use super::*;
use serde_json::{json, Value};

fn state(root: &Path) -> ServerState {
    ServerState {
        documents: Rc::new(HashMap::new()),
        analysis: None,
        diagnostic_uris: HashSet::new(),
        active_file_uri: None,
        workspace_root: root.to_owned(),
        root_file_override: None,
        standard_modules_dir: Rc::new(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../modules")
                .canonicalize()
                .unwrap(),
        ),
    }
}

fn open(connection: &Connection, state: &mut ServerState, path: &Path, text: &str) {
    handle_notification(
        connection,
        state,
        Notification::new(
            DidOpenTextDocument::METHOD.to_owned(),
            json!({"textDocument": {
                "uri": path_to_uri(path).unwrap(),
                "languageId": "abra", "version": 1, "text": text
            }}),
        ),
    )
    .unwrap();
}

fn request(
    server: &Connection,
    client: &Connection,
    state: &mut ServerState,
    method: &str,
    path: &Path,
    line: u32,
    character: u32,
) -> Value {
    handle_request(
        server,
        state,
        Request::new(
            1.into(),
            method.to_owned(),
            json!({
                "textDocument": {"uri": path_to_uri(path).unwrap()},
                "position": {"line": line, "character": character}
            }),
        ),
    )
    .unwrap();
    client
        .receiver
        .try_iter()
        .find_map(|message| match message {
            Message::Response(response) => {
                Some(response.response_result.expect("request should succeed"))
            }
            _ => None,
        })
        .expect("request should receive a response")
}

#[test]
fn file_uris_round_trip_reserved_characters_and_unicode() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a space/100% # café.abra");
    let uri = path_to_uri(&path).unwrap();
    assert!(uri
        .as_str()
        .contains("a%20space/100%25%20%23%20caf%C3%A9.abra"));
    assert_eq!(uri_to_path(&uri), Some(path));
    assert!(uri_to_path(&Uri::from_str("https://example.com/file.abra").unwrap()).is_none());
}

#[test]
fn escaped_file_names_use_unsaved_contents_and_publish_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    for name in ["with space.abra", "100% # café.abra"] {
        let path = root.join(name);
        std::fs::write(&path, "let value = 1\nvalue\n").unwrap();
        open(
            &server,
            &mut state,
            &path,
            "let value = \"unsaved\"\nvalue\n",
        );
        let uri = path_to_uri(&path).unwrap();
        assert!(client.receiver.try_iter().any(|message| match message {
            Message::Notification(notification) => {
                notification.method == "textDocument/publishDiagnostics"
                    && notification.params["uri"] == json!(uri)
            }
            _ => false,
        }));
        let result = request(
            &server,
            &client,
            &mut state,
            HoverRequest::METHOD,
            &path,
            1,
            1,
        );
        assert_eq!(result["contents"]["value"], "```abra\nstring\n```");
    }
}

#[test]
fn requests_work_when_returning_to_an_unrelated_open_file() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let a = root.join("a.abra");
    let b = root.join("b.abra");
    let source = "type Point = { x: int }\nlet p = Point(1)\np.x\n";

    // Each request must work as the first action after returning to A, without
    // the editor needing to resend didOpen or make a text edit.
    for method in [
        HoverRequest::METHOD,
        GotoDefinition::METHOD,
        Completion::METHOD,
    ] {
        open(&server, &mut state, &a, source);
        open(&server, &mut state, &b, "let other = 7\nother\n");
        let result = request(&server, &client, &mut state, method, &a, 2, 2);
        match method {
            HoverRequest::METHOD => assert_eq!(result["contents"]["value"], "```abra\nint\n```"),
            GotoDefinition::METHOD => {
                assert_eq!(result["uri"], json!(path_to_uri(&a).unwrap()));
                assert_eq!(
                    result["range"]["start"],
                    json!({"line": 0, "character": 15})
                );
            }
            Completion::METHOD => assert!(result
                .as_array()
                .unwrap()
                .iter()
                .any(|item| item["label"] == "x")),
            _ => unreachable!(),
        }
    }
}

#[test]
fn switching_documents_preserves_the_configured_root() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let main = root.join("main.abra");
    let other = root.join("other.abra");
    std::fs::write(&main, "let value = 42\nvalue\n").unwrap();
    state.root_file_override = Some("main.abra".to_owned());
    open(&server, &mut state, &other, "let other = 1\nother\n");
    let result = request(
        &server,
        &client,
        &mut state,
        HoverRequest::METHOD,
        &other,
        1,
        1,
    );
    assert!(result.is_null());
    assert!(state
        .analysis
        .as_ref()
        .unwrap()
        .file_id_for_path(&main)
        .is_some());
    assert!(state
        .analysis
        .as_ref()
        .unwrap()
        .file_id_for_path(&other)
        .is_none());
}

fn close(connection: &Connection, state: &mut ServerState, path: &Path) {
    handle_notification(
        connection,
        state,
        Notification::new(
            DidCloseTextDocument::METHOD.to_owned(),
            json!({"textDocument": {"uri": path_to_uri(path).unwrap()}}),
        ),
    )
    .unwrap();
}

#[test]
fn closing_a_document_restores_saved_contents_for_importers() {
    for (close_active, fixed_root) in [(false, false), (true, false), (true, true)] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().canonicalize().unwrap();
        let mut state = state(&root);
        let (server, client) = Connection::memory();
        let a = root.join("a.abra");
        let b = root.join("b.abra");
        let importer = "use a\nlet x = value()\nx\n";
        std::fs::write(&a, "fn value() -> int = 1\n").unwrap();
        std::fs::write(&b, importer).unwrap();
        if fixed_root {
            state.root_file_override = Some("b.abra".to_owned());
        }
        open(
            &server,
            &mut state,
            &a,
            "fn value() -> string = \"unsaved\"\n",
        );
        open(&server, &mut state, &b, importer);
        assert_eq!(
            request(&server, &client, &mut state, HoverRequest::METHOD, &b, 2, 0)["contents"]
                ["value"],
            "```abra\nstring\n```"
        );
        if close_active {
            open(
                &server,
                &mut state,
                &a,
                "fn value() -> string = \"unsaved\"\n",
            );
        }
        close(&server, &mut state, &a);
        assert!(!state
            .documents
            .contains_key(path_to_uri(&a).unwrap().as_str()));
        // Rechecking on close also replaces analysis which already contained B.
        assert_eq!(
            request(&server, &client, &mut state, HoverRequest::METHOD, &b, 2, 0)["contents"]
                ["value"],
            "```abra\nint\n```"
        );
    }
}

#[test]
fn closing_the_last_document_clears_analysis_and_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let path = root.join("unsaved.abra");
    open(&server, &mut state, &path, "unknown_name\n");
    client.receiver.try_iter().for_each(drop);
    close(&server, &mut state, &path);
    assert!(state.documents.is_empty());
    assert!(state.active_file_uri.is_none());
    assert!(state.analysis.is_none());
    let message = client.receiver.try_recv().unwrap();
    let Message::Notification(notification) = message else { panic!("expected diagnostics") };
    assert_eq!(
        notification.params["uri"],
        json!(path_to_uri(&path).unwrap())
    );
    assert_eq!(notification.params["diagnostics"], json!([]));
}

#[test]
fn language_features_use_utf16_positions_after_unicode() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let path = root.join("unicode.abra");
    open(&server, &mut state, &path,
        "let header = \"é😀\"\ntype Point = { x: int }\nlet p = Point(1)\nlet s = \"😀😀😀😀\"; p.x\n");
    let result = request(
        &server,
        &client,
        &mut state,
        HoverRequest::METHOD,
        &path,
        3,
        22,
    );
    assert_eq!(result["contents"]["value"], "```abra\nint\n```");
    let result = request(
        &server,
        &client,
        &mut state,
        GotoDefinition::METHOD,
        &path,
        3,
        22,
    );
    assert_eq!(
        result["range"],
        json!({"start": {"line": 1, "character": 15}, "end": {"line": 1, "character": 16}})
    );
    let result = request(
        &server,
        &client,
        &mut state,
        Completion::METHOD,
        &path,
        3,
        22,
    );
    assert!(result
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "x"));
}

#[test]
fn diagnostics_use_utf16_positions_after_unicode() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let path = root.join("unicode.abra");
    open(
        &server,
        &mut state,
        &path,
        "let header = \"é😀\"\nlet s = \"😀😀😀😀\"; missing\n",
    );
    let diagnostics = client
        .receiver
        .try_iter()
        .find_map(|message| match message {
            Message::Notification(notification)
                if notification.params["uri"] == json!(path_to_uri(&path).unwrap()) =>
            {
                Some(notification.params["diagnostics"].clone())
            }
            _ => None,
        })
        .unwrap();
    assert!(diagnostics.as_array().unwrap().iter().any(|diagnostic|
        diagnostic["range"] == json!({"start": {"line": 1, "character": 20}, "end": {"line": 1, "character": 27}})
    ), "unexpected diagnostics: {diagnostics}");
}

#[test]
fn position_conversion_handles_utf16_crlf_and_line_boundaries() {
    let file = FileData::new_simple(PathBuf::from("unicode.abra"), "aé😀z\r\n😀é\n".to_owned());
    assert_eq!(position_to_byte_offset(&file, Position::new(0, 4)), Some(7));
    assert_eq!(byte_offset_to_position(&file, 7), Position::new(0, 4));
    assert_eq!(position_to_byte_offset(&file, Position::new(0, 3)), None);
    assert_eq!(
        position_to_byte_offset(&file, Position::new(0, 99)),
        Some(8)
    );
    assert_eq!(
        position_to_byte_offset(&file, Position::new(1, 2)),
        Some(14)
    );
    assert_eq!(byte_offset_to_position(&file, 14), Position::new(1, 2));
    assert_eq!(
        position_to_byte_offset(&file, Position::new(2, 0)),
        Some(17)
    );
    assert_eq!(position_to_byte_offset(&file, Position::new(3, 0)), None);
}

fn diagnostics_for(client: &Connection, path: &Path) -> Option<Value> {
    let uri = json!(path_to_uri(path).unwrap());
    client
        .receiver
        .try_iter()
        .filter_map(|message| match message {
            Message::Notification(notification)
                if notification.method == "textDocument/publishDiagnostics"
                    && notification.params["uri"] == uri =>
            {
                Some(notification.params["diagnostics"].clone())
            }
            _ => None,
        })
        .last()
}

#[test]
fn removing_an_import_clears_its_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let main = root.join("main.abra");
    let helper = root.join("helper.abra");
    std::fs::write(&helper, "let bad: int = \"wrong\"\n").unwrap();
    let importer = "use helper\nlet x = 1\nx\n";
    open(&server, &mut state, &main, importer);
    assert!(!diagnostics_for(&client, &helper)
        .unwrap()
        .as_array()
        .unwrap()
        .is_empty());

    handle_notification(
        &server,
        &mut state,
        Notification::new(
            DidChangeTextDocument::METHOD.to_owned(),
            json!({
                "textDocument": {"uri": path_to_uri(&main).unwrap(), "version": 2},
                "contentChanges": [{"text": "let x = 1\nx\n"}]
            }),
        ),
    )
    .unwrap();
    assert_eq!(diagnostics_for(&client, &helper), Some(json!([])));
    assert!(!state
        .diagnostic_uris
        .contains(path_to_uri(&helper).unwrap().as_str()));

    // Reintroducing the import must publish real errors again.
    open(&server, &mut state, &main, importer);
    assert!(!diagnostics_for(&client, &helper)
        .unwrap()
        .as_array()
        .unwrap()
        .is_empty());
}

#[test]
fn closing_the_last_document_clears_imported_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let mut state = state(&root);
    let (server, client) = Connection::memory();
    let main = root.join("main.abra");
    let helper = root.join("helper.abra");
    std::fs::write(&helper, "let bad: int = \"wrong\"\n").unwrap();
    open(&server, &mut state, &main, "use helper\nlet x = 1\n");
    assert!(!diagnostics_for(&client, &helper)
        .unwrap()
        .as_array()
        .unwrap()
        .is_empty());
    close(&server, &mut state, &main);
    assert_eq!(diagnostics_for(&client, &helper), Some(json!([])));
    assert!(state.diagnostic_uris.is_empty());
}
