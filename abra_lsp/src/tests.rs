use super::*;
use serde_json::{json, Value};

fn state(root: &Path) -> ServerState {
    ServerState {
        documents: Rc::new(HashMap::new()),
        analysis: None,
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
