/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

use lsp_server::{Message, Notification, Request};
use serde_json::json;
use std::io::BufReader;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

struct Server(Child);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

#[test]
fn shutdown_and_exit_terminate_the_server() {
    let mut server = Server(
        Command::new(env!("CARGO_BIN_EXE_abra-lsp"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let mut input = server.0.stdin.take().unwrap();
    let mut output = BufReader::new(server.0.stdout.take().unwrap());
    let (sender, receiver) = mpsc::channel();
    let reader = thread::spawn(move || {
        while let Some(message) = Message::read(&mut output).unwrap() {
            if sender.send(message).is_err() {
                break;
            }
        }
    });

    Message::Request(Request::new(
        1.into(),
        "initialize".to_owned(),
        json!({
            "processId": null, "capabilities": {}
        }),
    ))
    .write(&mut input)
    .unwrap();
    let Message::Response(response) = receiver.recv_timeout(Duration::from_secs(5)).unwrap() else {
        panic!("expected initialize response")
    };
    assert_eq!(response.id, 1.into());
    assert!(response.response_result.is_ok());
    Message::Notification(Notification::new("initialized".to_owned(), json!({})))
        .write(&mut input)
        .unwrap();

    Message::Request(Request::new(2.into(), "shutdown".to_owned(), json!(null)))
        .write(&mut input)
        .unwrap();
    let Message::Response(response) = receiver.recv_timeout(Duration::from_secs(5)).unwrap() else {
        panic!("expected shutdown response")
    };
    assert_eq!(response.id, 2.into());
    assert!(response.response_result.is_ok());
    Message::Notification(Notification::new("exit".to_owned(), json!(null)))
        .write(&mut input)
        .unwrap();

    // Keep stdin open: receipt of exit must be sufficient to stop all I/O threads.
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        if let Some(status) = server.0.try_wait().unwrap() {
            break status;
        }
        assert!(
            Instant::now() < deadline,
            "server did not exit after shutdown and exit"
        );
        thread::sleep(Duration::from_millis(10));
    };
    assert!(
        status.success(),
        "server failed to shut down cleanly: {status}"
    );
    reader.join().unwrap();
}
