//! Unit tests of the witness-graph walk on hand-built execution graphs: labels the public API
//! cannot produce in an export (samples, inboxes), value refusals, and choice encodings.

use crate::channel::Thread;
use crate::conformance::witness_graph::threads_json;
use crate::event::Event;
use crate::event_label::{
    Begin, CToss, Choice, End, Inbox, LabelEnum, MonitorSends, RecvMsg, Sample, SendMsg, TCreate,
};
use crate::exec_graph::ExecutionGraph;
use crate::loc::{CommunicationModel, Loc, RecvLoc, SendLoc};
use crate::msg::Val;
use crate::runtime::task::TaskId;
use crate::thread::{construct_thread_id, main_thread_id};

/// main = t0 creates `v` = t1. Returns the graph after both BEGINs and the TCREATE.
fn two_threads() -> ExecutionGraph {
    let mut g = ExecutionGraph::new();
    let (t0, t1) = (main_thread_id(), construct_thread_id(1));
    let tc = TCreate::new(Event::new(t0, 1), t1, Some("v".to_owned()), false, None, vec![], vec![]);
    g.add_label(LabelEnum::TCreate(tc.clone()));
    g.add_new_thread(tc, TaskId(1));
    g.add_label(LabelEnum::Begin(Begin::new(Event::new(t1, 0), Some(Event::new(t0, 1)), None)));
    g
}

fn send(at: Event, to: Loc, v: Val) -> LabelEnum {
    LabelEnum::SendMsg(SendMsg::new(at, SendLoc::new(&to, at.thread, None), CommunicationModel::default(),
        v, MonitorSends::new(), false))
}

fn thread_loc(n: u32) -> Loc {
    Loc::new(Thread(construct_thread_id(n)))
}

fn recv(at: Event, rf: Option<Event>, non_blocking: bool) -> LabelEnum {
    let me = thread_loc(at.thread.to_number());
    LabelEnum::RecvMsg(RecvMsg::new(at, RecvLoc::new(vec![&me], None), CommunicationModel::default(),
        rf, non_blocking))
}

fn vis(names: &[&str]) -> Vec<String> {
    names.iter().map(|s| s.to_string()).collect()
}

#[test]
fn a_sample_anywhere_refuses_the_graph() {
    let mut g = ExecutionGraph::new();
    g.add_label(LabelEnum::Sample(Sample::new(Event::new(main_thread_id(), 1),
        serde_json::json!(3), vec![])));
    let r = threads_json(&g, &[]);
    assert!(matches!(&r, Err(e) if e.starts_with("unsupported event ") && e.contains("Sample")), "conformance: {r:?}");
}

#[test]
fn an_inbox_refuses_the_graph() {
    let mut g = ExecutionGraph::new();
    let me = thread_loc(0);
    g.add_label(LabelEnum::Inbox(Inbox::new(Event::new(main_thread_id(), 1),
        RecvLoc::new(vec![&me], None), CommunicationModel::default(), None, 0, None)));
    let r = threads_json(&g, &[]);
    assert!(matches!(&r, Err(e) if e.starts_with("unsupported event ") && e.contains("Inbox")), "conformance: {r:?}");
}

#[test]
fn a_send_to_a_channel_refuses_the_graph() {
    let mut g = ExecutionGraph::new();
    g.add_label(send(Event::new(main_thread_id(), 1), Loc::new(7u32), Val::new(1usize)));
    let r = threads_json(&g, &[]);
    assert!(matches!(&r, Err(e) if e.starts_with("unsupported event ")), "conformance: {r:?}");
}

#[test]
fn value_refusals_visible_and_invisible() {
    let (t0, t1) = (main_thread_id(), construct_thread_id(1));
    // main (invisible) sends a float that `v` reads, and a float nobody reads.
    let mut g = two_threads();
    g.add_label(send(Event::new(t0, 2), thread_loc(1), Val::new(0.5f64)));
    g.add_label(send(Event::new(t0, 3), thread_loc(0), Val::new(2.5f64)));
    g.add_label(recv(Event::new(t1, 1), Some(Event::new(t0, 2)), false));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 2), Val::new(()))));
    // Read by a visible thread: refused.
    assert!(threads_json(&g, &vis(&["v"])).is_err());
    // Nobody visible: both written opaque.
    let t = threads_json(&g, &[]).unwrap();
    let v: serde_json::Value = serde_json::from_str(&t).unwrap();
    assert!(v[0]["events"][2]["v"]["opaque"].is_string(), "conformance: {t}");
    assert!(v[0]["events"][3]["v"]["opaque"].is_string(), "conformance: {t}");
    assert_eq!(v[0]["events"][2]["v"].as_object().unwrap().len(), 1, "conformance: {t}");
    // Sent by a visible thread: refused, even though nobody reads it.
    let mut g = two_threads();
    g.add_label(send(Event::new(t1, 1), thread_loc(0), Val::new(0.5f64)));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 2), Val::new(()))));
    assert!(threads_json(&g, &vis(&["v"])).is_err());
    assert!(threads_json(&g, &[]).is_ok());
    // An encodable value of a visible thread is written in the interchange encoding.
    let mut g = two_threads();
    g.add_label(send(Event::new(t1, 1), thread_loc(0), Val::new(Some(3usize))));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 2), Val::new(()))));
    let t = threads_json(&g, &vis(&["v"])).unwrap();
    assert!(t.contains("{\"e\":\"SEND\",\"to\":0,\"v\":{\"t\":\"Some\",\"f\":[3]}}"), "conformance: {t}");
}

#[test]
fn choices_receives_and_positions() {
    let (t0, t1) = (main_thread_id(), construct_thread_id(1));
    let mut g = two_threads();
    let mut c = Choice::new(Event::new(t1, 1), &mut (4..=6));
    c.set_result(6);
    g.add_label(LabelEnum::Choice(c));
    // A one-option choice takes no position.
    g.add_label(LabelEnum::Choice(Choice::new(Event::new(t1, 2), &mut (9..=9))));
    g.add_label(LabelEnum::CToss(CToss::new(Event::new(t1, 3), true)));
    g.add_label(LabelEnum::CToss(CToss::new(Event::new(t1, 4), false)));
    g.add_label(send(Event::new(t0, 2), thread_loc(1), Val::new(5usize)));
    g.add_label(recv(Event::new(t1, 5), Some(Event::new(t0, 2)), true));
    g.add_label(recv(Event::new(t1, 6), None, true));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 7), Val::new(()))));
    let t = threads_json(&g, &vis(&["v"])).unwrap();
    assert_eq!(t, concat!(
        "[{\"name\":\"main\",\"daemon\":false,\"events\":[{\"e\":\"BEGIN\"},",
        "{\"e\":\"TCREATE\",\"child\":1},{\"e\":\"SEND\",\"to\":1,\"v\":5},{\"e\":\"END\"}]},",
        "{\"name\":\"v\",\"daemon\":false,\"events\":[{\"e\":\"BEGIN\"},",
        "{\"e\":\"NONDET\",\"n\":3,\"i\":2,\"lo\":4},{\"e\":\"NONDET\",\"n\":2,\"i\":1},",
        "{\"e\":\"NONDET\",\"n\":2,\"i\":0},{\"e\":\"RECV\",\"mode\":\"try\",\"rf\":[0,2]},",
        "{\"e\":\"RECV\",\"mode\":\"try\",\"rf\":null},{\"e\":\"END\"}]}]"));
}

#[test]
fn a_choice_over_every_usize_has_two_to_the_64_options() {
    let t1 = construct_thread_id(1);
    let mut g = two_threads();
    let mut c = Choice::new(Event::new(t1, 1), &mut (0..=usize::MAX));
    c.set_result(5);
    g.add_label(LabelEnum::Choice(c));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 2), Val::new(()))));
    let t = threads_json(&g, &vis(&["v"])).unwrap();
    assert!(t.contains("{\"e\":\"NONDET\",\"n\":18446744073709551616,\"i\":5,\"lo\":0}"),
        "conformance: {t}");
    let mut g = two_threads();
    let mut c = Choice::new(Event::new(t1, 1), &mut (1..=usize::MAX));
    c.set_result(usize::MAX);
    g.add_label(LabelEnum::Choice(c));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 2), Val::new(()))));
    let t = threads_json(&g, &vis(&["v"])).unwrap();
    assert!(t.contains("{\"e\":\"NONDET\",\"n\":18446744073709551615,\"i\":18446744073709551614,\"lo\":1}"),
        "conformance: {t}");
}

#[test]
fn the_deprecated_cd_model_is_written_causal() {
    use crate::conformance::witness_graph::model_label;
    use crate::ConsType;
    #[allow(deprecated)]
    let cd = ConsType::CD;
    assert_eq!(model_label(cd), "causal");
    assert_eq!(model_label(ConsType::Causal), "causal");
    assert_eq!(model_label(ConsType::FIFO), "fifo");
    assert_eq!(model_label(ConsType::Bag), "bag");
}

// =========================================================================
// Hiding (HIDING-DESIGN §5, O5): the graph's `"hidden":true`, its reader, the replay's
// `visibility` deviation, and the ⊥ rule of `is_visible` on hand-built graphs. The tester's.
// =========================================================================

use crate::conformance::obs::is_visible;
use crate::conformance::witness_graph::RunIdentity;
use crate::conformance::witness_json::{check_graph, Ev, Graph};
use crate::conformance::witness_replay::{replay, ReplayResult};
use crate::event_label::Annotation;
use crate::Visibility;

const INV: Annotation = Annotation::Explicit(Visibility::Invisible);
const VIS: Annotation = Annotation::Explicit(Visibility::Visible);

fn send_as(at: Event, to: Loc, v: Val, a: Annotation) -> LabelEnum {
    match send(at, to, v) {
        LabelEnum::SendMsg(s) => LabelEnum::SendMsg(s.annotated(a)),
        _ => unreachable!(),
    }
}

fn recv_as(at: Event, rf: Option<Event>, non_blocking: bool, a: Annotation) -> LabelEnum {
    match recv(at, rf, non_blocking) {
        LabelEnum::RecvMsg(r) => LabelEnum::RecvMsg(r.annotated(a)),
        _ => unreachable!(),
    }
}

/// main (undeclared) sends 5 to `v` with `m`; `v` receives it blocking with `r`, polls ⊥ with
/// `p`, and sends 6 and 7 to main with `s6`, `s7`.
fn hiding_graph(m: Annotation, r: Annotation, p: Annotation, s6: Annotation, s7: Annotation) -> ExecutionGraph {
    let (t0, t1) = (main_thread_id(), construct_thread_id(1));
    let mut g = two_threads();
    g.add_label(send_as(Event::new(t0, 2), thread_loc(1), Val::new(5usize), m));
    g.add_label(recv_as(Event::new(t1, 1), Some(Event::new(t0, 2)), false, r));
    g.add_label(recv_as(Event::new(t1, 2), None, true, p));
    g.add_label(send_as(Event::new(t1, 3), thread_loc(0), Val::new(6usize), s6));
    g.add_label(send_as(Event::new(t1, 4), thread_loc(0), Val::new(7usize), s7));
    g.add_label(LabelEnum::End(End::new(Event::new(t1, 5), Val::new(()))));
    g
}

const HIDING_MAIN: &str = "[{\"name\":\"main\",\"daemon\":false,\"events\":[{\"e\":\"BEGIN\"},{\"e\":\"TCREATE\",\"child\":1},";

/// Writer: a send or receive marked `Invisible` ends with `"hidden":true` — on an undeclared
/// thread too (main), on a blocking and on a ⊥ try receive; `Default` and explicit `Visible`
/// write nothing. Failing direction: the member on `Visible`, missing on one kind, or placed
/// before the last key.
#[test]
fn hidden_sends_and_receives_write_hidden_true() {
    let g = hiding_graph(INV, INV, INV, Annotation::Default, VIS);
    let t = threads_json(&g, &vis(&["v"])).unwrap();
    assert_eq!(t, [
        HIDING_MAIN,
        "{\"e\":\"SEND\",\"to\":1,\"v\":5,\"hidden\":true},{\"e\":\"END\"}]},",
        "{\"name\":\"v\",\"daemon\":false,\"events\":[{\"e\":\"BEGIN\"},",
        "{\"e\":\"RECV\",\"mode\":\"block\",\"rf\":[0,2],\"hidden\":true},",
        "{\"e\":\"RECV\",\"mode\":\"try\",\"rf\":null,\"hidden\":true},",
        "{\"e\":\"SEND\",\"to\":0,\"v\":6},{\"e\":\"SEND\",\"to\":0,\"v\":7},{\"e\":\"END\"}]}]",
    ].concat(), "conformance: {t}");
}

/// Writer: `Default` and explicit `Visible` are not told apart, and a graph without hiding is
/// written byte for byte as before (no `hidden` member anywhere).
#[test]
fn default_and_explicit_visible_write_the_same_graph() {
    let d = Annotation::Default;
    let plain = threads_json(&hiding_graph(d, d, d, d, d), &vis(&["v"])).unwrap();
    let visible = threads_json(&hiding_graph(VIS, VIS, VIS, VIS, VIS), &vis(&["v"])).unwrap();
    assert_eq!(plain, visible);
    assert!(!plain.contains("hidden"), "conformance: {plain}");
    assert_eq!(plain, [
        HIDING_MAIN,
        "{\"e\":\"SEND\",\"to\":1,\"v\":5},{\"e\":\"END\"}]},",
        "{\"name\":\"v\",\"daemon\":false,\"events\":[{\"e\":\"BEGIN\"},",
        "{\"e\":\"RECV\",\"mode\":\"block\",\"rf\":[0,2]},",
        "{\"e\":\"RECV\",\"mode\":\"try\",\"rf\":null},",
        "{\"e\":\"SEND\",\"to\":0,\"v\":6},{\"e\":\"SEND\",\"to\":0,\"v\":7},{\"e\":\"END\"}]}]",
    ].concat(), "conformance: {plain}");
}

/// A whole graph file around `threads` (visible `v`), as an export store writes it.
fn graph_file(threads: &str) -> String {
    let run = RunIdentity {
        side: "impl".to_owned(),
        args: vec![],
        model: "causal".to_owned(),
        seed: None,
        threshold: None,
        entry: "t".to_owned(),
        source: "\"unknown\"".to_owned(),
        warning: None,
        producer: "export",
    };
    let export = "{\"format\":1,\"tool\":\"traceforge\",\"program\":\"p\",\"size\":\"s\",\"visible\":[\"v\"],\
                  \"model\":\"p2p\",\"enumeration\":\"complete\",\"encoding\":1}";
    format!(
        "{{\"witness\":1,\"line\":\"l\",\"export\":{export},\"run\":{},\"join\":null,\"nearest\":null,\"threads\":{threads}}}",
        run.json(Some(1))
    )
}

/// The `hidden` flags of a read graph's sends and receives, thread by thread.
fn hidden_flags(g: &Graph) -> Vec<Vec<bool>> {
    g.events
        .iter()
        .map(|evs| {
            evs.iter()
                .filter_map(|e| match e {
                    Ev::Send { hidden, .. } | Ev::Recv { hidden, .. } => Some(*hidden),
                    _ => None,
                })
                .collect()
        })
        .collect()
}

/// Round trip: written with and without `hidden`, read back with the same flags, and the rest
/// of each event unchanged. Failing direction: the reader dropping the member or refusing it.
#[test]
fn the_hidden_member_round_trips() {
    let d = Annotation::Default;
    let hidden = graph_file(&threads_json(&hiding_graph(INV, d, INV, INV, VIS), &vis(&["v"])).unwrap());
    let g = check_graph(&hidden).unwrap_or_else(|e| panic!("conformance: {e}: {hidden}"));
    assert_eq!(hidden_flags(&g), vec![vec![true], vec![false, true, true, false]]);
    assert!(matches!(&g.events[1][2], Ev::Recv { try_: true, rf: None, hidden: true }), "conformance: {:?}", g.events[1]);
    assert!(matches!(&g.events[0][2], Ev::Send { to: 1, v: Some(v), hidden: true } if v == "5"), "conformance: {:?}", g.events[0]);
    let plain = graph_file(&threads_json(&hiding_graph(d, d, d, d, d), &vis(&["v"])).unwrap());
    let g = check_graph(&plain).unwrap_or_else(|e| panic!("conformance: {e}: {plain}"));
    assert_eq!(hidden_flags(&g), vec![vec![false], vec![false, false, false, false]]);
    assert!(matches!(&g.events[1][1], Ev::Recv { try_: false, rf: Some((0, 2)), hidden: false }), "conformance: {:?}", g.events[1]);
}

/// Reader: `hidden` takes only the value `true`, only on `SEND` and `RECV`, only as the last key.
/// Each mutation of an accepted file must be refused. Failing direction: any one accepted.
#[test]
fn the_reader_refuses_any_other_hidden() {
    let d = Annotation::Default;
    let good = graph_file(&threads_json(&hiding_graph(INV, INV, d, d, d), &vis(&["v"])).unwrap());
    check_graph(&good).unwrap_or_else(|e| panic!("conformance: {e}: {good}"));
    let send_h = "{\"e\":\"SEND\",\"to\":1,\"v\":5,\"hidden\":true}";
    let recv_h = "{\"e\":\"RECV\",\"mode\":\"block\",\"rf\":[0,2],\"hidden\":true}";
    assert!(good.contains(send_h) && good.contains(recv_h), "conformance: {good}");
    let mut bad: Vec<(&str, String)> = Vec::new();
    for (what, v) in [("false", "false"), ("1", "1"), ("a string", "\"true\""), ("null", "null"), ("an object", "{}")] {
        bad.push((what, good.replacen(send_h, &send_h.replace(":true}", &format!(":{v}}}")), 1)));
        bad.push((what, good.replacen(recv_h, &recv_h.replace(":true}", &format!(":{v}}}")), 1)));
    }
    bad.push(("not last on SEND", good.replacen(send_h, "{\"e\":\"SEND\",\"to\":1,\"hidden\":true,\"v\":5}", 1)));
    bad.push(("not last on RECV", good.replacen(recv_h, "{\"e\":\"RECV\",\"hidden\":true,\"mode\":\"block\",\"rf\":[0,2]}", 1)));
    bad.push(("on BEGIN", good.replacen("{\"e\":\"BEGIN\"}", "{\"e\":\"BEGIN\",\"hidden\":true}", 1)));
    bad.push(("on END", good.replacen("{\"e\":\"END\"}", "{\"e\":\"END\",\"hidden\":true}", 1)));
    bad.push(("on TCREATE", good.replacen("{\"e\":\"TCREATE\",\"child\":1}", "{\"e\":\"TCREATE\",\"child\":1,\"hidden\":true}", 1)));
    bad.push(("twice", good.replacen(send_h, "{\"e\":\"SEND\",\"to\":1,\"v\":5,\"hidden\":true,\"hidden\":true}", 1)));
    for (what, text) in &bad {
        assert_ne!(text, &good, "conformance: the mutation {what} did not apply");
        assert!(check_graph(text).is_err(), "conformance: hidden {what} accepted: {text}");
    }
}

/// `is_visible` on hand-built graphs: a receive with no `rf` is never visible — a try receive
/// of a declared thread, `Default` or explicit `Visible` — while the same try receive that read
/// a message is. Failing direction: the ⊥ rule missing, or applied to every try receive.
#[test]
fn is_visible_drops_only_the_bottom_receive() {
    let (t0, t1) = (main_thread_id(), construct_thread_id(1));
    for a in [Annotation::Default, VIS] {
        let mut g = two_threads();
        g.add_label(send(Event::new(t0, 2), thread_loc(1), Val::new(5usize)));
        g.add_label(recv_as(Event::new(t1, 1), Some(Event::new(t0, 2)), true, a));
        g.add_label(recv_as(Event::new(t1, 2), None, true, a));
        g.add_label(LabelEnum::End(End::new(Event::new(t1, 3), Val::new(()))));
        assert!(is_visible(&g, Event::new(t1, 1), &vis(&["v"])), "conformance: {a:?}: a try receive that read");
        assert!(!is_visible(&g, Event::new(t1, 2), &vis(&["v"])), "conformance: {a:?}: ⊥ visible");
        // The graph file keeps the ⊥ receive (it stays in porf); only the word drops it.
        let t = threads_json(&g, &vis(&["v"])).unwrap();
        assert!(t.contains("{\"e\":\"RECV\",\"mode\":\"try\",\"rf\":null}"), "conformance: {t}");
    }
}

// ---- replay: the `visibility` deviation ----

/// `v` sends 5 to main (`send`), polls ⊥ (`poll`); main receives the 5 blocking (`recv`). `None`
/// is the unannotated call.
fn hv(send: Option<Visibility>, recv: Option<Visibility>, poll: Option<Visibility>) {
    let main = main_thread_id();
    let _v = crate::thread::Builder::new()
        .name("v".to_owned())
        .spawn(move || {
            match send {
                Some(s) => crate::send_msg_as(main, s, 5usize),
                None => crate::send_msg(main, 5usize),
            }
            let _: Option<usize> = match poll {
                Some(p) => crate::recv_msg_as(p),
                None => crate::recv_msg(),
            };
        })
        .unwrap();
    let _: usize = match recv {
        Some(r) => crate::recv_msg_block_as(r),
        None => crate::recv_msg_block(),
    };
}

type Hv = (Option<Visibility>, Option<Visibility>, Option<Visibility>);

/// The graph file of `hv(rec)`'s one execution, read back.
fn recorded(rec: Hv) -> Graph {
    let g = crate::conformance::testing::run_once(crate::Config::builder().build(), move || hv(rec.0, rec.1, rec.2));
    let text = graph_file(&threads_json(&g, &vis(&["v"])).unwrap());
    check_graph(&text).unwrap_or_else(|e| panic!("conformance: {e}: {text}"))
}

/// Replays `hv(now)` along the graph of `hv(rec)`.
fn replay_hv(rec: Hv, now: Hv) -> (Graph, ReplayResult) {
    let g = recorded(rec);
    let r = replay(crate::Config::builder().build(), std::sync::Arc::new(move || hv(now.0, now.1, now.2)), &g)
        .unwrap_or_else(|e| panic!("conformance: replay failed: {e}"));
    (g, r.result)
}

/// The position of the `n`-th send or receive (by `pick`) of the graph thread named `name`.
fn pos_of(g: &Graph, name: &str, pick: fn(&Ev) -> bool) -> (usize, usize) {
    let t = g.names.iter().position(|n| n.as_deref() == Some(name)).expect("conformance: a thread");
    let k = g.events[t].iter().position(pick).expect("conformance: an event");
    (t, k)
}

fn is_send(e: &Ev) -> bool {
    matches!(e, Ev::Send { .. })
}
fn is_block_recv(e: &Ev) -> bool {
    matches!(e, Ev::Recv { try_: false, .. })
}
fn is_poll(e: &Ev) -> bool {
    matches!(e, Ev::Recv { try_: true, rf: None, .. })
}

fn expect_visibility(rec: Hv, now: Hv, name: &str, pick: fn(&Ev) -> bool) {
    let (g, r) = replay_hv(rec, now);
    let at = pos_of(&g, name, pick);
    match r {
        ReplayResult::Deviation(d) => {
            assert_eq!((d.kind, d.at, d.thread.as_deref()), ("visibility", at, Some(name)),
                "conformance: {rec:?} replayed as {now:?}: {d:?}");
            assert!(d.expected.is_some() && d.actual.is_some(), "conformance: {d:?}");
        }
        other => panic!("conformance: {rec:?} replayed as {now:?}: {other:?}, not a visibility deviation"),
    }
}

fn expect_reproduced(rec: Hv, now: Hv) {
    let (_, r) = replay_hv(rec, now);
    assert!(matches!(r, ReplayResult::Reproduced { .. }), "conformance: {rec:?} replayed as {now:?}: {r:?}");
}

const I: Option<Visibility> = Some(Visibility::Invisible);
const V: Option<Visibility> = Some(Visibility::Visible);
const D: Option<Visibility> = None;

/// The premise of the replay tests: the recorded files carry `hidden` where `hv` hides.
#[test]
fn replay_premise_the_recorded_flags() {
    let g = recorded((I, D, I));
    let flags = |name: &str, pick: fn(&Ev) -> bool| {
        let (t, k) = pos_of(&g, name, pick);
        matches!(g.events[t][k], Ev::Send { hidden: true, .. } | Ev::Recv { hidden: true, .. })
    };
    assert!(flags("v", is_send) && flags("v", is_poll) && !flags("main", is_block_recv));
    let g = recorded((D, D, D));
    assert!(hidden_flags(&g).iter().flatten().all(|h| !h));
}

/// A send hidden on one side only deviates with `visibility` at the send, both directions.
#[test]
fn replay_a_send_whose_hiding_changed_deviates() {
    expect_visibility((D, D, D), (I, D, D), "v", is_send);
    expect_visibility((I, D, D), (D, D, D), "v", is_send);
    expect_visibility((I, D, D), (V, D, D), "v", is_send);
}

/// A blocking receive hidden on one side only deviates at the receive, both directions.
#[test]
fn replay_a_receive_whose_hiding_changed_deviates() {
    expect_visibility((D, D, D), (D, I, D), "main", is_block_recv);
    expect_visibility((D, I, D), (D, V, D), "main", is_block_recv);
}

/// A ⊥ poll is still a graph event with a hidden-ness: changing it deviates too, both directions.
#[test]
fn replay_a_bottom_poll_whose_hiding_changed_deviates() {
    expect_visibility((D, D, I), (D, D, D), "v", is_poll);
    expect_visibility((D, D, V), (D, D, I), "v", is_poll);
}

/// Equal hidden-ness reproduces, and `Default` against explicit `Visible` is no deviation (the
/// file does not tell them apart).
#[test]
fn replay_equal_hiding_reproduces() {
    expect_reproduced((D, D, D), (D, D, D));
    expect_reproduced((I, I, I), (I, I, I));
    expect_reproduced((D, D, D), (V, V, V));
    expect_reproduced((V, V, V), (D, D, D));
    expect_reproduced((I, V, I), (I, D, I));
}
