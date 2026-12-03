use super::*;
use std::any::TypeId;

#[test]
fn ei_fixed_type_set_and_std_hash() {
    fn check<T: Default + Hash + 'static>() {
        let value = T::default();
        let mut expected = DefaultHasher::new();
        value.hash(&mut expected);
        let mut actual = DefaultHasher::new();
        value_hashers()[&TypeId::of::<T>()](&value, &mut actual);
        assert_eq!(actual.finish(), expected.finish());
    }
    macro_rules! third {
        ($t:ty, $u:ty; $($v:ty),*) => { $(check::<($t, $u, $v)>();)* };
    }
    macro_rules! second {
        ($t:ty; $($u:ty),*) => { $(
            check::<($t, $u)>();
            third!($t, $u; u8, u16, u32, u64, u128, usize,
                i8, i16, i32, i64, i128, isize, char, bool, String);
        )* };
    }
    macro_rules! first {
        ($($t:ty),*) => { $(
            check::<$t>();
            check::<Vec<$t>>();
            check::<Option<$t>>();
            second!($t; u8, u16, u32, u64, u128, usize,
                i8, i16, i32, i64, i128, isize, char, bool, String);
        )* };
    }
    first!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, char, bool, String);
    // Updated by the tester (feat/cj-dechash): DecVal is registered, so the set
    // is the fixed EI-0.2 set plus one, and DecVal's hasher is its std Hash.
    use crate::conformance::interchange::DecVal;
    let value = DecVal("{\"t\":\"Acq\",\"f\":[0]}".into());
    let mut expected = DefaultHasher::new();
    value.hash(&mut expected);
    let mut actual = DefaultHasher::new();
    value_hashers()[&TypeId::of::<DecVal>()](&value, &mut actual);
    assert_eq!(actual.finish(), expected.finish());
    assert_eq!(value_hashers().len(), 3 * 15 + 15 * 15 + 15 * 15 * 15 + 1);
    for excluded in [
        TypeId::of::<f32>(),
        TypeId::of::<f64>(),
        TypeId::of::<&str>(),
        TypeId::of::<()>(),
        TypeId::of::<Vec<Option<u64>>>(),
    ] {
        assert!(!value_hashers().contains_key(&excluded));
    }
}

#[test]
fn ei_key_uses_values_kinds_and_concrete_types() {
    fn sig(value: crate::Val, recv: bool) -> Sig {
        let obs = if recv {
            Obs::Recv(Some(value))
        } else {
            Obs::Send(value)
        };
        Sig::from_words(
            [("a".into(), Status::Done)].into(),
            [("a".into(), vec![obs])].into(),
        )
    }
    let a = sig(crate::Val::new(1u64), false);
    assert_ne!(a.value_key(), sig(crate::Val::new(2u64), false).value_key());
    assert_ne!(a.value_key(), sig(crate::Val::new(1u64), true).value_key());
    assert_ne!(a.value_key(), sig(crate::Val::new(1i64), false).value_key());
    let mut renamed = crate::Val::new(1u64);
    renamed.type_name = "not the type".into();
    assert_eq!(a.value_key(), sig(renamed, false).value_key());
    // Unsupported scalars and containers stay constant within a shape.
    assert_eq!(
        sig(crate::Val::new("a"), false).value_key(),
        sig(crate::Val::new("b"), false).value_key()
    );
    assert_eq!(
        sig(crate::Val::new(1.0f64), false).value_key(),
        sig(crate::Val::new(2.0f64), false).value_key()
    );
    assert_ne!(
        sig(crate::Val::new((1u64, 'a', String::from("x"))), false).value_key(),
        sig(crate::Val::new((1u64, 'a', String::from("y"))), false).value_key()
    );
}

/// Added by the tester (feat/cj-dechash): the key of signatures decoded from a
/// summary file. Lines over `a`, `b` that differ only in one value get distinct
/// keys (all 2000 pairwise distinct; with the constant contribution all were
/// equal); lines whose signatures are equal get equal keys, including two lines
/// of one normal form (with and without `n`) and lines differing only in
/// `counts`. Failing direction: DecVal unregistered (one key for all), or a key
/// that reads anything outside the canonical string (unequal keys for equal
/// signatures).
#[test]
fn dv_decoded_keys_separate_values_and_follow_equality() {
    use crate::conformance::interchange::{parse_line, DecVal};
    use std::collections::HashSet;
    let names: Vec<String> = vec!["a".into(), "b".into()];
    let line = |sent: &str, got: &str, ab: u32| {
        format!(
            r#"{{"statuses":{{"a":"done","b":"done"}},"words":{{"a":[{{"s":{sent}}}],"b":[{{"r":{got}}}]}},"counts":[0,{ab}]}}"#
        )
    };
    let acq = |k: u64| format!(r#"{{"t":"Acq","f":[{k}]}}"#);
    let parse = |l: &str| parse_line(l, &names).unwrap_or_else(|e| panic!("conformance: dechash: {l}: {e}"));
    let (_, base) = parse(&line(&acq(0), &acq(0), 1));
    let mut keys = HashSet::new();
    for k in 0..1000u64 {
        // the sent value only, then the received value only
        for l in [line(&acq(k + 1), &acq(0), 1), line(&acq(0), &acq(k + 1), 1)] {
            let (_, s) = parse(&l);
            assert_eq!(s.hash, base.hash, "conformance: dechash: one shape: {l}");
            assert!(s.sig != base.sig, "conformance: dechash: unequal signatures: {l}");
            assert_ne!(s.sig.value_key(), base.sig.value_key(), "conformance: dechash: {l}");
            assert!(keys.insert(s.sig.value_key()), "conformance: dechash: a repeated key: {l}");
        }
    }
    assert_eq!(keys.len(), 2000);
    // Strings and lists decode to DecVal too, and are told apart.
    let (_, x) = parse(&line(r#""x""#, &acq(0), 1));
    let (_, y) = parse(&line(r#""y""#, &acq(0), 1));
    let (_, l) = parse(&line("[1,2]", &acq(0), 1));
    let (_, m) = parse(&line("[1,3]", &acq(0), 1));
    assert_ne!(x.sig.value_key(), y.sig.value_key());
    assert_ne!(l.sig.value_key(), m.sig.value_key());
    // Equal signatures, equal keys: one normal form written with and without
    // `n`, and the same words with other counts.
    let plain = line(&acq(7), &acq(7), 1);
    let with_n = format!("{},\"n\":5}}", &plain[..plain.len() - 1]);
    let (k1, s1) = parse(&plain);
    let (k2, s2) = parse(&with_n);
    let (k3, s3) = parse(&line(&acq(7), &acq(7), 0));
    assert_eq!(k1, k2, "conformance: dechash: one normal form");
    assert_ne!(k1, k3);
    assert!(s1.sig == s2.sig && s1.sig == s3.sig);
    assert_eq!(s1.sig.value_key(), s2.sig.value_key());
    assert_eq!(s1.sig.value_key(), s3.sig.value_key());
    // and the same as a signature built by hand from the canonical strings
    let hand = Sig::from_words(
        [("a".into(), Status::Done), ("b".into(), Status::Done)].into(),
        [
            ("a".into(), vec![Obs::Send(crate::Val::new(DecVal(acq(7))))]),
            ("b".into(), vec![Obs::Recv(Some(crate::Val::new(DecVal(acq(7)))))]),
        ]
        .into(),
    );
    assert!(hand == s1.sig);
    assert_eq!(hand.value_key(), s1.sig.value_key());
}

// ---------------------------------------------------------------------------
// Default: a value outside the fixed set
// and the registry keeps the constant key (as before item 2). With `value_key_by_rendering` on
// (here the thread-local `with_rendering_key(true, ..)`), such a value is keyed by its `{:?}`
// rendering parsed by G1's grammar (`interchange::rendering_key`: a set's elements by their sorted
// hashes); a rendering the grammar refuses (a float, a map, a hand-written `Debug` outside it)
// keeps the constant. A fixed-set or registered type keeps its hasher either way.
// ---------------------------------------------------------------------------

mod n5_debug_key {
    use super::*;

    fn sig_of<T: crate::msg::Message + 'static>(v: T) -> Sig {
        Sig::from_words(
            [("a".into(), Status::Done)].into(),
            [("a".into(), vec![Obs::Send(crate::Val::new(v))])].into(),
        )
    }

    fn key<T: crate::msg::Message + 'static>(v: T) -> u64 {
        sig_of(v).value_key()
    }

    /// `run` with the rendering key on (this thread only).
    fn on(run: impl FnOnce()) {
        with_rendering_key(true, run)
    }

    #[derive(Clone, Debug, PartialEq)]
    enum F {
        V(f64),
        W { x: f64, tag: u8 },
    }

    #[derive(Clone, Debug, PartialEq)]
    struct S {
        xs: Vec<f64>,
        pair: (f64, F),
    }

    #[derive(Clone, Debug, PartialEq)]
    enum Op {
        Put(u32),
        Get,
        Named(String),
    }

    /// Every value `==`, every rendering `*` (an ErrCode-style hand-written pair that agrees).
    #[derive(Clone)]
    struct Star(#[allow(dead_code)] u32);
    impl PartialEq for Star {
        fn eq(&self, _: &Self) -> bool {
            true
        }
    }
    impl std::fmt::Debug for Star {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("*")
        }
    }

    #[test]
    fn n5_default_is_the_constant_key() {
        // No switch (and the switch explicitly off): an unregistered enum's unequal values share
        // the constant key, the pre-item-2 behaviour.
        assert_eq!(key(Op::Put(1)), key(Op::Put(2)));
        assert_eq!(key(Op::Get), key(Op::Named("x".into())));
        assert_eq!(key("a"), key("b"));
        with_rendering_key(false, || {
            assert_eq!(key(Op::Put(1)), key(Op::Put(2)));
        });
        // the same values split with the switch on
        on(|| assert_ne!(key(Op::Put(1)), key(Op::Put(2))));
        // and the override ends with the closure
        assert_eq!(key(Op::Put(1)), key(Op::Put(2)));
    }

    #[test]
    fn n5_fixed_set_types_keep_their_hasher_either_way() {
        // A fixed-set type is hashed by its own hasher before the switch is read: the same key
        // with the switch on and off, and unequal values apart in both.
        let off = (key(1u64), key(2u64), key(String::from("s")));
        let mut onk = (0, 0, 0);
        on(|| onk = (key(1u64), key(2u64), key(String::from("s"))));
        assert_eq!(off, onk);
        assert_ne!(off.0, off.1);
    }

    #[test]
    fn n5_equal_values_differing_in_the_sign_of_zero_get_equal_keys() {
        on(|| {
            assert!(F::V(0.0) == F::V(-0.0));
            assert_eq!(key(F::V(0.0)), key(F::V(-0.0)));
            assert_eq!(key(F::W { x: -0.0, tag: 1 }), key(F::W { x: 0.0, tag: 1 }));
            let a = S {
                xs: vec![0.0, -0.0, 1.5],
                pair: (-0.0, F::V(-0.0)),
            };
            let b = S {
                xs: vec![-0.0, 0.0, 1.5],
                pair: (0.0, F::V(0.0)),
            };
            assert!(a == b);
            assert_eq!(key(a), key(b));
            assert_eq!(key(vec![0.0f64, -0.0]), key(vec![-0.0f64, 0.0]));
            assert_eq!(key((-0.0f64, 3u8)), key((0.0f64, 3u8)));
            assert_eq!(key(-0.0f64), key(0.0f64));
            assert_eq!(key(-0.0f32), key(0.0f32));
            // equal because floats are refused by the grammar: the constant key
            use crate::conformance::interchange::rendering_key;
            assert_eq!(rendering_key(&crate::Val::new(F::V(0.0))), None);
            assert_eq!(rendering_key(&crate::Val::new(-0.0f64)), None);
        });
    }

    #[test]
    fn n5_hand_written_pair_that_agrees_gets_equal_keys() {
        on(|| {
            assert!(Star(1) == Star(2));
            assert_eq!(key(Star(1)), key(Star(2)));
            assert_eq!(key(vec![Star(1)]), key(vec![Star(7)]));
        });
    }

    #[test]
    fn n5_unequal_values_get_different_keys() {
        on(|| {
            let keys = [
                key(Op::Put(1)),
                key(Op::Put(2)),
                key(Op::Put(0)),
                key(Op::Get),
                key(Op::Named("x".into())),
                key(Op::Named("y".into())),
            ];
            for i in 0..keys.len() {
                for j in 0..i {
                    assert_ne!(keys[i], keys[j], "conformance: n5: values {i} and {j}");
                }
            }
            assert_ne!(key("a"), key("b"));
            // floats are refused by the grammar: one constant key for unequal values
            assert_eq!(key(1.0f64), key(2.0f64));
            assert_eq!(key(F::V(1.0)), key(F::V(-1.0)));
            assert_ne!(key(Op::Get), key(Star(0)));
            assert_eq!(key(Op::Put(5)), key(Op::Put(5)));
        });
    }

    #[test]
    fn n5_collisions_are_unequal_signatures_with_one_key() {
        on(|| {
            // Floats keep the constant key (the grammar refuses them): unequal values share it.
            let (a, b) = (sig_of(F::V(0.05)), sig_of(F::V(-0.05)));
            assert!(a != b, "conformance: n5: the signatures stay unequal");
            assert_eq!(a.value_key(), b.value_key());
            assert_eq!(a.hash128(), b.hash128());
            #[derive(Clone, PartialEq)]
            struct Blur(u32);
            impl std::fmt::Debug for Blur {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("Blur")
                }
            }
            let (c, d) = (sig_of(Blur(1)), sig_of(Blur(2)));
            assert!(c != d);
            assert_eq!(c.value_key(), d.value_key());
        });
    }

    #[test]
    fn n5_equal_hash_sets_get_equal_keys() {
        use std::collections::{HashMap, HashSet};
        on(|| {
            let a: HashSet<u32> = (0..64).collect();
            let b: HashSet<u32> = (0..64).rev().collect();
            assert!(a == b);
            assert_eq!(
                key(a.clone()),
                key(b.clone()),
                "conformance: n5: equal HashSets, renderings {:?} / {:?}",
                &format!("{a:?}")[..30],
                &format!("{b:?}")[..30]
            );
            // a map is refused by the grammar: the constant key, equal maps equal
            let m: HashMap<u32, u32> = (0..64).map(|i| (i, i)).collect();
            let n: HashMap<u32, u32> = (0..64).rev().map(|i| (i, i)).collect();
            assert!(m == n);
            assert_eq!(
                crate::conformance::interchange::rendering_key(&crate::Val::new(m.clone())),
                None
            );
            assert_eq!(key(m), key(n), "conformance: n5: equal HashMaps");
        });
    }

    #[test]
    fn n5_unequal_and_nested_sets() {
        use crate::conformance::interchange::rendering_key;
        use std::collections::{HashMap, HashSet};
        #[derive(Clone, Debug, PartialEq)]
        enum Msg {
            Members(HashSet<u32>),
            Batch(Vec<HashSet<String>>),
        }
        let set = |r: std::ops::Range<u32>, rev: bool| -> HashSet<u32> {
            if rev {
                r.rev().collect()
            } else {
                r.collect()
            }
        };
        let strs = |r: std::ops::Range<u32>, rev: bool| -> HashSet<String> {
            let v: Vec<String> = r.map(|i| format!("s{i}")).collect();
            if rev {
                v.into_iter().rev().collect()
            } else {
                v.into_iter().collect()
            }
        };
        on(|| {
            assert_ne!(key(set(0..64, false)), key(set(0..63, false)));
            assert_ne!(key(set(0..64, false)), key(set(1..65, true)));
            assert_eq!(
                key(Msg::Members(set(0..40, false))),
                key(Msg::Members(set(0..40, true)))
            );
            assert_ne!(
                key(Msg::Members(set(0..40, false))),
                key(Msg::Members(set(0..41, false)))
            );
            let x = Msg::Batch(vec![strs(0..30, false), strs(30..60, true)]);
            let y = Msg::Batch(vec![strs(0..30, true), strs(30..60, false)]);
            assert!(x == y);
            assert_eq!(key(x.clone()), key(y));
            let z = Msg::Batch(vec![strs(30..60, false), strs(0..30, false)]);
            assert!(x != z);
            assert_ne!(key(x), key(z));
            let es: HashSet<u32> = HashSet::new();
            let em: HashMap<u32, u32> = HashMap::new();
            let (rs, rm) = (
                rendering_key(&crate::Val::new(es.clone())),
                rendering_key(&crate::Val::new(em.clone())),
            );
            assert!(rs.is_some());
            assert_eq!(rs, rm);
            assert_ne!(key(es), key(em));
            let one: HashMap<u32, u32> = [(1, 1)].into();
            assert_ne!(key(one), key(HashMap::<u32, u32>::new()));
        });
        // off: every set of one type shares the constant
        assert_eq!(key(set(0..64, false)), key(set(0..63, false)));
    }

    #[test]
    fn n5_unparsed_renderings_keep_the_constant() {
        use crate::conformance::interchange::rendering_key;
        #[derive(Clone, PartialEq)]
        struct Angle(u32);
        impl std::fmt::Debug for Angle {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "<{}>", self.0)
            }
        }
        on(|| {
            assert_eq!(rendering_key(&crate::Val::new(Angle(1))), None);
            assert_eq!(key(Angle(1)), key(Angle(2)));
            assert_eq!(rendering_key(&crate::Val::new(Star(1))), None);
            assert_eq!(rendering_key(&crate::Val::new('c')), None);
            assert!(rendering_key(&crate::Val::new(Op::Put(1))).is_some());
        });
    }

    #[test]
    fn n5_coarser_partial_eq_splits_equal_values() {
        // The stated contract limit: `==` ignores a field the parsed `Debug` prints, so with the
        // switch on equal values get different keys (two chains); off, one constant.
        #[derive(Clone, Debug)]
        struct Loose {
            a: u8,
            b: u8,
        }
        impl PartialEq for Loose {
            fn eq(&self, o: &Self) -> bool {
                self.a == o.a
            }
        }
        let (x, y) = (Loose { a: 1, b: 1 }, Loose { a: 1, b: 2 });
        assert!(x == y);
        let _ = (x.b, y.b);
        on(|| assert_ne!(key(x.clone()), key(y.clone())));
        assert_eq!(key(x), key(y));
    }

    #[test]
    fn n5_path_buf_splits_with_the_switch_on() {
        // The documented example: `PathBuf`'s `==` compares components (`a/b == a//b`) while its
        // `Debug` prints the text; on, the two equal values get different keys; off, one key.
        use std::path::PathBuf;
        #[derive(Clone, Debug, PartialEq)]
        struct Msg(PathBuf);
        let (a, b) = (Msg(PathBuf::from("a/b")), Msg(PathBuf::from("a//b")));
        assert!(a == b);
        on(|| assert_ne!(key(a.clone()), key(b.clone())));
        assert_eq!(key(a), key(b));
    }

    // ---- the branches of `rendering_key` (G1's `DbgParser`), each `Some`/`None`
    // next to the key agreement it gives (switch on).

    fn rk<T: crate::msg::Message + 'static>(v: T) -> Option<u64> {
        crate::conformance::interchange::rendering_key(&crate::Val::new(v))
    }

    #[test]
    fn n5_branch_escaped_strings() {
        // `String` is in the fixed set: keys are compared through an enum holding it.
        #[derive(Clone, Debug, PartialEq)]
        enum Txt {
            T(String),
        }
        let samples = [
            "a\"b",
            "a\\b",
            "a\nb",
            "a\tb",
            "é漢😀",
            "",
            "a\u{0}b",
            "a\u{7f}b",
        ];
        on(|| {
            for s in samples {
                // the derived `Debug` escapes; the parser decodes: `Some` (a `Str`)
                assert!(rk(s.to_string()).is_some(), "conformance: n5: {s:?}");
                assert!(rk(Txt::T(s.into())).is_some(), "conformance: n5: {s:?}");
                assert_eq!(key(Txt::T(s.into())), key(Txt::T(s.into())));
            }
            for i in 0..samples.len() {
                for j in 0..i {
                    assert_ne!(
                        key(Txt::T(samples[i].into())),
                        key(Txt::T(samples[j].into())),
                        "conformance: n5: {:?} / {:?}",
                        samples[i],
                        samples[j]
                    );
                }
            }
            // an escape decodes to its character: `"\n"` is not `"n"`, `"\\"` not `"\\\\"`
            assert_ne!(key(Txt::T("\n".into())), key(Txt::T("n".into())));
            assert_ne!(key(Txt::T("\\".into())), key(Txt::T("\\\\".into())));
            // `&str` is outside the fixed set: keyed directly
            assert_eq!(key("a\"b"), key("a\"b"));
            assert_ne!(key("a\"b"), key("a\\b"));
            assert_ne!(key(""), key(" "));
        });
    }

    #[test]
    fn n5_branch_integer_boundaries() {
        #[derive(Clone, Debug, PartialEq)]
        enum I {
            S(i64),
            W(i128),
            U(u64),
            X(u128),
        }
        on(|| {
            // within i128: parsed (`rendering_key` does not check the 64-bit range of the export)
            for v in [
                I::S(i64::MIN),
                I::S(i64::MAX),
                I::W(i128::MIN),
                I::W(i128::MAX),
                I::U(u64::MAX),
                I::X(i128::MAX as u128),
            ] {
                assert!(rk(v.clone()).is_some(), "conformance: n5: {v:?}");
            }
            assert_ne!(key(I::S(i64::MIN)), key(I::S(i64::MAX)));
            assert_ne!(key(I::W(i128::MIN)), key(I::W(i128::MAX)));
            assert_ne!(key(I::U(u64::MAX)), key(I::U(u64::MAX - 1)));
            assert_eq!(key(I::S(i64::MIN)), key(I::S(i64::MIN)));
            // above i128: `parse::<i128>` fails, refused: `None`, the constant key, so two unequal
            // values share it (a harmless collision) and differ from a parsed one
            assert_eq!(rk(I::X(u128::MAX)), None);
            assert_eq!(rk(u128::MAX), None);
            assert_eq!(key(I::X(u128::MAX)), key(I::X(u128::MAX - 1)));
            assert_ne!(key(I::X(u128::MAX)), key(I::X(1)));
            // the variant is hashed with the number: `S(1)` and `W(1)` differ
            assert_ne!(key(I::S(1)), key(I::W(1)));
            // a negative zero integer (only a hand-written `Debug` prints `-0`) is `0`
            #[derive(Clone, PartialEq)]
            struct Z(bool);
            impl std::fmt::Debug for Z {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str(if self.0 { "Z(-0)" } else { "Z(0)" })
                }
            }
            assert!(rk(Z(true)).is_some());
            assert_eq!(rk(Z(true)), rk(Z(false)));
            assert_eq!(key(Z(true)), key(Z(false)));
        });
    }

    #[test]
    fn n5_branch_thread_ids() {
        use crate::thread::ThreadId;
        #[derive(Clone, Debug, PartialEq)]
        enum M {
            To(ThreadId),
            Pair(ThreadId, u8),
        }
        let tid = |n: u32| ThreadId::try_from(format!("t{n}")).ok().unwrap();
        on(|| {
            // `ThreadId { opaque_id: N }`: the reserved shape, `Thread(N)`, hashed by number
            assert_eq!(format!("{:?}", tid(3)), "ThreadId { opaque_id: 3 }");
            assert!(rk(tid(3)).is_some());
            assert!(rk(M::To(tid(3))).is_some());
            assert_eq!(key(M::To(tid(3))), key(M::To(tid(3))));
            assert_ne!(key(M::To(tid(3))), key(M::To(tid(4))));
            assert_ne!(key(M::Pair(tid(3), 1)), key(M::Pair(tid(4), 1)));
            assert_eq!(key(tid(0)), key(tid(0)));
            assert_ne!(key(tid(0)), key(tid(1)));
            // a `Thread(3)` is not the integer 3
            #[derive(Clone, Debug, PartialEq)]
            enum N {
                To(u32),
            }
            assert_ne!(rk(M::To(tid(3))), rk(N::To(3)));
            // the reserved shape with an id above u32 does not parse: `None`
            #[derive(Clone, PartialEq)]
            struct Big;
            impl std::fmt::Debug for Big {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("ThreadId { opaque_id: 4294967296 }")
                }
            }
            assert_eq!(rk(Big), None);
        });
    }

    #[test]
    fn n5_branch_transparent_wrappers() {
        use std::borrow::Cow;
        use std::rc::Rc;
        use std::sync::Arc;
        static OP: Op = Op::Get;
        /// One struct for both: `W<&'static Op>` and `W<Op>` print alike (`W { r: Get }`).
        #[derive(Clone, Debug, PartialEq)]
        struct W<T> {
            r: T,
        }
        on(|| {
            let base = rk(Op::Put(7));
            assert!(base.is_some());
            // `Box`, `Arc` and `&T` print as `T`: the same parsed form, the same `rendering_key`
            assert_eq!(rk(Box::new(Op::Put(7))), base);
            assert_eq!(rk(Arc::new(Op::Put(7))), base);
            assert_eq!(rk(W { r: &OP }), rk(W { r: Op::Get }));
            assert!(rk(W { r: &OP }).is_some());
            // the value key still holds the type: `Box<Op>` and `Op` differ
            assert_ne!(key(Box::new(Op::Put(7))), key(Op::Put(7)));
            assert_eq!(key(Box::new(Op::Put(7))), key(Box::new(Op::Put(7))));
            assert_ne!(key(Box::new(Op::Put(7))), key(Box::new(Op::Put(8))));
            // `Option`: `Some(x)` is a variant with one field, `None` one with none
            assert!(rk(Some(Op::Get)).is_some());
            assert!(rk(None::<Op>).is_some());
            assert_ne!(key(Some(Op::Get)), key(None::<Op>));
            assert_ne!(key(Some(Op::Get)), key(Some(Op::Put(0))));
            // `Cow<str>`: owned and borrowed print the same string: equal values, equal keys
            let owned: Cow<'static, str> = Cow::Owned("x\"y".to_string());
            let borrowed: Cow<'static, str> = Cow::Borrowed("x\"y");
            assert!(owned == borrowed);
            assert!(rk(owned.clone()).is_some());
            assert_eq!(rk(owned.clone()), rk("x\"y"));
            assert_eq!(key(owned), key(borrowed));
        });
        // `Rc` is not `Send`, so not a `Message`; its `Debug` is `T`'s, checked as text.
        assert_eq!(
            format!("{:?}", Rc::new(Op::Put(7))),
            format!("{:?}", Op::Put(7))
        );
    }

    mod n5_m1 {
        #[derive(Clone, Debug, PartialEq)]
        pub struct P {
            pub x: u8,
        }
    }
    mod n5_m2 {
        #[derive(Clone, Debug, PartialEq)]
        pub struct P {
            pub y: u8,
        }
        #[derive(Clone, Debug, PartialEq)]
        pub struct Q(pub u8);
    }
    mod n5_m3 {
        #[derive(Clone, Debug, PartialEq)]
        pub struct P(pub u8);
    }

    #[test]
    fn n5_branch_field_names_are_not_hashed() {
        on(|| {
            // `P { x: 1 }`, `P { y: 1 }` and `P(1)` parse to one form (`Named("P", [1])`): equal
            // `rendering_key`s, a collision across types
            let (a, b, c) = (
                rk(n5_m1::P { x: 1 }),
                rk(n5_m2::P { y: 1 }),
                rk(n5_m3::P(1)),
            );
            assert!(a.is_some());
            assert_eq!(a, b);
            assert_eq!(a, c);
            assert_ne!(
                a,
                rk(n5_m2::Q(1)),
                "conformance: n5: the type name is hashed"
            );
            // the value key holds the concrete type, so the keys differ, and so do the signatures
            let (sa, sb) = (sig_of(n5_m1::P { x: 1 }), sig_of(n5_m2::P { y: 1 }));
            assert_ne!(sa.value_key(), sb.value_key());
            assert!(sa != sb);
            assert_ne!(sa.hash128(), sb.hash128());
        });
    }

    #[test]
    fn n5_branch_unit_and_empty_shapes() {
        #[derive(Clone, Debug, PartialEq)]
        struct Unit;
        #[derive(Clone, Debug, PartialEq)]
        struct EmptyTuple();
        on(|| {
            // `()`: an anonymous tuple, refused: `None`
            assert_eq!(format!("{:?}", ()), "()");
            assert_eq!(rk(()), None);
            // a unit struct: `Named("Unit", [])`; an empty tuple struct prints `EmptyTuple`
            assert_eq!(format!("{:?}", EmptyTuple()), "EmptyTuple");
            assert!(rk(Unit).is_some());
            assert!(rk(EmptyTuple()).is_some());
            assert_ne!(rk(Unit), rk(EmptyTuple()));
            // an empty Vec (outside the fixed set): `List([])`, not a unit name
            let ev: Vec<Op> = Vec::new();
            assert!(rk(ev.clone()).is_some());
            assert_ne!(rk(ev.clone()), rk(EmptyTuple()));
            assert_ne!(key(ev), key(vec![Op::Get]));
            assert_eq!(key(Unit), key(Unit));
        });
    }
}
