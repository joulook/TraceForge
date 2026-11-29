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
