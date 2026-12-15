# alloy-rlp-derive

This crate provides derive macros for traits defined in
[`alloy-rlp`](https://docs.rs/alloy-rlp). See that crate's documentation for
more information.

`#[rlp(default)]` does not read the field when decoding: it is set to its
`Default` value and no bytes are consumed for it.

A struct that derives `RlpEncodable` must mark every `default` field with
`#[rlp(skip)]` too, so that the encoder leaves it out as well. Without `skip`,
the encoder would write the field but the decoder would not read it, so its
bytes would land in a later field or make decoding fail; the derive rejects
this with a compile error.

Optional trailing fields can be enabled with `#[rlp(trailing)]`.

- `#[rlp(trailing)]` allows trailing `Option<_>` fields and uses `0x80` as the
  placeholder for interior `None` values when a later optional field is present.
- `#[rlp(trailing(no_gaps))]` omits every `None` optional field. Consumers must
  ensure there are no gaps, meaning an optional field cannot be `None` if any
  later optional field is `Some`.
- `#[rlp(trailing(canonical))]` keeps the usual interior `0x80` placeholder but
  requires trailing `None` values to be omitted rather than encoded as `0x80`.

These options are contract-style APIs: the derive macros do not enforce the
`no_gaps` or `canonical` invariants at runtime in release builds, so callers are
responsible for constructing values that satisfy them.
