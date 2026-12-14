#![doc = include_str!("../README.md")]
#![doc(
    html_logo_url = "https://raw.githubusercontent.com/alloy-rs/core/main/assets/alloy.jpg",
    html_favicon_url = "https://raw.githubusercontent.com/alloy-rs/core/main/assets/favicon.ico"
)]
#![cfg_attr(docsrs, feature(doc_cfg))]

mod de;
mod en;
mod utils;

use de::{impl_decodable, impl_decodable_wrapper};
use en::{impl_encodable, impl_encodable_wrapper, impl_max_encoded_len};
use proc_macro::TokenStream;

/// Derives `Encodable` for the type which encodes the all fields as list:
/// `<rlp-header, fields...>`
#[proc_macro_derive(RlpEncodable, attributes(rlp))]
pub fn encodable(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|ast| impl_encodable(&ast))
        .unwrap_or_else(|err| err.to_compile_error())
        .into()
}

/// Derives `Encodable` for the `newtype` which encodes its single field as-is, without a header:
/// `<field>`
#[proc_macro_derive(RlpEncodableWrapper, attributes(rlp))]
pub fn encodable_wrapper(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|ast| impl_encodable_wrapper(&ast))
        .unwrap_or_else(|err| err.to_compile_error())
        .into()
}

/// Derives `MaxEncodedLen` for types of constant size.
#[proc_macro_derive(RlpMaxEncodedLen, attributes(rlp))]
pub fn max_encoded_len(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|ast| impl_max_encoded_len(&ast))
        .unwrap_or_else(|err| err.to_compile_error())
        .into()
}

/// Derives `Decodable` for the type whose implementation expects an rlp-list
/// input: `<rlp-header, fields...>`
///
/// This is the inverse of `RlpEncodable`.
#[proc_macro_derive(RlpDecodable, attributes(rlp))]
pub fn decodable(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|ast| impl_decodable(&ast))
        .unwrap_or_else(|err| err.to_compile_error())
        .into()
}

/// Derives `Decodable` for the type whose implementation expects only the
/// individual fields encoded: `<fields...>`
///
/// This is the inverse of `RlpEncodableWrapper`.
#[proc_macro_derive(RlpDecodableWrapper, attributes(rlp))]
pub fn decodable_wrapper(input: TokenStream) -> TokenStream {
    syn::parse(input)
        .and_then(|ast| impl_decodable_wrapper(&ast))
        .unwrap_or_else(|err| err.to_compile_error())
        .into()
}

#[cfg(test)]
mod tests {
    use super::*;
    use syn::{parse_quote, DeriveInput};

    #[test]
    fn unknown_rlp_options_are_rejected() {
        let valid: DeriveInput = parse_quote! {
            #[rlp(trailing(no_gaps, canonical))]
            struct S { #[rlp(skip, default)] a: u64, b: Option<u64> }
        };
        assert!(impl_encodable(&valid).is_ok());
        assert!(impl_decodable(&valid).is_ok());

        let invalid: [DeriveInput; 3] = [
            parse_quote! { #[rlp(trailing(cannonical))] struct S { a: Option<u64> } },
            parse_quote! { #[rlp(trailng)] struct S { a: u64 } },
            parse_quote! { struct S { #[rlp(skpi)] a: u64 } },
        ];
        for input in &invalid {
            assert!(impl_encodable(input).is_err());
            assert!(impl_decodable(input).is_err());
        }
        assert!(impl_max_encoded_len(&invalid[2]).is_err());
    }

    #[test]
    fn default_without_skip_is_rejected_by_encodable() {
        // The encoder writes `a` but the decoder never reads it, so `S { a: 5, b: None }` would
        // encode to `c1 05` and decode back as `S { a: 0, b: Some(5) }`.
        let decode_only: DeriveInput = parse_quote! {
            #[rlp(trailing)]
            struct S { #[rlp(default)] a: u64, b: Option<u64> }
        };
        let err = impl_encodable(&decode_only).unwrap_err();
        assert_eq!(
            err.to_string(),
            "`#[rlp(default)]` only affects decoding: add `#[rlp(skip)]` so the encoder omits \
             the field too"
        );

        // A decoder alone may still fill a field with its default value.
        assert!(impl_decodable(&decode_only).is_ok());

        // `skip` in the same attribute or in a separate one makes both sides agree.
        let skipped: [DeriveInput; 2] = [
            parse_quote! { struct S { #[rlp(default, skip)] a: u64, b: u64 } },
            parse_quote! { struct S { #[rlp(default)] #[rlp(skip)] a: u64, b: u64 } },
        ];
        for input in &skipped {
            assert!(impl_encodable(input).is_ok());
            assert!(impl_decodable(input).is_ok());
        }
    }
}
