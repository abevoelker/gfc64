//! NIST's published FF1 sample vectors (SP 800-38G, "FF1samples"): all nine,
//! AES-128, 192 and 256, radix 10 and 36, with and without a tweak.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing, clippy::arithmetic_side_effects)]

use gfc64::{Error, Ff1, WeakKey};

const KEY_128: &str = "2B7E151628AED2A6ABF7158809CF4F3C";
const KEY_192: &str = "2B7E151628AED2A6ABF7158809CF4F3CEF4359D8D580AA4F";
const KEY_256: &str = "2B7E151628AED2A6ABF7158809CF4F3CEF4359D8D580AA4F7F036D6F04FC6A94";

/// (sample, key, radix, tweak in hex, plaintext, ciphertext)
const SAMPLES: [(u8, &str, u32, &str, &str, &str); 9] = [
    (1, KEY_128, 10, "", "0123456789", "2433477484"),
    (2, KEY_128, 10, "39383736353433323130", "0123456789", "6124200773"),
    (3, KEY_128, 36, "3737373770717273373737", "0123456789abcdefghi", "a9tv40mll9kdu509eum"),
    (4, KEY_192, 10, "", "0123456789", "2830668132"),
    (5, KEY_192, 10, "39383736353433323130", "0123456789", "2496655549"),
    (6, KEY_192, 36, "3737373770717273373737", "0123456789abcdefghi", "xbj3kv35jrawxv32ysr"),
    (7, KEY_256, 10, "", "0123456789", "6657667009"),
    (8, KEY_256, 10, "39383736353433323130", "0123456789", "1001623463"),
    (9, KEY_256, 36, "3737373770717273373737", "0123456789abcdefghi", "xs8a0azh2avyalyzuwd"),
];

fn bytes(hex: &str) -> Vec<u8> {
    hex.as_bytes().chunks(2).map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap()).collect()
}

fn digits(text: &str) -> Vec<u16> {
    text.chars().map(|c| u16::try_from(c.to_digit(36).unwrap()).unwrap()).collect()
}

#[test]
fn every_nist_ff1_sample() {
    for (sample, key, radix, tweak, plain, cipher) in SAMPLES {
        let (key, tweak, plain, cipher) = (bytes(key), bytes(tweak), digits(plain), digits(cipher));
        // The samples' keys are published, so they are refused unless a test asks.
        assert_eq!(Ff1::builder(&key, radix).build().unwrap_err(), Error::WeakKey(WeakKey::Published), "sample {sample}");

        // The tweak on the cipher.
        let ff1 = Ff1::builder(&key, radix).tweak(&tweak).insecure_test_key(true).build().unwrap();
        assert_eq!(ff1.encrypt_digits(&plain).unwrap(), cipher, "sample {sample}");
        assert_eq!(ff1.decrypt_digits(&cipher).unwrap(), plain, "sample {sample}");

        // The tweak on the call.
        let ff1 = Ff1::builder(&key, radix).tweak("another").insecure_test_key(true).build().unwrap();
        assert_eq!(ff1.encrypt_digits_with_tweak(&plain, &tweak).unwrap(), cipher, "sample {sample}");
        assert_eq!(ff1.decrypt_digits_with_tweak(&cipher, &tweak).unwrap(), plain, "sample {sample}");
        assert_ne!(ff1.encrypt_digits(&plain).unwrap(), cipher, "sample {sample}");

        // The same strings as whole numbers.
        let number = |digits: &[u16]| digits.iter().fold(0_u128, |sum, digit| sum * u128::from(radix) + u128::from(*digit));
        let ff1 = Ff1::builder(&key, radix).length(plain.len()).tweak(&tweak).insecure_test_key(true).build().unwrap();
        assert_eq!(ff1.encrypt(number(&plain)).unwrap(), number(&cipher), "sample {sample}");
        assert_eq!(ff1.decrypt(number(&cipher)).unwrap(), number(&plain), "sample {sample}");
    }
}
