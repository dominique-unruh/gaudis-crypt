//! The one-time pad.

/// On a machine word: the ciphertext is the key xor the message.
pub fn otp(key: u32, msg: u32) -> u32 {
    key ^ msg
}

/// On a block of 16 bytes, in place.
pub fn otp_block(key: &[u8; 16], buf: &mut [u8; 16]) {
    let mut i = 0;
    while i < 16 {
        buf[i] ^= key[i];
        i += 1;
    }
}
