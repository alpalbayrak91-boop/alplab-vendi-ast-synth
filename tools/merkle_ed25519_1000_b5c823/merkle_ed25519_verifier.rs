// SPDX-License-Identifier: MIT
// Zero-dependency Pure Rust RFC 6234 SHA-256/SHA-512 + RFC 8032 Ed25519 + RFC 9162 Merkle Verifier
// Paket: HIBRIT-KESIF-202612030135-B5C823 | Konu: KONU-4-ONCU-ARGE-VITRIN

use std::fs;
use std::time::Instant;

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(data); padded.push(0x80);
    while padded.len() % 64 != 56 { padded.push(0); }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 { w[i] = u32::from_be_bytes([chunk[4*i], chunk[4*i+1], chunk[4*i+2], chunk[4*i+3]]); }
        for i in 16..64 {
            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K256[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(temp1); d = c; c = b; b = a; a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b); h[2] = h[2].wrapping_add(c); h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f); h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for i in 0..8 { out[4*i..4*i+4].copy_from_slice(&h[i].to_be_bytes()); }
    out
}

const K512: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn sha512(data: &[u8]) -> [u8; 64] {
    let mut h: [u64; 8] = [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179];
    let bit_len = (data.len() as u128) * 8;
    let mut padded = Vec::with_capacity(((data.len() + 17 + 127) / 128) * 128);
    padded.extend_from_slice(data); padded.push(0x80);
    while padded.len() % 128 != 112 { padded.push(0); }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.chunks_exact(128) {
        let mut w = [0u64; 80];
        for i in 0..16 { let b = &chunk[8*i..8*i+8]; w[i] = u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]); }
        for i in 16..80 {
            let s0 = w[i-15].rotate_right(1) ^ w[i-15].rotate_right(8) ^ (w[i-15] >> 7);
            let s1 = w[i-2].rotate_right(19) ^ w[i-2].rotate_right(61) ^ (w[i-2] >> 6);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..80 {
            let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K512[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(temp1); d = c; c = b; b = a; a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b); h[2] = h[2].wrapping_add(c); h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f); h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 64];
    for i in 0..8 { out[8*i..8*i+8].copy_from_slice(&h[i].to_be_bytes()); }
    out
}

#[derive(Clone, Copy, Debug)]
struct Fe([u64; 5]);
const MASK51: u64 = (1u64 << 51) - 1;

impl Fe {
    const ZERO: Fe = Fe([0, 0, 0, 0, 0]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);
    const D: Fe = Fe([0x00034dca135978a3, 0x0001a8283b156ebd, 0x0005e7a26001c029, 0x000739c663a03cbb, 0x00052036cee2b6ff]);
    const SQRT_M1: Fe = Fe([0x00061b274a0ea0b0, 0x0000d5a5fc8f189d, 0x0007ef5e9cbd0c60, 0x00078595a6804c9e, 0x0002b8324804fc1d]);
    fn from_bytes(b: &[u8; 32]) -> Fe {
        let load = |off: usize| u64::from_le_bytes([b[off], b[off+1], b[off+2], b[off+3], b[off+4], b[off+5], b[off+6], b[off+7]]);
        Fe([load(0) & MASK51, (load(6) >> 3) & MASK51, (load(12) >> 6) & MASK51, (load(19) >> 1) & MASK51, (load(24) >> 12) & MASK51])
    }
    fn reduce(mut l: [u64; 5]) -> Fe {
        let c0 = l[0] >> 51; l[0] &= MASK51; l[1] += c0;
        let c1 = l[1] >> 51; l[1] &= MASK51; l[2] += c1;
        let c2 = l[2] >> 51; l[2] &= MASK51; l[3] += c2;
        let c3 = l[3] >> 51; l[3] &= MASK51; l[4] += c3;
        let c4 = l[4] >> 51; l[4] &= MASK51; l[0] += c4 * 19;
        let c0 = l[0] >> 51; l[0] &= MASK51; l[1] += c0;
        Fe(l)
    }
    fn to_bytes(&self) -> [u8; 32] {
        let mut l = Fe::reduce(self.0).0;
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51; q = (l[2] + q) >> 51; q = (l[3] + q) >> 51; q = (l[4] + q) >> 51;
        l[0] += 19 * q;
        let c0 = l[0] >> 51; l[0] &= MASK51; l[1] += c0;
        let c1 = l[1] >> 51; l[1] &= MASK51; l[2] += c1;
        let c2 = l[2] >> 51; l[2] &= MASK51; l[3] += c2;
        let c3 = l[3] >> 51; l[3] &= MASK51; l[4] += c3;
        l[4] &= MASK51;
        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&(l[0] | (l[1] << 51)).to_le_bytes());
        out[8..16].copy_from_slice(&((l[1] >> 13) | (l[2] << 38)).to_le_bytes());
        out[16..24].copy_from_slice(&((l[2] >> 26) | (l[3] << 25)).to_le_bytes());
        out[24..32].copy_from_slice(&((l[3] >> 39) | (l[4] << 12)).to_le_bytes());
        out
    }
    fn add(&self, o: &Fe) -> Fe { Fe([self.0[0]+o.0[0], self.0[1]+o.0[1], self.0[2]+o.0[2], self.0[3]+o.0[3], self.0[4]+o.0[4]]) }
    fn sub(&self, o: &Fe) -> Fe {
        const TWO_P0: u64 = 0x000fffffffffffda;
        const TWO_P14: u64 = 0x000ffffffffffffe;
        let a = Fe::reduce(self.0).0; let b = Fe::reduce(o.0).0;
        Fe::reduce([(a[0]+TWO_P0)-b[0], (a[1]+TWO_P14)-b[1], (a[2]+TWO_P14)-b[2], (a[3]+TWO_P14)-b[3], (a[4]+TWO_P14)-b[4]])
    }
    fn neg(&self) -> Fe { Fe::ZERO.sub(self) }
    fn mul(&self, o: &Fe) -> Fe {
        let a = Fe::reduce(self.0).0; let b = Fe::reduce(o.0).0;
        let (a0,a1,a2,a3,a4) = (a[0] as u128, a[1] as u128, a[2] as u128, a[3] as u128, a[4] as u128);
        let (b0,b1,b2,b3,b4) = (b[0] as u128, b[1] as u128, b[2] as u128, b[3] as u128, b[4] as u128);
        let (b1_19,b2_19,b3_19,b4_19) = (b1*19, b2*19, b3*19, b4*19);
        let mut c0 = a0*b0 + a1*b4_19 + a2*b3_19 + a3*b2_19 + a4*b1_19;
        let mut c1 = a0*b1 + a1*b0 + a2*b4_19 + a3*b3_19 + a4*b2_19;
        let mut c2 = a0*b2 + a1*b1 + a2*b0 + a3*b4_19 + a4*b3_19;
        let mut c3 = a0*b3 + a1*b2 + a2*b1 + a3*b0 + a4*b4_19;
        let mut c4 = a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0;
        let mask = MASK51 as u128;
        c1 += c0 >> 51; c0 &= mask; c2 += c1 >> 51; c1 &= mask;
        c3 += c2 >> 51; c2 &= mask; c4 += c3 >> 51; c3 &= mask;
        c0 += (c4 >> 51)*19; c4 &= mask; c1 += c0 >> 51; c0 &= mask;
        Fe([c0 as u64, c1 as u64, c2 as u64, c3 as u64, c4 as u64])
    }
    fn sq(&self) -> Fe { self.mul(self) }
    fn pow22523(&self) -> Fe {
        let t0 = self.sq(); let t1 = t0.sq().sq(); let t2 = self.mul(&t1); let t3 = t0.mul(&t2);
        let t4 = t3.sq(); let t5 = t2.mul(&t4);
        let mut t6 = t5.sq(); for _ in 0..4 { t6 = t6.sq(); } let t7 = t6.mul(&t5);
        let mut t8 = t7.sq(); for _ in 0..9 { t8 = t8.sq(); } let t9 = t8.mul(&t7);
        let mut t10 = t9.sq(); for _ in 0..19 { t10 = t10.sq(); } let t11 = t10.mul(&t9);
        let mut t12 = t11.sq(); for _ in 0..9 { t12 = t12.sq(); } let t13 = t12.mul(&t7);
        let mut t14 = t13.sq(); for _ in 0..49 { t14 = t14.sq(); } let t15 = t14.mul(&t13);
        let mut t16 = t15.sq(); for _ in 0..99 { t16 = t16.sq(); } let t17 = t16.mul(&t15);
        let mut t18 = t17.sq(); for _ in 0..49 { t18 = t18.sq(); } let t19 = t18.mul(&t13);
        t19.sq().sq().mul(self)
    }
    fn inv(&self) -> Fe {
        let t0 = self.sq(); let t1 = t0.sq().sq(); let t2 = self.mul(&t1); let t3 = t0.mul(&t2);
        let t4 = t3.sq(); let t5 = t2.mul(&t4);
        let mut t6 = t5.sq(); for _ in 0..4 { t6 = t6.sq(); } let t7 = t6.mul(&t5);
        let mut t8 = t7.sq(); for _ in 0..9 { t8 = t8.sq(); } let t9 = t8.mul(&t7);
        let mut t10 = t9.sq(); for _ in 0..19 { t10 = t10.sq(); } let t11 = t10.mul(&t9);
        let mut t12 = t11.sq(); for _ in 0..9 { t12 = t12.sq(); } let t13 = t12.mul(&t7);
        let mut t14 = t13.sq(); for _ in 0..49 { t14 = t14.sq(); } let t15 = t14.mul(&t13);
        let mut t16 = t15.sq(); for _ in 0..99 { t16 = t16.sq(); } let t17 = t16.mul(&t15);
        let mut t18 = t17.sq(); for _ in 0..49 { t18 = t18.sq(); } let t19 = t18.mul(&t13);
        let mut t20 = t19.sq(); for _ in 0..4 { t20 = t20.sq(); }
        t20.mul(&t3)
    }
    fn eq_bytes(&self, o: &Fe) -> bool { self.to_bytes() == o.to_bytes() }
}

#[derive(Clone, Copy)]
struct ExtPoint { x: Fe, y: Fe, z: Fe, t: Fe }

impl ExtPoint {
    const IDENTITY: ExtPoint = ExtPoint { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };
    fn basepoint() -> ExtPoint {
        let by = [0x58,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66];
        ExtPoint::decompress(&by).expect("valid basepoint")
    }
    fn decompress(bytes: &[u8; 32]) -> Option<ExtPoint> {
        let sign = (bytes[31] >> 7) & 1;
        let mut y_bytes = *bytes; y_bytes[31] &= 0x7f;
        let y = Fe::from_bytes(&y_bytes);
        if y.to_bytes() != y_bytes { return None; }
        let y2 = y.sq(); let u = y2.sub(&Fe::ONE); let v = Fe::D.mul(&y2).add(&Fe::ONE);
        let v3 = v.sq().mul(&v); let v7 = v3.sq().mul(&v);
        let mut x = u.mul(&v3).mul(&u.mul(&v7).pow22523());
        let check = v.mul(&x.sq());
        if !check.eq_bytes(&u) {
            if check.eq_bytes(&u.neg()) { x = x.mul(&Fe::SQRT_M1); } else { return None; }
        }
        let xb = x.to_bytes();
        if xb == [0u8; 32] && sign == 1 { return None; }
        if (xb[0] & 1) != sign { x = x.neg(); }
        Some(ExtPoint { x, y, z: Fe::ONE, t: x.mul(&y) })
    }
    fn compress(&self) -> [u8; 32] {
        let z_inv = self.z.inv();
        let x = self.x.mul(&z_inv); let y = self.y.mul(&z_inv);
        let mut out = y.to_bytes(); out[31] |= (x.to_bytes()[0] & 1) << 7; out
    }
    fn add(&self, q: &ExtPoint) -> ExtPoint {
        let a = self.y.sub(&self.x).mul(&q.y.sub(&q.x));
        let b = self.y.add(&self.x).mul(&q.y.add(&q.x));
        let c = self.t.mul(&Fe::D).mul(&q.t); let c = c.add(&c);
        let d = self.z.mul(&q.z); let d = d.add(&d);
        let e = b.sub(&a); let f = d.sub(&c); let g = d.add(&c); let h = b.add(&a);
        ExtPoint { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g), t: e.mul(&h) }
    }
    fn double(&self) -> ExtPoint {
        let a = self.x.sq(); let b = self.y.sq(); let c = self.z.sq(); let c = c.add(&c);
        let h = a.add(&b); let e = h.sub(&self.x.add(&self.y).sq()); let g = a.sub(&b); let f = c.add(&g);
        ExtPoint { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g), t: e.mul(&h) }
    }
    fn scalar_mul(&self, scalar_le: &[u8; 32]) -> ExtPoint {
        let mut res = ExtPoint::IDENTITY; let mut acc = *self;
        for byte in scalar_le.iter() {
            for bit in 0..8 {
                if (byte >> bit) & 1 == 1 { res = res.add(&acc); }
                acc = acc.double();
            }
        }
        res
    }
}

const L_BYTES: [u8; 32] = [0xed,0xd3,0xf5,0x5c,0x1a,0x63,0x12,0x58,0xd6,0x9c,0xf7,0xa2,0xde,0xf9,0xde,0x14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x10];

fn lt_l(s: &[u8; 32]) -> bool {
    for i in (0..32).rev() { if s[i] < L_BYTES[i] { return true; } if s[i] > L_BYTES[i] { return false; } }
    false
}

fn reduce_512_mod_l(h: &[u8; 64]) -> [u8; 32] {
    let mut rem = [0u8; 33];
    for byte_idx in (0..64).rev() {
        for bit_idx in (0..8).rev() {
            let mut carry = (h[byte_idx] >> bit_idx) & 1;
            for b in rem.iter_mut() { let nc = *b >> 7; *b = (*b << 1) | carry; carry = nc; }
            let mut ge = rem[32] > 0;
            if !ge {
                ge = true;
                for i in (0..32).rev() {
                    if rem[i] < L_BYTES[i] { ge = false; break; }
                    if rem[i] > L_BYTES[i] { ge = true; break; }
                }
            }
            if ge {
                let mut borrow: u16 = 0;
                for i in 0..32 {
                    let sub = (L_BYTES[i] as u16) + borrow;
                    if (rem[i] as u16) >= sub { rem[i] = ((rem[i] as u16) - sub) as u8; borrow = 0; }
                    else { rem[i] = (256u16 + (rem[i] as u16) - sub) as u8; borrow = 1; }
                }
                rem[32] = rem[32].wrapping_sub(borrow as u8);
            }
        }
    }
    let mut out = [0u8; 32]; out.copy_from_slice(&rem[0..32]); out
}

pub fn verify_ed25519(pubkey: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
    let mut r_bytes = [0u8; 32]; let mut s_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&sig[0..32]); s_bytes.copy_from_slice(&sig[32..64]);
    if !lt_l(&s_bytes) { return false; }
    let a_pt = match ExtPoint::decompress(pubkey) { Some(p) => p, None => return false };
    let r_pt = match ExtPoint::decompress(&r_bytes) { Some(p) => p, None => return false };
    let mut preimage = Vec::with_capacity(64 + msg.len());
    preimage.extend_from_slice(&r_bytes); preimage.extend_from_slice(pubkey); preimage.extend_from_slice(msg);
    let k = reduce_512_mod_l(&sha512(&preimage));
    ExtPoint::basepoint().scalar_mul(&s_bytes).compress() == r_pt.add(&a_pt.scalar_mul(&k)).compress()
}

fn hash_leaf(agent_hash: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 33]; buf[0] = 0x00; buf[1..33].copy_from_slice(agent_hash); sha256(&buf)
}

fn hash_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 65]; buf[0] = 0x01; buf[1..33].copy_from_slice(left); buf[33..65].copy_from_slice(right); sha256(&buf)
}

pub fn build_merkle_root(agent_hashes: &[[u8; 32]]) -> [u8; 32] {
    let mut level: Vec<[u8; 32]> = agent_hashes.iter().map(hash_leaf).collect();
    while level.len() > 1 {
        let mut next = Vec::with_capacity((level.len() + 1) / 2);
        let mut i = 0;
        while i < level.len() {
            if i + 1 < level.len() { next.push(hash_node(&level[i], &level[i+1])); }
            else { next.push(level[i]); }
            i += 2;
        }
        level = next;
    }
    level[0]
}

pub fn verify_leaf_inclusion(agent_hash: &[u8; 32], steps: &[([u8; 32], bool)], expected_root: &[u8; 32]) -> bool {
    let mut acc = hash_leaf(agent_hash);
    for (sib, is_left) in steps { acc = if *is_left { hash_node(sib, &acc) } else { hash_node(&acc, sib) }; }
    &acc == expected_root
}

fn hex_to_vec(s: &str) -> Vec<u8> {
    let b = s.as_bytes(); let mut out = Vec::with_capacity(b.len()/2); let mut i = 0;
    while i < b.len() {
        out.push(((b[i] as char).to_digit(16).unwrap() as u8) << 4 | ((b[i+1] as char).to_digit(16).unwrap() as u8));
        i += 2;
    }
    out
}
fn hex_to_32(s: &str) -> [u8; 32] { let mut a = [0u8; 32]; a.copy_from_slice(&hex_to_vec(s)); a }
fn hex_to_64(s: &str) -> [u8; 64] { let mut a = [0u8; 64]; a.copy_from_slice(&hex_to_vec(s)); a }
fn to_hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

fn extract_str_field(json: &str, key: &str) -> String {
    let pat = format!("\"{}\": \"", key);
    let start = json.find(&pat).expect("field not found") + pat.len();
    let end = json[start..].find('"').unwrap() + start;
    json[start..end].to_string()
}

fn extract_agent_hashes(json: &str) -> Vec<[u8; 32]> {
    let pat = "\"agent_hashes_hex\": [";
    let start = json.find(pat).unwrap() + pat.len();
    let end = json[start..].find(']').unwrap() + start;
    json[start..end].split('"').filter(|p| p.len() == 64 && p.chars().all(|c| c.is_ascii_hexdigit())).map(hex_to_32).collect()
}

fn extract_proofs(json: &str) -> Vec<([u8; 32], Vec<([u8; 32], bool)>)> {
    let pat = "\"proofs\": [";
    let start = json.find(pat).unwrap() + pat.len();
    let end = json[start..].find("\"ts_benchmark\":").unwrap() + start;
    let mut proofs = Vec::new();
    for chunk in json[start..end].split("\"leafIndex\":").skip(1) {
        let agent_hash = hex_to_32(&extract_str_field(chunk, "agentHashHex"));
        let mut steps = Vec::new();
        for sc in chunk.split("\"siblingHex\": \"").skip(1) {
            let pstart = sc.find("\"position\": \"").unwrap() + 13;
            steps.push((hex_to_32(&sc[0..64]), sc[pstart..].starts_with("left")));
        }
        proofs.push((agent_hash, steps));
    }
    proofs
}

fn main() {
    let raw = fs::read_to_string("merkle_bundle_1000.json").expect("read merkle_bundle_1000.json");
    let expected_root = hex_to_32(&extract_str_field(&raw, "root_hex"));
    let pubkey = hex_to_32(&extract_str_field(&raw, "public_key_hex"));
    let sig = hex_to_64(&extract_str_field(&raw, "signature_hex"));
    let agent_hashes = extract_agent_hashes(&raw);
    let proofs = extract_proofs(&raw);
    let recomputed = build_merkle_root(&agent_hashes);
    let root_ok = recomputed == expected_root;
    let sig_ok = verify_ed25519(&pubkey, &expected_root, &sig);
    let leaves_ok = proofs.iter().all(|(ah, st)| verify_leaf_inclusion(ah, st, &expected_root));
    let t0 = Instant::now(); let _ = build_merkle_root(&agent_hashes); let build_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let t1 = Instant::now(); assert!(verify_ed25519(&pubkey, &expected_root, &sig)); let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;
    let t2 = Instant::now(); assert!(proofs.iter().all(|(ah, st)| verify_leaf_inclusion(ah, st, &expected_root))); let all_leaves_ms = t2.elapsed().as_secs_f64() * 1000.0;
    println!("{{\"root\":\"{}\",\"root_match\":{},\"ed25519_ok\":{},\"all_1000_leaves_ok\":{},\"build_ms\":{:.3},\"ed25519_verify_ms\":{:.3},\"all_1000_verify_ms\":{:.3}}}",
        to_hex(&recomputed), root_ok, sig_ok, leaves_ok, build_ms, verify_ms, all_leaves_ms);
}
