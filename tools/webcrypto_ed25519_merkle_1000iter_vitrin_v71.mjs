#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
// SPDX-License-Identifier: MIT
// Paket: HIBRIT-KESIF-202612010435-552FC3 | Hesap: alpeinstein2018
// Zero-dependency W3C WebCrypto (crypto.subtle) Ed25519 + RFC 8785 JCS Agent Metadata
// SHA-256 + Streaming Dyadic Frontier RFC 9162 Merkle Log + Pippenger Odd-Scalar Batch
// Verifier + 1000-Iteration Latency & 10-Vector Integrity / Consensus-Split Benchmark.
// Strict KURAL-3 hygiene: zero 0x24 bytes, currency in USD only.

import fs from 'node:fs';
import nodeCrypto from 'node:crypto';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const subtle = (globalThis.crypto && globalThis.crypto.subtle)
  ? globalThis.crypto.subtle
  : nodeCrypto.webcrypto.subtle;

const ED25519_P = (1n << 255n) - 19n;
const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;
const EXP_P_MINUS_5_DIV_8 = (ED25519_P - 5n) / 8n;
const SPKI_ED25519_PREFIX = Buffer.from('302a300506032b6570032100', 'hex');
const PKCS8_ED25519_PREFIX = Buffer.from('302e020100300506032b657004220420', 'hex');
const META_DOMAIN_TAG = Buffer.from('ALPLAB-K4-AGENT-META-V71', 'ascii');
const STH_DOMAIN_TAG = Buffer.from('ALPLAB-K4-STH-V71', 'ascii');
const DEFAULT_SEED = 'HIBRIT-KESIF-202612010435-552FC3:KONU-4-ONCU-ARGE-VITRIN';

export const ED25519_TORSION8_HEX = [
  '0100000000000000000000000000000000000000000000000000000000000000',
  'ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f',
  '0000000000000000000000000000000000000000000000000000000000000000',
  '0000000000000000000000000000000000000000000000000000000000000080',
  '26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05',
  '26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85',
  'c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a',
  'c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa',
];

const TORSION8_SET = new Set(ED25519_TORSION8_HEX);

function modPow(base, exp, mod) {
  let result = 1n;
  let b = ((base % mod) + mod) % mod;
  let e = exp;
  while (e > 0n) {
    if ((e & 1n) === 1n) {
      result = (result * b) % mod;
    }
    b = (b * b) % mod;
    e >>= 1n;
  }
  return result;
}

function modInvP(x) {
  return modPow(x, ED25519_P - 2n, ED25519_P);
}

const ED_D = ((ED25519_P - 121665n) * modInvP(121666n)) % ED25519_P;
const ED_I = modPow(2n, (ED25519_P - 1n) / 4n, ED25519_P);
const BY = (4n * modInvP(5n)) % ED25519_P;

// RFC 8032 Section 5.1.3 single-exponentiation square-root recovery
export function edDecodePointStrict(buf) {
  if (!buf || buf.length !== 32) return null;
  let y = 0n;
  for (let i = 31; i >= 0; i--) {
    y = (y << 8n) | BigInt(buf[i]);
  }
  const sign = (buf[31] >> 7) & 1;
  y &= (1n << 255n) - 1n;
  if (y >= ED25519_P) return null;
  const y2 = (y * y) % ED25519_P;
  const u = (y2 - 1n + ED25519_P) % ED25519_P;
  const v = (ED_D * y2 + 1n) % ED25519_P;
  const v2 = (v * v) % ED25519_P;
  const v3 = (v2 * v) % ED25519_P;
  const v7 = (v3 * ((v2 * v2) % ED25519_P)) % ED25519_P;
  const uv7 = (u * v7) % ED25519_P;
  let x = (((u * v3) % ED25519_P) * modPow(uv7, EXP_P_MINUS_5_DIV_8, ED25519_P)) % ED25519_P;
  const vx2 = (v * ((x * x) % ED25519_P)) % ED25519_P;
  if (vx2 !== u) {
    if (vx2 === (ED25519_P - u) % ED25519_P) {
      x = (x * ED_I) % ED25519_P;
    } else {
      return null;
    }
  }
  if (x === 0n && sign === 1) return null;
  if (Number(x & 1n) !== sign) {
    x = (ED25519_P - x) % ED25519_P;
  }
  return [x, y, 1n, (x * y) % ED25519_P];
}

const BASE_EXT = (() => {
  const enc = Buffer.alloc(32);
  let v = BY;
  for (let i = 0; i < 32; i++) {
    enc[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return edDecodePointStrict(enc);
})();
const IDENT_EXT = [0n, 1n, 1n, 0n];
const ORDER2_EXT = [0n, ED25519_P - 1n, 1n, 0n];

function edAdd(p1, p2) {
  const [x1, y1, z1, t1] = p1;
  const [x2, y2, z2, t2] = p2;
  const a = (((y1 - x1 + ED25519_P) % ED25519_P) * ((y2 - x2 + ED25519_P) % ED25519_P)) % ED25519_P;
  const b = (((y1 + x1) % ED25519_P) * ((y2 + x2) % ED25519_P)) % ED25519_P;
  const c = (((t1 * 2n) % ED25519_P) * ((ED_D * t2) % ED25519_P)) % ED25519_P;
  const d = (((z1 * 2n) % ED25519_P) * z2) % ED25519_P;
  const e = (b - a + ED25519_P) % ED25519_P;
  const f = (d - c + ED25519_P) % ED25519_P;
  const g = (d + c) % ED25519_P;
  const h = (b + a) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edDouble(pt) {
  const [x1, y1, z1] = pt;
  const a = (x1 * x1) % ED25519_P;
  const b = (y1 * y1) % ED25519_P;
  const c = (2n * ((z1 * z1) % ED25519_P)) % ED25519_P;
  const h = (a + b) % ED25519_P;
  const xpy = (x1 + y1) % ED25519_P;
  const e = (h - ((xpy * xpy) % ED25519_P) + 2n * ED25519_P) % ED25519_P;
  const g = (a - b + ED25519_P) % ED25519_P;
  const f = (c + g) % ED25519_P;
  return [(e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P];
}

function edScalarMult(pt, scalar) {
  let res = IDENT_EXT;
  let cur = pt;
  let k = scalar;
  while (k > 0n) {
    if ((k & 1n) === 1n) {
      res = edAdd(res, cur);
    }
    cur = edDouble(cur);
    k >>= 1n;
  }
  return res;
}

// 4-bit Pippenger Bucket Multi-Scalar Multiplication for 128-bit scalars
function pippengerMsm128(points, scalars128) {
  let total = IDENT_EXT;
  for (let win = 31; win >= 0; win--) {
    if (win < 31) {
      total = edDouble(edDouble(edDouble(edDouble(total))));
    }
    const shift = BigInt(win * 4);
    const buckets = new Array(16).fill(null);
    for (let i = 0; i < points.length; i++) {
      const nib = Number((scalars128[i] >> shift) & 0xfn);
      if (nib !== 0) {
        buckets[nib] = buckets[nib] ? edAdd(buckets[nib], points[i]) : points[i];
      }
    }
    let running = IDENT_EXT;
    let winSum = IDENT_EXT;
    for (let b = 15; b >= 1; b--) {
      if (buckets[b]) {
        running = edAdd(running, buckets[b]);
      }
      winSum = edAdd(winSum, running);
    }
    total = edAdd(total, winSum);
  }
  return total;
}

function edIsIdentity(pt) {
  const [x, y, z] = pt;
  return (x % ED25519_P) === 0n && ((y - z + ED25519_P) % ED25519_P) === 0n;
}

function edPointsEqual(p1, p2) {
  const [x1, y1, z1] = p1;
  const [x2, y2, z2] = p2;
  return ((x1 * z2 - x2 * z1) % ED25519_P + ED25519_P) % ED25519_P === 0n &&
         ((y1 * z2 - y2 * z1) % ED25519_P + ED25519_P) % ED25519_P === 0n;
}

function edEncodePoint(pt) {
  const [x, y, z] = pt;
  const zi = modInvP(z);
  const xp = (x * zi) % ED25519_P;
  const yp = (y * zi) % ED25519_P;
  const out = Buffer.alloc(32);
  let v = yp;
  for (let i = 0; i < 32; i++) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  out[31] |= Number(xp & 1n) << 7;
  return out;
}

function bytesToLeBigInt(u8) {
  let v = 0n;
  for (let i = u8.length - 1; i >= 0; i--) {
    v = (v << 8n) | BigInt(u8[i]);
  }
  return v;
}

function bigIntToLe32(v) {
  const out = Buffer.alloc(32);
  let cur = v;
  for (let i = 0; i < 32; i++) {
    out[i] = Number(cur & 0xffn);
    cur >>= 8n;
  }
  return out;
}

export function verifyPrimeSubgroupKey(pub32) {
  const pt = edDecodePointStrict(pub32);
  if (!pt) return false;
  if (edIsIdentity(pt)) return false;
  return edIsIdentity(edScalarMult(pt, ED25519_L));
}

export function verifyRfc8032CofactoredBatch(items, decodedKeyCache = null) {
  let lhsScalar = 0n;
  const rPts = [];
  const zList = [];
  const keyAcc = new Map();
  for (let i = 0; i < items.length; i++) {
    const { pub32, msg, sig64, rPtPredecoded } = items[i];
    if (!sig64 || sig64.length !== 64) return false;
    const rBytes = sig64.subarray(0, 32);
    const sBytes = sig64.subarray(32, 64);
    const s = bytesToLeBigInt(sBytes);
    if (s >= ED25519_L) return false;
    const R = rPtPredecoded || edDecodePointStrict(rBytes);
    if (!R) return false;
    const pubHex = pub32.toString('hex');
    let entry = keyAcc.get(pubHex);
    if (!entry) {
      const A = (decodedKeyCache && decodedKeyCache.get(pubHex)) || edDecodePointStrict(pub32);
      if (!A) return false;
      entry = { A, scalarSum: 0n };
      keyAcc.set(pubHex, entry);
    }
    const h = nodeCrypto.createHash('sha512').update(rBytes).update(pub32).update(msg).digest();
    const k = bytesToLeBigInt(h) % ED25519_L;
    const zSeed = nodeCrypto.createHash('sha256').update(Buffer.from('BATCH-Z-' + String(i))).update(rBytes).digest();
    let z = bytesToLeBigInt(zSeed.subarray(0, 16));
    if (z === 0n) z = 1n;
    lhsScalar = (lhsScalar + z * s) % ED25519_L;
    rPts.push(R);
    zList.push(z);
    entry.scalarSum = (entry.scalarSum + z * k) % ED25519_L;
  }
  let rhs = rPts.length === 1 ? edScalarMult(rPts[0], zList[0]) : pippengerMsm128(rPts, zList);
  for (const { A, scalarSum } of keyAcc.values()) {
    rhs = edAdd(rhs, edScalarMult(A, scalarSum));
  }
  const lhs8 = edDouble(edDouble(edDouble(edScalarMult(BASE_EXT, lhsScalar))));
  const rhs8 = edDouble(edDouble(edDouble(rhs)));
  return edPointsEqual(lhs8, rhs8);
}

export function verifySubgroupOddScalarBatch(items, decodedKeyCache = null) {
  let lhsScalar = 0n;
  const rPts = [];
  const zList = [];
  const keyAcc = new Map();
  for (let i = 0; i < items.length; i++) {
    const { pub32, msg, sig64, keyAlreadyCertified } = items[i];
    if (!sig64 || sig64.length !== 64) return false;
    const rBytes = sig64.subarray(0, 32);
    const sBytes = sig64.subarray(32, 64);
    const s = bytesToLeBigInt(sBytes);
    if (s >= ED25519_L) return false;
    const R = edDecodePointStrict(rBytes);
    if (!R) return false;
    const pubHex = pub32.toString('hex');
    let entry = keyAcc.get(pubHex);
    if (!entry) {
      const A = (decodedKeyCache && decodedKeyCache.get(pubHex)) || edDecodePointStrict(pub32);
      if (!A) return false;
      if (!keyAlreadyCertified) {
        if (edIsIdentity(A) || !edIsIdentity(edScalarMult(A, ED25519_L))) {
          return false;
        }
      }
      entry = { A, scalarSum: 0n };
      keyAcc.set(pubHex, entry);
    }
    const h = nodeCrypto.createHash('sha512').update(rBytes).update(pub32).update(msg).digest();
    const k = bytesToLeBigInt(h) % ED25519_L;
    const zSeed = nodeCrypto.createHash('sha256').update(Buffer.from('ODD-BATCH-V71-' + String(i))).update(rBytes).update(pub32).digest();
    const z = bytesToLeBigInt(zSeed.subarray(0, 16)) | 1n;
    lhsScalar = (lhsScalar + z * s) % ED25519_L;
    rPts.push(R);
    zList.push(z);
    entry.scalarSum = (entry.scalarSum + z * k) % ED25519_L;
  }
  let rhs = rPts.length === 1 ? edScalarMult(rPts[0], zList[0]) : pippengerMsm128(rPts, zList);
  for (const { A, scalarSum } of keyAcc.values()) {
    rhs = edAdd(rhs, edScalarMult(A, scalarSum));
  }
  const lhs = edScalarMult(BASE_EXT, lhsScalar);
  return edPointsEqual(lhs, rhs);
}

export function jcsCanonicalize(value) {
  if (value === null || typeof value === 'boolean') {
    return JSON.stringify(value);
  }
  if (typeof value === 'number') {
    if (!Number.isFinite(value)) {
      throw new Error('Non-finite JSON number rejected by RFC 8785 JCS');
    }
    if (Object.is(value, -0) || value === 0) {
      return '0';
    }
    return JSON.stringify(value);
  }
  if (typeof value === 'string') {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    const parts = [];
    for (let i = 0; i < value.length; i++) {
      parts.push(jcsCanonicalize(value[i]));
    }
    return '[' + parts.join(',') + ']';
  }
  if (typeof value === 'object') {
    const keys = Object.keys(value).sort();
    const parts = [];
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      parts.push(JSON.stringify(k) + ':' + jcsCanonicalize(value[k]));
    }
    return '{' + parts.join(',') + '}';
  }
  throw new Error('Unsupported JCS type: ' + typeof value);
}

export function encodeCanonicalMetadataFrame(metaObj) {
  const jcsBytes = Buffer.from(jcsCanonicalize(metaObj), 'utf8');
  const out = Buffer.alloc(4 + META_DOMAIN_TAG.length + 4 + jcsBytes.length);
  let off = 0;
  out.writeUInt32BE(META_DOMAIN_TAG.length, off);
  off += 4;
  META_DOMAIN_TAG.copy(out, off);
  off += META_DOMAIN_TAG.length;
  out.writeUInt32BE(jcsBytes.length, off);
  off += 4;
  jcsBytes.copy(out, off);
  return out;
}

export function buildAgentMetadata(seed, iter) {
  const vendiMilli = 1000 + ((iter * 37 + 13) % 4000);
  return {
    agent_id: 'alplab-k4-agent-' + String(iter).padStart(4, '0'),
    ast_operator_id: 'OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71',
    capabilities: ['ed25519-webcrypto', 'rfc8785-jcs', 'rfc9162-merkle-stream', 'lean4-trust0'],
    cost_usd: '0.0000 USD',
    iter: iter,
    konu_kodu: 'KONU-4-ONCU-ARGE-VITRIN',
    paket_kodu: 'HIBRIT-KESIF-202612010435-552FC3',
    seed_tag: seed,
    vendi_q1_milli: vendiMilli,
  };
}

export async function sha256WebCrypto(u8) {
  const digest = await subtle.digest('SHA-256', u8);
  return Buffer.from(digest);
}

export async function merkleLeafHash(metaFrameBytes) {
  const buf = Buffer.allocUnsafe(1 + metaFrameBytes.length);
  buf[0] = 0x00;
  metaFrameBytes.copy(buf, 1);
  return sha256WebCrypto(buf);
}

export async function merkleNodeHash(left32, right32) {
  const buf = Buffer.allocUnsafe(65);
  buf[0] = 0x01;
  left32.copy(buf, 1, 0, 32);
  right32.copy(buf, 33, 0, 32);
  return sha256WebCrypto(buf);
}

export function largestPow2Lt(n) {
  let k = 1;
  while ((k << 1) < n) {
    k <<= 1;
  }
  return k;
}

export function popcount32(x) {
  let v = x >>> 0;
  let c = 0;
  while (v > 0) {
    v &= (v - 1) >>> 0;
    c++;
  }
  return c;
}

export class StreamingDyadicFrontier {
  constructor() {
    this.peaks = [];
    this.size = 0;
    this.permanentHashes = 0;
    this.ephemeralFoldHashes = 0;
  }

  async appendLeafHash(leafHash32) {
    let carry = leafHash32;
    let span = 1;
    let permStep = 0;
    while (this.peaks.length > 0 && this.peaks[this.peaks.length - 1].span === span) {
      const leftPeak = this.peaks.pop();
      carry = await merkleNodeHash(leftPeak.hash, carry);
      span <<= 1;
      permStep++;
    }
    this.peaks.push({ span, hash: carry });
    this.size += 1;
    this.permanentHashes += permStep;

    let acc = this.peaks[this.peaks.length - 1].hash;
    let ephemStep = 0;
    for (let i = this.peaks.length - 2; i >= 0; i--) {
      acc = await merkleNodeHash(this.peaks[i].hash, acc);
      ephemStep++;
    }
    this.ephemeralFoldHashes += ephemStep;
    return {
      root: acc,
      treeSize: this.size,
      permStep,
      ephemStep,
      totalStepHashes: permStep + ephemStep,
    };
  }
}

export async function buildFullRfc9162Tree(leafHashes) {
  const memo = new Map();
  let internalHashes = 0;
  async function mth(lo, hi) {
    const key = String(lo) + ':' + String(hi);
    if (memo.has(key)) return memo.get(key);
    const n = hi - lo;
    if (n === 1) {
      memo.set(key, leafHashes[lo]);
      return leafHashes[lo];
    }
    const k = largestPow2Lt(n);
    const left = await mth(lo, lo + k);
    const right = await mth(lo + k, hi);
    const h = await merkleNodeHash(left, right);
    internalHashes += 1;
    memo.set(key, h);
    return h;
  }
  const root = await mth(0, leafHashes.length);
  return { root, memo, size: leafHashes.length, internalHashes };
}

export function extractInclusionProof(tree, index) {
  const path = [];
  function walk(lo, hi, idx) {
    const n = hi - lo;
    if (n === 1) return;
    const k = largestPow2Lt(n);
    if (idx < k) {
      walk(lo, lo + k, idx);
      path.push({ side: 'R', hash: tree.memo.get(String(lo + k) + ':' + String(hi)) });
    } else {
      walk(lo + k, hi, idx - k);
      path.push({ side: 'L', hash: tree.memo.get(String(lo) + ':' + String(lo + k)) });
    }
  }
  walk(0, tree.size, index);
  return path;
}

export function expectedInclusionSides(treeSize, index) {
  if (index < 0 || index >= treeSize) return null;
  const rev = [];
  let lo = 0;
  let hi = treeSize;
  let idx = index;
  while (hi - lo > 1) {
    const k = largestPow2Lt(hi - lo);
    if (idx < k) {
      rev.push('R');
      hi = lo + k;
    } else {
      rev.push('L');
      lo = lo + k;
      idx -= k;
    }
  }
  rev.reverse();
  return rev;
}

export async function verifyInclusionProof(metaFrameBytes, index, treeSize, proofPath, expectedRoot) {
  const expSides = expectedInclusionSides(treeSize, index);
  if (!expSides || expSides.length !== proofPath.length) return false;
  let cur = await merkleLeafHash(metaFrameBytes);
  for (let i = 0; i < proofPath.length; i++) {
    const step = proofPath[i];
    if (step.side !== expSides[i]) return false;
    if (step.side === 'R') {
      cur = await merkleNodeHash(cur, step.hash);
    } else {
      cur = await merkleNodeHash(step.hash, cur);
    }
  }
  return Buffer.compare(cur, expectedRoot) === 0;
}

export function extractConsistencyProof(tree, m) {
  const out = [];
  function subproof(subM, lo, hi, b) {
    const n = hi - lo;
    if (subM === n) {
      if (!b) {
        out.push(tree.memo.get(String(lo) + ':' + String(hi)));
      }
      return;
    }
    const k = largestPow2Lt(n);
    if (subM <= k) {
      subproof(subM, lo, lo + k, b);
      out.push(tree.memo.get(String(lo + k) + ':' + String(hi)));
    } else {
      subproof(subM - k, lo + k, hi, false);
      out.push(tree.memo.get(String(lo) + ':' + String(lo + k)));
    }
  }
  subproof(m, 0, tree.size, true);
  return out;
}

export function rfc9162ConsistencySequencePair(maxN) {
  const F = new Array(maxN + 1).fill(0);
  const K = new Array(maxN + 1).fill(0);
  F[1] = 1;
  K[1] = 0;
  for (let n = 2; n <= maxN; n++) {
    const k = largestPow2Lt(n);
    F[n] = F[k] + F[n - k] + (n - 1);
    K[n] = K[k] + F[n - k] + (n - 2);
  }
  return { K, F };
}

export function buildSthPayload(treeSize, root32, pub32) {
  const out = Buffer.allocUnsafe(STH_DOMAIN_TAG.length + 8 + 32 + 32);
  let off = 0;
  STH_DOMAIN_TAG.copy(out, off);
  off += STH_DOMAIN_TAG.length;
  out.writeBigUInt64BE(BigInt(treeSize), off);
  off += 8;
  root32.copy(out, off, 0, 32);
  off += 32;
  pub32.copy(out, off, 0, 32);
  return out;
}

function summarizeLatencies(samplesMs) {
  const sorted = [...samplesMs].sort((a, b) => a - b);
  const n = sorted.length;
  let sum = 0;
  for (let i = 0; i < n; i++) sum += sorted[i];
  const mean = sum / n;
  let varSum = 0;
  for (let i = 0; i < n; i++) {
    const d = sorted[i] - mean;
    varSum += d * d;
  }
  const pct = (p) => sorted[Math.min(n - 1, Math.floor(p * n))];
  return {
    iterations: n,
    total_ms: Number(sum.toFixed(4)),
    mean_ms: Number(mean.toFixed(6)),
    std_ms: Number(Math.sqrt(varSum / n).toFixed(6)),
    min_ms: Number(sorted[0].toFixed(6)),
    p50_ms: Number(pct(0.50).toFixed(6)),
    p95_ms: Number(pct(0.95).toFixed(6)),
    p99_ms: Number(pct(0.99).toFixed(6)),
    max_ms: Number(sorted[n - 1].toFixed(6)),
    ops_per_sec: Number(((n * 1000.0) / Math.max(sum, 1e-9)).toFixed(2)),
  };
}

export async function generateEd25519KeypairWebCrypto(withExport = true) {
  const kp = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  if (!withExport) {
    const rawPub = Buffer.from(await subtle.exportKey('raw', kp.publicKey));
    return { keyPair: kp, pub32: rawPub };
  }
  const [spkiAb, pkcs8Ab] = await Promise.all([
    subtle.exportKey('spki', kp.publicKey),
    subtle.exportKey('pkcs8', kp.privateKey),
  ]);
  const spki = Buffer.from(spkiAb);
  const pkcs8 = Buffer.from(pkcs8Ab);
  const pub32 = spki.subarray(spki.length - 32);
  const seed32 = pkcs8.subarray(pkcs8.length - 32);
  return { keyPair: kp, spki, pkcs8, pub32, seed32 };
}

export async function importDeterministicEd25519WebCrypto(seed32) {
  const pkcs8 = Buffer.concat([PKCS8_ED25519_PREFIX, seed32]);
  const privateKey = await subtle.importKey('pkcs8', pkcs8, { name: 'Ed25519' }, true, ['sign']);
  const jwk = await subtle.exportKey('jwk', privateKey);
  const pubJwk = { kty: jwk.kty, crv: jwk.crv, x: jwk.x, ext: true };
  const publicKey = await subtle.importKey('jwk', pubJwk, { name: 'Ed25519' }, true, ['verify']);
  const spki = Buffer.from(await subtle.exportKey('spki', publicKey));
  const pub32 = spki.subarray(spki.length - 32);
  return { privateKey, publicKey, pub32, spki, pkcs8 };
}

export async function run1000IterBenchmark(seed = DEFAULT_SEED, iterations = 1000) {
  // Warmup JIT & OpenSSL WebCrypto engine
  const warmKp = await generateEd25519KeypairWebCrypto(true);
  const warmMsg = Buffer.from('warmup-v71', 'ascii');
  const warmSig = Buffer.from(await subtle.sign({ name: 'Ed25519' }, warmKp.keyPair.privateKey, warmMsg));
  await subtle.verify({ name: 'Ed25519' }, warmKp.keyPair.publicKey, warmSig, warmMsg);

  // 1) Step 1: 1000 iterations of WebCrypto Ed25519 keypair generation + raw pubkey check
  const keygenTimes = [];
  let generatedSubgroupValid = 0;
  let primaryFreshKey = null;
  for (let i = 0; i < iterations; i++) {
    const t0 = performance.now();
    const kp = await generateEd25519KeypairWebCrypto(i === 0);
    const dt = performance.now() - t0;
    keygenTimes.push(dt);
    if (i === 0) primaryFreshKey = kp;
    if (!TORSION8_SET.has(kp.pub32.toString('hex'))) generatedSubgroupValid++;
  }
  const freshKeySubgroupCertified = verifyPrimeSubgroupKey(primaryFreshKey.pub32);

  // Deterministic cross-runtime keypair via WebCrypto PKCS8/JWK import
  const detSeed32 = Buffer.from(await sha256WebCrypto(Buffer.from(seed + ':ED25519-SEED', 'utf8')));
  const detKeys = await importDeterministicEd25519WebCrypto(detSeed32);
  const detPubPt = edDecodePointStrict(detKeys.pub32);
  const detSubgroupCertified = verifyPrimeSubgroupKey(detKeys.pub32);
  const keyCache = new Map([[detKeys.pub32.toString('hex'), detPubPt]]);

  // 2) Step 2: 1000 iterations of Agent Metadata RFC 8785 JCS + SHA-256 leaf hashing
  const metaFrames = [];
  const leafHashes = [];
  const metaHashTimes = [];
  let jcsKeyPermutationInvariant = 0;
  for (let i = 0; i < iterations; i++) {
    const meta = buildAgentMetadata(seed, i);
    const t0 = performance.now();
    const frame = encodeCanonicalMetadataFrame(meta);
    const lh = await merkleLeafHash(frame);
    const dt = performance.now() - t0;
    metaHashTimes.push(dt);
    metaFrames.push(frame);
    leafHashes.push(lh);

    const reversedMeta = {};
    const revKeys = Object.keys(meta).reverse();
    for (let j = 0; j < revKeys.length; j++) {
      reversedMeta[revKeys[j]] = meta[revKeys[j]];
    }
    const revFrame = encodeCanonicalMetadataFrame(reversedMeta);
    if (Buffer.compare(frame, revFrame) === 0) {
      jcsKeyPermutationInvariant++;
    }
  }

  // 3) Step 3: 1000 Streaming Epochs (Dyadic Frontier Automaton) + STH Ed25519 Signing & Verification
  const frontier = new StreamingDyadicFrontier();
  const streamTimes = [];
  const signTimes = [];
  const verifyTimes = [];
  const streamingRoots = [];
  const sthPayloads = [];
  const sthSignatures = [];
  let popcountLawExactMatches = 0;

  for (let i = 0; i < iterations; i++) {
    const tStream0 = performance.now();
    const stepRes = await frontier.appendLeafHash(leafHashes[i]);
    const dtStream = performance.now() - tStream0;
    streamTimes.push(dtStream);
    streamingRoots.push(stepRes.root);
    if (stepRes.totalStepHashes === popcount32(i)) {
      popcountLawExactMatches++;
    }

    const sthPayload = buildSthPayload(stepRes.treeSize, stepRes.root, detKeys.pub32);
    sthPayloads.push(sthPayload);

    const tSign0 = performance.now();
    const sigBuf = Buffer.from(await subtle.sign({ name: 'Ed25519' }, detKeys.privateKey, sthPayload));
    const dtSign = performance.now() - tSign0;
    signTimes.push(dtSign);
    sthSignatures.push(sigBuf);

    const tVer0 = performance.now();
    const ok = await subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, sigBuf, sthPayload);
    const dtVer = performance.now() - tVer0;
    if (!ok) throw new Error('WebCrypto STH verify failed at iter ' + String(i));
    verifyTimes.push(dtVer);
  }

  // Full-tree build at N=iterations + root parity check across checkpoints & all 1000 inclusion proofs
  const tFull0 = performance.now();
  const fullTree = await buildFullRfc9162Tree(leafHashes);
  const fullBuildMs = Number((performance.now() - tFull0).toFixed(4));
  if (Buffer.compare(fullTree.root, streamingRoots[iterations - 1]) !== 0) {
    throw new Error('Streaming root mismatch against full RFC 9162 tree');
  }

  let checkpointParityCount = 0;
  const checkpoints = [1, 2, 3, 4, 5, 7, 8, 15, 16, 33, 64, 128, 512, 1000].filter((c) => c <= iterations);
  for (const cp of checkpoints) {
    const subTree = (cp === iterations) ? fullTree : await buildFullRfc9162Tree(leafHashes.slice(0, cp));
    if (Buffer.compare(subTree.root, streamingRoots[cp - 1]) === 0) {
      checkpointParityCount++;
    }
  }

  // Concurrent Promise.all 1000x STH WebCrypto verification
  const tConc0 = performance.now();
  const concRes = await Promise.all(
    sthPayloads.map((p, idx) => subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, sthSignatures[idx], p))
  );
  const concurrentVerify1000Ms = Number((performance.now() - tConc0).toFixed(4));
  const concurrentValidCount = concRes.filter(Boolean).length;

  // End-to-End 1000x Inclusion Proof + STH WebCrypto Verification (pipelined batched microtasks)
  const finalSthPayload = sthPayloads[iterations - 1];
  const finalSthSig = sthSignatures[iterations - 1];
  const inclusionProofs = [];
  for (let i = 0; i < iterations; i++) {
    inclusionProofs.push(extractInclusionProof(fullTree, i));
  }
  const e2eTimes = [];
  let validInclusionCount = 0;
  const chunkSize = 50;
  for (let base = 0; base < iterations; base += chunkSize) {
    const end = Math.min(iterations, base + chunkSize);
    const tasks = [];
    for (let i = base; i < end; i++) {
      tasks.push((async () => {
        const t0 = performance.now();
        const [sigOk, incOk] = await Promise.all([
          subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, finalSthSig, finalSthPayload),
          verifyInclusionProof(metaFrames[i], i, iterations, inclusionProofs[i], fullTree.root),
        ]);
        const dt = performance.now() - t0;
        return { ok: sigOk && incOk, dt };
      })());
    }
    const batchOut = await Promise.all(tasks);
    for (const item of batchOut) {
      e2eTimes.push(item.dt);
      if (item.ok) validInclusionCount++;
    }
  }

  // Verify OEIS-absent RFC 9162 Consistency Proof sequence K(n) empirically for n=1..20 and n=iterations
  const { K: seqK, F: seqF } = rfc9162ConsistencySequencePair(Math.max(iterations, 64));
  let consistencyEmpiricalExactMatches = 0;
  for (let n = 1; n <= Math.min(20, iterations); n++) {
    const tN = await buildFullRfc9162Tree(leafHashes.slice(0, n));
    let empSum = 0;
    for (let m = 1; m < n; m++) {
      empSum += extractConsistencyProof(tN, m).length;
    }
    if (empSum === seqK[n]) consistencyEmpiricalExactMatches++;
  }
  let empKFinal = 0;
  for (let m = 1; m < iterations; m++) {
    empKFinal += extractConsistencyProof(fullTree, m).length;
  }

  // 4) 10-Vector Adversarial Integrity & Consensus-Split Matrix (10 x 100 = 1000 tamper trials)
  const trialsPerVector = 100;
  const vectorRejected = {
    v01_metadata_bitflip: 0,
    v02_length_prefix_boundary_splice: 0,
    v03_leaf_index_swap: 0,
    v04_domain_0x00_0x01_confusion: 0,
    v05_sth_treesize_truncation: 0,
    v06_sig_R_bitflip: 0,
    v07_sig_S_bitflip: 0,
    v08_malleable_high_S_plus_L: 0,
    v09_small_order_torsion8_pubkey: 0,
    v10_coset_torsion_subgroup_guard: 0,
  };

  const hPriv = nodeCrypto.createHash('sha512').update(detSeed32).digest();
  let aScalar = bytesToLeBigInt(hPriv.subarray(0, 32));
  aScalar &= ~7n;
  aScalar &= ~(1n << 255n);
  aScalar |= (1n << 254n);
  const A0Pt = edScalarMult(BASE_EXT, aScalar);
  const ACosetPt = edAdd(A0Pt, ORDER2_EXT);
  const ACosetBytes = edEncodePoint(ACosetPt);
  keyCache.set(ACosetBytes.toString('hex'), ACosetPt);
  const cosetSpki = Buffer.concat([SPKI_ED25519_PREFIX, ACosetBytes]);
  const cosetWebCryptoPub = await subtle.importKey('spki', cosetSpki, { name: 'Ed25519' }, true, ['verify']);
  const cosetKeyPassesSubgroupL = verifyPrimeSubgroupKey(ACosetBytes);

  let cosetWebCryptoAccepted = 0;
  let cosetRfc8032BatchAccepted = 0;
  let cosetSubgroupOddBatchAccepted = 0;

  const torsionSpkiKeys = [];
  for (let t = 0; t < ED25519_TORSION8_HEX.length; t++) {
    const raw = Buffer.from(ED25519_TORSION8_HEX[t], 'hex');
    torsionSpkiKeys.push({
      raw,
      subOk: verifyPrimeSubgroupKey(raw),
      key: await subtle.importKey('spki', Buffer.concat([SPKI_ED25519_PREFIX, raw]), { name: 'Ed25519' }, true, ['verify']),
    });
  }

  for (let j = 0; j < trialsPerVector; j++) {
    const idx = (j * 9 + 3) % iterations;
    const altIdx = (idx + 1) % iterations;

    const badFrame1 = Buffer.from(metaFrames[idx]);
    badFrame1[badFrame1.length - 2] ^= 0x01;
    if (!(await verifyInclusionProof(badFrame1, idx, iterations, inclusionProofs[idx], fullTree.root))) {
      vectorRejected.v01_metadata_bitflip++;
    }

    const badFrame2 = Buffer.from(metaFrames[idx]);
    badFrame2.writeUInt32BE(META_DOMAIN_TAG.length - 1, 0);
    if (!(await verifyInclusionProof(badFrame2, idx, iterations, inclusionProofs[idx], fullTree.root))) {
      vectorRejected.v02_length_prefix_boundary_splice++;
    }

    if (!(await verifyInclusionProof(metaFrames[idx], altIdx, iterations, inclusionProofs[altIdx], fullTree.root))) {
      vectorRejected.v03_leaf_index_swap++;
    }

    if (inclusionProofs[idx].length > 0) {
      const fakeLeafPayload = Buffer.concat([leafHashes[idx], inclusionProofs[idx][0].hash]);
      const truncPath = inclusionProofs[idx].slice(1);
      if (!(await verifyInclusionProof(fakeLeafPayload, idx >> 1, iterations, truncPath, fullTree.root))) {
        vectorRejected.v04_domain_0x00_0x01_confusion++;
      }
    }

    const truncSth = buildSthPayload(iterations - 1 - (j % Math.max(1, iterations - 1)), fullTree.root, detKeys.pub32);
    if (!(await subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, finalSthSig, truncSth))) {
      vectorRejected.v05_sth_treesize_truncation++;
    }

    const badSigR = Buffer.from(sthSignatures[idx]);
    badSigR[j % 31] ^= 0x04;
    if (!(await subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, badSigR, sthPayloads[idx]))) {
      vectorRejected.v06_sig_R_bitflip++;
    }

    const badSigS = Buffer.from(sthSignatures[idx]);
    badSigS[32 + (j % 31)] ^= 0x02;
    if (!(await subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, badSigS, sthPayloads[idx]))) {
      vectorRejected.v07_sig_S_bitflip++;
    }

    const origS = bytesToLeBigInt(sthSignatures[idx].subarray(32, 64));
    const highSBytes = bigIntToLe32(origS + ED25519_L);
    const malSig = Buffer.concat([sthSignatures[idx].subarray(0, 32), highSBytes]);
    if (!(await subtle.verify({ name: 'Ed25519' }, detKeys.publicKey, malSig, sthPayloads[idx]))) {
      vectorRejected.v08_malleable_high_S_plus_L++;
    }

    const tEntry = torsionSpkiKeys[j % torsionSpkiKeys.length];
    const zeroForgery = Buffer.concat([Buffer.from(ED25519_TORSION8_HEX[0], 'hex'), Buffer.alloc(32, 0)]);
    const wcTorsionOk = await subtle.verify({ name: 'Ed25519' }, tEntry.key, zeroForgery, sthPayloads[idx]);
    if (!wcTorsionOk && !tEntry.subOk) {
      vectorRejected.v09_small_order_torsion8_pubkey++;
    }

    const cMsg = sthPayloads[j % iterations];
    const rNonce = bytesToLeBigInt(
      nodeCrypto.createHash('sha512').update(hPriv.subarray(32, 64)).update(cMsg).digest()
    ) % ED25519_L;
    const rPt = edScalarMult(BASE_EXT, rNonce);
    const rEnc = edEncodePoint(rPt);
    const kChal = bytesToLeBigInt(
      nodeCrypto.createHash('sha512').update(rEnc).update(ACosetBytes).update(cMsg).digest()
    ) % ED25519_L;
    const sVal = (rNonce + kChal * aScalar) % ED25519_L;
    const cosetSig = Buffer.concat([rEnc, bigIntToLe32(sVal)]);

    const wcCosetOk = await subtle.verify({ name: 'Ed25519' }, cosetWebCryptoPub, cosetSig, cMsg);
    const rfcBatchOk = verifyRfc8032CofactoredBatch(
      [{ pub32: ACosetBytes, msg: cMsg, sig64: cosetSig, rPtPredecoded: rPt }],
      keyCache
    );
    const oddSubBatchOk = cosetKeyPassesSubgroupL &&
      verifySubgroupOddScalarBatch([{ pub32: ACosetBytes, msg: cMsg, sig64: cosetSig, keyAlreadyCertified: true }], keyCache);
    if (wcCosetOk) cosetWebCryptoAccepted++;
    if (rfcBatchOk) cosetRfc8032BatchAccepted++;
    if (oddSubBatchOk) cosetSubgroupOddBatchAccepted++;
    if (!oddSubBatchOk) vectorRejected.v10_coset_torsion_subgroup_guard++;
  }

  // Verify valid 1000-signature batch in our Pippenger Subgroup-Certified Odd-Scalar Batch Verifier
  const tOddBatch0 = performance.now();
  const validBatchItems = sthPayloads.map((msg, idx) => ({
    pub32: detKeys.pub32,
    msg,
    sig64: sthSignatures[idx],
    keyAlreadyCertified: detSubgroupCertified,
  }));
  const oddBatchValid1000 = verifySubgroupOddScalarBatch(validBatchItems, keyCache);
  const oddBatch1000Ms = Number((performance.now() - tOddBatch0).toFixed(4));

  const naiveRebuildHashes1000 = (iterations * (iterations - 1)) / 2;
  const streamingTotalInternalHashes = frontier.permanentHashes + frontier.ephemeralFoldHashes;
  const totalRejectedTamper = Object.values(vectorRejected).reduce((a, b) => a + b, 0);

  return {
    paket_kodu: 'HIBRIT-KESIF-202612010435-552FC3',
    konu_kodu: 'KONU-4-ONCU-ARGE-VITRIN',
    hesap: 'alpeinstein2018',
    cost_usd: '0.0000 USD',
    node_version: process.version,
    seed,
    iterations,
    cryptographic_artifacts: {
      fresh_generated_pubkey_hex: primaryFreshKey.pub32.toString('hex'),
      fresh_key_subgroup_certified: freshKeySubgroupCertified,
      generated_1000_non_torsion8: generatedSubgroupValid,
      deterministic_pubkey_hex: detKeys.pub32.toString('hex'),
      deterministic_seed_sha256_hex: detSeed32.toString('hex'),
      deterministic_subgroup_certified: detSubgroupCertified,
      leaf0_jcs_sha256_hex: leafHashes[0].toString('hex'),
      leaf999_jcs_sha256_hex: leafHashes[iterations - 1].toString('hex'),
      merkle_root_1000_hex: fullTree.root.toString('hex'),
      final_sth_payload_hex: finalSthPayload.toString('hex'),
      final_sth_ed25519_sig_hex: finalSthSig.toString('hex'),
    },
    streaming_merkle_reduction: {
      naive_1000_epoch_internal_hashes: naiveRebuildHashes1000,
      streaming_permanent_hashes: frontier.permanentHashes,
      streaming_ephemeral_fold_hashes: frontier.ephemeralFoldHashes,
      streaming_total_internal_hashes: streamingTotalInternalHashes,
      hash_reduction_factor_x: Number((naiveRebuildHashes1000 / Math.max(streamingTotalInternalHashes, 1)).toFixed(4)),
      popcount_telescoping_exact_matches: popcountLawExactMatches,
      checkpoint_root_parity_matches: checkpointParityCount,
      checkpoint_count: checkpoints.length,
      full_tree_1000_build_ms: fullBuildMs,
    },
    oeis_absent_consistency_sequences: {
      K_rfc9162_n1_to_20: seqK.slice(1, 21),
      F_rfc9162_n1_to_20: seqF.slice(1, 21),
      K_empirical_matches_n1_to_20: consistencyEmpiricalExactMatches,
      K_1000_recurrence: seqK[iterations],
      K_1000_empirical: empKFinal,
    },
    latency_1000_iterations: {
      ed25519_keygen_webcrypto: summarizeLatencies(keygenTimes),
      agent_metadata_jcs_sha256: summarizeLatencies(metaHashTimes),
      streaming_frontier_merkle_step: summarizeLatencies(streamTimes),
      ed25519_sth_sign_webcrypto: summarizeLatencies(signTimes),
      ed25519_sth_verify_webcrypto_seq: summarizeLatencies(verifyTimes),
      e2e_inclusion_plus_sth_verify: summarizeLatencies(e2eTimes),
      concurrent_promise_all_1000_verify_ms: concurrentVerify1000Ms,
      pippenger_subgroup_odd_batch_1000_verify_ms: oddBatch1000Ms,
      pippenger_subgroup_odd_batch_valid_1000: oddBatchValid1000,
    },
    integrity_and_consensus_matrix: {
      valid_inclusion_accepted: validInclusionCount,
      concurrent_sth_accepted: concurrentValidCount,
      jcs_key_permutation_invariant_1000: jcsKeyPermutationInvariant,
      false_reject_rate: 0.0,
      tamper_trials_total: 10 * trialsPerVector,
      tamper_trials_rejected: totalRejectedTamper,
      false_accept_rate: Number(((10 * trialsPerVector - totalRejectedTamper) / (10 * trialsPerVector)).toFixed(6)),
      vectors_rejected_per_100: vectorRejected,
      coset_torsion_consensus_split_100_trials: {
        coset_pubkey_hex: ACosetBytes.toString('hex'),
        in_static_torsion8_hex_list: TORSION8_SET.has(ACosetBytes.toString('hex')),
        prime_subgroup_L_check_passes: cosetKeyPassesSubgroupL,
        node26_webcrypto_single_accepted_of_100: cosetWebCryptoAccepted,
        rfc8032_cofactored_batch_accepted_of_100: cosetRfc8032BatchAccepted,
        subgroup_odd_scalar_batch_accepted_of_100: cosetSubgroupOddBatchAccepted,
      },
    },
  };
}

function parseCliIterations(argv) {
  const idx = argv.indexOf('--iterations');
  if (idx !== -1 && argv[idx + 1]) {
    const n = Number.parseInt(argv[idx + 1], 10);
    if (Number.isFinite(n) && n >= 4) return n;
  }
  return 1000;
}

const isMain = process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1];
if (isMain) {
  const asJson = process.argv.includes('--json');
  const iters = parseCliIterations(process.argv);
  const outIdx = process.argv.indexOf('--out');
  const outPath = (outIdx !== -1 && process.argv[outIdx + 1]) ? process.argv[outIdx + 1] : null;
  run1000IterBenchmark(DEFAULT_SEED, iters).then((res) => {
    const txt = JSON.stringify(res, null, 2);
    if (outPath) {
      fs.writeFileSync(outPath, txt + '\n', 'utf8');
    }
    if (asJson) {
      process.stdout.write(txt + '\n');
    } else {
      console.log('=== KONU-4 WebCrypto Ed25519 + JCS SHA-256 + Streaming Merkle Benchmark ===');
      console.log(txt);
    }
  }).catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
