#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
// SPDX-License-Identifier: MIT
// Paket: HIBRIT-KESIF-202611301937-902877 | Hesap: fsporkulubu9
// Zero-dependency W3C WebCrypto (crypto.subtle) 1000-Agent RFC 9162 Binary-Split
// Merkle Tree + Ed25519 Root & STH Signer + 5-Regime 1000-Node Verification
// Benchmark (including Flat-Arena Level-Order Slab Multiproof < 50 ms) +
// Consistency Proof Chain + Sackin/OEIS-A396769 & Delta(n) Savings.
// Strict KURAL-3 hygiene: zero 0x24 bytes, currency in USD only.

import fs from 'node:fs';
import os from 'node:os';
import nodeCrypto from 'node:crypto';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

const subtle = (globalThis.crypto && globalThis.crypto.subtle)
  ? globalThis.crypto.subtle
  : nodeCrypto.webcrypto.subtle;

const getRandomValues = (globalThis.crypto && globalThis.crypto.getRandomValues)
  ? globalThis.crypto.getRandomValues.bind(globalThis.crypto)
  : nodeCrypto.webcrypto.getRandomValues.bind(nodeCrypto.webcrypto);

const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;
const STH_DOMAIN_BYTES = new Uint8Array(Buffer.from('ALPLAB-RFC9162-STH-V2', 'ascii'));
const DEFAULT_SEED = 'HIBRIT-KESIF-202611301937-902877:KONU-4-ONCU-ARGE-VITRIN';

const ED25519_TORSION8_HEX = new Set([
  '0100000000000000000000000000000000000000000000000000000000000000',
  'ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f',
  '0000000000000000000000000000000000000000000000000000000000000000',
  '0000000000000000000000000000000000000000000000000000000000000080',
  '26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05',
  '26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85',
  'c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a',
  'c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa',
]);

export function toHex(u8) {
  return Buffer.from(u8).toString('hex');
}

export function largestPow2Lt(n) {
  let k = 1;
  while ((k << 1) < n) {
    k <<= 1;
  }
  return k;
}

export function ceilLog2(n) {
  if (n <= 1) {
    return 0;
  }
  let v = n - 1;
  let bits = 0;
  while (v > 0) {
    v >>= 1;
    bits += 1;
  }
  return bits;
}

export function sackinEchelonPathSum(n) {
  if (n <= 1) {
    return 0;
  }
  const exps = [];
  for (let b = 30; b >= 0; b -= 1) {
    if (((n >> b) & 1) === 1) {
      exps.push(b);
    }
  }
  const r = exps.length;
  let total = 0;
  for (let j = 0; j < r; j += 1) {
    const e = exps[j];
    const depth = j < r - 1 ? (e + j + 1) : (e + j);
    total += (1 << e) * depth;
  }
  return total;
}

export function rfc9162SiblingSavingsDelta(n) {
  if (n <= 1) {
    return 0;
  }
  return n * ceilLog2(n) - sackinEchelonPathSum(n);
}

function encodeU64BE(n) {
  const out = new Uint8Array(8);
  let v = BigInt(n);
  for (let i = 7; i >= 0; i -= 1) {
    out[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return out;
}

function decodeLeScalar32(bytes32) {
  let acc = 0n;
  for (let i = 31; i >= 0; i -= 1) {
    acc = (acc << 8n) | BigInt(bytes32[i]);
  }
  return acc;
}

export function isCanonicalEd25519LowS(sig64) {
  if (!(sig64 instanceof Uint8Array) || sig64.length !== 64) {
    return false;
  }
  return decodeLeScalar32(sig64.subarray(32, 64)) < ED25519_L;
}

export function isEd25519Torsion8Bytes(bytes32) {
  if (!(bytes32 instanceof Uint8Array) || bytes32.length !== 32) {
    return true;
  }
  return ED25519_TORSION8_HEX.has(toHex(bytes32));
}

function bytesEqual32(a, b) {
  if (!a || !b || a.length !== 32 || b.length !== 32) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < 32; i += 1) {
    diff |= (a[i] ^ b[i]);
  }
  return diff === 0;
}

export function buildSthPayload(treeSize, root32) {
  const out = new Uint8Array(STH_DOMAIN_BYTES.length + 8 + 32);
  out.set(STH_DOMAIN_BYTES, 0);
  out.set(encodeU64BE(treeSize), STH_DOMAIN_BYTES.length);
  out.set(root32, STH_DOMAIN_BYTES.length + 8);
  return out;
}

export function deterministicAgentPayload(seedText, index) {
  const text = seedText + '|agent:' + String(index).padStart(4, '0');
  return new Uint8Array(Buffer.from(text, 'utf8'));
}

export async function webcryptoLeafHash(payloadBytes, counter) {
  const buf = new Uint8Array(1 + payloadBytes.length);
  buf[0] = 0x00;
  buf.set(payloadBytes, 1);
  if (counter) {
    counter.sha256Leaf += 1;
  }
  const d = await subtle.digest('SHA-256', buf);
  return new Uint8Array(d);
}

export async function webcryptoNodeHash(left32, right32, counter) {
  const buf = new Uint8Array(65);
  buf[0] = 0x01;
  buf.set(left32, 1);
  buf.set(right32, 33);
  if (counter) {
    counter.sha256Internal += 1;
  }
  const d = await subtle.digest('SHA-256', buf);
  return new Uint8Array(d);
}

export async function buildRfc9162Tree(leafHashes, counter) {
  const n = leafHashes.length;
  const intervals = new Map();

  async function buildRange(lo, hi) {
    const key = lo * 4096 + hi;
    if (hi - lo === 1) {
      const h = leafHashes[lo];
      intervals.set(key, h);
      return h;
    }
    const mid = lo + largestPow2Lt(hi - lo);
    const [lh, rh] = await Promise.all([buildRange(lo, mid), buildRange(mid, hi)]);
    const nh = await webcryptoNodeHash(lh, rh, counter);
    intervals.set(key, nh);
    return nh;
  }

  const root = await buildRange(0, n);
  return { root, treeSize: n, intervals };
}

export function deriveExpectedSides(treeSize, index) {
  const sidesTopDown = [];
  let lo = 0;
  let hi = treeSize;
  while (hi - lo > 1) {
    const mid = lo + largestPow2Lt(hi - lo);
    if (index < mid) {
      sidesTopDown.push('R');
      hi = mid;
    } else {
      sidesTopDown.push('L');
      lo = mid;
    }
  }
  return sidesTopDown.reverse();
}

export function extractInclusionProof(tree, index) {
  const steps = [];
  let lo = 0;
  let hi = tree.treeSize;
  while (hi - lo > 1) {
    const mid = lo + largestPow2Lt(hi - lo);
    if (index < mid) {
      steps.push({ side: 'R', hash: tree.intervals.get(mid * 4096 + hi) });
      hi = mid;
    } else {
      steps.push({ side: 'L', hash: tree.intervals.get(lo * 4096 + mid) });
      lo = mid;
    }
  }
  return steps.reverse();
}

export function buildConsistencyProofFromTree(tree, m) {
  const n = tree.treeSize;
  if (m <= 0 || m > n) {
    throw new RangeError('Invalid consistency m');
  }
  if (m === n) {
    return [];
  }
  function subproof(lo, hi, subM, isStart) {
    const span = hi - lo;
    if (subM === span) {
      return isStart ? [] : [tree.intervals.get(lo * 4096 + hi)];
    }
    const k = largestPow2Lt(span);
    const mid = lo + k;
    if (subM <= k) {
      return subproof(lo, mid, subM, isStart).concat([tree.intervals.get(mid * 4096 + hi)]);
    }
    return subproof(mid, hi, subM - k, false).concat([tree.intervals.get(lo * 4096 + mid)]);
  }
  return subproof(0, n, m, true);
}

export async function verifyConsistencyProofWebCrypto(m, n, oldRoot, newRoot, proof, counter) {
  if (m <= 0 || m > n) {
    return false;
  }
  if (m === n) {
    return proof.length === 0 && bytesEqual32(oldRoot, newRoot);
  }
  if (proof.length === 0) {
    return false;
  }
  const isPow2 = (m & (m - 1)) === 0;
  const path = isPow2 ? [oldRoot].concat(proof) : proof.slice();
  let fn = m - 1;
  let sn = n - 1;
  while ((fn & 1) === 1) {
    fn >>= 1;
    sn >>= 1;
  }
  let fr = path[0];
  let sr = path[0];
  for (let i = 1; i < path.length; i += 1) {
    const c = path[i];
    if (sn === 0) {
      return false;
    }
    if ((fn & 1) === 1 || fn === sn) {
      fr = await webcryptoNodeHash(c, fr, counter);
      sr = await webcryptoNodeHash(c, sr, counter);
      while (fn !== 0 && (fn & 1) === 0) {
        fn >>= 1;
        sn >>= 1;
      }
    } else {
      sr = await webcryptoNodeHash(sr, c, counter);
    }
    fn >>= 1;
    sn >>= 1;
  }
  return sn === 0 && bytesEqual32(fr, oldRoot) && bytesEqual32(sr, newRoot);
}

export function buildFrontierMultiproof(tree, sortedIndices) {
  const aux = [];
  function collect(lo, hi, sub) {
    if (sub.length === 0) {
      aux.push(tree.intervals.get(lo * 4096 + hi));
      return;
    }
    if (hi - lo === 1) {
      return;
    }
    const mid = lo + largestPow2Lt(hi - lo);
    const leftSub = [];
    const rightSub = [];
    for (let i = 0; i < sub.length; i += 1) {
      if (sub[i] < mid) {
        leftSub.push(sub[i]);
      } else {
        rightSub.push(sub[i]);
      }
    }
    collect(lo, mid, leftSub);
    collect(mid, hi, rightSub);
  }
  collect(0, tree.treeSize, sortedIndices);
  return aux;
}

export async function verifySingleNodeHardened(params, counter) {
  const {
    publicKey,
    rawPubBytes,
    sthSignature,
    expectedTreeSize,
    claimedTreeSize,
    rootHash,
    index,
    payloadBytes,
    proofSteps,
  } = params;

  if (claimedTreeSize !== expectedTreeSize) {
    return { ok: false, reason: 'STH_TREE_SIZE_MISMATCH' };
  }
  if (index < 0 || index >= claimedTreeSize) {
    return { ok: false, reason: 'INDEX_OUT_OF_RANGE' };
  }
  if (isEd25519Torsion8Bytes(rawPubBytes)) {
    return { ok: false, reason: 'ED25519_TORSION8_PUBKEY' };
  }
  if (!isCanonicalEd25519LowS(sthSignature) || isEd25519Torsion8Bytes(sthSignature.subarray(0, 32))) {
    return { ok: false, reason: 'ED25519_NON_CANONICAL_OR_TORSION_SIG' };
  }
  const expectedSides = deriveExpectedSides(claimedTreeSize, index);
  if (proofSteps.length !== expectedSides.length) {
    return { ok: false, reason: 'SPINE_DEPTH_MISMATCH' };
  }

  const sthBytes = buildSthPayload(claimedTreeSize, rootHash);
  if (counter) {
    counter.ed25519Verify += 1;
  }
  const sigOk = await subtle.verify({ name: 'Ed25519' }, publicKey, sthSignature, sthBytes);
  if (!sigOk) {
    return { ok: false, reason: 'ED25519_SIGNATURE_INVALID' };
  }

  let acc = await webcryptoLeafHash(payloadBytes, counter);
  for (let i = 0; i < proofSteps.length; i += 1) {
    const st = proofSteps[i];
    if (st.side !== expectedSides[i]) {
      return { ok: false, reason: 'DIRECTION_INDEX_MISMATCH' };
    }
    acc = st.side === 'R'
      ? await webcryptoNodeHash(acc, st.hash, counter)
      : await webcryptoNodeHash(st.hash, acc, counter);
  }
  if (!bytesEqual32(acc, rootHash)) {
    return { ok: false, reason: 'MERKLE_ROOT_MISMATCH' };
  }
  return { ok: true, reason: 'OK' };
}

export async function verifyFrontierMultiproofWebCrypto(params, counter) {
  const {
    publicKey,
    rawPubBytes,
    sthSignature,
    expectedTreeSize,
    claimedTreeSize,
    rootHash,
    sortedIndices,
    payloadsByPos,
    auxHashes,
  } = params;

  if (claimedTreeSize !== expectedTreeSize || claimedTreeSize < 1) {
    return { ok: false, reason: 'STH_TREE_SIZE_MISMATCH' };
  }
  if (sortedIndices.length !== payloadsByPos.length || sortedIndices.length === 0) {
    return { ok: false, reason: 'EMPTY_OR_MISMATCHED_BATCH' };
  }
  for (let i = 0; i < sortedIndices.length; i += 1) {
    const idx = sortedIndices[i];
    if (idx < 0 || idx >= claimedTreeSize || (i > 0 && idx <= sortedIndices[i - 1])) {
      return { ok: false, reason: 'NON_STRICT_SORTED_INDICES' };
    }
  }
  if (isEd25519Torsion8Bytes(rawPubBytes)) {
    return { ok: false, reason: 'ED25519_TORSION8_PUBKEY' };
  }
  if (!isCanonicalEd25519LowS(sthSignature) || isEd25519Torsion8Bytes(sthSignature.subarray(0, 32))) {
    return { ok: false, reason: 'ED25519_NON_CANONICAL_OR_TORSION_SIG' };
  }

  const sthBytes = buildSthPayload(claimedTreeSize, rootHash);
  if (counter) {
    counter.ed25519Verify += 1;
  }
  const sigOk = await subtle.verify({ name: 'Ed25519' }, publicKey, sthSignature, sthBytes);
  if (!sigOk) {
    return { ok: false, reason: 'ED25519_SIGNATURE_INVALID' };
  }

  const leafDigests = await Promise.all(
    payloadsByPos.map((p) => webcryptoLeafHash(p, counter))
  );

  let auxCursor = 0;
  async function evalRange(lo, hi, posLo, posHi) {
    if (posLo === posHi) {
      if (auxCursor >= auxHashes.length) {
        throw new Error('AUX_PROOF_UNDERFLOW');
      }
      const h = auxHashes[auxCursor];
      auxCursor += 1;
      return h;
    }
    if (hi - lo === 1) {
      return leafDigests[posLo];
    }
    const mid = lo + largestPow2Lt(hi - lo);
    let splitPos = posLo;
    while (splitPos < posHi && sortedIndices[splitPos] < mid) {
      splitPos += 1;
    }
    const [lh, rh] = await Promise.all([
      evalRange(lo, mid, posLo, splitPos),
      evalRange(mid, hi, splitPos, posHi),
    ]);
    return webcryptoNodeHash(lh, rh, counter);
  }

  let reconstructed;
  try {
    reconstructed = await evalRange(0, claimedTreeSize, 0, sortedIndices.length);
  } catch (err) {
    return { ok: false, reason: String(err.message || err) };
  }
  if (auxCursor !== auxHashes.length) {
    return { ok: false, reason: 'AUX_PROOF_TRAILING_BYTES' };
  }
  if (!bytesEqual32(reconstructed, rootHash)) {
    return { ok: false, reason: 'MERKLE_ROOT_MISMATCH' };
  }
  return { ok: true, reason: 'OK', verifiedCount: sortedIndices.length };
}

export function compileLevelOrderSchedule(treeSize) {
  const levels = [];
  let slotCounter = 0;
  function buildPlan(lo, hi) {
    if (hi - lo === 1) {
      return { isLeaf: true, leafIndex: lo, height: 0 };
    }
    const mid = lo + largestPow2Lt(hi - lo);
    const left = buildPlan(lo, mid);
    const right = buildPlan(mid, hi);
    const h = Math.max(left.height, right.height) + 1;
    while (levels.length < h) {
      levels.push([]);
    }
    const slot = slotCounter;
    slotCounter += 1;
    levels[h - 1].push({ slot, left, right });
    return { isLeaf: false, slot, height: h };
  }
  const rootRef = buildPlan(0, treeSize);
  const slabBuffer = new ArrayBuffer(slotCounter * 65);
  const slabViews = Array.from({ length: slotCounter }, (_, s) => {
    const v = new Uint8Array(slabBuffer, s * 65, 65);
    v[0] = 0x01;
    return v;
  });
  return { treeSize, internalCount: slotCounter, levels, rootRef, slabViews };
}

export async function verifyFlatArenaLevelOrderWebCrypto(params, schedule, leafBuffers, counter) {
  const {
    publicKey,
    rawPubBytes,
    sthSignature,
    expectedTreeSize,
    claimedTreeSize,
    rootHash,
    payloads,
  } = params;

  if (claimedTreeSize !== expectedTreeSize || claimedTreeSize !== schedule.treeSize) {
    return { ok: false, reason: 'STH_TREE_SIZE_MISMATCH' };
  }
  if (isEd25519Torsion8Bytes(rawPubBytes)) {
    return { ok: false, reason: 'ED25519_TORSION8_PUBKEY' };
  }
  if (!isCanonicalEd25519LowS(sthSignature) || isEd25519Torsion8Bytes(sthSignature.subarray(0, 32))) {
    return { ok: false, reason: 'ED25519_NON_CANONICAL_OR_TORSION_SIG' };
  }

  const sthBytes = buildSthPayload(claimedTreeSize, rootHash);
  if (counter) {
    counter.ed25519Verify += 1;
    counter.sha256Leaf += payloads.length;
  }

  const sigPromise = subtle.verify({ name: 'Ed25519' }, publicKey, sthSignature, sthBytes);
  const leafPromises = payloads.map((p, idx) => {
    const lb = leafBuffers[idx];
    lb[0] = 0x00;
    lb.set(p, 1);
    return subtle.digest('SHA-256', lb);
  });

  const [sigOk, leafArrayBuffers] = await Promise.all([sigPromise, Promise.all(leafPromises)]);
  if (!sigOk) {
    return { ok: false, reason: 'ED25519_SIGNATURE_INVALID' };
  }

  const leafOut = leafArrayBuffers.map((ab) => new Uint8Array(ab));
  const internalOut = new Array(schedule.internalCount);
  const slabViews = schedule.slabViews;

  for (let lv = 0; lv < schedule.levels.length; lv += 1) {
    const ops = schedule.levels[lv];
    if (counter) {
      counter.sha256Internal += ops.length;
    }
    const digests = await Promise.all(
      ops.map((op) => {
        const view = slabViews[op.slot];
        const lBytes = op.left.isLeaf ? leafOut[op.left.leafIndex] : internalOut[op.left.slot];
        const rBytes = op.right.isLeaf ? leafOut[op.right.leafIndex] : internalOut[op.right.slot];
        view.set(lBytes, 1);
        view.set(rBytes, 33);
        return subtle.digest('SHA-256', view);
      })
    );
    for (let j = 0; j < ops.length; j += 1) {
      internalOut[ops[j].slot] = new Uint8Array(digests[j]);
    }
  }

  const computedRoot = schedule.rootRef.isLeaf
    ? leafOut[schedule.rootRef.leafIndex]
    : internalOut[schedule.rootRef.slot];
  if (!bytesEqual32(computedRoot, rootHash)) {
    return { ok: false, reason: 'MERKLE_ROOT_MISMATCH' };
  }
  return { ok: true, reason: 'OK', verifiedCount: payloads.length };
}

function makeCounter() {
  return { sha256Leaf: 0, sha256Internal: 0, ed25519Verify: 0 };
}

function round4(x) {
  return Math.round(x * 10000) / 10000;
}

function summarizeMs(values) {
  const sorted = values.slice().sort((a, b) => a - b);
  const n = sorted.length;
  const sum = sorted.reduce((a, b) => a + b, 0);
  const mean = sum / n;
  const variance = sorted.reduce((acc, v) => acc + (v - mean) * (v - mean), 0) / n;
  return {
    samples: n,
    mean_ms: round4(mean),
    median_p50_ms: round4(sorted[Math.floor(n * 0.5)]),
    p95_ms: round4(sorted[Math.min(n - 1, Math.floor(n * 0.95))]),
    p99_ms: round4(sorted[Math.min(n - 1, Math.floor(n * 0.99))]),
    min_ms: round4(sorted[0]),
    max_ms: round4(sorted[n - 1]),
    stddev_ms: round4(Math.sqrt(variance)),
    total_sum_ms: round4(sum),
  };
}

export async function runBenchmark(opts) {
  const agentCount = opts.agentCount || 1000;
  const seed = opts.seed || DEFAULT_SEED;
  const manifestPath = opts.manifestPath || '';
  const dagTrials = opts.dagTrials || 7;

  let datasetSource = 'deterministic_seeded';
  let payloads = [];
  if (manifestPath && fs.existsSync(manifestPath)) {
    const rawText = fs.readFileSync(manifestPath, 'utf8').trim();
    const entries = rawText.split(';').filter(Boolean).slice(0, agentCount);
    payloads = entries.map((entry, idx) =>
      new Uint8Array(Buffer.from('PG17-SAFE-EPISODE|' + String(idx) + '|' + entry, 'utf8'))
    );
    datasetSource = 'alp_bulut_pg17_alplab_episodes_non_personal_1000';
  } else if (opts.random) {
    for (let i = 0; i < agentCount; i += 1) {
      const rnd = new Uint8Array(32);
      getRandomValues(rnd);
      payloads.push(rnd);
    }
    datasetSource = 'csprng_webcrypto_getRandomValues';
  } else {
    for (let i = 0; i < agentCount; i += 1) {
      payloads.push(deterministicAgentPayload(seed, i));
    }
  }

  const warmKp = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const warmSig = await subtle.sign({ name: 'Ed25519' }, warmKp.privateKey, payloads[0]);
  await subtle.verify({ name: 'Ed25519' }, warmKp.publicKey, warmSig, payloads[0]);
  await webcryptoLeafHash(payloads[0], null);

  const buildCounter = makeCounter();
  const tLeaf0 = performance.now();
  const leafHashes = await Promise.all(payloads.map((p) => webcryptoLeafHash(p, buildCounter)));
  const leafHashGenMs = performance.now() - tLeaf0;

  const tTree0 = performance.now();
  const tree = await buildRfc9162Tree(leafHashes, buildCounter);
  const merkleBuildMs = performance.now() - tTree0;

  const proofs = [];
  let depth10Leaves = 0;
  let depth8Leaves = 0;
  let totalInclusionSteps = 0;
  for (let i = 0; i < agentCount; i += 1) {
    const p = extractInclusionProof(tree, i);
    proofs.push(p);
    totalInclusionSteps += p.length;
    if (p.length === 10) {
      depth10Leaves += 1;
    } else if (p.length === 8) {
      depth8Leaves += 1;
    }
  }

  const tKey0 = performance.now();
  const keyPair = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const ed25519KeygenMs = performance.now() - tKey0;

  const rawPubBytes = new Uint8Array(await subtle.exportKey('raw', keyPair.publicKey));
  const jwkPub = await subtle.exportKey('jwk', keyPair.publicKey);

  const tSignRoot0 = performance.now();
  const rootSignature = new Uint8Array(
    await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, tree.root)
  );
  const signRootMs = performance.now() - tSignRoot0;

  const sthPayload = buildSthPayload(agentCount, tree.root);
  const tSignSth0 = performance.now();
  const sthSignature = new Uint8Array(
    await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, sthPayload)
  );
  const signSthMs = performance.now() - tSignSth0;

  const tVerRoot0 = performance.now();
  const rootSigValid = await subtle.verify(
    { name: 'Ed25519' },
    keyPair.publicKey,
    rootSignature,
    tree.root
  );
  const verifyRootSigSingleMs = performance.now() - tVerRoot0;

  const schedule = compileLevelOrderSchedule(agentCount);
  const reusableLeafBuffers = payloads.map((p) => new Uint8Array(1 + p.length));
  await verifyFlatArenaLevelOrderWebCrypto({
    publicKey: keyPair.publicKey,
    rawPubBytes,
    sthSignature,
    expectedTreeSize: agentCount,
    claimedTreeSize: agentCount,
    rootHash: tree.root,
    payloads,
  }, schedule, reusableLeafBuffers, null);

  const arenaTrialTimes = [];
  let arenaCounter = makeCounter();
  let arenaVerdict = { ok: false };
  for (let t = 0; t < dagTrials; t += 1) {
    const c = makeCounter();
    const ta0 = performance.now();
    const v = await verifyFlatArenaLevelOrderWebCrypto({
      publicKey: keyPair.publicKey,
      rawPubBytes,
      sthSignature,
      expectedTreeSize: agentCount,
      claimedTreeSize: agentCount,
      rootHash: tree.root,
      payloads,
    }, schedule, reusableLeafBuffers, c);
    arenaTrialTimes.push(performance.now() - ta0);
    if (t === 0) {
      arenaCounter = c;
      arenaVerdict = v;
    }
  }
  const arenaStats = summarizeMs(arenaTrialTimes);

  const allIndices = Array.from({ length: agentCount }, (_, i) => i);
  const auxAll = buildFrontierMultiproof(tree, allIndices);
  const dagTrialTimes = [];
  let dagCounter = makeCounter();
  let dagVerdict = { ok: false };
  for (let t = 0; t < dagTrials; t += 1) {
    const c = makeCounter();
    const td0 = performance.now();
    const v = await verifyFrontierMultiproofWebCrypto({
      publicKey: keyPair.publicKey,
      rawPubBytes,
      sthSignature,
      expectedTreeSize: agentCount,
      claimedTreeSize: agentCount,
      rootHash: tree.root,
      sortedIndices: allIndices,
      payloadsByPos: payloads,
      auxHashes: auxAll,
    }, c);
    dagTrialTimes.push(performance.now() - td0);
    if (t === 0) {
      dagCounter = c;
      dagVerdict = v;
    }
  }
  const dagStats = summarizeMs(dagTrialTimes);

  const seqNodeLatencies = [];
  const seqCounter = makeCounter();
  let seqValidNodes = 0;
  const tSeq0 = performance.now();
  for (let i = 0; i < agentCount; i += 1) {
    const tn0 = performance.now();
    const res = await verifySingleNodeHardened({
      publicKey: keyPair.publicKey,
      rawPubBytes,
      sthSignature,
      expectedTreeSize: agentCount,
      claimedTreeSize: agentCount,
      rootHash: tree.root,
      index: i,
      payloadBytes: payloads[i],
      proofSteps: proofs[i],
    }, seqCounter);
    seqNodeLatencies.push(performance.now() - tn0);
    if (res.ok) {
      seqValidNodes += 1;
    }
  }
  const verify1000SeqWallMs = performance.now() - tSeq0;

  const concCounter = makeCounter();
  const tConc0 = performance.now();
  const concVerdicts = await Promise.all(
    payloads.map((p, i) =>
      verifySingleNodeHardened({
        publicKey: keyPair.publicKey,
        rawPubBytes,
        sthSignature,
        expectedTreeSize: agentCount,
        claimedTreeSize: agentCount,
        rootHash: tree.root,
        index: i,
        payloadBytes: p,
        proofSteps: proofs[i],
      }, concCounter)
    )
  );
  const verify1000ConcWallMs = performance.now() - tConc0;
  const concValidNodes = concVerdicts.filter((v) => v.ok).length;

  const amortCounter = makeCounter();
  const tAmort0 = performance.now();
  amortCounter.ed25519Verify += 1;
  const sthOnceOk = !isEd25519Torsion8Bytes(rawPubBytes)
    && isCanonicalEd25519LowS(sthSignature)
    && await subtle.verify({ name: 'Ed25519' }, keyPair.publicKey, sthSignature, sthPayload);
  let amortValidNodes = 0;
  if (sthOnceOk) {
    const checks = await Promise.all(
      payloads.map(async (p, i) => {
        let acc = await webcryptoLeafHash(p, amortCounter);
        const steps = proofs[i];
        for (let s = 0; s < steps.length; s += 1) {
          acc = steps[s].side === 'R'
            ? await webcryptoNodeHash(acc, steps[s].hash, amortCounter)
            : await webcryptoNodeHash(steps[s].hash, acc, amortCounter);
        }
        return bytesEqual32(acc, tree.root);
      })
    );
    amortValidNodes = checks.filter(Boolean).length;
  }
  const verify1000AmortWallMs = performance.now() - tAmort0;

  const consistencyChecks = [];
  if (agentCount >= 1000) {
    for (const m of [128, 500, 512]) {
      const subTree = await buildRfc9162Tree(leafHashes.slice(0, m), null);
      const cProof = buildConsistencyProofFromTree(tree, m);
      const cCounter = makeCounter();
      const tc0 = performance.now();
      const cOk = await verifyConsistencyProofWebCrypto(
        m,
        agentCount,
        subTree.root,
        tree.root,
        cProof,
        cCounter
      );
      const cMs = performance.now() - tc0;
      consistencyChecks.push({
        from_size: m,
        to_size: agentCount,
        proof_hashes: cProof.length,
        verified: cOk,
        sha256_internal_hashes: cCounter.sha256Internal,
        verify_ms: round4(cMs),
      });
    }
  }

  const torsionPub = Buffer.from(
    '0100000000000000000000000000000000000000000000000000000000000000',
    'hex'
  );
  const torsionZeroSig = new Uint8Array(64);
  torsionZeroSig[0] = 0x01;
  const torsionGuardRejected = !(await verifySingleNodeHardened({
    publicKey: keyPair.publicKey,
    rawPubBytes: new Uint8Array(torsionPub),
    sthSignature: torsionZeroSig,
    expectedTreeSize: agentCount,
    claimedTreeSize: agentCount,
    rootHash: tree.root,
    index: 0,
    payloadBytes: payloads[0],
    proofSteps: proofs[0],
  })).ok;

  const deltaSeq34 = Array.from({ length: 34 }, (_, idx) => rfc9162SiblingSavingsDelta(idx + 1));
  const sackinSeq16 = Array.from({ length: 16 }, (_, idx) => sackinEchelonPathSum(idx + 1));

  return {
    schema: 'alplab.konu4.webcrypto_1000_merkle_ed25519_echelon_v2',
    paket_kodu: 'HIBRIT-KESIF-202611301937-902877',
    konu_kodu: 'KONU-4-ONCU-ARGE-VITRIN',
    operator_id: 'OP-K4-ECHELON-SACKIN-MULTIPROOF-GUARD-V2',
    runtime: {
      node_version: process.version,
      platform: process.platform + '-' + process.arch,
      cpu_model: (os.cpus()[0] && os.cpus()[0].model) ? os.cpus()[0].model.trim() : 'unknown',
      cpu_logical_cores: os.cpus().length,
      webcrypto_api: 'W3C SubtleCrypto (SHA-256 + Ed25519)',
      dataset_source: datasetSource,
      seed: datasetSource === 'deterministic_seeded' ? seed : null,
    },
    step1_merkle_tree_1000: {
      agent_count: agentCount,
      domain_separation: { leaf_prefix_hex: '00', internal_prefix_hex: '01' },
      dyadic_echelon_blocks: agentCount === 1000 ? [512, 256, 128, 64, 32, 8] : null,
      depth_histogram: { depth_10_leaves: depth10Leaves, depth_8_leaves: depth8Leaves },
      leaf_sha256_hashes: buildCounter.sha256Leaf,
      internal_sha256_hashes: buildCounter.sha256Internal,
      sackin_index_A396769_sum_paths: totalInclusionSteps,
      closed_form_sackin_matches: totalInclusionSteps === sackinEchelonPathSum(agentCount),
      sibling_hashes_saved_vs_padded_delta_n: rfc9162SiblingSavingsDelta(agentCount),
      root_hash_sha256_hex: toHex(tree.root),
      leaf_0_hash_hex: toHex(leafHashes[0]),
      leaf_999_hash_hex: toHex(leafHashes[agentCount - 1]),
      proof_leaf_999: proofs[agentCount - 1].map((s) => ({ side: s.side, hash_hex: toHex(s.hash) })),
      leaf_hash_generation_ms: round4(leafHashGenMs),
      merkle_tree_build_ms: round4(merkleBuildMs),
      total_step1_ms: round4(leafHashGenMs + merkleBuildMs),
    },
    step2_ed25519_signature: {
      algorithm: 'Ed25519',
      jwk_crv: jwkPub.crv,
      public_key_hex: toHex(rawPubBytes),
      public_key_torsion8_safe: !isEd25519Torsion8Bytes(rawPubBytes),
      root_signature_hex: toHex(rootSignature),
      root_signature_canonical_low_s: isCanonicalEd25519LowS(rootSignature),
      root_signature_verified: rootSigValid,
      sth_domain: 'ALPLAB-RFC9162-STH-V2',
      sth_payload_hex: toHex(sthPayload),
      sth_signature_hex: toHex(sthSignature),
      sth_signature_canonical_low_s: isCanonicalEd25519LowS(sthSignature),
      keygen_ms: round4(ed25519KeygenMs),
      sign_root_ms: round4(signRootMs),
      sign_sth_ms: round4(signSthMs),
      verify_root_single_ms: round4(verifyRootSigSingleMs),
    },
    step3_1000_node_verification_ms: {
      hypothesis_under_50ms_evaluation: {
        per_single_node_under_50ms: summarizeMs(seqNodeLatencies).p99_ms < 50.0,
        fleet_1000_independent_sequential_under_50ms: verify1000SeqWallMs < 50.0,
        fleet_1000_independent_concurrent_under_50ms: verify1000ConcWallMs < 50.0,
        fleet_1000_sth_pinned_uncoalesced_under_50ms: verify1000AmortWallMs < 50.0,
        fleet_1000_recursive_frontier_dag_under_50ms: dagStats.median_p50_ms < 50.0,
        fleet_1000_flat_arena_level_order_under_50ms: arenaStats.median_p50_ms < 50.0,
      },
      regime_1_independent_1000_sequential: {
        valid_nodes: seqValidNodes,
        ed25519_verifies: seqCounter.ed25519Verify,
        sha256_digests: seqCounter.sha256Leaf + seqCounter.sha256Internal,
        wall_total_ms: round4(verify1000SeqWallMs),
        per_node_latency_ms: summarizeMs(seqNodeLatencies),
      },
      regime_2_independent_1000_concurrent_promise_all: {
        valid_nodes: concValidNodes,
        ed25519_verifies: concCounter.ed25519Verify,
        sha256_digests: concCounter.sha256Leaf + concCounter.sha256Internal,
        wall_total_ms: round4(verify1000ConcWallMs),
        amortized_per_node_ms: round4(verify1000ConcWallMs / agentCount),
      },
      regime_3_sth_pinned_1000_paths: {
        valid_nodes: amortValidNodes,
        ed25519_verifies: amortCounter.ed25519Verify,
        sha256_digests: amortCounter.sha256Leaf + amortCounter.sha256Internal,
        wall_total_ms: round4(verify1000AmortWallMs),
        amortized_per_node_ms: round4(verify1000AmortWallMs / agentCount),
      },
      regime_4_frontier_multiproof_dag_1000_nodes: {
        ok: dagVerdict.ok,
        valid_nodes: dagVerdict.verifiedCount || 0,
        aux_boundary_hashes: auxAll.length,
        ed25519_verifies: dagCounter.ed25519Verify,
        sha256_leaf_digests: dagCounter.sha256Leaf,
        sha256_internal_digests: dagCounter.sha256Internal,
        sha256_total_digests: dagCounter.sha256Leaf + dagCounter.sha256Internal,
        internal_sha256_reduction_pct: round4(
          100.0 * (seqCounter.sha256Internal - dagCounter.sha256Internal) / seqCounter.sha256Internal
        ),
        multi_trial_wall_ms: dagStats,
      },
      regime_5_flat_arena_level_order_multiproof_1000_nodes: {
        ok: arenaVerdict.ok,
        valid_nodes: arenaVerdict.verifiedCount || 0,
        level_waves: schedule.levels.length,
        preallocated_slab_bytes: schedule.internalCount * 65,
        ed25519_verifies: arenaCounter.ed25519Verify,
        sha256_leaf_digests: arenaCounter.sha256Leaf,
        sha256_internal_digests: arenaCounter.sha256Internal,
        sha256_total_digests: arenaCounter.sha256Leaf + arenaCounter.sha256Internal,
        multi_trial_wall_ms: arenaStats,
        speedup_vs_concurrent_independent_x: round4(
          verify1000ConcWallMs / Math.max(0.0001, arenaStats.median_p50_ms)
        ),
        speedup_vs_sequential_independent_x: round4(
          verify1000SeqWallMs / Math.max(0.0001, arenaStats.median_p50_ms)
        ),
      },
    },
    consistency_proofs_rfc9162: consistencyChecks,
    number_theory_sequences: {
      oeis_A396769_sackin_prefix_1_to_16: sackinSeq16,
      oeis_candidate_delta_savings_1_to_34: deltaSeq34,
      torsion8_small_subgroup_rejected: torsionGuardRejected,
    },
    cost_usd: '0.0000 USD',
  };
}

async function main() {
  const args = process.argv.slice(2);
  let agentCount = 1000;
  let seed = DEFAULT_SEED;
  let manifestPath = '';
  let random = false;
  let dagTrials = 7;
  for (let i = 0; i < args.length; i += 1) {
    if (args[i] === '--agents' && args[i + 1]) {
      agentCount = Number(args[i + 1]);
      i += 1;
    } else if (args[i] === '--seed' && args[i + 1]) {
      seed = args[i + 1];
      i += 1;
    } else if (args[i] === '--manifest' && args[i + 1]) {
      manifestPath = args[i + 1];
      i += 1;
    } else if (args[i] === '--trials' && args[i + 1]) {
      dagTrials = Number(args[i + 1]);
      i += 1;
    } else if (args[i] === '--random') {
      random = true;
    }
  }
  const out = await runBenchmark({ agentCount, seed, manifestPath, random, dagTrials });
  process.stdout.write(JSON.stringify(out, null, 2) + '\n');
}

const isDirectRun = process.argv[1] && fileURLToPath(import.meta.url) === fs.realpathSync(process.argv[1]);
if (isDirectRun) {
  main().catch((err) => {
    process.stderr.write(String(err && err.stack ? err.stack : err) + '\n');
    process.exit(1);
  });
}
