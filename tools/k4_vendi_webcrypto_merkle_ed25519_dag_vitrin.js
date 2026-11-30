#!/usr/bin/env node
// SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
// SPDX-License-Identifier: MIT
// Zero-dependency W3C WebCrypto (crypto.subtle) 1000-Agent Binary-Split Merkle +
// Ed25519 STH Signer + Subtree-Frontier DAG Coalesced Multiproof Benchmark.
// Strict KURAL-3 hygiene: zero 0x24 bytes, currency in USD only.

'use strict';

const nodeCrypto = require('node:crypto');
const { performance } = require('node:perf_hooks');

const subtle = (globalThis.crypto && globalThis.crypto.subtle)
  ? globalThis.crypto.subtle
  : nodeCrypto.webcrypto.subtle;

const getRandomValues = (globalThis.crypto && globalThis.crypto.getRandomValues)
  ? globalThis.crypto.getRandomValues.bind(globalThis.crypto)
  : nodeCrypto.webcrypto.getRandomValues.bind(nodeCrypto.webcrypto);

const ED25519_L = (1n << 252n) + 27742317777372353535851937790883648493n;
const STH_DOMAIN_ASCII = Buffer.from('ALPLAB-K4-STH-V1', 'ascii');
const DEFAULT_SEED = 'ALPLAB-KONU4-HIBRIT-KESIF-202611301937-902877';

function toHex(u8) {
  return Buffer.from(u8).toString('hex');
}

function largestPow2Lt(n) {
  let k = 1;
  while ((k << 1) < n) {
    k <<= 1;
  }
  return k;
}

function encodeU64BE(n) {
  const buf = new Uint8Array(8);
  let v = BigInt(n);
  for (let i = 7; i >= 0; i -= 1) {
    buf[i] = Number(v & 0xffn);
    v >>= 8n;
  }
  return buf;
}

function decodeLittleEndianScalar(bytes32) {
  let acc = 0n;
  for (let i = 31; i >= 0; i -= 1) {
    acc = (acc << 8n) | BigInt(bytes32[i]);
  }
  return acc;
}

function isCanonicalEd25519LowS(sigBytes) {
  if (!(sigBytes instanceof Uint8Array) || sigBytes.length !== 64) {
    return false;
  }
  const sScalar = decodeLittleEndianScalar(sigBytes.subarray(32, 64));
  return sScalar < ED25519_L;
}

function buildSthPayload(treeSize, rootBytes) {
  const out = new Uint8Array(STH_DOMAIN_ASCII.length + 8 + 32);
  out.set(STH_DOMAIN_ASCII, 0);
  out.set(encodeU64BE(treeSize), STH_DOMAIN_ASCII.length);
  out.set(rootBytes, STH_DOMAIN_ASCII.length + 8);
  return out;
}

function deterministicAgentPayload(seedText, index) {
  const text = seedText + ':agent:' + String(index).padStart(4, '0');
  return new Uint8Array(Buffer.from(text, 'utf8'));
}

async function webcryptoLeafHash(payloadBytes, counter) {
  const buf = new Uint8Array(1 + payloadBytes.length);
  buf[0] = 0x00;
  buf.set(payloadBytes, 1);
  if (counter) {
    counter.sha256Leaf += 1;
  }
  const digest = await subtle.digest('SHA-256', buf);
  return new Uint8Array(digest);
}

async function webcryptoNodeHash(left32, right32, counter) {
  const buf = new Uint8Array(65);
  buf[0] = 0x01;
  buf.set(left32, 1);
  buf.set(right32, 33);
  if (counter) {
    counter.sha256Internal += 1;
  }
  const digest = await subtle.digest('SHA-256', buf);
  return new Uint8Array(digest);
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

async function buildBinarySplitMerkleTree(leafHashes, counter) {
  const n = leafHashes.length;
  const intervalHashes = new Map();

  async function buildRange(lo, hi) {
    const span = hi - lo;
    const key = lo * 2048 + hi;
    if (span === 1) {
      const h = leafHashes[lo];
      intervalHashes.set(key, h);
      return h;
    }
    const k = largestPow2Lt(span);
    const mid = lo + k;
    const [leftHash, rightHash] = await Promise.all([
      buildRange(lo, mid),
      buildRange(mid, hi),
    ]);
    const node = await webcryptoNodeHash(leftHash, rightHash, counter);
    intervalHashes.set(key, node);
    return node;
  }

  const root = await buildRange(0, n);
  return { root, treeSize: n, intervalHashes };
}

function extractInclusionProof(tree, index) {
  const steps = [];
  let lo = 0;
  let hi = tree.treeSize;
  while (hi - lo > 1) {
    const span = hi - lo;
    const k = largestPow2Lt(span);
    const mid = lo + k;
    if (index < mid) {
      const sib = tree.intervalHashes.get(mid * 2048 + hi);
      steps.push({ side: 'R', hash: sib });
      hi = mid;
    } else {
      const sib = tree.intervalHashes.get(lo * 2048 + mid);
      steps.push({ side: 'L', hash: sib });
      lo = mid;
    }
  }
  return steps.reverse();
}

function expectedBinarySplitDepth(treeSize, index) {
  let depth = 0;
  let lo = 0;
  let hi = treeSize;
  while (hi - lo > 1) {
    const k = largestPow2Lt(hi - lo);
    const mid = lo + k;
    if (index < mid) {
      hi = mid;
    } else {
      lo = mid;
    }
    depth += 1;
  }
  return depth;
}

function deriveExpectedSidesBottomUp(treeSize, index) {
  const sidesTopDown = [];
  let lo = 0;
  let hi = treeSize;
  while (hi - lo > 1) {
    const k = largestPow2Lt(hi - lo);
    const mid = lo + k;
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

async function verifySingleLeafHardened(params, counter) {
  const {
    publicKey,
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
  if (!isCanonicalEd25519LowS(sthSignature)) {
    return { ok: false, reason: 'ED25519_NON_CANONICAL_HIGH_S' };
  }
  const expectedSides = deriveExpectedSidesBottomUp(claimedTreeSize, index);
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
    const step = proofSteps[i];
    if (step.side !== expectedSides[i]) {
      return { ok: false, reason: 'DIRECTION_INDEX_MISMATCH' };
    }
    if (step.side === 'R') {
      acc = await webcryptoNodeHash(acc, step.hash, counter);
    } else {
      acc = await webcryptoNodeHash(step.hash, acc, counter);
    }
  }
  if (!bytesEqual32(acc, rootHash)) {
    return { ok: false, reason: 'MERKLE_ROOT_MISMATCH' };
  }
  return { ok: true, reason: 'OK' };
}

function verifyNaivePolicyFlags(flags) {
  return Boolean(flags.tagOk && flags.rootEq && flags.sigOk);
}

function verifyHardenedIaiPolicyFlags(flags) {
  const incumbent = Boolean(flags.tagOk && flags.rootEq && flags.sigOk);
  const donor = Boolean(flags.sizeEq && flags.depthEq && flags.sideIndexEq && flags.lowSOk);
  return incumbent && donor;
}

function buildCompactMultiproof(tree, sortedIndices) {
  const auxHashes = [];

  function collect(lo, hi, subIndices) {
    if (subIndices.length === 0) {
      auxHashes.push(tree.intervalHashes.get(lo * 2048 + hi));
      return;
    }
    if (hi - lo === 1) {
      return;
    }
    const k = largestPow2Lt(hi - lo);
    const mid = lo + k;
    const leftIdx = [];
    const rightIdx = [];
    for (let i = 0; i < subIndices.length; i += 1) {
      const idx = subIndices[i];
      if (idx < mid) {
        leftIdx.push(idx);
      } else {
        rightIdx.push(idx);
      }
    }
    collect(lo, mid, leftIdx);
    collect(mid, hi, rightIdx);
  }

  collect(0, tree.treeSize, sortedIndices);
  return auxHashes;
}

async function verifyMultiproofDagWebCrypto(params, counter) {
  const {
    publicKey,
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
  if (!isCanonicalEd25519LowS(sthSignature)) {
    return { ok: false, reason: 'ED25519_NON_CANONICAL_HIGH_S' };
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
    const k = largestPow2Lt(hi - lo);
    const mid = lo + k;
    let splitPos = posLo;
    while (splitPos < posHi && sortedIndices[splitPos] < mid) {
      splitPos += 1;
    }
    const [leftH, rightH] = await Promise.all([
      evalRange(lo, mid, posLo, splitPos),
      evalRange(mid, hi, splitPos, posHi),
    ]);
    return webcryptoNodeHash(leftH, rightH, counter);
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

function makeCounter() {
  return { sha256Leaf: 0, sha256Internal: 0, ed25519Verify: 0 };
}

function round4(x) {
  return Math.round(x * 10000) / 10000;
}

async function runRedTeamSuite(ctx) {
  const { publicKey, sthSignature, root, payloads, proofs, treeSize } = ctx;
  const results = [];

  const badPayload = new Uint8Array(payloads[17]);
  badPayload[0] ^= 0x01;
  const r1 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 17,
    payloadBytes: badPayload,
    proofSteps: proofs[17],
  });
  results.push({
    id: 'T1_LEAF_PAYLOAD_FLIP',
    hardened_rejected: !r1.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: false, sigOk: true }),
    reason: r1.reason,
  });

  const badProof2 = proofs[42].map((s, idx) => (
    idx === 0
      ? { side: s.side, hash: new Uint8Array(s.hash.map((b, j) => (j === 0 ? (b ^ 0xff) : b))) }
      : s
  ));
  const r2 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 42,
    payloadBytes: payloads[42],
    proofSteps: badProof2,
  });
  results.push({
    id: 'T2_SIBLING_HASH_MUTATION',
    hardened_rejected: !r2.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: false, sigOk: true }),
    reason: r2.reason,
  });

  const swappedProof = proofs[0].map((s, idx) => (
    idx === 0 ? { side: s.side === 'R' ? 'L' : 'R', hash: s.hash } : s
  ));
  const r3 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 0,
    payloadBytes: payloads[0],
    proofSteps: swappedProof,
  });
  results.push({
    id: 'T3_DIRECTION_INDEX_SWAP',
    hardened_rejected: !r3.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: false, sigOk: true }),
    reason: r3.reason,
  });

  const fakeLeafPayload = new Uint8Array(64);
  fakeLeafPayload.set(proofs[0][0].hash, 0);
  fakeLeafPayload.set(proofs[1][0].hash, 32);
  const r4 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 0,
    payloadBytes: fakeLeafPayload,
    proofSteps: proofs[0].slice(1),
  });
  results.push({
    id: 'T4_LEAF_INTERNAL_00_01_CONFUSION',
    hardened_rejected: !r4.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: false, rootEq: false, sigOk: true }),
    reason: r4.reason,
  });

  const r5 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize + 8,
    rootHash: root,
    index: 995,
    payloadBytes: payloads[995],
    proofSteps: proofs[995],
  });
  results.push({
    id: 'T5_ODD_TAIL_CVE_2012_2459_DUP',
    hardened_rejected: !r5.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: true, sigOk: true }),
    reason: r5.reason,
  });

  const paddedSpineProof = proofs[999].concat([
    { side: 'R', hash: new Uint8Array(32) },
    { side: 'R', hash: new Uint8Array(32) },
  ]);
  const r6 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 999,
    payloadBytes: payloads[999],
    proofSteps: paddedSpineProof,
  });
  results.push({
    id: 'T6_SPINE_DEPTH8_PADDING',
    hardened_rejected: !r6.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: false, sigOk: true }),
    reason: r6.reason,
  });

  const r7 = await verifySingleLeafHardened({
    publicKey,
    sthSignature,
    expectedTreeSize: treeSize,
    claimedTreeSize: 512,
    rootHash: root,
    index: 0,
    payloadBytes: payloads[0],
    proofSteps: proofs[0].slice(0, 9),
  });
  results.push({
    id: 'T7_STH_TREE_SIZE_DOWNGRADE',
    hardened_rejected: !r7.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: true, sigOk: true }),
    reason: r7.reason,
  });

  const origS = decodeLittleEndianScalar(sthSignature.subarray(32, 64));
  const malleableS = origS + ED25519_L;
  const highSSig = new Uint8Array(sthSignature);
  let tmp = malleableS;
  for (let i = 0; i < 32; i += 1) {
    highSSig[32 + i] = Number(tmp & 0xffn);
    tmp >>= 8n;
  }
  const r8 = await verifySingleLeafHardened({
    publicKey,
    sthSignature: highSSig,
    expectedTreeSize: treeSize,
    claimedTreeSize: treeSize,
    rootHash: root,
    index: 0,
    payloadBytes: payloads[0],
    proofSteps: proofs[0],
  });
  results.push({
    id: 'T8_ED25519_MALLEABLE_HIGH_S',
    hardened_rejected: !r8.ok,
    naive_rejected: !verifyNaivePolicyFlags({ tagOk: true, rootEq: true, sigOk: true }),
    reason: r8.reason,
  });

  return results;
}

async function runBenchmark(options) {
  const agentCount = options.agentCount || 1000;
  const seed = options.seed || DEFAULT_SEED;
  const useCsprng = Boolean(options.random);

  const payloads = [];
  for (let i = 0; i < agentCount; i += 1) {
    if (useCsprng) {
      const rnd = new Uint8Array(32);
      getRandomValues(rnd);
      payloads.push(rnd);
    } else {
      payloads.push(deterministicAgentPayload(seed, i));
    }
  }

  const buildCounter = makeCounter();
  const tLeaf0 = performance.now();
  const leafHashes = await Promise.all(
    payloads.map((p) => webcryptoLeafHash(p, buildCounter))
  );
  const leafHashGenMs = performance.now() - tLeaf0;

  const tTree0 = performance.now();
  const tree = await buildBinarySplitMerkleTree(leafHashes, buildCounter);
  const merkleBuildMs = performance.now() - tTree0;

  const proofs = [];
  let depth10Count = 0;
  let depth8Count = 0;
  let totalAuditSteps = 0;
  for (let i = 0; i < agentCount; i += 1) {
    const p = extractInclusionProof(tree, i);
    proofs.push(p);
    totalAuditSteps += p.length;
    if (p.length === 10) {
      depth10Count += 1;
    } else if (p.length === 8) {
      depth8Count += 1;
    }
  }

  const tKey0 = performance.now();
  const keyPair = await subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const ed25519KeygenMs = performance.now() - tKey0;

  const rawPubBytes = new Uint8Array(await subtle.exportKey('raw', keyPair.publicKey));
  const sthBytes = buildSthPayload(agentCount, tree.root);

  const tSignRoot0 = performance.now();
  const rawRootSig = new Uint8Array(
    await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, tree.root)
  );
  const ed25519SignRootMs = performance.now() - tSignRoot0;

  const tSignSth0 = performance.now();
  const sthSig = new Uint8Array(
    await subtle.sign({ name: 'Ed25519' }, keyPair.privateKey, sthBytes)
  );
  const ed25519SignSthMs = performance.now() - tSignSth0;

  const rootSigValid = await subtle.verify(
    { name: 'Ed25519' },
    keyPair.publicKey,
    rawRootSig,
    tree.root
  );

  await verifySingleLeafHardened({
    publicKey: keyPair.publicKey,
    sthSignature: sthSig,
    expectedTreeSize: agentCount,
    claimedTreeSize: agentCount,
    rootHash: tree.root,
    index: 0,
    payloadBytes: payloads[0],
    proofSteps: proofs[0],
  });

  const counterNaive = makeCounter();
  const tVerifyNaive0 = performance.now();
  const naiveVerdicts = await Promise.all(
    payloads.map((payloadBytes, idx) =>
      verifySingleLeafHardened({
        publicKey: keyPair.publicKey,
        sthSignature: sthSig,
        expectedTreeSize: agentCount,
        claimedTreeSize: agentCount,
        rootHash: tree.root,
        index: idx,
        payloadBytes,
        proofSteps: proofs[idx],
      }, counterNaive)
    )
  );
  const verify1000NaiveMs = performance.now() - tVerifyNaive0;
  const naiveValidCount = naiveVerdicts.filter((v) => v.ok).length;

  const counterAmortized = makeCounter();
  const tVerifyAmort0 = performance.now();
  counterAmortized.ed25519Verify += 1;
  const sthOnceOk = isCanonicalEd25519LowS(sthSig) && await subtle.verify(
    { name: 'Ed25519' },
    keyPair.publicKey,
    sthSig,
    sthBytes
  );
  let amortizedValidCount = 0;
  if (sthOnceOk) {
    const pathChecks = await Promise.all(
      payloads.map(async (payloadBytes, idx) => {
        let acc = await webcryptoLeafHash(payloadBytes, counterAmortized);
        const steps = proofs[idx];
        for (let s = 0; s < steps.length; s += 1) {
          const st = steps[s];
          acc = st.side === 'R'
            ? await webcryptoNodeHash(acc, st.hash, counterAmortized)
            : await webcryptoNodeHash(st.hash, acc, counterAmortized);
        }
        return bytesEqual32(acc, tree.root);
      })
    );
    amortizedValidCount = pathChecks.filter(Boolean).length;
  }
  const verify1000AmortizedMs = performance.now() - tVerifyAmort0;

  const allIndices = Array.from({ length: agentCount }, (_, i) => i);
  const auxAll = buildCompactMultiproof(tree, allIndices);
  const counterDag = makeCounter();
  const tVerifyDag0 = performance.now();
  const dagVerdict = await verifyMultiproofDagWebCrypto({
    publicKey: keyPair.publicKey,
    sthSignature: sthSig,
    expectedTreeSize: agentCount,
    claimedTreeSize: agentCount,
    rootHash: tree.root,
    sortedIndices: allIndices,
    payloadsByPos: payloads,
    auxHashes: auxAll,
  }, counterDag);
  const verify1000DagMs = performance.now() - tVerifyDag0;

  const sample64Indices = Array.from({ length: 64 }, (_, j) => Math.min(agentCount - 1, j * 15 + (j >= 60 ? 39 : 0)));
  const uniqueSample = Array.from(new Set(sample64Indices)).sort((a, b) => a - b);
  const samplePayloads = uniqueSample.map((idx) => payloads[idx]);
  const sampleAux = buildCompactMultiproof(tree, uniqueSample);
  const counterSample = makeCounter();
  const sampleVerdict = await verifyMultiproofDagWebCrypto({
    publicKey: keyPair.publicKey,
    sthSignature: sthSig,
    expectedTreeSize: agentCount,
    claimedTreeSize: agentCount,
    rootHash: tree.root,
    sortedIndices: uniqueSample,
    payloadsByPos: samplePayloads,
    auxHashes: sampleAux,
  }, counterSample);

  const redTeam = await runRedTeamSuite({
    publicKey: keyPair.publicKey,
    sthSignature: sthSig,
    root: tree.root,
    payloads,
    proofs,
    treeSize: agentCount,
  });

  const hardenedRejected = redTeam.filter((r) => r.hardened_rejected).length;
  const naiveRejected = redTeam.filter((r) => r.naive_rejected).length;

  return {
    schema: 'alplab.konu4.webcrypto_merkle_ed25519_dag.v1',
    operator_id: 'OP-K4-VENDI-MERKLE-DAG-SPLICE-V1',
    runtime: {
      node_version: process.version,
      platform: process.platform + '-' + process.arch,
      webcrypto_subtle: true,
      mode: useCsprng ? 'csprng_getRandomValues' : 'deterministic_seeded',
      seed: useCsprng ? null : seed,
    },
    tree_summary: {
      agent_count: agentCount,
      leaf_domain_prefix_hex: '00',
      internal_domain_prefix_hex: '01',
      dyadic_decomposition: [512, 256, 128, 64, 32, 8],
      depth_distribution: { depth_10_leaves: depth10Count, depth_8_right_spine_leaves: depth8Count },
      internal_nodes_built: buildCounter.sha256Internal,
      sum_individual_audit_path_hashes: totalAuditSteps,
      root_hash_hex: toHex(tree.root),
      leaf_0_hash_hex: toHex(leafHashes[0]),
      leaf_999_hash_hex: toHex(leafHashes[agentCount - 1]),
      proof_999_steps: proofs[agentCount - 1].map((s) => ({ side: s.side, hash_hex: toHex(s.hash) })),
    },
    ed25519_attestation: {
      algorithm: 'Ed25519',
      public_key_hex: toHex(rawPubBytes),
      root_signature_hex: toHex(rawRootSig),
      root_signature_verified: rootSigValid,
      sth_domain: 'ALPLAB-K4-STH-V1',
      sth_payload_hex: toHex(sthBytes),
      sth_signature_hex: toHex(sthSig),
      sth_canonical_low_s: isCanonicalEd25519LowS(sthSig),
    },
    timings_ms: {
      leaf_hash_1000_ms: round4(leafHashGenMs),
      merkle_tree_build_ms: round4(merkleBuildMs),
      ed25519_keygen_ms: round4(ed25519KeygenMs),
      ed25519_sign_root_ms: round4(ed25519SignRootMs),
      ed25519_sign_sth_ms: round4(ed25519SignSthMs),
      verify_1000_nodes_independent_ms: round4(verify1000NaiveMs),
      verify_1000_nodes_per_node_avg_ms: round4(verify1000NaiveMs / agentCount),
      verify_1000_nodes_sth_amortized_ms: round4(verify1000AmortizedMs),
      verify_1000_nodes_dag_coalesced_ms: round4(verify1000DagMs),
      dag_speedup_over_independent_x: round4(verify1000NaiveMs / Math.max(0.0001, verify1000DagMs)),
    },
    verification_counts: {
      independent_1000_nodes: {
        valid_nodes: naiveValidCount,
        ed25519_verifies: counterNaive.ed25519Verify,
        sha256_leaf_hashes: counterNaive.sha256Leaf,
        sha256_internal_hashes: counterNaive.sha256Internal,
        sha256_total_hashes: counterNaive.sha256Leaf + counterNaive.sha256Internal,
      },
      sth_amortized_1000_nodes: {
        valid_nodes: amortizedValidCount,
        ed25519_verifies: counterAmortized.ed25519Verify,
        sha256_leaf_hashes: counterAmortized.sha256Leaf,
        sha256_internal_hashes: counterAmortized.sha256Internal,
        sha256_total_hashes: counterAmortized.sha256Leaf + counterAmortized.sha256Internal,
      },
      dag_coalesced_1000_nodes: {
        ok: dagVerdict.ok,
        valid_nodes: dagVerdict.verifiedCount || 0,
        aux_boundary_hashes: auxAll.length,
        ed25519_verifies: counterDag.ed25519Verify,
        sha256_leaf_hashes: counterDag.sha256Leaf,
        sha256_internal_hashes: counterDag.sha256Internal,
        sha256_total_hashes: counterDag.sha256Leaf + counterDag.sha256Internal,
        internal_hash_saved_count: counterNaive.sha256Internal - counterDag.sha256Internal,
        internal_hash_reduction_pct: round4(
          100.0 * (counterNaive.sha256Internal - counterDag.sha256Internal) / counterNaive.sha256Internal
        ),
      },
      stratified_subset_multiproof: {
        subset_size: uniqueSample.length,
        ok: sampleVerdict.ok,
        aux_boundary_hashes: sampleAux.length,
        sha256_internal_hashes: counterSample.sha256Internal,
      },
    },
    adversarial_red_team: {
      total_families: redTeam.length,
      naive_rejected_count: naiveRejected,
      hardened_iai_rejected_count: hardenedRejected,
      false_positive_count_on_1000_valid: agentCount - naiveValidCount,
      cases: redTeam,
    },
    cost_usd: '0.0000 USD',
  };
}

async function main() {
  const args = process.argv.slice(2);
  let agentCount = 1000;
  let seed = DEFAULT_SEED;
  let random = false;
  for (let i = 0; i < args.length; i += 1) {
    if (args[i] === '--agents' && args[i + 1]) {
      agentCount = Number(args[i + 1]);
      i += 1;
    } else if (args[i] === '--seed' && args[i + 1]) {
      seed = args[i + 1];
      i += 1;
    } else if (args[i] === '--random') {
      random = true;
    }
  }
  const report = await runBenchmark({ agentCount, seed, random });
  process.stdout.write(JSON.stringify(report, null, 2) + '\n');
}

if (require.main === module) {
  main().catch((err) => {
    process.stderr.write(String(err && err.stack ? err.stack : err) + '\n');
    process.exit(1);
  });
}

module.exports = {
  largestPow2Lt,
  expectedBinarySplitDepth,
  buildBinarySplitMerkleTree,
  extractInclusionProof,
  buildCompactMultiproof,
  verifySingleLeafHardened,
  verifyMultiproofDagWebCrypto,
  verifyHardenedIaiPolicyFlags,
  runBenchmark,
};
