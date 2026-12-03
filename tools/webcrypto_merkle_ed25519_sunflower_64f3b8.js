#!/usr/bin/env node
// SPDX-License-Identifier: MIT
/**
 * KONU-4-ONCU-ARGE-VITRIN | HIBRIT-KESIF-202612031037-64F3B8 | IS-AALPESS-F3A112
 * 1. WebCrypto (crypto.subtle) SHA-256 hashing of 1000 random agent IDs
 * 2. Merkle tree construction and Ed25519 root signature via WebCrypto
 * 3. Leaf-by-leaf verification of all 1000 leaves + Shared-Cone Frontier Deduplication latency in ms
 * 4. JSON output (0.0000 USD, zero currency symbols)
 */
"use strict";
const crypto = require("node:crypto").webcrypto;

async function runBenchmark() {
  const N = 1000;
  const enc = new TextEncoder();
  const toHex = (arr) => Buffer.from(arr).toString("hex");

  const t0_hash = performance.now();
  const agentIds = [];
  const leafHashes = [];
  for (let i = 0; i < N; i++) {
    const randBytes = crypto.getRandomValues(new Uint8Array(16));
    const agentId = "agent-alplab-v15-" + String(i).padStart(4, "0") + "-" + toHex(randBytes);
    agentIds.push(agentId);
    const hBuf = await crypto.subtle.digest("SHA-256", enc.encode(agentId));
    leafHashes.push(new Uint8Array(hBuf));
  }
  const t1_hash = performance.now();

  const t0_tree = performance.now();
  const levels = [leafHashes];
  let curLevel = leafHashes;
  while (curLevel.length > 1) {
    const nextLevel = [];
    for (let i = 0; i < curLevel.length; i += 2) {
      const left = curLevel[i];
      const right = (i + 1 < curLevel.length) ? curLevel[i + 1] : curLevel[i];
      const combined = new Uint8Array(64);
      combined.set(left, 0);
      combined.set(right, 32);
      const parentBuf = await crypto.subtle.digest("SHA-256", combined);
      nextLevel.push(new Uint8Array(parentBuf));
    }
    levels.push(nextLevel);
    curLevel = nextLevel;
  }
  const merkleRoot = curLevel[0];
  const t1_tree = performance.now();

  const t0_sign = performance.now();
  const keyPair = await crypto.subtle.generateKey({ name: "Ed25519" }, true, ["sign", "verify"]);
  const signature = new Uint8Array(await crypto.subtle.sign({ name: "Ed25519" }, keyPair.privateKey, merkleRoot));
  const publicKeyRaw = new Uint8Array(await crypto.subtle.exportKey("raw", keyPair.publicKey));
  const t1_sign = performance.now();

  const proofs = [];
  for (let idx = 0; idx < N; idx++) {
    const path = [];
    let c = idx;
    for (let lvl = 0; lvl < levels.length - 1; lvl++) {
      const lvlNodes = levels[lvl];
      const isRight = (c % 2 === 1);
      const sibIdx = isRight ? c - 1 : (c + 1 < lvlNodes.length ? c + 1 : c);
      path.push({ sibling: lvlNodes[sibIdx], isRight });
      c = Math.floor(c / 2);
    }
    proofs.push(path);
  }

  const perLeafWithEd25519Ms = [];
  let verifiedWithSig = 0;
  const t0_v1 = performance.now();
  for (let i = 0; i < N; i++) {
    const ts = performance.now();
    let acc = new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(agentIds[i])));
    for (const step of proofs[i]) {
      const combined = new Uint8Array(64);
      if (step.isRight) {
        combined.set(step.sibling, 0);
        combined.set(acc, 32);
      } else {
        combined.set(acc, 0);
        combined.set(step.sibling, 32);
      }
      acc = new Uint8Array(await crypto.subtle.digest("SHA-256", combined));
    }
    const sigOk = await crypto.subtle.verify({ name: "Ed25519" }, keyPair.publicKey, signature, acc);
    const te = performance.now();
    perLeafWithEd25519Ms.push(te - ts);
    if (sigOk && Buffer.compare(acc, merkleRoot) === 0) verifiedWithSig++;
  }
  const t1_v1 = performance.now();

  const perLeafPathOnlyMs = [];
  let verifiedPathOnly = 0;
  const t0_v2 = performance.now();
  const rootSigValid = await crypto.subtle.verify({ name: "Ed25519" }, keyPair.publicKey, signature, merkleRoot);
  for (let i = 0; i < N; i++) {
    const ts = performance.now();
    let acc = new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(agentIds[i])));
    for (const step of proofs[i]) {
      const combined = new Uint8Array(64);
      if (step.isRight) {
        combined.set(step.sibling, 0);
        combined.set(acc, 32);
      } else {
        combined.set(acc, 0);
        combined.set(step.sibling, 32);
      }
      acc = new Uint8Array(await crypto.subtle.digest("SHA-256", combined));
    }
    const ok = rootSigValid && Buffer.compare(acc, merkleRoot) === 0;
    const te = performance.now();
    perLeafPathOnlyMs.push(te - ts);
    if (ok) verifiedPathOnly++;
  }
  const t1_v2 = performance.now();

  const t0_v3 = performance.now();
  const rootSigValidCone = await crypto.subtle.verify({ name: "Ed25519" }, keyPair.publicKey, signature, merkleRoot);
  const coneLeaves = [];
  for (let i = 0; i < N; i++) {
    coneLeaves.push(new Uint8Array(await crypto.subtle.digest("SHA-256", enc.encode(agentIds[i]))));
  }
  let coneCur = coneLeaves;
  let internalDigestCalls = 0;
  while (coneCur.length > 1) {
    const next = [];
    for (let i = 0; i < coneCur.length; i += 2) {
      const left = coneCur[i];
      const right = (i + 1 < coneCur.length) ? coneCur[i + 1] : coneCur[i];
      const combined = new Uint8Array(64);
      combined.set(left, 0);
      combined.set(right, 32);
      next.push(new Uint8Array(await crypto.subtle.digest("SHA-256", combined)));
      internalDigestCalls++;
    }
    coneCur = next;
  }
  const coneAllValid = rootSigValidCone && Buffer.compare(coneCur[0], merkleRoot) === 0;
  const t1_v3 = performance.now();

  const stats = (arr) => {
    const s = [...arr].sort((a, b) => a - b);
    const sum = s.reduce((a, b) => a + b, 0);
    return {
      avg_ms: Number((sum / s.length).toFixed(6)),
      min_ms: Number(s[0].toFixed(6)),
      p50_ms: Number(s[Math.floor(s.length * 0.5)].toFixed(6)),
      p95_ms: Number(s[Math.floor(s.length * 0.95)].toFixed(6)),
      p99_ms: Number(s[Math.floor(s.length * 0.99)].toFixed(6)),
      max_ms: Number(s[s.length - 1].toFixed(6)),
      total_ms: Number(sum.toFixed(4))
    };
  };

  return {
    paket_kodu: "HIBRIT-KESIF-202612031037-64F3B8",
    konu: "KONU-4-ONCU-ARGE-VITRIN",
    hesap: "parska97",
    is_id: "IS-AALPESS-F3A112",
    maliyet_usd: "0.0000 USD",
    webcrypto_runtime: "Node.js " + process.version + " (W3C WebCrypto crypto.subtle SHA-256 + Ed25519)",
    agent_count: N,
    tree_depth: levels.length - 1,
    level_widths: levels.map(l => l.length),
    total_tree_nodes: levels.reduce((acc, l) => acc + l.length, 0),
    merkle_root_sha256: toHex(merkleRoot),
    ed25519_public_key_hex: toHex(publicKeyRaw),
    ed25519_signature_hex: toHex(signature),
    ed25519_signature_valid: rootSigValid,
    verified_leaves_count: verifiedWithSig,
    all_1000_verified: verifiedWithSig === N && verifiedPathOnly === N && coneAllValid,
    build_and_sign_ms: {
      sha256_1000_random_agents_ms: Number((t1_hash - t0_hash).toFixed(4)),
      merkle_tree_build_ms: Number((t1_tree - t0_tree).toFixed(4)),
      ed25519_keygen_and_sign_ms: Number((t1_sign - t0_sign).toFixed(4))
    },
    verification_1000_leaves_individual_with_ed25519: {
      ...stats(perLeafWithEd25519Ms),
      wall_clock_total_ms: Number((t1_v1 - t0_v1).toFixed(4)),
      sha256_calls: N * (1 + (levels.length - 1)),
      ed25519_verify_calls: N
    },
    verification_1000_leaves_individual_merkle_path_root_signed_once: {
      ...stats(perLeafPathOnlyMs),
      wall_clock_total_ms: Number((t1_v2 - t0_v2).toFixed(4)),
      sha256_calls: N * (1 + (levels.length - 1)),
      ed25519_verify_calls: 1
    },
    verification_1000_leaves_shared_cone_frontier_dedup: {
      wall_clock_total_ms: Number((t1_v3 - t0_v3).toFixed(4)),
      avg_per_leaf_ms: Number(((t1_v3 - t0_v3) / N).toFixed(6)),
      internal_sha256_calls: internalDigestCalls,
      total_sha256_calls: N + internalDigestCalls,
      ed25519_verify_calls: 1,
      speedup_vs_individual_with_ed25519_x: Number(((t1_v1 - t0_v1) / (t1_v3 - t0_v3)).toFixed(2)),
      speedup_vs_individual_path_only_x: Number(((t1_v2 - t0_v2) / (t1_v3 - t0_v3)).toFixed(2))
    }
  };
}

if (require.main === module) {
  runBenchmark().then(res => console.log(JSON.stringify(res, null, 2)));
}
module.exports = { runBenchmark };
