// WebCrypto SHA-256 1000-Agent Merkle Tree + Ed25519 Root Signing & Verification (TypeScript)
// Paket: HIBRIT-KESIF-202612030135-B5C823 | Konu: KONU-4-ONCU-ARGE-VITRIN

import { webcrypto } from "node:crypto";
import { performance } from "node:perf_hooks";
import { writeFileSync } from "node:fs";

const subtle = (globalThis.crypto?.subtle ?? webcrypto.subtle) as unknown as SubtleCrypto;

export interface ProofStep {
  siblingHex: string;
  position: "left" | "right";
}

export interface LeafProof {
  leafIndex: number;
  agentId: string;
  agentHashHex: string;
  steps: ProofStep[];
}

export interface MerkleTreeResult {
  leafCount: number;
  levels: Uint8Array[][];
  root: Uint8Array;
  rootHex: string;
}

function toHex(bytes: Uint8Array): string {
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

function fromHex(hex: string): Uint8Array {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

async function sha256(data: Uint8Array): Promise<Uint8Array> {
  const buf = await subtle.digest("SHA-256", data);
  return new Uint8Array(buf);
}

async function hashLeaf(agentHash: Uint8Array): Promise<Uint8Array> {
  const buf = new Uint8Array(1 + agentHash.length);
  buf[0] = 0x00;
  buf.set(agentHash, 1);
  return sha256(buf);
}

async function hashNode(left: Uint8Array, right: Uint8Array): Promise<Uint8Array> {
  const buf = new Uint8Array(1 + left.length + right.length);
  buf[0] = 0x01;
  buf.set(left, 1);
  buf.set(right, 1 + left.length);
  return sha256(buf);
}

export async function generateAgentHashes(count: number): Promise<{ agentIds: string[]; hashes: Uint8Array[] }> {
  const enc = new TextEncoder();
  const agentIds: string[] = new Array(count);
  const promises: Promise<Uint8Array>[] = new Array(count);
  for (let i = 0; i < count; i++) {
    const id = "ai-agent-" + String(i).padStart(4, "0");
    agentIds[i] = id;
    const payload = enc.encode("alplab-v15|KONU-4|" + id + "|epoch-20261203");
    promises[i] = sha256(payload);
  }
  const hashes = await Promise.all(promises);
  return { agentIds, hashes };
}

export async function buildMerkleTree(agentHashes: Uint8Array[]): Promise<MerkleTreeResult> {
  if (agentHashes.length === 0) throw new Error("Cannot build Merkle tree from empty leaf set");
  const levels: Uint8Array[][] = [];
  let currentLevel: Uint8Array[] = await Promise.all(agentHashes.map((h) => hashLeaf(h)));
  levels.push(currentLevel);
  while (currentLevel.length > 1) {
    const nextPromises: Promise<Uint8Array>[] = [];
    for (let i = 0; i < currentLevel.length; i += 2) {
      if (i + 1 < currentLevel.length) {
        nextPromises.push(hashNode(currentLevel[i], currentLevel[i + 1]));
      } else {
        nextPromises.push(Promise.resolve(currentLevel[i]));
      }
    }
    currentLevel = await Promise.all(nextPromises);
    levels.push(currentLevel);
  }
  const root = currentLevel[0];
  return { leafCount: agentHashes.length, levels, root, rootHex: toHex(root) };
}

export function getInclusionProof(
  tree: MerkleTreeResult,
  agentIds: string[],
  agentHashes: Uint8Array[],
  leafIndex: number
): LeafProof {
  const steps: ProofStep[] = [];
  let idx = leafIndex;
  for (let level = 0; level < tree.levels.length - 1; level++) {
    const nodes = tree.levels[level];
    const isRight = idx % 2 === 1;
    const siblingIdx = isRight ? idx - 1 : idx + 1;
    if (siblingIdx < nodes.length) {
      steps.push({ siblingHex: toHex(nodes[siblingIdx]), position: isRight ? "left" : "right" });
    }
    idx = Math.floor(idx / 2);
  }
  return { leafIndex, agentId: agentIds[leafIndex], agentHashHex: toHex(agentHashes[leafIndex]), steps };
}

export async function verifyLeafInclusion(proof: LeafProof, expectedRootHex: string): Promise<boolean> {
  let acc = await hashLeaf(fromHex(proof.agentHashHex));
  for (const step of proof.steps) {
    const sib = fromHex(step.siblingHex);
    acc = step.position === "left" ? await hashNode(sib, acc) : await hashNode(acc, sib);
  }
  return toHex(acc) === expectedRootHex;
}

export async function signMerkleRoot(root: Uint8Array): Promise<{
  publicKeyRaw: Uint8Array;
  publicKeyHex: string;
  signature: Uint8Array;
  signatureHex: string;
}> {
  const kp = (await subtle.generateKey({ name: "Ed25519" } as any, true, ["sign", "verify"])) as CryptoKeyPair;
  const sigBuf = await subtle.sign("Ed25519" as any, kp.privateKey, root);
  const pubRawBuf = await subtle.exportKey("raw", kp.publicKey);
  const publicKeyRaw = new Uint8Array(pubRawBuf);
  const signature = new Uint8Array(sigBuf);
  return { publicKeyRaw, publicKeyHex: toHex(publicKeyRaw), signature, signatureHex: toHex(signature) };
}

export async function verifyRootSignature(rootHex: string, signatureHex: string, publicKeyHex: string): Promise<boolean> {
  const pubKey = await subtle.importKey("raw", fromHex(publicKeyHex), { name: "Ed25519" } as any, false, ["verify"]);
  return subtle.verify("Ed25519" as any, pubKey, fromHex(signatureHex), fromHex(rootHex));
}

function percentile(sorted: number[], p: number): number {
  const idx = Math.min(sorted.length - 1, Math.max(0, Math.ceil((p / 100) * sorted.length) - 1));
  return Number(sorted[idx].toFixed(3));
}

async function main(): Promise<void> {
  const N = 1000;
  const { agentIds, hashes } = await generateAgentHashes(N);
  for (let w = 0; w < 3; w++) {
    const t = await buildMerkleTree(hashes);
    const s = await signMerkleRoot(t.root);
    await verifyRootSignature(t.rootHex, s.signatureHex, s.publicKeyHex);
  }
  const RUNS = 15;
  const buildMs: number[] = [], signMs: number[] = [], rootVerifyMs: number[] = [], leafVerifyMs: number[] = [], totalMs: number[] = [];
  let finalTree!: MerkleTreeResult;
  let finalSig!: Awaited<ReturnType<typeof signMerkleRoot>>;
  for (let r = 0; r < RUNS; r++) {
    const t0 = performance.now();
    const tree = await buildMerkleTree(hashes);
    const t1 = performance.now();
    const signed = await signMerkleRoot(tree.root);
    const t2 = performance.now();
    const rootOk = await verifyRootSignature(tree.rootHex, signed.signatureHex, signed.publicKeyHex);
    const t3 = performance.now();
    const leafOk = await verifyLeafInclusion(getInclusionProof(tree, agentIds, hashes, (r * 67) % N), tree.rootHex);
    const t4 = performance.now();
    if (!rootOk || !leafOk) throw new Error("Verification failed on run " + String(r));
    buildMs.push(t1 - t0); signMs.push(t2 - t1); rootVerifyMs.push(t3 - t2); leafVerifyMs.push(t4 - t3); totalMs.push(t4 - t0);
    finalTree = tree; finalSig = signed;
  }
  const allProofs = Array.from({ length: N }, (_, i) => getInclusionProof(finalTree, agentIds, hashes, i));
  const batchStart = performance.now();
  const batchOk = (await Promise.all(allProofs.map((p) => verifyLeafInclusion(p, finalTree.rootHex)))).every(Boolean);
  const batchMs = performance.now() - batchStart;
  const sortNum = (arr: number[]) => [...arr].sort((a, b) => a - b);
  const out = {
    node_count: N, tree_height: finalTree.levels.length, root_hex: finalTree.rootHex,
    public_key_hex: finalSig.publicKeyHex, signature_hex: finalSig.signatureHex,
    agent_hashes_hex: hashes.map(toHex), proofs: allProofs,
    ts_benchmark: {
      runs: RUNS, node_version: process.version,
      merkle_build_p50_ms: percentile(sortNum(buildMs), 50), merkle_build_p95_ms: percentile(sortNum(buildMs), 95),
      total_pipeline_p50_ms: percentile(sortNum(totalMs), 50), total_pipeline_p95_ms: percentile(sortNum(totalMs), 95),
      batch_all_1000_leaf_verify_ms: Number(batchMs.toFixed(3)), all_1000_leaves_verified: batchOk,
      under_50ms_sla_met: percentile(sortNum(totalMs), 95) < 50.0,
    },
  };
  writeFileSync("merkle_bundle_1000.json", JSON.stringify(out, null, 2), "utf8");
  console.log(JSON.stringify(out.ts_benchmark, null, 2));
}
main().catch((err) => { console.error(err); process.exit(1); });
