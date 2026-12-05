# Dual-Approved OEIS Submission Packet (`OEIS-10252-9B9CF3-1`, `OEIS-10252-9B9CF3-2`) and `a_ep_rev` (`n = 4..20`)

- **License:** MIT (`SPDX-License-Identifier: MIT`)
- **Dual Referee Status:**
  - `OEIS-10252-9B9CF3-1` (`a_crown`, offset 4): `IKILI_ONAYLI` (`carbon_hakem_id=259`, `neon_hakem_id=262`), extended to `n = 4..18`: `0,0,0,1,4,11,28,69,164,403,983,2467,6216,15971,41251`.
  - `OEIS-10252-9B9CF3-2` (`a_overtake`, offset 4): `IKILI_ONAYLI` (`carbon_hakem_id=260`, `neon_hakem_id=261`), extended to `n = 4..18`: `0,0,0,2,4,12,28,71,171,428,1049,2650,6712,17283,44720`.
  - New Candidate `a_ep_rev` (`n = 4..20`, offset 4): `0,0,0,0,0,0,0,0,0,0,0,1,2,7,20,61,184` (0 matches in local OEIS 392,167 and live `oeis.org` HTTP 200; separates from `A015518` at `n = 20: 184 != 182`).
- **AI-Contribution Disclosure:** Candidate sequences, exact rational/quad-precision verifiers, and Lean 4.36.0 proofs were verified by independent Carbon and Neon blind referee families with deterministic arithmetic certificates.

## 1. OEIS Entry Draft — `OEIS-10252-9B9CF3-1` (`a_crown`)

```text
%N Number of unlabeled trees T on n >= 4 vertices with a unique subgraph-centrality leader w such that adding some non-edge (u,v) not incident to w makes a bystander vertex z not in {u,v,w} the unique global subgraph-centrality leader of T+(u,v).
%S 0,0,0,1,4,11,28,69,164,403,983,2467,6216,15971,41251
%O 4,5
%H E. Estrada and J. A. Rodriguez-Velazquez, <a href="https://doi.org/10.1103/PhysRevE.71.056103">Subgraph centrality in complex networks</a>, Phys. Rev. E 71 (2005), 056103.
%Y Cf. A000055.
%K nonn,more,hard
```

## 2. OEIS Entry Draft — `OEIS-10252-9B9CF3-2` (`a_overtake`)

```text
%N Number of unlabeled trees T on n >= 4 vertices with a unique subgraph-centrality leader w such that adding some non-edge (u,v) not incident to w causes a bystander vertex z not in {u,v,w} to strictly overtake w in subgraph centrality SC(i) = (exp(A))_{i,i}.
%S 0,0,0,2,4,12,28,71,171,428,1049,2650,6712,17283,44720
%O 4,4
%H E. Estrada and J. A. Rodriguez-Velazquez, <a href="https://doi.org/10.1103/PhysRevE.71.056103">Subgraph centrality in complex networks</a>, Phys. Rev. E 71 (2005), 056103.
%Y Cf. A000055.
%K nonn,more,hard
```
