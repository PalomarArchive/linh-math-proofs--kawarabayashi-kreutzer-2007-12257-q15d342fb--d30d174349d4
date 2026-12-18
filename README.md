# A Polynomial Half-Integral Erdős–Pósa Theorem for Directed Odd Cycles

[![Palomar Verified (PALOMAR-2026-12-18-000166)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000166](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033788](https://doi.org/10.5281/zenodo.25033788)  
**Source Problem:** [arXiv:2007.12257](https://arxiv.org/abs/2007.12257)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033788)

We resolve Question 2 of Kawarabayashi, Kreutzer, Kwon, and Xie (J. Combin. Theory Ser. B 172 (2025), 115–145; arXiv:2007.12257) affirmatively. The Lean-checked theorem (KawarabayashiKreutzer2007.main_target) proves the existence of a uniform real polynomial f such that for every finite loopless directed graph G (antiparallel arcs allowed) and every positive integer k, either G contains an indexed half-integral packing of k simple directed odd cycles (every vertex of G belongs to at most two cycles), or G contains a directed odd cycle transversal of size at most f(k). The companion note (RESEARCH_NOTE.pdf) further proves a sharpened explicit bound of C k^29 (log_2(k + 2))^14 for k >= 2 (and 0 for k = 1), hence O(k^30), with pairwise distinct vertex sets among the k packed cycles; those sharper quantitative and distinct-vertex-set claims are proved in the companion note and are not mechanized in Lean. Both proofs avoid the Directed Grid Theorem completely, combining a superadditive separation reduction, a well-linked path spine, a congestion-2 strong bramble construction (sharpened via collapsed ear-walkages in the companion note), a bipartite odd-triple sieve, and a two-phase Menger and directional arc-pruning argument in the bipartite double cover G × K_2.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 13 Lean modules (10,203 lines total), including the 129-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (129 lines, SHA-256 `ba9c5eee3b856e75…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KawarabayashiKreutzer2007.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KawarabayashiKreutzer2007.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `KawarabayashiKreutzer2007.Digraph` | Finite simple loopless directed graph G on vertex set Fin n (antiparallel arcs permitted) |
| `KawarabayashiKreutzer2007.DirectedOddCycle` | Simple directed odd cycle O in G |
| `KawarabayashiKreutzer2007.HasHalfIntegralPacking` | Indexed half-integral packing of k directed odd cycles in G (vertex congestion <= 2) |
| `KawarabayashiKreutzer2007.HasDistinctHalfIntegralPacking` | Half-integral packing of k directed odd cycles with pairwise distinct vertex sets (nu_2(G) >= k; defined in Challenge.lean/Defs.lean, proved in prose in Theorem 1 of RESEARCH_NOTE.pdf) |
| `KawarabayashiKreutzer2007.IsOddCycleHittingSet` | Directed odd cycle transversal (DOCT) S hitting every simple directed odd cycle of G |
| `KawarabayashiKreutzer2007.PolyHalfIntegralOddCycleEP` | Affirmative statement of Question 2 (existence of a uniform polynomial bound f for indexed half-integral packings) |
| `KawarabayashiKreutzer2007.StarProp` | Unique giant non-bipartite strong component property (★_k) in Section 2 |
| `KawarabayashiKreutzer2007.superadditive_reduction` | Superadditive separation reduction (Section 2) |
| `KawarabayashiKreutzer2007.well_linked_spine` | Well-linked path spine linked to T (Section 3) |
| `KawarabayashiKreutzer2007.spine_to_cong2_bramble` | Well-linked path spine to congestion-2 strong bramble meeting A (Section 4) |
| `KawarabayashiKreutzer2007.bipartite_subbramble` | Bipartite sub-bramble of size 72k with property (†_{18k}) (Section 5) |
| `KawarabayashiKreutzer2007.bipartite_bramble_to_packing` | Two-phase Menger and directional arc pruning in G × K_2 (Section 6) |
| `KawarabayashiKreutzer2007.main_target` | Positive resolution of Question 2 (checked existence of a uniform polynomial bound for indexed half-integral packings) |

**Scope:** There exists a single real polynomial f : Polynomial R that works uniformly for all natural numbers n, all finite simple loopless directed graphs G on Fin n (antiparallel arcs allowed), and all positive integers k >= 1: for every such G and k, either G admits an indexed half-integral packing of k simple directed odd cycles (HasHalfIntegralPacking G k) or G admits a directed odd cycle hitting set S with |S| <= f(k). Verified with standard axioms only (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The Lean formalization is completely self-contained and checks the full affirmative answer to Question 2 for indexed half-integral packings (PolyHalfIntegralOddCycleEP, existence of a uniform real polynomial bound) using only standard axioms, including formal proofs of directed vertex-Menger's theorem, quadratic clique-minor density, multipartite independent transversals, bipartite segment partitioning, walkage structuring, and all five stages of the proof. The sharpened explicit bound C k^29 (log_2(k + 2))^14 <= O(k^30) (via Kostochka–Thomason, MMPRS Lemma 15, finite averaging, and ear-walkages), the distinct-vertex-set guarantee (Theorem 1), and the counting equivalence between indexed and distinct-vertex-set packings (Remark 2; stated as an unproved sorry stub sanity_distinct_packing_equiv in Challenge.lean and excluded from comparator.json) are proved in prose in RESEARCH_NOTE.pdf and are not mechanized in Lean.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-18-000166`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=13 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `ba9c5eee3b856e75…`, `Defs.lean` `cdf86c6cd73adf43…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/kawarabayashi-kreutzer-2007-12257-q15d342fb
cd kawarabayashi-kreutzer-2007-12257-q15d342fb
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KawarabayashiKreutzer2007.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BipartitePartition.lean`](BipartitePartition.lean), [`DigraphBasics.lean`](DigraphBasics.lean), [`KtMinor.lean`](KtMinor.lean), [`Menger.lean`](Menger.lean), [`Step1Superadditive.lean`](Step1Superadditive.lean), [`Step2Spine.lean`](Step2Spine.lean), +4 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kawarabayashi_kreutzer_2007_12257_q15d342fb,
  author       = {Linh V. H. Le},
  title        = {A Polynomial Half-Integral Erdős–Pósa Theorem for Directed Odd Cycles},
  year         = {2026},
  doi          = {10.5281/zenodo.25033788},
  url          = {https://doi.org/10.5281/zenodo.25033788}
}
```
