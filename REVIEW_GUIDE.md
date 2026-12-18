# Review guide: A Polynomial Half-Integral Erdős–Pósa Theorem for Directed Odd Cycles

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000166](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25033788](https://doi.org/10.5281/zenodo.25033788)
- **Source problem:** [arXiv:2007.12257](https://arxiv.org/abs/2007.12257)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 129 | `ba9c5eee3b856e755c7da25acd2c5825451e59bb601ee21e0513bbc6fbf326c4` |
| [`Defs.lean`](Defs.lean) | 78 | `cdf86c6cd73adf43c31294273285751ea8ec8f1c25ae6c79715ccd65107c7b6b` |
| [`comparator.json`](comparator.json) | 15 | `b84d19ffa8c9cc6115725968f522f11955ac8a20881331b750563fb08e7eca4e` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `KawarabayashiKreutzer2007.main_target`
- **Exported answer/definition(s):** `KawarabayashiKreutzer2007.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace KawarabayashiKreutzer2007

/-- A finite simple directed graph on `Fin n`: no loops and no parallel edges in the same
direction, while antiparallel edges `adj u v` and `adj v u` are allowed (`arXiv:2007.12257`,
Section 2, Preliminaries). -/
structure Digraph (n : ℕ) where
  adj : Fin n → Fin n → Prop
  loopless : ∀ v, ¬ adj v v

/-- A simple directed odd cycle in `G`: an odd-length cyclic sequence of distinct vertices
`(v₀, v₁, ..., v_{len-1})` with directed edges `(v_i, v_{(i+1) mod len})`. Because `G` is
loopless, every directed odd cycle automatically has `len ≥ 3`. -/
structure DirectedOddCycle {n : ℕ} (G : Digraph n) where
  len : ℕ
  hOdd : Odd len
  hPos : 0 < len
  verts : Fin len → Fin n
  hInj : Function.Injective verts
  hAdj : ∀ i : Fin len, G.adj (verts i) (verts ⟨(i.val + 1) % len, Nat.mod_lt _ hPos⟩)

/-- The finite vertex set of a directed odd cycle. -/
def DirectedOddCycle.vertexSet {n : ℕ} {G : Digraph n} (C : DirectedOddCycle G) :
    Finset (Fin n) :=
  Finset.univ.image C.verts

/-- A half-integral packing of `k` directed odd cycles in `G`: an indexed family `(C_i : i ∈ [k])`
of directed odd cycles such that every vertex of `G` belongs to at most `2` of them
(`arXiv:2007.12257`, Section 2, Preliminaries). -/
def HasHalfIntegralPacking {n : ℕ} (G : Digraph n) (k : ℕ) : Prop :=
  ∃ C : Fin k → DirectedOddCycle G,
    ∀ v : Fin n, (Finset.univ.filter (fun i : Fin k => v ∈ (C i).vertexSet)).card ≤ 2

/-- A half-integral packing of `k` directed odd cycles with pairwise distinct vertex sets (a
fortiori pairwise distinct cycles). -/
def HasDistinctHalfIntegralPacking {n : ℕ} (G : Digraph n) (k : ℕ) : Prop :=
  ∃ C : Fin k → DirectedOddCycle G,
    Function.Injective (fun i => (C i).vertexSet) ∧
      ∀ v : Fin n, (Finset.univ.filter (fun i : Fin k => v ∈ (C i).vertexSet)).card ≤ 2

/-- A hitting set (directed odd cycle transversal) for directed odd cycles in `G`: a vertex set
`S` meeting every directed odd cycle of `G` (`arXiv:2007.12257`, Section 1). -/
def IsOddCycleHittingSet {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) : Prop :=
  ∀ C : DirectedOddCycle G, ∃ v ∈ S, v ∈ C.vertexSet

/-- **Question 2** of Kawarabayashi, Kreutzer, Kwon, and Xie, *A half-integral Erdős–Pósa theorem
for directed odd cycles* (J. Combin. Theory Ser. B, 2025; `arXiv:2007.12257`, Section 6,
Discussion):

> Is there a polynomial function `f : ℕ → ℝ` such that for every directed graph `G` and every
> positive integer `k`, `G` contains a half-integral packing of `k` directed odd cycles, or a set
> of at most `f(k)` vertices meeting all directed odd cycles? -/
def PolyHalfIntegralOddCycleEP : Prop :=
  ∃ f : Polynomial ℝ,
    ∀ (n : ℕ) (G : Digraph n) (k : ℕ), 1 ≤ k →
      HasHalfIntegralPacking G k ∨
        ∃ S : Finset (Fin n), IsOddCycleHittingSet G S ∧ (S.card : ℝ) ≤ f.eval (k : ℝ)

/-- The directed triangle `C₃` on `Fin 3`. -/
def directedTriangle : Digraph 3 where
  adj u v := u ≠ v ∧ (u.val + 1) % 3 = v.val
  loopless _ h := h.1 rfl

/-- The disjoint union of `m` directed triangles on `Fin (3 * m)`. -/
def disjointTriangles (m : ℕ) : Digraph (3 * m) where
  adj u v := u ≠ v ∧ u.val / 3 = v.val / 3 ∧ (u.val % 3 + 1) % 3 = v.val % 3
  loopless _ h := h.1 rfl

/-- Sanity anchor 1: the directed triangle `C₃` on `Fin 3` has a half-integral packing of `2`
directed odd cycles, no half-integral packing of `3` directed odd cycles, a hitting set of size
`1`, and no empty hitting set. -/
theorem sanity_directed_triangle :
    HasHalfIntegralPacking directedTriangle 2 ∧
      ¬ HasHalfIntegralPacking directedTriangle 3 ∧
      (∃ S : Finset (Fin 3), IsOddCycleHittingSet directedTriangle S ∧ S.card = 1) ∧
      ¬ IsOddCycleHittingSet directedTriangle ∅ := by
  sorry

/-- Sanity anchor 2: any digraph admitting a proper 2-coloring of its underlying undirected graph
contains no directed odd cycle, so `∅` is a hitting set and no half-integral packing of size `1`
exists (`arXiv:2007.12257`, Proposition 2.1). -/
theorem sanity_bipartite_no_odd_cycle {n : ℕ} (G : Digraph n) (c : Fin n → Bool)
    (hc : ∀ u v, G.adj u v → c u ≠ c v) :
    IsOddCycleHittingSet G ∅ ∧ ¬ HasHalfIntegralPacking G 1 := by
  sorry

/-- Sanity anchor 3 (`arXiv:2007.12257`, Section 1, `f(k) = Ω(k)`): the disjoint union of `m`
directed triangles on `Fin (3 * m)` admits a half-integral packing of `2 * m` directed odd cycles,
no half-integral packing of `2 * m + 1` directed odd cycles, and every hitting set has cardinality
at least `m`. -/
theorem sanity_disjoint_triangles (m : ℕ) :
    HasHalfIntegralPacking (disjointTriangles m) (2 * m) ∧
      ¬ HasHalfIntegralPacking (disjointTriangles m) (2 * m + 1) ∧
      ∀ S : Finset (Fin (3 * m)), IsOddCycleHittingSet (disjointTriangles m) S → m ≤ S.card := by
  sorry

/-- Sanity anchor 4 (convention invariance): the existence of a polynomial Erdős–Pósa bound for
indexed half-integral packings (`HasHalfIntegralPacking`) is logically equivalent to the existence
of a polynomial bound for half-integral packings of pairwise-distinct directed odd cycles
(`HasDistinctHalfIntegralPacking`). -/
theorem sanity_distinct_packing_equiv :
    PolyHalfIntegralOddCycleEP ↔
      ∃ f : Polynomial ℝ,
        ∀ (n : ℕ) (G : Digraph n) (k : ℕ), 1 ≤ k →
          HasDistinctHalfIntegralPacking G k ∨
            ∃ S : Finset (Fin n), IsOddCycleHittingSet G S ∧ (S.card : ℝ) ≤ f.eval (k : ℝ) := by
  sorry

/-- Open truth value of Question 2 of Kawarabayashi, Kreutzer, Kwon, and Xie (`arXiv:2007.12257`):
`true` if a polynomial half-integral Erdős–Pósa function exists for directed odd cycles, `false`
otherwise. -/
def answer : Bool := sorry

/-- Main target: settle Question 2 of Kawarabayashi, Kreutzer, Kwon, and Xie
(`arXiv:2007.12257`, Section 6) according to `answer`. -/
theorem main_target :
    if answer then PolyHalfIntegralOddCycleEP else ¬ PolyHalfIntegralOddCycleEP := by
  sorry

end KawarabayashiKreutzer2007

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** There exists a single real polynomial f : Polynomial R that works uniformly for all natural numbers n, all finite simple loopless directed graphs G on Fin n (antiparallel arcs allowed), and all positive integers k >= 1: for every such G and k, either G admits an indexed half-integral packing of k simple directed odd cycles (HasHalfIntegralPacking G k) or G admits a directed odd cycle hitting set S with |S| <= f(k). Verified with standard axioms only (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The Lean formalization is completely self-contained and checks the full affirmative answer to Question 2 for indexed half-integral packings (PolyHalfIntegralOddCycleEP, existence of a uniform real polynomial bound) using only standard axioms, including formal proofs of directed vertex-Menger's theorem, quadratic clique-minor density, multipartite independent transversals, bipartite segment partitioning, walkage structuring, and all five stages of the proof. The sharpened explicit bound C k^29 (log_2(k + 2))^14 <= O(k^30) (via Kostochka–Thomason, MMPRS Lemma 15, finite averaging, and ear-walkages), the distinct-vertex-set guarantee (Theorem 1), and the counting equivalence between indexed and distinct-vertex-set packings (Remark 2; stated as an unproved sorry stub sanity_distinct_packing_equiv in Challenge.lean and excluded from comparator.json) are proved in prose in RESEARCH_NOTE.pdf and are not mechanized in Lean.
- **Statement divergences from source paper:** Two transparent differences separate the Lean formalization from the companion Research Note (RESEARCH_NOTE.pdf). First, the compared Lean theorem (KawarabayashiKreutzer2007.main_target) proves the existential uniform polynomial bound PolyHalfIntegralOddCycleEP using self-contained elementary polynomial bounds in KtMinor.lean (dCM(t) = max(2, 48 t^2)), BipartitePartition.lean (dP(s, r) = 32 s^2 r), and the strong-system Step 3 construction in Step3Walkages.lean, and supplies no degree-30 guarantee; the companion note sharpens the bound to C k^29 (log_2(k + 2))^14 <= O(k^30) using Kostochka–Thomason clique-minor density, MMPRS Lemma 15 (512 s r), finite averaging, and the ear-walkage collapse. Second, PolyHalfIntegralOddCycleEP uses the indexed half-integral packing definition HasHalfIntegralPacking from Section 2 of arXiv:2007.12257, whereas Theorem 1 of the companion note states the stronger distinct-vertex-set packing HasDistinctHalfIntegralPacking. The declaration sanity_distinct_packing_equiv in Challenge.lean is an unproved Challenge statement ending in sorry and is not proved in Solution.lean or included in comparator.json; the equivalence between indexed and distinct-vertex-set half-integral packings is justified in prose by the counting argument in Remark 2 of RESEARCH_NOTE.pdf (at most two indices in a congestion-2 family can share the same non-empty vertex set, so 2k - 1 indexed cycles yield at least k cycles with pairwise distinct vertex sets).

## 3. Proof architecture and module map

Solution.lean assembles five sequential Lean modules matching the paper's five stages, built over self-contained graph-theory libraries (DigraphBasics.lean, Menger.lean, KtMinor.lean, BipartitePartition.lean, and WalkageBasics.lean). Step1Superadditive.lean formalizes the convexity-based separation reduction to StarProp; Step2Spine.lean proves the DFS bramble-path lemma and extracts a well-linked spine linked to T; Step3Walkages.lean builds a congestion-2 strong bramble of size 78k meeting the spine with polynomial overhead; Step4BipartiteBramble.lean sieves out a size-72k bipartite sub-bramble tethered to every giant component; and Step5TwoPhaseMenger.lean executes the two-phase Menger, bramble-minimal shortening, and directional arc-pruning argument in the bipartite double cover to close the half-integral packing.

Total Lean source: **13 modules** (**10,203 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BipartitePartition.lean`](BipartitePartition.lean) | 460 | Bipartite Segment Partitioning Lemma (Self-Contained Pure-`ℕ` Version of MMPRS Lemma 15) — `bipEdges` (L19), `bipEdges_comm` (L23), `bipEdges_union_left` (L30), `bipEdges_union_right` (L35), `bipEdges_singleton_left_le` (L40), `bipEdges_singleton_right_le` (L46), +6 more |
| [`Challenge.lean`](Challenge.lean) | 129 | `Digraph` (L14), `DirectedOddCycle` (L21), `DirectedOddCycle.vertexSet` (L30), `HasHalfIntegralPacking` (L37), `HasDistinctHalfIntegralPacking` (L43), `IsOddCycleHittingSet` (L50), +9 more |
| [`Defs.lean`](Defs.lean) | 78 | `Digraph` (L14), `DirectedOddCycle` (L21), `DirectedOddCycle.vertexSet` (L30), `HasHalfIntegralPacking` (L37), `HasDistinctHalfIntegralPacking` (L43), `IsOddCycleHittingSet` (L50), +3 more |
| [`DigraphBasics.lean`](DigraphBasics.lean) | 905 | Directed Walks — `DWalk` (L21), `start` (L30), `finish` (L32), `len` (L35), `vset` (L37), `isClosed` (L39), +72 more |
| [`KtMinor.lean`](KtMinor.lean) | 1660 | Undirected Graphs, Degeneracy, Greedy Transversals, and Quadratic `K_t`-Minors — `UGraph` (L21), `degIn` (L31), `edgeCount2` (L35), `HasMinDegIn` (L39), `HasMinDeg` (L43), `UWalk` (L47), +24 more |
| [`Menger.lean`](Menger.lean) | 481 | Göring's Inductive Proof of Directed Vertex-Menger's Theorem — `menger_theorem` (L41) |
| [`Solution.lean`](Solution.lean) | 230 | Polynomial Upper Bound on `2 * pBramble (78 * k) * (pBramble (78 * k) + 1)` — `answer` (L179), `main_target` (L183) |
| [`Step1Superadditive.lean`](Step1Superadditive.lean) | 540 | Step 1: Superadditive Separation Reduction (Lemma 2.1) — `StarProp` (L23), `superadditive_ineq` (L205), `superadditive_reduction` (L358) |
| [`Step2Spine.lean`](Step2Spine.lean) | 897 | Step 2: DFS-Stack Strong-Bramble Path (Lemma 3.1) & Well-Linked Spine (Lemma 3.2) — `bramble_intersecting_path` (L64), `well_linked_spine` (L464) |
| [`Step3Walkages.lean`](Step3Walkages.lean) | 1532 | Step 3 (Part 2): Lemmas 4.9–4.11 and Theorem 4.12 — `isWellLinked_mono` (L23), `subwalk_mem_of_between` (L28), `walkage_transversal_of_low_bip_degen` (L41), `closed_walkage_transversal_or_bramble` (L145), `sCWS` (L239), `uCWS` (L240), +12 more |
| [`Step4BipartiteBramble.lean`](Step4BipartiteBramble.lean) | 461 | Step 4: Extracting a Bipartite Sub-Bramble Linked to `T` (Lemma 5.1) — `union_isStronglyConnected` (L22), `biUnion_isStronglyConnected` (L45), `oddCycle_lift_from_subdigraph` (L66), `bipartite_subbramble` (L89) |
| [`Step5TwoPhaseMenger.lean`](Step5TwoPhaseMenger.lean) | 1299 | Step 5: Two-Phase Menger + `ℬ`-Minimality Half-Integral Odd Cycle Theorem (Theorem 6.1) — `dcEnc` (L23), `dcProj` (L26), `dcBit` (L29), `dcEnc_injective` (L47), `doubleCover` (L53), `dcWalk_parity` (L58), +9 more |
| [`WalkageBasics.lean`](WalkageBasics.lean) | 1531 | Walkages, Threaded/Untangled/Cyclic Walkages, and Lemmas 4.4–4.8 — `IsWalkage` (L22), `MeetsA` (L26), `IsThreaded` (L30), `IsUntangled` (L38), `HasUntangled` (L45), `IsCCyclic` (L49), +21 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=13 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-18-000166`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000166&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms KawarabayashiKreutzer2007.main_target'
```
