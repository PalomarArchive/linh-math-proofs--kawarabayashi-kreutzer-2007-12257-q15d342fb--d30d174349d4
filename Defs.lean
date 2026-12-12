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

end KawarabayashiKreutzer2007

end
