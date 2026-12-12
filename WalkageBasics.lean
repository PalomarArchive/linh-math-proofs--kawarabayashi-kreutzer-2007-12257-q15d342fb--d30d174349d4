module

public import Defs
public import DigraphBasics
public import KtMinor
public import BipartitePartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Walkages, Threaded/Untangled/Cyclic Walkages, and Lemmas 4.4–4.8 -/

/-- A walkage is an indexed family of pairwise vertex-disjoint directed walks. -/
def IsWalkage {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) : Prop :=
  ∀ i j : Fin m, i ≠ j → Disjoint (W i).vset (W j).vset

/-- Every walk in `W` intersects `A`. -/
def MeetsA {n m : ℕ} {G : Digraph n} (A : Finset (Fin n)) (W : Fin m → DWalk G) : Prop :=
  ∀ i : Fin m, ((W i).vset ∩ A).Nonempty

/-- `(W, T)` is a threaded walkage: `W` and `T` are walkages with `T i` linking `W i` to `W (i+1)`. -/
def IsThreaded {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G)
    (T : Fin (m - 1) → DWalk G) : Prop :=
  IsWalkage W ∧ IsWalkage T ∧
  ∀ (i : ℕ) (hi : i + 1 < m),
    (T ⟨i, by omega⟩).start = (W ⟨i, by omega⟩).finish ∧
    (T ⟨i, by omega⟩).finish = (W ⟨i + 1, hi⟩).start

/-- `(W, T)` is untangled if each thread `T i` is disjoint from every `W r` with `r ∉ {i, i+1}`. -/
def IsUntangled {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G)
    (T : Fin (m - 1) → DWalk G) : Prop :=
  IsThreaded W T ∧
  ∀ (i : ℕ) (hi : i + 1 < m) (r : Fin m),
    r.val ≠ i → r.val ≠ i + 1 → Disjoint (T ⟨i, by omega⟩).vset (W r).vset

/-- `W` is untangled if it admits an untangled threading `T`. -/
def HasUntangled {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) : Prop :=
  ∃ T : Fin (m - 1) → DWalk G, IsUntangled W T

/-- `W` is `c`-cyclic if witnessed by a congestion-`≤ c` family of closed walks covering each `W i`. -/
def IsCCyclic {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) (c : ℕ) : Prop :=
  ∃ Z : Fin m → DWalk G,
    (∀ i, (Z i).isClosed ∧ (W i).vset ⊆ (Z i).vset) ∧
    (∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ (Z i).vset)).card ≤ c)

/-- `W` is cyclic (`1`-cyclic), i.e. witnessed by a closed walkage. -/
def IsCyclic {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) : Prop :=
  ∃ Z : Fin m → DWalk G,
    IsWalkage Z ∧ ∀ i, (Z i).isClosed ∧ (W i).vset ⊆ (Z i).vset

/-- `W` is structured if it is cyclic or untangled. -/
def IsStructured {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) : Prop :=
  IsCyclic W ∨ HasUntangled W

theorem isCyclic_of_isCCyclic_one {n m : ℕ} {G : Digraph n} {W : Fin m → DWalk G}
    (h : IsCCyclic W 1) : IsCyclic W := by
  rcases h with ⟨Z, hZ, hcong⟩
  refine ⟨Z, fun i j hij => ?_, hZ⟩
  rw [Finset.disjoint_left]
  intro v hvi hvj
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun r => v ∈ (Z r).vset) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
    · rw [Finset.mem_singleton.mp hr']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at hc
  have := hcong v; omega

theorem isCCyclic_one_of_isCyclic {n m : ℕ} {G : Digraph n} {W : Fin m → DWalk G}
    (h : IsCyclic W) : IsCCyclic W 1 := by
  rcases h with ⟨Z, hwalk, hZ⟩
  refine ⟨Z, hZ, fun v => ?_⟩
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  by_contra hne
  exact Finset.disjoint_left.mp (hwalk i j hne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- Helper: suffix of a walk starting from a vertex `v ∈ w.vset`. -/
theorem walk_suffix_from {n : ℕ} {G : Digraph n} (w : DWalk G) {v : Fin n} (hv : v ∈ w.vset) :
    ∃ p : DWalk G, p.start = v ∧ p.finish = w.finish ∧ p.vset ⊆ w.vset := by
  rcases List.mem_iff_getElem.mp ((w.mem_vset_iff v).mp hv) with ⟨i, hi, rfl⟩
  let p := w.subwalk i (w.verts.length - 1) (Nat.le_sub_one_of_lt hi) (Nat.sub_lt w.length_pos Nat.one_pos)
  exact ⟨p, DWalk.subwalk_start _ _ _ _ _, DWalk.subwalk_finish _ _ _ _ _, DWalk.subwalk_vset_subset _ _ _ _ _⟩

/-- Helper: prefix of a walk ending at a vertex `v ∈ w.vset`. -/
theorem walk_prefix_to {n : ℕ} {G : Digraph n} (w : DWalk G) {v : Fin n} (hv : v ∈ w.vset) :
    ∃ p : DWalk G, p.start = w.start ∧ p.finish = v ∧ p.vset ⊆ w.vset := by
  rcases List.mem_iff_getElem.mp ((w.mem_vset_iff v).mp hv) with ⟨i, hi, rfl⟩
  let p := w.subwalk 0 i (Nat.zero_le i) hi
  exact ⟨p, DWalk.subwalk_start _ _ _ _ _, DWalk.subwalk_finish _ _ _ _ _, DWalk.subwalk_vset_subset _ _ _ _ _⟩

/-- Helper: inside a closed walk `Z`, go from `u ∈ Z.vset` to `v ∈ Z.vset` visiting all of `Z.vset`. -/
theorem closed_walk_cover_between {n : ℕ} {G : Digraph n} (Z : DWalk G) (hcl : Z.isClosed)
    {u v : Fin n} (hu : u ∈ Z.vset) (hv : v ∈ Z.vset) :
    ∃ p : DWalk G, p.start = u ∧ p.finish = v ∧ p.vset = Z.vset := by
  rcases walk_suffix_from Z hu with ⟨p₁, hp₁s, hp₁f, hp₁v⟩
  rcases walk_prefix_to Z hv with ⟨p₂, hp₂s, hp₂f, hp₂v⟩
  let q := p₁.append Z (hp₁f.trans hcl.symm)
  let r := q.append p₂ (by rw [DWalk.append_finish, ← hcl]; exact hp₂s.symm)
  refine ⟨r, by rw [DWalk.append_start, DWalk.append_start, hp₁s],
    by rw [DWalk.append_finish, hp₂f], ?_⟩
  rw [DWalk.append_vset, DWalk.append_vset]
  apply Finset.Subset.antisymm
  · exact Finset.union_subset (Finset.union_subset hp₁v Finset.Subset.rfl) hp₂v
  · exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

/-! ### Segment Concatenation `W(a, b)` of a Threaded Walkage -/

/-- Exact vertex set of segment `a .. b` of `(W, T)`. -/
def segUnion {n m : ℕ} {G : Digraph n} (W : Fin m → DWalk G) (T : Fin (m - 1) → DWalk G)
    (a b : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin m)).filter (fun r => a ≤ r.val ∧ r.val ≤ b)).biUnion (fun r => (W r).vset) ∪
  ((Finset.univ : Finset (Fin (m - 1))).filter (fun c => a ≤ c.val ∧ c.val < b)).biUnion (fun c => (T c).vset)

/-- Existence of the concatenated walk `W(a, b)` for `a ≤ b < m`. -/
theorem threadConcat_exists {n m : ℕ} {G : Digraph n} {W : Fin m → DWalk G}
    {T : Fin (m - 1) → DWalk G} (hth : IsThreaded W T) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < m),
      ∃ w : DWalk G, w.start = (W ⟨a, by omega⟩).start ∧
        w.finish = (W ⟨b, hb⟩).finish ∧
        w.vset = segUnion W T a b := by
  intro a b hab
  suffices ∀ d (hd : a + d < m),
      ∃ w : DWalk G, w.start = (W ⟨a, by omega⟩).start ∧
        w.finish = (W ⟨a + d, hd⟩).finish ∧
        w.vset = segUnion W T a (a + d) by
    intro hb
    have h := this (b - a) (by omega)
    have heq : a + (b - a) = b := by omega
    simpa [heq] using h
  intro d
  induction d with
  | zero =>
    intro ha
    refine ⟨W ⟨a, ha⟩, rfl, rfl, ?_⟩
    ext v
    simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hv; exact Or.inl ⟨⟨a, ha⟩, ⟨le_rfl, le_rfl⟩, hv⟩
    · rintro (⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, _⟩)
      · have hr : r = ⟨a, ha⟩ := Fin.ext (by dsimp; omega)
        rwa [← hr]
      · omega
  | succ d ih =>
    intro had
    rcases ih (by omega) with ⟨w, hws, hwf, hwv⟩
    let w1 := w.append (T ⟨a + d, by omega⟩) (hwf.trans (hth.2.2 (a + d) had).1.symm)
    let w2 := w1.append (W ⟨a + d + 1, had⟩) (by rw [DWalk.append_finish]; exact (hth.2.2 (a + d) had).2)
    refine ⟨w2, by rw [DWalk.append_start, DWalk.append_start, hws],
      by rw [DWalk.append_finish]; congr 1, ?_⟩
    rw [DWalk.append_vset, DWalk.append_vset, hwv]
    ext v
    simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (((⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, hv⟩) | hvT) | hvW)
      · exact Or.inl ⟨r, ⟨h1, by omega⟩, hv⟩
      · exact Or.inr ⟨c, ⟨h1, by omega⟩, hv⟩
      · exact Or.inr ⟨⟨a + d, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hvT⟩
      · exact Or.inl ⟨⟨a + d + 1, had⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hvW⟩
    · rintro (⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, hv⟩)
      · by_cases hlt : r.val ≤ a + d
        · exact Or.inl (Or.inl (Or.inl ⟨r, ⟨h1, hlt⟩, hv⟩))
        · have hr : r = ⟨a + d + 1, had⟩ := Fin.ext (by dsimp; omega)
          exact Or.inr (hr ▸ hv)
      · by_cases hlt : c.val < a + d
        · exact Or.inl (Or.inl (Or.inr ⟨c, ⟨h1, hlt⟩, hv⟩))
        · have hc : c = ⟨a + d, by omega⟩ := Fin.ext (by dsimp; omega)
          exact Or.inl (Or.inr (hc ▸ hv))

/-- **Lemma 4.4(1) (Untangled Segment Disjointness):**
In an untangled threaded walkage `(W, T)`, disjoint index intervals `[a₁, b₁]` and `[a₂, b₂]`
(`b₁ < a₂`) have disjoint segment vertex sets `segUnion W T a₁ b₁` and `segUnion W T a₂ b₂`. -/
theorem untangled_segUnion_disjoint {n m : ℕ} {G : Digraph n} {W : Fin m → DWalk G}
    {T : Fin (m - 1) → DWalk G} (hu : IsUntangled W T)
    {a₁ b₁ a₂ b₂ : ℕ} (hsep : b₁ < a₂) :
    Disjoint (segUnion W T a₁ b₁) (segUnion W T a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv1 hv2
  rcases hv1 with ⟨r₁, ⟨_, hr₁b⟩, hv1⟩ | ⟨c₁, ⟨_, hc₁b⟩, hv1⟩ <;>
    rcases hv2 with ⟨r₂, ⟨hr₂a, _⟩, hv2⟩ | ⟨c₂, ⟨hc₂a, _⟩, hv2⟩
  · exact Finset.disjoint_left.mp (hu.1.1 r₁ r₂ (fun h => by have := congrArg Fin.val h; omega)) hv1 hv2
  · have hc₂_lt : c₂.val + 1 < m := by have := c₂.isLt; omega
    have hdisj := hu.2 c₂.val hc₂_lt r₁ (by omega) (by omega)
    exact Finset.disjoint_right.mp hdisj hv1 (by simpa using hv2)
  · have hc₁_lt : c₁.val + 1 < m := by have := c₁.isLt; omega
    have hdisj := hu.2 c₁.val hc₁_lt r₂ (by omega) (by omega)
    exact Finset.disjoint_left.mp hdisj (by simpa using hv1) hv2
  · exact Finset.disjoint_left.mp (hu.1.2.1 c₁ c₂ (fun h => by have := congrArg Fin.val h; omega)) hv1 hv2

/-- **Lemma 4.4(1b) (Block-Grouping an Untangled Walkage):**
Grouping consecutive blocks of length `b ≥ 1` of an untangled walkage of size `b * k` produces
an untangled walkage of size `k` (preserving `IsUntangled`). -/
theorem untangled_block_group {n b k : ℕ} {G : Digraph n} (hb : 1 ≤ b)
    {W : Fin (b * k) → DWalk G} {T : Fin (b * k - 1) → DWalk G} (hu : IsUntangled W T) :
    ∃ (U : Fin k → DWalk G) (T' : Fin (k - 1) → DWalk G),
      IsUntangled U T' ∧
      ∀ j : Fin k, (U j).vset = segUnion W T (b * j.val) (b * j.val + b - 1) ∧
        (U j).start = (W ⟨b * j.val, by have := (by nlinarith [j.isLt] : b * j.val + b ≤ b * k); omega⟩).start ∧
        (U j).finish = (W ⟨b * j.val + b - 1, by have := (by nlinarith [j.isLt] : b * j.val + b ≤ b * k); omega⟩).finish := by
  have hex : ∀ j : Fin k, ∃ w : DWalk G,
      w.start = (W ⟨b * j.val, by have := (by nlinarith [j.isLt] : b * j.val + b ≤ b * k); omega⟩).start ∧
      w.finish = (W ⟨b * j.val + b - 1, by have := (by nlinarith [j.isLt] : b * j.val + b ≤ b * k); omega⟩).finish ∧
      w.vset = segUnion W T (b * j.val) (b * j.val + b - 1) :=
    fun j => threadConcat_exists hu.1 (b * j.val) (b * j.val + b - 1) (by omega)
      (by have := (by nlinarith [j.isLt] : b * j.val + b ≤ b * k); omega)
  choose U hUs hUf hUv using hex
  let T' : Fin (k - 1) → DWalk G := fun i => T ⟨b * i.val + b - 1, by
    have hi : i.val + 2 ≤ k := by have := i.isLt; omega
    have : b * i.val + 2 * b ≤ b * k := by nlinarith
    omega⟩
  refine ⟨U, T', ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun j => ⟨hUv j, hUs j, hUf j⟩⟩
  · intro j₁ j₂ hne
    rw [hUv j₁, hUv j₂]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact untangled_segUnion_disjoint hu (by have := (by nlinarith : b * j₁.val + b ≤ b * j₂.val); omega)
    · exact (untangled_segUnion_disjoint hu (by have := (by nlinarith : b * j₂.val + b ≤ b * j₁.val); omega)).symm
  · intro i₁ i₂ hne
    apply hu.1.2.1
    intro heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hbi : b * i₁.val = b * i₂.val := by omega
    have : i₁.val = i₂.val := Nat.eq_of_mul_eq_mul_left (by omega) hbi
    exact hne (Fin.ext this)
  · intro i hi
    have hi_bk : b * i + b - 1 + 1 < b * k := by
      have : b * i + 2 * b ≤ b * k := by nlinarith
      omega
    have hlink := hu.1.2.2 (b * i + b - 1) hi_bk
    have heq1 : b * i + b - 1 + 1 = b * (i + 1) := by ring_nf; omega
    refine ⟨?_, ?_⟩
    · dsimp [T']; rw [hUf ⟨i, by omega⟩]; exact hlink.1
    · dsimp [T']; rw [hUs ⟨i + 1, hi⟩]; simpa [heq1] using hlink.2
  · intro i hi r hr1 hr2
    rw [hUv r]
    rw [Finset.disjoint_right]
    intro v hv hvT
    simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    rcases hv with ⟨r', ⟨h1, h2⟩, hvW⟩ | ⟨c', ⟨h1, h2⟩, hvC⟩
    · have hne1 : r'.val ≠ b * i + b - 1 := by
        intro heq
        by_cases hlt : r.val < i
        · have : b * r.val + b ≤ b * i := by nlinarith
          omega
        · have hgt : i < r.val := by omega
          have : b * i + b ≤ b * r.val := by nlinarith
          omega
      have hne2 : r'.val ≠ b * i + b - 1 + 1 := by
        intro heq
        by_cases hlt : r.val < i + 1
        · have : b * r.val + b ≤ b * (i + 1) := by nlinarith
          have : b * (i + 1) = b * i + b := by ring
          omega
        · have hgt : i + 1 < r.val := by omega
          have : b * (i + 1) + b ≤ b * r.val := by nlinarith
          have : b * (i + 1) = b * i + b := by ring
          omega
      have hi_bk : b * i + b - 1 + 1 < b * k := by
        have : b * i + 2 * b ≤ b * k := by nlinarith
        omega
      have hd := hu.2 (b * i + b - 1) hi_bk r' hne1 hne2
      exact Finset.disjoint_left.mp hd hvT hvW
    · have hcne : (⟨b * i + b - 1, by
        have : b * i + 2 * b ≤ b * k := by nlinarith
        omega⟩ : Fin (b * k - 1)) ≠ c' := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp at hval
        by_cases hlt : r.val < i
        · have : b * r.val + b ≤ b * i := by nlinarith
          omega
        · by_cases hgt : i < r.val
          · have : b * i + b ≤ b * r.val := by nlinarith
            omega
          · have : r.val = i := by omega
            rw [this] at h2; omega
      exact Finset.disjoint_left.mp (hu.1.2.1 _ _ hcne) hvT hvC

/-- **Lemma 4.4(2) (Subwalkage Inheritance of Untangledness):**
Any strictly increasing subsequence `idx : Fin r → Fin m` of an untangled walkage `W` is untangled. -/
theorem untangled_subwalkage {n m r : ℕ} {G : Digraph n} {W : Fin m → DWalk G}
    (hu : HasUntangled W) (idx : Fin r → Fin m)
    (hmono : ∀ i j : Fin r, i.val < j.val → (idx i).val < (idx j).val) :
    HasUntangled (fun i => W (idx i)) := by
  rcases hu with ⟨T, hu⟩
  -- For each i : Fin (r - 1), stitch thread T̃_i from finish(W (idx i)) to start(W (idx (i+1)))
  have hstitch : ∀ (i : ℕ) (hi : i + 1 < r),
      ∃ w : DWalk G,
        w.start = (W (idx ⟨i, by omega⟩)).finish ∧
        w.finish = (W (idx ⟨i + 1, hi⟩)).start ∧
        w.vset ⊆
          ((Finset.univ : Finset (Fin m)).filter (fun a =>
              (idx ⟨i, by omega⟩).val < a.val ∧ a.val < (idx ⟨i + 1, hi⟩).val)).biUnion (fun a => (W a).vset) ∪
          ((Finset.univ : Finset (Fin (m - 1))).filter (fun c =>
              (idx ⟨i, by omega⟩).val ≤ c.val ∧ c.val < (idx ⟨i + 1, hi⟩).val)).biUnion (fun c => (T c).vset) := by
    intro i hi
    let a := (idx ⟨i, by omega⟩).val
    let b := (idx ⟨i + 1, hi⟩).val
    have hab : a < b := hmono ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
    have hb_lt : b < m := (idx ⟨i + 1, hi⟩).isLt
    by_cases hstep1 : a + 1 = b
    · refine ⟨T ⟨a, by omega⟩, ?_, ?_, ?_⟩
      · exact (hu.1.2.2 a (by omega)).1
      · have h2 := (hu.1.2.2 a (by omega)).2
        have heq : (⟨a + 1, by omega⟩ : Fin m) = idx ⟨i + 1, hi⟩ := Fin.ext hstep1
        simpa [heq] using h2
      · intro v hv
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩, hv⟩)
    · have hab2 : a + 1 ≤ b - 1 := by omega
      rcases threadConcat_exists hu.1 (a + 1) (b - 1) hab2 (by omega) with ⟨mid, hmids, hmidf, hmidv⟩
      let w1 := (T ⟨a, by omega⟩).append mid ((hu.1.2.2 a (by omega)).2.trans hmids.symm)
      let w2 := w1.append (T ⟨b - 1, by omega⟩) (by
        rw [DWalk.append_finish, hmidf]
        exact (hu.1.2.2 (b - 1) (by omega)).1.symm)
      refine ⟨w2, by rw [DWalk.append_start, DWalk.append_start]; exact (hu.1.2.2 a (by omega)).1,
        ?_, ?_⟩
      · rw [DWalk.append_finish]
        have h2 := (hu.1.2.2 (b - 1) (by omega)).2
        have heq : (⟨b - 1 + 1, by omega⟩ : Fin m) = idx ⟨i + 1, hi⟩ := Fin.ext (by dsimp [b]; omega)
        simpa [heq] using h2
      · intro v hv
        rw [DWalk.append_vset, DWalk.append_vset, hmidv] at hv
        simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ((hvTa | (⟨r', ⟨h1, h2⟩, hvW⟩ | ⟨c', ⟨h1, h2⟩, hvC⟩)) | hvTb)
        · exact Or.inr ⟨⟨a, by omega⟩, ⟨le_rfl, hab⟩, hvTa⟩
        · exact Or.inl ⟨r', ⟨by omega, by omega⟩, hvW⟩
        · exact Or.inr ⟨c', ⟨by omega, by omega⟩, hvC⟩
        · exact Or.inr ⟨⟨b - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hvTb⟩
  have hT'_ex : ∀ i : Fin (r - 1), ∃ w : DWalk G,
      w.start = (W (idx ⟨i.val, by omega⟩)).finish ∧
      w.finish = (W (idx ⟨i.val + 1, by omega⟩)).start ∧
      w.vset ⊆
        ((Finset.univ : Finset (Fin m)).filter (fun a =>
            (idx ⟨i.val, by omega⟩).val < a.val ∧ a.val < (idx ⟨i.val + 1, by omega⟩).val)).biUnion (fun a => (W a).vset) ∪
        ((Finset.univ : Finset (Fin (m - 1))).filter (fun c =>
            (idx ⟨i.val, by omega⟩).val ≤ c.val ∧ c.val < (idx ⟨i.val + 1, by omega⟩).val)).biUnion (fun c => (T c).vset) :=
    fun i => hstitch i.val (by omega)
  choose T' hT's hT'f hT'v using hT'_ex
  have hidx_le : ∀ i j : Fin r, i.val ≤ j.val → (idx i).val ≤ (idx j).val := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · rw [Fin.ext heq]
    · exact le_of_lt (hmono i j hlt)
  refine ⟨T', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    apply hu.1.1
    intro heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact absurd (congrArg Fin.val heq) (ne_of_lt (hmono i j hlt))
    · exact absurd (congrArg Fin.val heq) (ne_of_gt (hmono j i hgt))
  · intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · exact (this j i hij.symm (by have := Fin.val_ne_of_ne hij; omega)).symm
    have hsep : (idx ⟨i.val + 1, by omega⟩).val ≤ (idx ⟨j.val, by omega⟩).val :=
      hidx_le _ _ (by dsimp; omega)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hvi' := hT'v i hvi
    have hvj' := hT'v j hvj
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hvi' hvj'
    rcases hvi' with ⟨a₁, ⟨_, h1b⟩, hv1⟩ | ⟨c₁, ⟨_, h1b⟩, hv1⟩ <;>
      rcases hvj' with ⟨a₂, ⟨h2a, _⟩, hv2⟩ | ⟨c₂, ⟨h2a, _⟩, hv2⟩
    · exact Finset.disjoint_left.mp (hu.1.1 a₁ a₂ (fun h => by have := congrArg Fin.val h; omega)) hv1 hv2
    · have hc2 : c₂.val + 1 < m := by have := c₂.isLt; omega
      exact Finset.disjoint_right.mp (hu.2 c₂.val hc2 a₁ (by omega) (by omega)) hv1 (by simpa using hv2)
    · have hc1 : c₁.val + 1 < m := by have := c₁.isLt; omega
      exact Finset.disjoint_left.mp (hu.2 c₁.val hc1 a₂ (by omega) (by omega)) (by simpa using hv1) hv2
    · exact Finset.disjoint_left.mp (hu.1.2.1 c₁ c₂ (fun h => by have := congrArg Fin.val h; omega)) hv1 hv2
  · intro i hi
    exact ⟨hT's ⟨i, by omega⟩, hT'f ⟨i, by omega⟩⟩
  · intro i hi j hj1 hj2
    rw [Finset.disjoint_left]
    intro v hvT hvW
    have hv' := hT'v ⟨i, by omega⟩ hvT
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv'
    have hj_out : (idx j).val < (idx ⟨i, by omega⟩).val ∨ (idx ⟨i + 1, hi⟩).val < (idx j).val := by
      by_cases hlt : j.val < i
      · exact Or.inl (hmono j ⟨i, by omega⟩ hlt)
      · exact Or.inr (hmono ⟨i + 1, hi⟩ j (by dsimp; omega))
    rcases hv' with ⟨a, ⟨ha1, ha2⟩, hva⟩ | ⟨c, ⟨hc1, hc2⟩, hvc⟩
    · exact Finset.disjoint_left.mp
        (hu.1.1 a (idx j) (fun h => by have := congrArg Fin.val h; omega)) hva hvW
    · have hclt : c.val + 1 < m := by have := c.isLt; omega
      exact Finset.disjoint_left.mp
        (hu.2 c.val hclt (idx j) (by omega) (by omega)) (by simpa using hvc) hvW

/-! ### Lemma 4.5: Untangling a Threaded Walkage -/

/-- Size threshold for Lemma 4.5: `wUW(s, u) = s * (u + 1)`. -/
def wUW (s u : ℕ) : ℕ := s * (u + 1)

/-- **Lemma 4.5 (Untangling a Threaded Walkage):**
If `(W, T)` is a threaded walkage of size `w ≥ wUW s u` (`s ≥ 1`, `u ≥ 1`), then `W` contains
either (a) a `2`-cyclic subwalkage of size `s`, or (b) an untangled subwalkage of size `u`. -/
theorem untangle_threaded_walkage {n w s u : ℕ} {G : Digraph n}
    (_hs : 1 ≤ s) (hu : 1 ≤ u) (hw : wUW s u ≤ w)
    {W : Fin w → DWalk G} {T : Fin (w - 1) → DWalk G} (hth : IsThreaded W T) :
    (∃ idx : Fin s → Fin w, Function.Injective idx ∧ IsCCyclic (fun i => W (idx i)) 2) ∨
    (∃ idx : Fin u → Fin w, Function.Injective idx ∧ HasUntangled (fun i => W (idx i))) := by
  -- Define `Useful a b`: ∃ r ∈ [a, b], ∃ closed walk Z with (W r).vset ⊆ Z.vset ⊆ segUnion W T a b
  let Useful (a b : ℕ) : Prop :=
    a < b ∧ b < w ∧
    ∃ (r : Fin w) (Z : DWalk G), a ≤ r.val ∧ r.val ≤ b ∧
      Z.isClosed ∧ (W r).vset ⊆ Z.vset ∧ Z.vset ⊆ segUnion W T a b
  -- Key claim: if no subinterval [i, j] ⊆ [a, b] is Useful, then W[a..b] is untangled!
  have hno_useful_untangled : ∀ (a b : ℕ) (hb : b < w) (hlen : u ≤ b + 1 - a),
      (∀ i j, a ≤ i → j ≤ b → ¬ Useful i j) →
      ∃ idx : Fin u → Fin w, Function.Injective idx ∧ HasUntangled (fun k => W (idx k)) := by
    intro a b hb hlen hno
    let idx : Fin u → Fin w := fun k => ⟨a + k.val, by omega⟩
    let Tsub : Fin (u - 1) → DWalk G := fun k => T ⟨a + k.val, by omega⟩
    refine ⟨idx, fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega),
      ⟨Tsub, ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact hth.1 (idx i) (idx j) (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)))
    · intro i j hij
      exact hth.2.1 _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · intro i hi
      have h1 := hth.2.2 (a + i) (by omega)
      have heq : a + i + 1 = a + (i + 1) := by omega
      exact ⟨h1.1, by simpa [idx, heq] using h1.2⟩
    · intro i hi r hr1 hr2
      rw [Finset.disjoint_left]
      intro v hvT hvW
      let c := a + i
      let r' := a + r.val
      by_cases hrc : r' < c
      · -- Closed walk in [r', c + 1] containing W (r' + 1)!
        apply hno r' (c + 1) (by omega) (by omega)
        refine ⟨by omega, by omega, ⟨r' + 1, by omega⟩, ?_⟩
        rcases walk_suffix_from (W ⟨r', by omega⟩) hvW with ⟨p₁, hp₁s, hp₁f, hp₁v⟩
        rcases walk_prefix_to (T ⟨c, by omega⟩) hvT with ⟨p₂, hp₂s, hp₂f, hp₂v⟩
        rcases threadConcat_exists hth (r' + 1) c (by omega) (by omega) with ⟨mid, hmids, hmidf, hmidv⟩
        let w1 := p₁.append (T ⟨r', by omega⟩) (hp₁f.trans (hth.2.2 r' (by omega)).1.symm)
        let w2 := w1.append mid (by rw [DWalk.append_finish, hmids]; exact (hth.2.2 r' (by omega)).2)
        let Z := w2.append p₂ (by rw [DWalk.append_finish, hmidf, hp₂s]; exact (hth.2.2 c (by omega)).1.symm)
        refine ⟨Z, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
        · rw [DWalk.isClosed, DWalk.append_start, DWalk.append_start, DWalk.append_start,
            DWalk.append_finish, hp₁s, hp₂f]
        · intro x hx
          rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv]
          apply Finset.mem_union_left; apply Finset.mem_union_right
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨⟨r' + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩, hx⟩
        · intro x hx
          rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv] at hx
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ((hxp1 | hvTr) | (⟨j, ⟨h1, h2⟩, hvj⟩ | ⟨d, ⟨h1, h2⟩, hvd⟩)) | hxp2
          · exact Or.inl ⟨⟨r', by omega⟩, ⟨le_rfl, by dsimp; omega⟩, hp₁v hxp1⟩
          · exact Or.inr ⟨⟨r', by omega⟩, ⟨le_rfl, by dsimp; omega⟩, hvTr⟩
          · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
          · exact Or.inr ⟨d, ⟨by omega, by omega⟩, hvd⟩
          · exact Or.inr ⟨⟨c, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hp₂v hxp2⟩
      · -- r' > c + 1: closed walk in [c, r'] containing W (c + 1)!
        have hgt : c + 1 < r' := by omega
        apply hno c r' (by omega) (by omega)
        refine ⟨by omega, by omega, ⟨c + 1, by omega⟩, ?_⟩
        rcases walk_suffix_from (T ⟨c, by omega⟩) hvT with ⟨p₁, hp₁s, hp₁f, hp₁v⟩
        rcases walk_prefix_to (W ⟨r', by omega⟩) hvW with ⟨p₂, hp₂s, hp₂f, hp₂v⟩
        rcases threadConcat_exists hth (c + 1) (r' - 1) (by omega) (by omega) with ⟨mid, hmids, hmidf, hmidv⟩
        let w1 := p₁.append mid (hp₁f.trans ((hth.2.2 c (by omega)).2.trans hmids.symm))
        let w2 := w1.append (T ⟨r' - 1, by omega⟩) (by
          rw [DWalk.append_finish, hmidf]
          exact (hth.2.2 (r' - 1) (by omega)).1.symm)
        let Z := w2.append p₂ (by
          rw [DWalk.append_finish, hp₂s]
          have h2 := (hth.2.2 (r' - 1) (by omega)).2
          have heq : (⟨r' - 1 + 1, by omega⟩ : Fin w) = ⟨r', by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [heq] using h2)
        refine ⟨Z, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
        · rw [DWalk.isClosed, DWalk.append_start, DWalk.append_start, DWalk.append_start,
            DWalk.append_finish, hp₁s, hp₂f]
        · intro x hx
          rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv]
          apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨⟨c + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp; omega⟩, hx⟩
        · intro x hx
          rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv] at hx
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ((hxp1 | (⟨j, ⟨h1, h2⟩, hvj⟩ | ⟨d, ⟨h1, h2⟩, hvd⟩)) | hvTr) | hxp2
          · exact Or.inr ⟨⟨c, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, hp₁v hxp1⟩
          · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
          · exact Or.inr ⟨d, ⟨by omega, by omega⟩, hvd⟩
          · exact Or.inr ⟨⟨r' - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hvTr⟩
          · exact Or.inl ⟨⟨r', by omega⟩, ⟨by dsimp; omega, le_rfl⟩, hp₂v hxp2⟩
  -- Greedily peel off disjoint Useful intervals minimizing right endpoint, up to s steps!
  suffices hgreedy : ∀ (k : ℕ) (startIdx : ℕ),
      k * (u + 1) ≤ w - startIdx →
      (∃ (a b : Fin k → ℕ),
        (∀ i, startIdx ≤ a i ∧ Useful (a i) (b i)) ∧
        (∀ i j : Fin k, i.val < j.val → b i < a j)) ∨
      (∃ idx : Fin u → Fin w, Function.Injective idx ∧ HasUntangled (fun i => W (idx i))) by
    rcases hgreedy s 0 (by dsimp [wUW] at hw; omega) with ⟨a, b, hU, hsep⟩ | hunt
    · left
      have hex_each : ∀ i : Fin s, ∃ (r : Fin w) (Z : DWalk G),
          a i ≤ r.val ∧ r.val ≤ b i ∧ Z.isClosed ∧ (W r).vset ⊆ Z.vset ∧
          Z.vset ⊆ segUnion W T (a i) (b i) :=
        fun i => (hU i).2.2.2
      choose idx Z hia hib hZcl hZW hZseg using hex_each
      refine ⟨idx, ?_, Z, fun i => ⟨hZcl i, hZW i⟩, fun v => ?_⟩
      · intro i j heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hsep i j hlt; have := hib i; have := hia j; have := congrArg Fin.val heq; omega
        · have := hsep j i hgt; have := hib j; have := hia i; have := congrArg Fin.val heq; omega
      · -- Congestion ≤ 2: v can belong to at most one W_r (so at most one interval via W)
        -- and at most one T_c (so at most one interval via T)!
        let S_W := Finset.univ.filter (fun i : Fin s =>
          ∃ r : Fin w, a i ≤ r.val ∧ r.val ≤ b i ∧ v ∈ (W r).vset)
        let S_T := Finset.univ.filter (fun i : Fin s =>
          ∃ c : Fin (w - 1), a i ≤ c.val ∧ c.val < b i ∧ v ∈ (T c).vset)
        have hsub : Finset.univ.filter (fun i : Fin s => v ∈ (Z i).vset) ⊆ S_W ∪ S_T := by
          intro i hi
          have hv := hZseg i (Finset.mem_filter.mp hi).2
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at hv
          rcases hv with ⟨r, ⟨h1, h2⟩, hvW⟩ | ⟨c, ⟨h1, h2⟩, hvT⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h1, h2, hvW⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, h1, h2, hvT⟩)
        have hSW1 : S_W.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨r₁, h1a, h1b, hv1⟩
          rcases (Finset.mem_filter.mp hj).2 with ⟨r₂, h2a, h2b, hv2⟩
          by_contra hne
          have hrne : r₁ ≠ r₂ := by
            intro hr; have hval := congrArg Fin.val hr
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := hsep i j hlt; omega
            · have := hsep j i hgt; omega
          exact Finset.disjoint_left.mp (hth.1 r₁ r₂ hrne) hv1 hv2
        have hST1 : S_T.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨c₁, h1a, h1b, hv1⟩
          rcases (Finset.mem_filter.mp hj).2 with ⟨c₂, h2a, h2b, hv2⟩
          by_contra hne
          have hcne : c₁ ≠ c₂ := by
            intro hc; have hval := congrArg Fin.val hc
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := hsep i j hlt; omega
            · have := hsep j i hgt; omega
          exact Finset.disjoint_left.mp (hth.2.1 c₁ c₂ hcne) hv1 hv2
        have hcu := Finset.card_union_le S_W S_T
        have hcle := Finset.card_le_card hsub
        omega
    · exact Or.inr hunt
  intro k
  induction k with
  | zero =>
    intro _ _
    left
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro startIdx hrem
    -- Look for a Useful interval [a₀, b₀] with startIdx ≤ a₀ and b₀ < startIdx + u + 1 (Wait: if none with b₀ < startIdx + u, then [startIdx, startIdx + u - 1] has NO useful subinterval -> untangled of size u!)
    by_cases hex : ∃ b₀ : ℕ, b₀ < startIdx + u ∧ ∃ a₀ : ℕ, startIdx ≤ a₀ ∧ Useful a₀ b₀
    · let b₀ := Nat.find hex
      have hb₀_spec := Nat.find_spec hex
      rcases hb₀_spec.2 with ⟨a₀, ha₀_ge, hU₀⟩
      have hrem' : k * (u + 1) ≤ w - (b₀ + 1) := by
        have h1 : (k + 1) * (u + 1) = k * (u + 1) + (u + 1) := by rw [Nat.add_mul, Nat.one_mul]
        have hb₀_lt : b₀ < startIdx + u := hb₀_spec.1
        omega
      rcases ih (b₀ + 1) hrem' with ⟨a', b', hU', hsep'⟩ | hunt
      · left
        refine ⟨Fin.cons a₀ a', Fin.cons b₀ b', ?_, ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨ha₀_ge, hU₀⟩
          | succ i => exact ⟨by dsimp [Fin.cons]; have := (hU' i).1; have := hU₀.1; omega, (hU' i).2⟩
        · intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j => exact lt_of_lt_of_le (Nat.lt_succ_self b₀) (hU' j).1
          | succ i =>
            cases j using Fin.cases with
            | zero => simp at hij
            | succ j => exact hsep' i j (by simpa using hij)
      · exact Or.inr hunt
    · right
      push Not at hex
      have hbu : startIdx + u - 1 < w := by
        have h1 : (k + 1) * (u + 1) = k * (u + 1) + (u + 1) := by rw [Nat.add_mul, Nat.one_mul]
        omega
      exact hno_useful_untangled startIdx (startIdx + u - 1) hbu (by omega)
        (fun i j hi hj => hex j (by omega) i hi)

/-! ### Lemma 4.6: Decluttering a `c`-Cyclic Walkage -/

/-- Size threshold for Lemma 4.6: `wCW(t, s) = s * dCM(t)`. -/
def wCW (t s : ℕ) : ℕ := s * UGraph.dCM t

/-- **Lemma 4.6 (Decluttering a `c`-Cyclic Walkage):**
If `W` is a `c`-cyclic walkage of size `w ≥ wCW t s` (`t ≥ 1`) meeting `A`, then either
(a) `G` contains a strong bramble of size `t` and congestion `≤ c` whose bags all meet `A`, or
(b) `W` contains a cyclic (`1`-cyclic) subwalkage of size `s`. -/
theorem declutter_c_cyclic {n w t s c : ℕ} {G : Digraph n} (ht : 1 ≤ t)
    (hw : wCW t s ≤ w) (A : Finset (Fin n)) {W : Fin w → DWalk G}
    (hmeet : MeetsA A W) (hcyc : IsCCyclic W c) :
    (∃ B : StrongBramble G t, B.congestionLe c ∧ ∀ r : Fin t, ((B.bag r).verts ∩ A).Nonempty) ∨
    (∃ idx : Fin s → Fin w, Function.Injective idx ∧ IsCyclic (fun i => W (idx i))) := by
  rcases hcyc with ⟨Z, hZ, hcong⟩
  have hZmeet : ∀ i, ((Z i).vset ∩ A).Nonempty := fun i => by
    rcases hmeet i with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    exact ⟨a, Finset.mem_inter.mpr ⟨(hZ i).2 ha.1, ha.2⟩⟩
  by_cases hdense : (walkInterGraph Z).HasMinDeg (UGraph.dCM t)
  · left
    exact dense_closed_walks_to_bramble ht A Z (fun i => (hZ i).1) hcong hZmeet hdense
  · right
    have hdpos : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    rcases UGraph.greedy_indep_of_not_hasMinDegIn (walkInterGraph Z) hdpos hdense with
      ⟨I, _, hIind, hIcard⟩
    have hs_le : s ≤ I.card := by
      have h1 : s * UGraph.dCM t ≤ UGraph.dCM t * I.card := by
        have : (Finset.univ : Finset (Fin w)).card = w := by simp
        dsimp [wCW] at hw; omega
      have h2 : UGraph.dCM t * s ≤ UGraph.dCM t * I.card := by rw [Nat.mul_comm]; exact h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq hs_le
    let e : Fin s ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
    refine ⟨fun i => (e i).val, fun i j heq => e.injective (Subtype.ext heq), ?_⟩
    refine ⟨fun i => Z (e i).val, fun i j hij => ?_, fun i => hZ (e i).val⟩
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hnotadj := hIind (e i).val (hsub (e i).property) (e j).val (hsub (e j).property)
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne_int
    exact hnotadj ⟨hne, hne_int⟩

/-! ### Lemma 4.7: Bowtie Lemma (Dense Intersection of Structured Walkages) -/

/-- Bipartite intersection graph on `Fin a ⊕ Fin b` between walk families `W` and `S`. -/
def bipWalkInterGraph {n a b : ℕ} {G : Digraph n} (W : Fin a → DWalk G) (S : Fin b → DWalk G) :
    UGraph (Fin a ⊕ Fin b) where
  adj x y := match x, y with
    | Sum.inl i, Sum.inr j => ((W i).vset ∩ (S j).vset).Nonempty
    | Sum.inr j, Sum.inl i => ((W i).vset ∩ (S j).vset).Nonempty
    | _, _ => False
  symm x y h := by cases x <;> cases y <;> exact h
  loopless x h := by cases x <;> exact h

/-- Degeneracy threshold for Lemma 4.7: `dCE(t, s) = dP(wCW(t, s), 3)`. -/
def dCE (t s : ℕ) : ℕ := dP (wCW t s) 3

/-- **Lemma 4.7 (Bowtie Lemma):**
Let `W` be an untangled walkage meeting `A` and `S` be a structured walkage (cyclic or untangled).
If `bipWalkInterGraph W S` has a non-empty subgraph of minimum degree `≥ dCE t s` (`t ≥ 1, s ≥ 1`),
then either:
(a) `G` contains a strong bramble of size `t` and congestion `≤ 2` whose bags all meet `A`; or
(b) there is a closed walkage `Z : Fin s → DWalk G` and injective maps `idxW : Fin s → Fin a`,
`idxS : Fin s → Fin b` such that `(W (idxW i)).vset ⊆ (Z i).vset` and
`(S (idxS i)).vset ⊆ (Z i).vset` for every `i : Fin s`. -/
theorem bowtie_lemma {n a b t s : ℕ} {G : Digraph n} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (A : Finset (Fin n)) {W : Fin a → DWalk G} {S : Fin b → DWalk G}
    (hWunt : HasUntangled W) (hWmeet : MeetsA A W) (hSstr : IsStructured S)
    (hdense : (bipWalkInterGraph W S).HasMinDeg (dCE t s)) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ r : Fin t, ((B.bag r).verts ∩ A).Nonempty) ∨
    (∃ (Z : Fin s → DWalk G) (idxW : Fin s → Fin a) (idxS : Fin s → Fin b),
      IsWalkage Z ∧ Function.Injective idxW ∧ Function.Injective idxS ∧
      ∀ i : Fin s, (Z i).isClosed ∧ (W (idxW i)).vset ⊆ (Z i).vset ∧ (S (idxS i)).vset ⊆ (Z i).vset) := by
  rcases hWunt with ⟨TW, hTW⟩
  let q := wCW t s
  have hq : 1 ≤ q := by
    have : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    dsimp [q, wCW]; nlinarith
  rcases hdense with ⟨Vsub, _, hVne, hVdeg⟩
  let SX : Finset (Fin a) := Finset.univ.filter (fun i => Sum.inl i ∈ Vsub)
  let SY : Finset (Fin b) := Finset.univ.filter (fun j => Sum.inr j ∈ Vsub)
  have hE_ex : ∃ E : Fin a → Fin b → Prop, ∀ i j, E i j ↔ ((W i).vset ∩ (S j).vset).Nonempty :=
    ⟨fun i j => ((W i).vset ∩ (S j).vset).Nonempty, fun _ _ => Iff.rfl⟩
  rcases hE_ex with ⟨E, hE⟩
  have hSXY_ne : SX.Nonempty ∨ SY.Nonempty := by
    rcases hVne with ⟨x, hx⟩
    cases x with
    | inl i => exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    | inr j => exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hdegX : ∀ i ∈ SX, dP q 3 ≤ (SY.filter (fun j => E i j)).card := by
    intro i hi
    have h1 := hVdeg (Sum.inl i) (Finset.mem_filter.mp hi).2
    have hbij : (Vsub.filter (fun y => (bipWalkInterGraph W S).adj (Sum.inl i) y)).card =
        (SY.filter (fun j => E i j)).card := by
      refine Finset.card_bij (fun y hy => match y with | Sum.inr j => j | Sum.inl _ => ⟨0, by
          have : False := (Finset.mem_filter.mp hy).2; exact this.elim⟩) ?_ ?_ ?_
      · intro y hy
        cases y with
        | inl _ => exact ((Finset.mem_filter.mp hy).2).elim
        | inr j =>
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩, (hE i j).mpr hy.2⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        cases y₁ with
        | inl _ => exact ((Finset.mem_filter.mp hy₁).2).elim
        | inr j₁ =>
          cases y₂ with
          | inl _ => exact ((Finset.mem_filter.mp hy₂).2).elim
          | inr j₂ => exact congrArg Sum.inr heq
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj.1).2, (hE i j).mp hj.2⟩, rfl⟩
    dsimp [UGraph.degIn, dCE] at h1; dsimp [q]; omega
  have hdegY : ∀ j ∈ SY, dP q 3 ≤ (SX.filter (fun i => E i j)).card := by
    intro j hj
    have h1 := hVdeg (Sum.inr j) (Finset.mem_filter.mp hj).2
    have hbij : (Vsub.filter (fun x => (bipWalkInterGraph W S).adj (Sum.inr j) x)).card =
        (SX.filter (fun i => E i j)).card := by
      refine Finset.card_bij (fun x hx => match x with | Sum.inl i => i | Sum.inr _ => ⟨0, by
          have : False := (Finset.mem_filter.mp hx).2; exact this.elim⟩) ?_ ?_ ?_
      · intro x hx
        cases x with
        | inr _ => exact ((Finset.mem_filter.mp hx).2).elim
        | inl i =>
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, (hE i j).mpr hx.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        cases x₁ with
        | inr _ => exact ((Finset.mem_filter.mp hx₁).2).elim
        | inl i₁ =>
          cases x₂ with
          | inr _ => exact ((Finset.mem_filter.mp hx₂).2).elim
          | inl i₂ => exact congrArg Sum.inl heq
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi.1).2, (hE i j).mp hi.2⟩, rfl⟩
    dsimp [UGraph.degIn, dCE] at h1; dsimp [q]; omega
  -- Apply Bipartite Segment Partitioning Lemma with s = q, r = 3
  rcases bipartite_segment_partition hq (by decide : 1 ≤ 3) E SX SY hSXY_ne hdegX hdegY with
    ⟨I, J, _, hIJ_disj, hIJ_dense⟩
  -- For each r : Fin q, find nonempty sub-bipartite graph H_r ⊆ I r ⊕ J r with min degree ≥ 3!
  have hmin3 : ∀ r : Fin q, ∃ (AX : Finset (Fin a)) (AY : Finset (Fin b)),
      AX ⊆ I r ∧ AY ⊆ J r ∧ AX.Nonempty ∧ AY.Nonempty ∧
      (∀ i ∈ AX, 3 ≤ (AY.filter (fun j => E i j)).card) ∧
      (∀ j ∈ AY, 3 ≤ (AX.filter (fun i => E i j)).card) := by
    intro r
    let H := bipWalkInterGraph W S
    let Vr : Finset (Fin a ⊕ Fin b) := (I r).image Sum.inl ∪ (J r).image Sum.inr
    have hVr_card : Vr.card = (I r).card + (J r).card := by
      have hd : Disjoint ((I r).image Sum.inl) ((J r).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hVr_edge : H.edgeCount2 Vr = 2 * bipEdges E (I r) (J r) := by
      have hd : Disjoint ((I r).image Sum.inl) ((J r).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      unfold UGraph.edgeCount2
      rw [Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h)]
      have h1 : ∑ i ∈ I r, H.degIn Vr (Sum.inl i) = bipEdges E (I r) (J r) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold UGraph.degIn
        refine Finset.card_bij (fun y hy => match y with | Sum.inr j => j | Sum.inl _ => ⟨0, by
            have : False := (Finset.mem_filter.mp hy).2; exact this.elim⟩) ?_ ?_ ?_
        · intro y hy; cases y with
          | inl _ => exact ((Finset.mem_filter.mp hy).2).elim
          | inr j =>
            rw [Finset.mem_filter] at hy ⊢
            rcases Finset.mem_union.mp hy.1 with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨_, _, h⟩; cases h
            · rcases Finset.mem_image.mp hR with ⟨j', hj', h⟩
              cases Sum.inr_injective h; exact ⟨hj', (hE i j).mpr hy.2⟩
        · intro y₁ hy₁ y₂ hy₂ heq; cases y₁ with
          | inl _ => exact ((Finset.mem_filter.mp hy₁).2).elim
          | inr _ => cases y₂ with
            | inl _ => exact ((Finset.mem_filter.mp hy₂).2).elim
            | inr _ => exact congrArg Sum.inr heq
        · intro j hj; rw [Finset.mem_filter] at hj
          exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj.1), (hE i j).mp hj.2⟩, rfl⟩
      have h2 : ∑ j ∈ J r, H.degIn Vr (Sum.inr j) = bipEdges E (I r) (J r) := by
        rw [bipEdges_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold UGraph.degIn
        refine Finset.card_bij (fun x hx => match x with | Sum.inl i => i | Sum.inr _ => ⟨0, by
            have : False := (Finset.mem_filter.mp hx).2; exact this.elim⟩) ?_ ?_ ?_
        · intro x hx; cases x with
          | inr _ => exact ((Finset.mem_filter.mp hx).2).elim
          | inl i =>
            rw [Finset.mem_filter] at hx ⊢
            rcases Finset.mem_union.mp hx.1 with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨i', hi', h⟩
              cases Sum.inl_injective h; exact ⟨hi', (hE i j).mpr hx.2⟩
            · rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
        · intro x₁ hx₁ x₂ hx₂ heq; cases x₁ with
          | inr _ => exact ((Finset.mem_filter.mp hx₁).2).elim
          | inl _ => cases x₂ with
            | inr _ => exact ((Finset.mem_filter.mp hx₂).2).elim
            | inl _ => exact congrArg Sum.inl heq
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi.1), (hE i j).mp hi.2⟩, rfl⟩
      omega
    have hVr_ne : Vr.Nonempty := by
      rcases (hIJ_dense r).1 with ⟨i, hi⟩
      exact ⟨Sum.inl i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
    have havg : 5 * Vr.card ≤ H.edgeCount2 Vr := by
      have h3 := (hIJ_dense r).2.2; omega
    rcases UGraph.avg_deg_to_min_deg H (by decide : 1 ≤ 5) hVr_ne havg with ⟨Tr, hTrsub, hTrne, hTrdeg⟩
    let AX := (I r).filter (fun i => Sum.inl i ∈ Tr)
    let AY := (J r).filter (fun j => Sum.inr j ∈ Tr)
    have hdegAX : ∀ i ∈ AX, 3 ≤ (AY.filter (fun j => E i j)).card := by
      intro i hi
      have h1 := hTrdeg (Sum.inl i) (Finset.mem_filter.mp hi).2
      have hbij : (Tr.filter (fun y => H.adj (Sum.inl i) y)).card = (AY.filter (fun j => E i j)).card := by
        refine Finset.card_bij (fun y hy => match y with | Sum.inr j => j | Sum.inl _ => ⟨0, by
            have : False := (Finset.mem_filter.mp hy).2; exact this.elim⟩) ?_ ?_ ?_
        · intro y hy; cases y with
          | inl _ => exact ((Finset.mem_filter.mp hy).2).elim
          | inr j =>
            rw [Finset.mem_filter] at hy ⊢
            have hjJr : j ∈ J r := by
              rcases Finset.mem_union.mp (hTrsub hy.1) with hL | hR
              · rcases Finset.mem_image.mp hL with ⟨_, _, h⟩; cases h
              · rcases Finset.mem_image.mp hR with ⟨j', hj', h⟩; cases Sum.inr_injective h; exact hj'
            exact ⟨Finset.mem_filter.mpr ⟨hjJr, hy.1⟩, (hE i j).mpr hy.2⟩
        · intro y₁ hy₁ y₂ hy₂ heq; cases y₁ with
          | inl _ => exact ((Finset.mem_filter.mp hy₁).2).elim
          | inr _ => cases y₂ with
            | inl _ => exact ((Finset.mem_filter.mp hy₂).2).elim
            | inr _ => exact congrArg Sum.inr heq
        · intro j hj; rw [Finset.mem_filter] at hj
          exact ⟨Sum.inr j, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj.1).2, (hE i j).mp hj.2⟩, rfl⟩
      dsimp [UGraph.degIn] at h1; omega
    have hdegAY : ∀ j ∈ AY, 3 ≤ (AX.filter (fun i => E i j)).card := by
      intro j hj
      have h1 := hTrdeg (Sum.inr j) (Finset.mem_filter.mp hj).2
      have hbij : (Tr.filter (fun x => H.adj (Sum.inr j) x)).card = (AX.filter (fun i => E i j)).card := by
        refine Finset.card_bij (fun x hx => match x with | Sum.inl i => i | Sum.inr _ => ⟨0, by
            have : False := (Finset.mem_filter.mp hx).2; exact this.elim⟩) ?_ ?_ ?_
        · intro x hx; cases x with
          | inr _ => exact ((Finset.mem_filter.mp hx).2).elim
          | inl i =>
            rw [Finset.mem_filter] at hx ⊢
            have hiIr : i ∈ I r := by
              rcases Finset.mem_union.mp (hTrsub hx.1) with hL | hR
              · rcases Finset.mem_image.mp hL with ⟨i', hi', h⟩; cases Sum.inl_injective h; exact hi'
              · rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
            exact ⟨Finset.mem_filter.mpr ⟨hiIr, hx.1⟩, (hE i j).mpr hx.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq; cases x₁ with
          | inr _ => exact ((Finset.mem_filter.mp hx₁).2).elim
          | inl _ => cases x₂ with
            | inr _ => exact ((Finset.mem_filter.mp hx₂).2).elim
            | inl _ => exact congrArg Sum.inl heq
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi.1).2, (hE i j).mp hi.2⟩, rfl⟩
      dsimp [UGraph.degIn] at h1; omega
    have hAXne : AX.Nonempty := by
      rcases hTrne with ⟨x, hx⟩
      cases x with
      | inl i =>
        have hiIr : i ∈ I r := by
          rcases Finset.mem_union.mp (hTrsub hx) with hL | hR
          · rcases Finset.mem_image.mp hL with ⟨i', hi', h⟩; cases Sum.inl_injective h; exact hi'
          · rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
        exact ⟨i, Finset.mem_filter.mpr ⟨hiIr, hx⟩⟩
      | inr j =>
        have hjJr : j ∈ J r := by
          rcases Finset.mem_union.mp (hTrsub hx) with hL | hR
          · rcases Finset.mem_image.mp hL with ⟨_, _, h⟩; cases h
          · rcases Finset.mem_image.mp hR with ⟨j', hj', h⟩; cases Sum.inr_injective h; exact hj'
        have h3 := hdegAY j (Finset.mem_filter.mpr ⟨hjJr, hx⟩)
        rcases Finset.card_pos.mp (by omega : 0 < (AX.filter (fun i => E i j)).card) with ⟨i, hi⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1⟩
    have hAYne : AY.Nonempty := by
      rcases hAXne with ⟨i, hi⟩
      have h3 := hdegAX i hi
      rcases Finset.card_pos.mp (by omega : 0 < (AY.filter (fun j => E i j)).card) with ⟨j, hj⟩
      exact ⟨j, (Finset.mem_filter.mp hj).1⟩
    exact ⟨AX, AY, Finset.filter_subset _ _, Finset.filter_subset _ _, hAXne, hAYne, hdegAX, hdegAY⟩
  -- Helper: from a set of size ≥ 3 in Fin m, pick 3 elements x₁ < x₂ < x₃!
  have hpick3 : ∀ {m : ℕ} (F : Finset (Fin m)), 3 ≤ F.card →
      ∃ x₁ x₂ x₃ : Fin m, x₁ ∈ F ∧ x₂ ∈ F ∧ x₃ ∈ F ∧ x₁.val < x₂.val ∧ x₂.val < x₃.val := by
    intro m F hF
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let x₁ := F.min' hne
    have hx₁ : x₁ ∈ F := Finset.min'_mem F hne
    let F' := F.erase x₁
    have hne' : F'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₁]; omega)
    let x₂ := F'.min' hne'
    have hx₂' : x₂ ∈ F' := Finset.min'_mem F' hne'
    have hx₂ : x₂ ∈ F := Finset.mem_of_mem_erase hx₂'
    let F'' := F'.erase x₂
    have hne'' : F''.Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx₂', Finset.card_erase_of_mem hx₁]; omega)
    let x₃ := F''.min' hne''
    have hx₃'' : x₃ ∈ F'' := Finset.min'_mem F'' hne''
    have hx₃' : x₃ ∈ F' := Finset.mem_of_mem_erase hx₃''
    have hx₃ : x₃ ∈ F := Finset.mem_of_mem_erase hx₃'
    have h12 : x₁.val < x₂.val :=
      lt_of_le_of_ne (Finset.min'_le F x₂ hx₂) (Fin.val_ne_of_ne (Ne.symm (Finset.mem_erase.mp hx₂').1))
    have h23 : x₂.val < x₃.val :=
      lt_of_le_of_ne (Finset.min'_le F' x₃ hx₃') (Fin.val_ne_of_ne (Ne.symm (Finset.mem_erase.mp hx₃'').1))
    exact ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h23⟩
  -- Helper: given untangled (U, TU) and i₁ < i₂ < i₃ with u ∈ U i₁, v ∈ U i₃,
  -- build walk from u to v inside segUnion U TU i₁ i₃ containing (U i₂).vset!
  have hunt_bridge : ∀ {m : ℕ} {U : Fin m → DWalk G} {TU : Fin (m - 1) → DWalk G}
      (hU : IsUntangled U TU) {i₁ i₂ i₃ : Fin m} (h12 : i₁.val < i₂.val) (h23 : i₂.val < i₃.val)
      {u v : Fin n} (hu : u ∈ (U i₁).vset) (hv : v ∈ (U i₃).vset),
      ∃ p : DWalk G, p.start = u ∧ p.finish = v ∧
        (U i₂).vset ⊆ p.vset ∧ p.vset ⊆ segUnion U TU i₁.val i₃.val := by
    intro m U TU hU i₁ i₂ i₃ h12 h23 u v hu hv
    rcases walk_suffix_from (U i₁) hu with ⟨p₁, hp₁s, hp₁f, hp₁v⟩
    rcases walk_prefix_to (U i₃) hv with ⟨p₂, hp₂s, hp₂f, hp₂v⟩
    rcases threadConcat_exists hU.1 (i₁.val + 1) (i₃.val - 1) (by omega) (by omega) with
      ⟨mid, hmids, hmidf, hmidv⟩
    let w1 := p₁.append (TU ⟨i₁.val, by omega⟩) (hp₁f.trans (hU.1.2.2 i₁.val (by omega)).1.symm)
    let w2 := w1.append mid (by rw [DWalk.append_finish, hmids]; exact (hU.1.2.2 i₁.val (by omega)).2)
    let w3 := w2.append (TU ⟨i₃.val - 1, by omega⟩) (by
      rw [DWalk.append_finish, hmidf]; exact (hU.1.2.2 (i₃.val - 1) (by omega)).1.symm)
    let p := w3.append p₂ (by
      rw [DWalk.append_finish, hp₂s]
      have h2 := (hU.1.2.2 (i₃.val - 1) (by omega)).2
      have heq : (⟨i₃.val - 1 + 1, by omega⟩ : Fin m) = i₃ := Fin.ext (by dsimp; omega)
      simpa [heq] using h2)
    refine ⟨p, by rw [DWalk.append_start, DWalk.append_start, DWalk.append_start, DWalk.append_start, hp₁s],
      by rw [DWalk.append_finish, hp₂f], ?_, ?_⟩
    · intro x hx
      rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv]
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, hx⟩
    · intro x hx
      rw [DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, DWalk.append_vset, hmidv] at hx
      simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      rcases hx with (((hxp1 | hvT1) | (⟨j, ⟨h1, h2⟩, hvj⟩ | ⟨c, ⟨h1, h2⟩, hvc⟩)) | hvT2) | hxp2
      · exact Or.inl ⟨i₁, ⟨le_rfl, by omega⟩, hp₁v hxp1⟩
      · exact Or.inr ⟨⟨i₁.val, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, hvT1⟩
      · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
      · exact Or.inr ⟨c, ⟨by omega, by omega⟩, hvc⟩
      · exact Or.inr ⟨⟨i₃.val - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hvT2⟩
      · exact Or.inl ⟨i₃, ⟨by omega, le_rfl⟩, hp₂v hxp2⟩
  -- Construct q closed walks C_r of congestion ≤ 2, each covering W (wIdx r) and S (sIdx r)
  have hbowtie : ∃ (C : Fin q → DWalk G) (wIdx : Fin q → Fin a) (sIdx : Fin q → Fin b),
      Function.Injective wIdx ∧ Function.Injective sIdx ∧
      (∀ r, (C r).isClosed ∧ (W (wIdx r)).vset ⊆ (C r).vset ∧ (S (sIdx r)).vset ⊆ (C r).vset) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun r : Fin q => v ∈ (C r).vset)).card ≤ 2) := by
    rcases hSstr with ⟨ZS, hZSwalk, hZS⟩ | ⟨TS, hTS⟩
    · -- Case 2: S is cyclic (witnessed by closed walkage ZS)
      have hpiece : ∀ r : Fin q, ∃ (cW : DWalk G) (cS : DWalk G) (wi : Fin a) (si : Fin b),
          wi ∈ I r ∧ si ∈ J r ∧
          cW.finish = cS.start ∧ cS.finish = cW.start ∧
          (W wi).vset ⊆ cW.vset ∧ cW.vset ⊆ segUnion W TW ((I r).min' (hIJ_dense r).1).val ((I r).max' (hIJ_dense r).1).val ∧
          (S si).vset ⊆ cS.vset ∧ cS.vset = (ZS si).vset := by
        intro r
        rcases hmin3 r with ⟨AX, AY, hAXsub, hAYsub, _, hAYne, _, hAYdeg⟩
        rcases hAYne with ⟨si, hsi⟩
        rcases hpick3 (AX.filter (fun i => E i si)) (hAYdeg si hsi) with
          ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h23⟩
        have hi₁I : i₁ ∈ I r := hAXsub (Finset.mem_filter.mp hi₁).1
        have hi₂I : i₂ ∈ I r := hAXsub (Finset.mem_filter.mp hi₂).1
        have hi₃I : i₃ ∈ I r := hAXsub (Finset.mem_filter.mp hi₃).1
        rcases (hE _ _).mp (Finset.mem_filter.mp hi₁).2 with ⟨u, hu⟩
        rcases (hE _ _).mp (Finset.mem_filter.mp hi₃).2 with ⟨v, hv⟩
        rw [Finset.mem_inter] at hu hv
        rcases hunt_bridge hTW h12 h23 hu.1 hv.1 with ⟨cW, hcWs, hcWf, hcW2, hcWseg⟩
        rcases closed_walk_cover_between (ZS si) (hZS si).1 ((hZS si).2 hv.2) ((hZS si).2 hu.2) with
          ⟨cS, hcSs, hcSf, hcSv⟩
        refine ⟨cW, cS, i₂, si, hi₂I, hAYsub hsi, hcWf.trans hcSs.symm, hcSf.trans hcWs.symm,
          hcW2, ?_, ?_, hcSv⟩
        · intro x hx
          have h1 := hcWseg hx
          have hmin : ((I r).min' (hIJ_dense r).1).val ≤ i₁.val := Finset.min'_le (I r) i₁ hi₁I
          have hmax : i₃.val ≤ ((I r).max' (hIJ_dense r).1).val := Finset.le_max' (I r) i₃ hi₃I
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at h1 ⊢
          rcases h1 with ⟨j, ⟨ha1, hb1⟩, hvj⟩ | ⟨c, ⟨ha1, hb1⟩, hvc⟩
          · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
          · exact Or.inr ⟨c, ⟨by omega, by omega⟩, hvc⟩
        · rw [hcSv]; exact (hZS si).2
      choose cW cS wIdx sIdx hwMem hsMem hjoin1 hjoin2 hwSub hwSeg hsSub hsEq using hpiece
      have hwInj : Function.Injective wIdx := by
        intro r₁ r₂ heq; by_contra hne
        rcases (hIJ_disj r₁ r₂ hne).1 with hlt | hgt
        · have := hlt _ (hwMem r₁) _ (hwMem r₂); rw [heq] at this; omega
        · have := hgt _ (hwMem r₁) _ (hwMem r₂); rw [heq] at this; omega
      have hsInj : Function.Injective sIdx := by
        intro r₁ r₂ heq; by_contra hne
        rcases (hIJ_disj r₁ r₂ hne).2 with hlt | hgt
        · have := hlt _ (hsMem r₁) _ (hsMem r₂); rw [heq] at this; omega
        · have := hgt _ (hsMem r₁) _ (hsMem r₂); rw [heq] at this; omega
      have hcW_disj : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → Disjoint (cW r₁).vset (cW r₂).vset := by
        intro r₁ r₂ hne
        apply Finset.disjoint_of_subset_left (hwSeg r₁)
        apply Finset.disjoint_of_subset_right (hwSeg r₂)
        rcases (hIJ_disj r₁ r₂ hne).1 with hlt | hgt
        · exact untangled_segUnion_disjoint hTW
            (hlt _ (Finset.max'_mem (I r₁) (hIJ_dense r₁).1) _ (Finset.min'_mem (I r₂) (hIJ_dense r₂).1))
        · exact (untangled_segUnion_disjoint hTW
            (hgt _ (Finset.min'_mem (I r₁) (hIJ_dense r₁).1) _ (Finset.max'_mem (I r₂) (hIJ_dense r₂).1))).symm
      have hcS_disj : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → Disjoint (cS r₁).vset (cS r₂).vset := by
        intro r₁ r₂ hne
        rw [hsEq r₁, hsEq r₂]
        exact hZSwalk (sIdx r₁) (sIdx r₂) (fun h => hne (hsInj h))
      refine ⟨fun r => (cW r).append (cS r) (hjoin1 r), wIdx, sIdx, hwInj, hsInj, fun r => ?_, fun v => ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish]; exact (hjoin2 r).symm
        · rw [DWalk.append_vset]; exact Finset.Subset.trans (hwSub r) Finset.subset_union_left
        · rw [DWalk.append_vset]; exact Finset.Subset.trans (hsSub r) Finset.subset_union_right
      · let S1 := Finset.univ.filter (fun r : Fin q => v ∈ (cW r).vset)
        let S2 := Finset.univ.filter (fun r : Fin q => v ∈ (cS r).vset)
        have hsub : Finset.univ.filter (fun r : Fin q => v ∈ ((cW r).append (cS r) (hjoin1 r)).vset) ⊆
            S1 ∪ S2 := by
          intro r hr; rw [Finset.mem_filter, DWalk.append_vset] at hr
          rcases Finset.mem_union.mp hr.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        have h1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
          by_contra hne; exact Finset.disjoint_left.mp (hcW_disj r₁ r₂ hne)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have h2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
          by_contra hne; exact Finset.disjoint_left.mp (hcS_disj r₁ r₂ hne)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hcu := Finset.card_union_le S1 S2
        have hcle := Finset.card_le_card hsub; dsimp only; omega
    · -- Case 1: S is untangled (witnessed by TS)
      have hpiece : ∀ r : Fin q, ∃ (cW : DWalk G) (cS : DWalk G) (wi : Fin a) (si : Fin b),
          wi ∈ I r ∧ si ∈ J r ∧
          cW.finish = cS.start ∧ cS.finish = cW.start ∧
          (W wi).vset ⊆ cW.vset ∧ cW.vset ⊆ segUnion W TW ((I r).min' (hIJ_dense r).1).val ((I r).max' (hIJ_dense r).1).val ∧
          (S si).vset ⊆ cS.vset ∧ cS.vset ⊆ segUnion S TS ((J r).min' (hIJ_dense r).2.1).val ((J r).max' (hIJ_dense r).2.1).val := by
        intro r
        rcases hmin3 r with ⟨AX, AY, hAXsub, hAYsub, _, hAYne, hAXdeg, hAYdeg⟩
        let j₃ := AY.max' hAYne
        have hj₃ : j₃ ∈ AY := Finset.max'_mem AY hAYne
        rcases hpick3 (AX.filter (fun i => E i j₃)) (hAYdeg j₃ hj₃) with
          ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h23⟩
        have hi₃AX : i₃ ∈ AX := (Finset.mem_filter.mp hi₃).1
        -- Pick 2 neighbors j₁ < j₂ of i₃ in AY \ {j₃}
        have hcard_er : 2 ≤ ((AY.filter (fun j => E i₃ j)).erase j₃).card := by
          have h3 := hAXdeg i₃ hi₃AX
          have hle := Finset.card_erase_le (a := j₃) (s := AY.filter (fun j => E i₃ j))
          by_cases hm : j₃ ∈ AY.filter (fun j => E i₃ j)
          · rw [Finset.card_erase_of_mem hm]; omega
          · rw [Finset.erase_eq_of_notMem hm]; omega
        let N3 := (AY.filter (fun j => E i₃ j)).erase j₃
        have hN3_card : 2 ≤ N3.card := hcard_er
        have hN3ne : N3.Nonempty := Finset.card_pos.mp (by omega)
        let j₁ := N3.min' hN3ne
        have hj₁' : j₁ ∈ N3 := Finset.min'_mem N3 hN3ne
        have hN3ne' : (N3.erase j₁).Nonempty := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hj₁']; omega)
        let j₂ := (N3.erase j₁).min' hN3ne'
        have hj₂'' : j₂ ∈ N3.erase j₁ := Finset.min'_mem (N3.erase j₁) hN3ne'
        have hj₂' : j₂ ∈ N3 := Finset.mem_of_mem_erase hj₂''
        have hj₁_lt_j₂ : j₁.val < j₂.val :=
          lt_of_le_of_ne (Finset.min'_le N3 j₂ hj₂') (Fin.val_ne_of_ne (Ne.symm (Finset.mem_erase.mp hj₂'').1))
        have hj₂_lt_j₃ : j₂.val < j₃.val :=
          lt_of_le_of_ne (Finset.le_max' AY j₂ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₂')).1)
            (Fin.val_ne_of_ne (Finset.mem_erase.mp hj₂').1)
        rcases (hE _ _).mp (Finset.mem_filter.mp hi₁).2 with ⟨u, hu⟩
        rcases (hE _ _).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₁')).2 with ⟨v, hv⟩
        rw [Finset.mem_inter] at hu hv
        rcases hunt_bridge hTW h12 h23 hu.1 hv.1 with ⟨cW, hcWs, hcWf, hcW2, hcWseg⟩
        rcases hunt_bridge hTS hj₁_lt_j₂ hj₂_lt_j₃ hv.2 hu.2 with ⟨cS, hcSs, hcSf, hcS2, hcSseg⟩
        refine ⟨cW, cS, i₂, j₂, hAXsub (Finset.mem_filter.mp hi₂).1,
          hAYsub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₂')).1,
          hcWf.trans hcSs.symm, hcSf.trans hcWs.symm, hcW2, ?_, hcS2, ?_⟩
        · intro x hx
          have h1 := hcWseg hx
          have hmin : ((I r).min' (hIJ_dense r).1).val ≤ i₁.val :=
            Finset.min'_le (I r) i₁ (hAXsub (Finset.mem_filter.mp hi₁).1)
          have hmax : i₃.val ≤ ((I r).max' (hIJ_dense r).1).val :=
            Finset.le_max' (I r) i₃ (hAXsub hi₃AX)
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at h1 ⊢
          rcases h1 with ⟨j, ⟨ha1, hb1⟩, hvj⟩ | ⟨c, ⟨ha1, hb1⟩, hvc⟩
          · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
          · exact Or.inr ⟨c, ⟨by omega, by omega⟩, hvc⟩
        · intro x hx
          have h1 := hcSseg hx
          have hmin : ((J r).min' (hIJ_dense r).2.1).val ≤ j₁.val :=
            Finset.min'_le (J r) j₁ (hAYsub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj₁')).1)
          have hmax : j₃.val ≤ ((J r).max' (hIJ_dense r).2.1).val :=
            Finset.le_max' (J r) j₃ (hAYsub hj₃)
          simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at h1 ⊢
          rcases h1 with ⟨j, ⟨ha1, hb1⟩, hvj⟩ | ⟨c, ⟨ha1, hb1⟩, hvc⟩
          · exact Or.inl ⟨j, ⟨by omega, by omega⟩, hvj⟩
          · exact Or.inr ⟨c, ⟨by omega, by omega⟩, hvc⟩
      choose cW cS wIdx sIdx hwMem hsMem hjoin1 hjoin2 hwSub hwSeg hsSub hsSeg using hpiece
      have hwInj : Function.Injective wIdx := by
        intro r₁ r₂ heq; by_contra hne
        rcases (hIJ_disj r₁ r₂ hne).1 with hlt | hgt
        · have := hlt _ (hwMem r₁) _ (hwMem r₂); rw [heq] at this; omega
        · have := hgt _ (hwMem r₁) _ (hwMem r₂); rw [heq] at this; omega
      have hsInj : Function.Injective sIdx := by
        intro r₁ r₂ heq; by_contra hne
        rcases (hIJ_disj r₁ r₂ hne).2 with hlt | hgt
        · have := hlt _ (hsMem r₁) _ (hsMem r₂); rw [heq] at this; omega
        · have := hgt _ (hsMem r₁) _ (hsMem r₂); rw [heq] at this; omega
      have hcW_disj : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → Disjoint (cW r₁).vset (cW r₂).vset := by
        intro r₁ r₂ hne
        apply Finset.disjoint_of_subset_left (hwSeg r₁)
        apply Finset.disjoint_of_subset_right (hwSeg r₂)
        rcases (hIJ_disj r₁ r₂ hne).1 with hlt | hgt
        · exact untangled_segUnion_disjoint hTW
            (hlt _ (Finset.max'_mem (I r₁) (hIJ_dense r₁).1) _ (Finset.min'_mem (I r₂) (hIJ_dense r₂).1))
        · exact (untangled_segUnion_disjoint hTW
            (hgt _ (Finset.min'_mem (I r₁) (hIJ_dense r₁).1) _ (Finset.max'_mem (I r₂) (hIJ_dense r₂).1))).symm
      have hcS_disj : ∀ r₁ r₂ : Fin q, r₁ ≠ r₂ → Disjoint (cS r₁).vset (cS r₂).vset := by
        intro r₁ r₂ hne
        apply Finset.disjoint_of_subset_left (hsSeg r₁)
        apply Finset.disjoint_of_subset_right (hsSeg r₂)
        rcases (hIJ_disj r₁ r₂ hne).2 with hlt | hgt
        · exact untangled_segUnion_disjoint hTS
            (hlt _ (Finset.max'_mem (J r₁) (hIJ_dense r₁).2.1) _ (Finset.min'_mem (J r₂) (hIJ_dense r₂).2.1))
        · exact (untangled_segUnion_disjoint hTS
            (hgt _ (Finset.min'_mem (J r₁) (hIJ_dense r₁).2.1) _ (Finset.max'_mem (J r₂) (hIJ_dense r₂).2.1))).symm
      refine ⟨fun r => (cW r).append (cS r) (hjoin1 r), wIdx, sIdx, hwInj, hsInj, fun r => ?_, fun v => ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish]; exact (hjoin2 r).symm
        · rw [DWalk.append_vset]; exact Finset.Subset.trans (hwSub r) Finset.subset_union_left
        · rw [DWalk.append_vset]; exact Finset.Subset.trans (hsSub r) Finset.subset_union_right
      · let S1 := Finset.univ.filter (fun r : Fin q => v ∈ (cW r).vset)
        let S2 := Finset.univ.filter (fun r : Fin q => v ∈ (cS r).vset)
        have hsub : Finset.univ.filter (fun r : Fin q => v ∈ ((cW r).append (cS r) (hjoin1 r)).vset) ⊆
            S1 ∪ S2 := by
          intro r hr; rw [Finset.mem_filter, DWalk.append_vset] at hr
          rcases Finset.mem_union.mp hr.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        have h1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
          by_contra hne; exact Finset.disjoint_left.mp (hcW_disj r₁ r₂ hne)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have h2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
          by_contra hne; exact Finset.disjoint_left.mp (hcS_disj r₁ r₂ hne)
            (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hcu := Finset.card_union_le S1 S2
        have hcle := Finset.card_le_card hsub; dsimp only; omega
  -- Declutter C (size q = wCW t s, congestion ≤ 2) via Lemma 4.6 logic
  rcases hbowtie with ⟨C, wIdx, sIdx, hwInj, hsInj, hCprop, hCcong⟩
  have hCmeet : ∀ r : Fin q, ((C r).vset ∩ A).Nonempty := fun r => by
    rcases hWmeet (wIdx r) with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    exact ⟨a, Finset.mem_inter.mpr ⟨(hCprop r).2.1 ha.1, ha.2⟩⟩
  by_cases hCdense : (walkInterGraph C).HasMinDeg (UGraph.dCM t)
  · left
    exact dense_closed_walks_to_bramble ht A C (fun r => (hCprop r).1) hCcong hCmeet hCdense
  · right
    have hdpos : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    rcases UGraph.greedy_indep_of_not_hasMinDegIn (walkInterGraph C) hdpos hCdense with
      ⟨Ind, _, hInd, hIndCard⟩
    have hs_le : s ≤ Ind.card := by
      have h1 : s * UGraph.dCM t ≤ UGraph.dCM t * Ind.card := by
        have : (Finset.univ : Finset (Fin q)).card = q := by simp
        dsimp [q, wCW] at *; omega
      have h2 : UGraph.dCM t * s ≤ UGraph.dCM t * Ind.card := by rw [Nat.mul_comm]; exact h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq hs_le
    let e : Fin s ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
    refine ⟨fun i => C (e i).val, fun i => wIdx (e i).val, fun i => sIdx (e i).val,
      fun i j hij => ?_,
      fun i j heq => e.injective (Subtype.ext (hwInj heq)),
      fun i j heq => e.injective (Subtype.ext (hsInj heq)),
      fun i => hCprop (e i).val⟩
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hnotadj := hInd (e i).val (hsub (e i).property) (e j).val (hsub (e j).property)
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne_int
    exact hnotadj ⟨hne, hne_int⟩

/-! ### Lemma 4.8: Structuring a Well-Linked Walkage -/

/-- Size threshold for Lemma 4.8: `wSW(t, s, u) = wCW(t, s) * wUW(wCW(t, s), u) + 1`. -/
def wSW (t s u : ℕ) : ℕ := wCW t s * wUW (wCW t s) u + 1

/-- Helper: cycle decomposition of a bijection `π : Fin w → Fin w`:
either there is an orbit of length `≥ L` (`L ≥ 1`), or there are at least `q` disjoint orbits
whenever `w > (q - 1) * (L - 1)` (in particular `w ≥ q * L`). -/
private theorem perm_long_or_many_orbits {w q L : ℕ} (hL : 1 ≤ L) (hw : q * L ≤ w)
    (π : Equiv.Perm (Fin w)) :
    (∃ x : Fin w, ∀ a b : Fin L, a ≠ b → (π ^ a.val) x ≠ (π ^ b.val) x) ∨
    (∃ reps : Fin q → Fin w,
      ∀ i j : Fin q, i ≠ j → ∀ k : ℕ, (π ^ k) (reps i) ≠ reps j) := by
  -- Orbit of x: O(x) = { (π^k) x : k < w }
  let orb (x : Fin w) : Finset (Fin w) := (Finset.range w).image (fun k => (π ^ k) x)
  have hmem_orb_self : ∀ x, x ∈ orb x := fun x => by
    by_cases hw0 : w = 0
    · exact Fin.elim0 (hw0 ▸ x)
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have horb_inv : ∀ x k, (π ^ k) x ∈ orb x := by
    intro x k
    -- Pigeonhole: sequence k ↦ (π^k) x repeats within w steps, so orbit is periodic!
    have hfin : ∃ d : ℕ, 0 < d ∧ d ≤ w ∧ (π ^ d) x = x := by
      have hcard_lt : (Finset.univ : Finset (Fin w)).card < (Finset.range (w + 1)).card := by simp
      rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (fun k _ => Finset.mem_univ ((π ^ k) x)) with ⟨i, hi, j, hj, hne, heq⟩
      rw [Finset.mem_range] at hi hj
      wlog hlt : i < j generalizing i j
      · exact this j hj i hi hne.symm heq.symm (by omega)
      refine ⟨j - i, by omega, by omega, ?_⟩
      have hpow : π ^ j = π ^ i * π ^ (j - i) := by rw [← pow_add]; congr 1; omega
      have h1 : (π ^ i) ((π ^ (j - i)) x) = (π ^ i) x := by
        simpa [Equiv.Perm.mul_apply, hpow] using heq.symm
      exact (π ^ i).injective h1
    rcases hfin with ⟨d, hdpos, hdle, hpd⟩
    have hmod : (π ^ k) x = (π ^ (k % d)) x := by
      have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
      have hfix : ∀ t, (π ^ (d * t)) x = x := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          have : d * (t + 1) = d * t + d := by ring
          rw [this, pow_add, Equiv.Perm.mul_apply, hpd, iht]
      conv_lhs => rw [hdiv, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hfix (k / d)]
    rw [hmod]
    exact Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt k hdpos) hdle), rfl⟩
  have horb_eq_of_mem : ∀ x y, y ∈ orb x → orb y = orb x := by
    intro x y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    have hsub : orb ((π ^ k) x) ⊆ orb x := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      exact horb_inv x (j + k)
    -- Also x ∈ orb ((π^k) x) because π^d x = x for some d > 0!
    have hx_in : x ∈ orb ((π ^ k) x) := by
      have hfin : ∃ d : ℕ, 0 < d ∧ (π ^ d) x = x := by
        have hcard_lt : (Finset.univ : Finset (Fin w)).card < (Finset.range (w + 1)).card := by simp
        rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (fun t _ => Finset.mem_univ ((π ^ t) x)) with ⟨i, _, j, _, hne, heq⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨j - i, by omega, ?_⟩
          have hpow : π ^ j = π ^ i * π ^ (j - i) := by rw [← pow_add]; congr 1; omega
          exact (π ^ i).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq.symm)
        · refine ⟨i - j, by omega, ?_⟩
          have hpow : π ^ i = π ^ j * π ^ (i - j) := by rw [← pow_add]; congr 1; omega
          exact (π ^ j).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq)
      rcases hfin with ⟨d, hdpos, hpd⟩
      have hfix : ∀ t, (π ^ (d * t)) x = x := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          have : d * (t + 1) = d * t + d := by ring
          rw [this, pow_add, Equiv.Perm.mul_apply, hpd, iht]
      let m := d * (k + 1) - k
      have hmk : m + k = d * (k + 1) := by
        have hle : k ≤ d * (k + 1) := by nlinarith
        omega
      have hx_eq : (π ^ m) ((π ^ k) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, hmk, hfix (k + 1)]
      have h1 : (π ^ m) ((π ^ k) x) ∈ orb ((π ^ k) x) := horb_inv ((π ^ k) x) m
      exact Eq.subst (motive := fun t => t ∈ orb ((π ^ k) x)) hx_eq h1
    apply Finset.Subset.antisymm hsub
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hx_in with ⟨m, _, hm⟩
    have hz' : (π ^ (j + m)) ((π ^ k) x) = (π ^ j) x := by
      rw [pow_add, Equiv.Perm.mul_apply, hm]
    exact hz' ▸ horb_inv ((π ^ k) x) (j + m)
  by_cases hlong : ∃ x : Fin w, L ≤ (orb x).card
  · left
    rcases hlong with ⟨x, hxcard⟩
    refine ⟨x, fun a b hab heq => ?_⟩
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm heq.symm (by have := Fin.val_ne_of_ne hab; omega)
    -- Period d = b.val - a.val < L fixes x, so |orb x| ≤ d < L, contradiction!
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < L := by have := b.isLt; omega
    have hpd : (π ^ d) x = x := by
      have hpow : π ^ b.val = π ^ a.val * π ^ d := by rw [← pow_add]; congr 1; omega
      exact (π ^ a.val).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq.symm)
    have hsub_d : orb x ⊆ (Finset.range d).image (fun k => (π ^ k) x) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      have hdiv : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
      have hfix : ∀ t, (π ^ (d * t)) x = x := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          have : d * (t + 1) = d * t + d := by ring
          rw [this, pow_add, Equiv.Perm.mul_apply, hpd, iht]
      have hm : (π ^ k) x = (π ^ (k % d)) x := by
        conv_lhs => rw [hdiv, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hfix (k / d)]
      rw [hm]
      exact Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd_pos), rfl⟩
    have hle : (orb x).card ≤ d :=
      le_trans (Finset.card_le_card hsub_d) (Finset.card_image_le.trans (by simp))
    omega
  · right
    push Not at hlong
    let orbs : Finset (Finset (Fin w)) := Finset.univ.image orb
    have hcov : (Finset.univ : Finset (Fin w)) ⊆ orbs.biUnion id := by
      intro x _
      exact Finset.mem_biUnion.mpr ⟨orb x, Finset.mem_image_of_mem orb (Finset.mem_univ x), hmem_orb_self x⟩
    have hw_le : w ≤ orbs.card * L := by
      calc w = (Finset.univ : Finset (Fin w)).card := by simp
        _ ≤ (orbs.biUnion id).card := Finset.card_le_card hcov
        _ ≤ ∑ O ∈ orbs, O.card := Finset.card_biUnion_le
        _ ≤ ∑ _O ∈ orbs, L := Finset.sum_le_sum fun O hO => by
            rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩; exact le_of_lt (hlong x)
        _ = orbs.card * L := by simp
    have hq_le : q ≤ orbs.card := Nat.le_of_mul_le_mul_right (le_trans hw hw_le) (by omega)
    obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq hq_le
    let e : Fin q ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
    have hpick : ∀ i : Fin q, ∃ x : Fin w, orb x = (e i).val := fun i => by
      rcases Finset.mem_image.mp (hsub (e i).property) with ⟨x, _, hx⟩; exact ⟨x, hx⟩
    choose reps hreps using hpick
    refine ⟨reps, fun i j hij k heq => ?_⟩
    have hmem : reps j ∈ orb (reps i) := heq ▸ horb_inv (reps i) k
    have horb_eq := horb_eq_of_mem (reps i) (reps j) hmem
    rw [hreps i, hreps j] at horb_eq
    exact hij (e.injective (Subtype.ext horb_eq.symm))

/-- **Lemma 4.8 (Structuring a Well-Linked Walkage):**
If `W` is a walkage of size `w ≥ wSW t s u` (`t ≥ 1, s ≥ 1, u ≥ 1`) meeting `A` such that
`start(W) ∪ end(W)` is well-linked, then either:
(a) `G` contains a strong bramble of size `t` and congestion `≤ 2` whose bags all meet `A`;
(b) `W` contains a cyclic subwalkage of size `s`; or
(c) `W` contains an untangled subwalkage of size `u`. -/
theorem structure_well_linked_walkage {n w t s u : ℕ} {G : Digraph n}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hu : 1 ≤ u) (hw : wSW t s u ≤ w)
    (A : Finset (Fin n)) {W : Fin w → DWalk G}
    (hW : IsWalkage W) (hmeet : MeetsA A W)
    (hwl : IsWellLinked G (Finset.univ.image (fun i => (W i).start) ∪
                           Finset.univ.image (fun i => (W i).finish))) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ r : Fin t, ((B.bag r).verts ∩ A).Nonempty) ∨
    (∃ idx : Fin s → Fin w, Function.Injective idx ∧ IsCyclic (fun i => W (idx i))) ∨
    (∃ idx : Fin u → Fin w, Function.Injective idx ∧ HasUntangled (fun i => W (idx i))) := by
  let Sset := Finset.univ.image (fun i : Fin w => (W i).start)
  let Eset := Finset.univ.image (fun i : Fin w => (W i).finish)
  have hst_inj : Function.Injective (fun i : Fin w => (W i).start) := by
    intro i j heq; dsimp at heq; by_contra hne
    exact Finset.disjoint_left.mp (hW i j hne) (W i).start_mem (heq ▸ (W j).start_mem)
  have hfn_inj : Function.Injective (fun i : Fin w => (W i).finish) := by
    intro i j heq; dsimp at heq; by_contra hne
    exact Finset.disjoint_left.mp (hW i j hne) (W i).finish_mem (heq ▸ (W j).finish_mem)
  have hScard : Sset.card = w := by
    rw [Finset.card_image_of_injective _ hst_inj, Finset.card_univ, Fintype.card_fin]
  have hEcard : Eset.card = w := by
    rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_univ, Fintype.card_fin]
  have hlink := hwl Eset Sset Finset.subset_union_right Finset.subset_union_left (hEcard.trans hScard.symm)
  rw [hEcard] at hlink
  rcases hlink with ⟨L, hL1, hL2⟩
  -- Each L k starts at finish(W (src k)) and ends at start(W (dst k)); both src and dst are bijections Fin w → Fin w!
  have hsrc_ex : ∀ k : Fin w, ∃ i : Fin w, (W i).finish = (L k).start := fun k => by
    rcases Finset.mem_image.mp (hL1 k).2.1 with ⟨i, _, hi⟩; exact ⟨i, hi⟩
  have hdst_ex : ∀ k : Fin w, ∃ j : Fin w, (W j).start = (L k).finish := fun k => by
    rcases Finset.mem_image.mp (hL1 k).2.2 with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  choose src hsrc using hsrc_ex
  choose dst hdst using hdst_ex
  have hsrc_inj : Function.Injective src := by
    intro k₁ k₂ heq; by_contra hne
    exact Finset.disjoint_left.mp (hL2 k₁ k₂ hne) (L k₁).start_mem
      (by rw [← hsrc k₁, heq, hsrc k₂]; exact (L k₂).start_mem)
  have hdst_inj : Function.Injective dst := by
    intro k₁ k₂ heq; by_contra hne
    exact Finset.disjoint_left.mp (hL2 k₁ k₂ hne) (L k₁).finish_mem
      (by rw [← hdst k₁, heq, hdst k₂]; exact (L k₂).finish_mem)
  let eSrc : Fin w ≃ Fin w := Equiv.ofBijective src (Finite.injective_iff_bijective.mp hsrc_inj)
  let eDst : Fin w ≃ Fin w := Equiv.ofBijective dst (Finite.injective_iff_bijective.mp hdst_inj)
  -- Re-index linkage as Tlink i := L (eSrc.symm i), connecting finish(W i) to start(W (π i))
  let Tlink : Fin w → DWalk G := fun i => L (eSrc.symm i)
  let π : Equiv.Perm (Fin w) := eSrc.symm.trans eDst
  have hTlink_walk : IsWalkage Tlink := fun i j hij =>
    hL2 (eSrc.symm i) (eSrc.symm j) (fun h => hij (eSrc.symm.injective h))
  have hTlink_st : ∀ i : Fin w, (Tlink i).start = (W i).finish := fun i => by
    have := (hsrc (eSrc.symm i)).symm
    have h1 : src (eSrc.symm i) = i := eSrc.apply_symm_apply i
    simpa [Tlink, h1] using this
  have hTlink_fn : ∀ i : Fin w, (Tlink i).finish = (W (π i)).start := fun i =>
    (hdst (eSrc.symm i)).symm
  -- Apply permutation orbit dichotomy with s₀ = wCW t s, L₀ = wUW s₀ u
  let s₀ := wCW t s
  let L₀ := wUW s₀ u
  have hs₀_pos : 1 ≤ s₀ := by
    have : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    dsimp [s₀, wCW]; nlinarith
  have hL₀_pos : 1 ≤ L₀ := by dsimp [L₀, wUW]; nlinarith
  rcases perm_long_or_many_orbits (q := s₀) hL₀_pos (by dsimp [s₀, L₀, wSW] at hw ⊢; omega) π with
    ⟨x, hx_long⟩ | ⟨reps, hreps⟩
  · -- Long orbit of length ≥ L₀: build threaded walkage of size L₀ and apply Lemma 4.5!
    let orbIdx : Fin L₀ → Fin w := fun k => (π ^ k.val) x
    have horb_inj : Function.Injective orbIdx := fun a b h => by
      by_contra hne; exact hx_long a b hne h
    let Wsub : Fin L₀ → DWalk G := fun k => W (orbIdx k)
    let Tsub : Fin (L₀ - 1) → DWalk G := fun k => Tlink (orbIdx ⟨k.val, by omega⟩)
    have hth : IsThreaded Wsub Tsub := by
      refine ⟨fun i j hij => hW _ _ (fun h => hij (horb_inj h)),
        fun i j hij => hTlink_walk _ _ (fun h => hij (Fin.ext (by
          have := congrArg Fin.val (horb_inj h); dsimp at this; exact this))),
        fun i hi => ?_⟩
      refine ⟨hTlink_st _, ?_⟩
      rw [hTlink_fn]
      dsimp [Wsub, orbIdx]
      have hpow : (π ^ (i + 1)) x = π ((π ^ i) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hpow]
    rcases untangle_threaded_walkage hs₀_pos hu le_rfl hth with
      ⟨idx', hidx'_inj, h2cyc⟩ | ⟨idx', hidx'_inj, hunt⟩
    · rcases declutter_c_cyclic ht le_rfl A (fun i => hmeet (orbIdx (idx' i))) h2cyc with hB | ⟨idx'', hidx''_inj, hcyc⟩
      · exact Or.inl hB
      · exact Or.inr (Or.inl ⟨fun i => orbIdx (idx' (idx'' i)),
          horb_inj.comp (hidx'_inj.comp hidx''_inj), hcyc⟩)
    · exact Or.inr (Or.inr ⟨fun i => orbIdx (idx' i), horb_inj.comp hidx'_inj, hunt⟩)
  · -- At least s₀ disjoint orbits: each orbit gives a closed walk covering W (reps i), congestion ≤ 2!
    have horb_walk : ∀ r : Fin s₀, ∃ Z : DWalk G,
        Z.isClosed ∧ (W (reps r)).vset ⊆ Z.vset ∧
        ∀ v ∈ Z.vset, ∃ k : ℕ, v ∈ (W ((π ^ k) (reps r))).vset ∨ v ∈ (Tlink ((π ^ k) (reps r))).vset := by
      intro r
      -- Minimal period d ≥ 1 with (π^d) (reps r) = reps r
      have hper_ex : ∃ d : ℕ, 0 < d ∧ (π ^ d) (reps r) = reps r := by
        have hcard_lt : (Finset.univ : Finset (Fin w)).card < (Finset.range (w + 1)).card := by simp
        rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
          (fun k _ => Finset.mem_univ ((π ^ k) (reps r))) with ⟨i, _, j, _, hne, heq⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨j - i, by omega, ?_⟩
          have hpow : π ^ j = π ^ i * π ^ (j - i) := by rw [← pow_add]; congr 1; omega
          exact (π ^ i).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq.symm)
        · refine ⟨i - j, by omega, ?_⟩
          have hpow : π ^ i = π ^ j * π ^ (i - j) := by rw [← pow_add]; congr 1; omega
          exact (π ^ j).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq)
      rcases hper_ex with ⟨d, hdpos, hpd⟩
      -- Walk W(x) · T(x) · W(π x) · T(π x) · ... · W(π^(d-1) x) · T(π^(d-1) x)
      have hchain : ∀ m : ℕ, 1 ≤ m → ∃ p : DWalk G,
          p.start = (W (reps r)).start ∧ p.finish = (W ((π ^ m) (reps r))).start ∧
          (W (reps r)).vset ⊆ p.vset ∧
          ∀ v ∈ p.vset, ∃ k < m, v ∈ (W ((π ^ k) (reps r))).vset ∨ v ∈ (Tlink ((π ^ k) (reps r))).vset := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro _
          cases m with
          | zero =>
            let p := (W (reps r)).append (Tlink (reps r)) (hTlink_st (reps r)).symm
            refine ⟨p, DWalk.append_start _ _ _, by rw [DWalk.append_finish, hTlink_fn]; simp,
              by rw [DWalk.append_vset]; exact Finset.subset_union_left, fun v hv => ?_⟩
            rw [DWalk.append_vset] at hv
            exact ⟨0, Nat.zero_lt_one, by simpa using Finset.mem_union.mp hv⟩
          | succ m =>
            rcases ihm (Nat.succ_pos m) with ⟨p, hps, hpf, hpW, hpv⟩
            let xk := (π ^ (m + 1)) (reps r)
            let p1 := p.append (W xk) hpf
            let p2 := p1.append (Tlink xk) (by rw [DWalk.append_finish]; exact (hTlink_st xk).symm)
            refine ⟨p2, by rw [DWalk.append_start, DWalk.append_start, hps], ?_,
              by rw [DWalk.append_vset, DWalk.append_vset]
                 exact Finset.Subset.trans hpW (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left),
              fun v hv => ?_⟩
            · rw [DWalk.append_finish, hTlink_fn]
              have hpow : (π ^ (m + 2)) (reps r) = π xk := by
                dsimp [xk]; rw [pow_succ', Equiv.Perm.mul_apply]
              rw [hpow]
            · rw [DWalk.append_vset, DWalk.append_vset] at hv
              rcases Finset.mem_union.mp hv with h1 | hT
              · rcases Finset.mem_union.mp h1 with hp' | hW'
                · rcases hpv v hp' with ⟨k, hk, hvk⟩
                  exact ⟨k, by omega, hvk⟩
                · exact ⟨m + 1, by omega, Or.inl hW'⟩
              · exact ⟨m + 1, by omega, Or.inr hT⟩
      rcases hchain d hdpos with ⟨Z, hZs, hZf, hZW, hZv⟩
      refine ⟨Z, ?_, hZW, fun v hv => by rcases hZv v hv with ⟨k, _, h⟩; exact ⟨k, h⟩⟩
      rw [DWalk.isClosed, hZs, hZf, hpd]
    choose Z hZcl hZW hZv using horb_walk
    have h2cyc : IsCCyclic (fun r : Fin s₀ => W (reps r)) 2 := by
      refine ⟨Z, fun r => ⟨hZcl r, hZW r⟩, fun v => ?_⟩
      let SW := Finset.univ.filter (fun r : Fin s₀ => ∃ k : ℕ, v ∈ (W ((π ^ k) (reps r))).vset)
      let ST := Finset.univ.filter (fun r : Fin s₀ => ∃ k : ℕ, v ∈ (Tlink ((π ^ k) (reps r))).vset)
      have hsub : Finset.univ.filter (fun r : Fin s₀ => v ∈ (Z r).vset) ⊆ SW ∪ ST := by
        intro r hr
        rcases hZv r v (Finset.mem_filter.mp hr).2 with ⟨k, hW' | hT'⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hW'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hT'⟩)
      have hSW1 : SW.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨k₁, hv1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨k₂, hv2⟩
        by_contra hne
        have heq_orb : (π ^ k₁) (reps r₁) ≠ (π ^ k₂) (reps r₂) := by
          intro heq
          -- Then reps r₂ = π^(k₁ - k₂) (reps r₁) or symmetric!
          rcases le_total k₁ k₂ with hle | hle
          · have hpow : π ^ k₂ = π ^ k₁ * π ^ (k₂ - k₁) := by rw [← pow_add]; congr 1; omega
            have : (π ^ (k₂ - k₁)) (reps r₂) = reps r₁ :=
              (π ^ k₁).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq.symm)
            exact hreps r₂ r₁ (Ne.symm hne) (k₂ - k₁) this
          · have hpow : π ^ k₁ = π ^ k₂ * π ^ (k₁ - k₂) := by rw [← pow_add]; congr 1; omega
            have : (π ^ (k₁ - k₂)) (reps r₁) = reps r₂ :=
              (π ^ k₂).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq)
            exact hreps r₁ r₂ hne (k₁ - k₂) this
        exact Finset.disjoint_left.mp (hW _ _ heq_orb) hv1 hv2
      have hST1 : ST.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨k₁, hv1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨k₂, hv2⟩
        by_contra hne
        have heq_orb : (π ^ k₁) (reps r₁) ≠ (π ^ k₂) (reps r₂) := by
          intro heq
          rcases le_total k₁ k₂ with hle | hle
          · have hpow : π ^ k₂ = π ^ k₁ * π ^ (k₂ - k₁) := by rw [← pow_add]; congr 1; omega
            have : (π ^ (k₂ - k₁)) (reps r₂) = reps r₁ :=
              (π ^ k₁).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq.symm)
            exact hreps r₂ r₁ (Ne.symm hne) (k₂ - k₁) this
          · have hpow : π ^ k₁ = π ^ k₂ * π ^ (k₁ - k₂) := by rw [← pow_add]; congr 1; omega
            have : (π ^ (k₁ - k₂)) (reps r₁) = reps r₂ :=
              (π ^ k₂).injective (by simpa [Equiv.Perm.mul_apply, hpow] using heq)
            exact hreps r₁ r₂ hne (k₁ - k₂) this
        exact Finset.disjoint_left.mp (hTlink_walk _ _ heq_orb) hv1 hv2
      have hcu := Finset.card_union_le SW ST
      have hcle := Finset.card_le_card hsub; omega
    have hreps_inj : Function.Injective reps := fun i j heq => by
      by_contra hne; exact hreps i j hne 0 heq
    rcases declutter_c_cyclic ht le_rfl A (fun r => hmeet (reps r)) h2cyc with hB | ⟨idx', hidx'_inj, hcyc⟩
    · exact Or.inl hB
    · exact Or.inr (Or.inl ⟨fun i => reps (idx' i), hreps_inj.comp hidx'_inj, hcyc⟩)

end KawarabayashiKreutzer2007

end
