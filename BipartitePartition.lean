module

public import Defs
public import KtMinor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Bipartite Segment Partitioning Lemma (Self-Contained Pure-`ℕ` Version of MMPRS Lemma 15) -/

/-- Number of edges between `X ⊆ Fin a` and `Y ⊆ Fin b` under a bipartite relation `E`. -/
noncomputable def bipEdges {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) (Y : Finset (Fin b)) : ℕ :=
  ∑ x ∈ X, (Y.filter (fun y => E x y)).card

theorem bipEdges_comm {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) (Y : Finset (Fin b)) :
    bipEdges E X Y = ∑ y ∈ Y, (X.filter (fun x => E x y)).card := by
  unfold bipEdges
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

theorem bipEdges_union_left {a b : ℕ} (E : Fin a → Fin b → Prop)
    {X₁ X₂ : Finset (Fin a)} (hdisj : Disjoint X₁ X₂) (Y : Finset (Fin b)) :
    bipEdges E (X₁ ∪ X₂) Y = bipEdges E X₁ Y + bipEdges E X₂ Y :=
  Finset.sum_union hdisj

theorem bipEdges_union_right {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) {Y₁ Y₂ : Finset (Fin b)} (hdisj : Disjoint Y₁ Y₂) :
    bipEdges E X (Y₁ ∪ Y₂) = bipEdges E X Y₁ + bipEdges E X Y₂ := by
  rw [bipEdges_comm, Finset.sum_union hdisj, ← bipEdges_comm, ← bipEdges_comm]

theorem bipEdges_singleton_left_le {a b : ℕ} (E : Fin a → Fin b → Prop)
    (x : Fin a) (Y : Finset (Fin b)) :
    bipEdges E {x} Y ≤ Y.card := by
  simp only [bipEdges, Finset.sum_singleton]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem bipEdges_singleton_right_le {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) (y : Fin b) :
    bipEdges E X {y} ≤ X.card := by
  rw [bipEdges_comm, Finset.sum_singleton]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Helper: split a finite subset `X ⊆ Fin a` at its half-edge-sum pivot `s ∈ X`. -/
private theorem split_half_left {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) (Y : Finset (Fin b)) (hne : 0 < bipEdges E X Y) :
    ∃ s ∈ X,
      let X₁ := X.filter (fun x => x.val < s.val)
      let X₂ := X.filter (fun x => s.val < x.val)
      2 * bipEdges E X₁ Y ≤ bipEdges E X Y ∧
      2 * bipEdges E X₂ Y ≤ bipEdges E X Y ∧
      bipEdges E X₁ Y + bipEdges E {s} Y + bipEdges E X₂ Y = bipEdges E X Y := by
  have hex : ∃ t : ℕ, ∃ s ∈ X, s.val = t ∧
      bipEdges E X Y ≤ 2 * bipEdges E (X.filter (fun x => x.val ≤ s.val)) Y := by
    have hXne : X.Nonempty := by
      by_contra hXe
      rw [Finset.not_nonempty_iff_eq_empty] at hXe
      rw [hXe] at hne; simp [bipEdges] at hne
    let smax := X.max' hXne
    have hsmax_mem := Finset.max'_mem X hXne
    refine ⟨smax.val, smax, hsmax_mem, rfl, ?_⟩
    have hfilt : X.filter (fun x => x.val ≤ smax.val) = X := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; exact Finset.le_max' X x hx
    rw [hfilt]; omega
  let t₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨s, hsX, hsval, hge⟩
  let X₁ := X.filter (fun x => x.val < s.val)
  let X₂ := X.filter (fun x => s.val < x.val)
  have hpart_le : X.filter (fun x => x.val ≤ s.val) = X₁ ∪ {s} := by
    ext x; simp only [X₁, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hxX, hle⟩
      by_cases hlt : x.val < s.val
      · exact Or.inl ⟨hxX, hlt⟩
      · right; exact Fin.ext (by omega)
    · rintro (⟨hxX, hlt⟩ | rfl)
      · exact ⟨hxX, le_of_lt hlt⟩
      · exact ⟨hsX, le_rfl⟩
  have hdisj1s : Disjoint X₁ {s} := by
    rw [Finset.disjoint_singleton_right]
    simp [X₁]
  have hpart_all : X = (X₁ ∪ {s}) ∪ X₂ := by
    ext x; simp only [X₁, X₂, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hxX
      rcases lt_trichotomy x.val s.val with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hxX, hlt⟩)
      · exact Or.inl (Or.inr (Fin.ext heq))
      · exact Or.inr ⟨hxX, hgt⟩
    · rintro ((⟨hxX, _⟩ | rfl) | ⟨hxX, _⟩)
      · exact hxX
      · exact hsX
      · exact hxX
  have hdisj12 : Disjoint (X₁ ∪ {s}) X₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hgt : s.val < x.val := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx1 with h1 | hs_eq
    · have hlt := (Finset.mem_filter.mp h1).2; omega
    · rw [Finset.mem_singleton.mp hs_eq] at hgt; omega
  have hsum_all : bipEdges E X₁ Y + bipEdges E {s} Y + bipEdges E X₂ Y = bipEdges E X Y := by
    conv_rhs => rw [hpart_all]
    rw [bipEdges_union_left E hdisj12, bipEdges_union_left E hdisj1s]
  have hle1 : 2 * bipEdges E X₁ Y ≤ bipEdges E X Y := by
    by_cases hX1ne : X₁.Nonempty
    · let s₁ := X₁.max' hX1ne
      have hs₁_mem := Finset.max'_mem X₁ hX1ne
      have hs₁_X : s₁ ∈ X := (Finset.mem_filter.mp hs₁_mem).1
      have hs₁_lt : s₁.val < t₀ := by dsimp only [t₀]; rw [← hsval]; exact (Finset.mem_filter.mp hs₁_mem).2
      have hnot := Nat.find_min hex hs₁_lt
      have hfilt_eq : X.filter (fun x => x.val ≤ s₁.val) = X₁ := by
        ext x; simp only [X₁, Finset.mem_filter]
        constructor
        · rintro ⟨hxX, hle⟩; exact ⟨hxX, lt_of_le_of_lt hle (Finset.mem_filter.mp hs₁_mem).2⟩
        · rintro ⟨hxX, hlt⟩; exact ⟨hxX, Finset.le_max' X₁ x (Finset.mem_filter.mpr ⟨hxX, hlt⟩)⟩
      by_contra hgt
      apply hnot
      refine ⟨s₁, hs₁_X, rfl, ?_⟩
      rw [hfilt_eq]; omega
    · have hX1e : X₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX1ne
      rw [hX1e]; simp [bipEdges]
  have hle2 : 2 * bipEdges E X₂ Y ≤ bipEdges E X Y := by
    rw [hpart_le, bipEdges_union_left E hdisj1s] at hge
    omega
  exact ⟨s, hsX, hle1, hle2, hsum_all⟩

/-- Symmetric split on the right side `Y`. -/
private theorem split_half_right {a b : ℕ} (E : Fin a → Fin b → Prop)
    (X : Finset (Fin a)) (Y : Finset (Fin b)) (hne : 0 < bipEdges E X Y) :
    ∃ t ∈ Y,
      let Y₁ := Y.filter (fun y => y.val < t.val)
      let Y₂ := Y.filter (fun y => t.val < y.val)
      2 * bipEdges E X Y₁ ≤ bipEdges E X Y ∧
      2 * bipEdges E X Y₂ ≤ bipEdges E X Y ∧
      bipEdges E X Y₁ + bipEdges E X {t} + bipEdges E X Y₂ = bipEdges E X Y := by
  let E' : Fin b → Fin a → Prop := fun y x => E x y
  have hcomm : ∀ A B, bipEdges E A B = bipEdges E' B A := fun A B => bipEdges_comm E A B
  rw [hcomm X Y] at hne
  rcases split_half_left E' Y X hne with ⟨t, htY, h1, h2, h3⟩
  refine ⟨t, htY, ?_, ?_, ?_⟩
  · simpa [hcomm] using h1
  · simpa [hcomm] using h2
  · simpa [hcomm] using h3

/-- A subset `I ⊆ Fin a` is bounded by an interval `[lo, hi]` if every element lies in `[lo, hi]`.
Two subsets are *interval-disjoint* if one lies strictly to the left of the other (either
`∀ x ∈ I₁, ∀ y ∈ I₂, x.val < y.val` or `∀ x ∈ I₁, ∀ y ∈ I₂, y.val < x.val`). -/
def IntervalDisjoint {a : ℕ} (I₁ I₂ : Finset (Fin a)) : Prop :=
  (∀ x ∈ I₁, ∀ y ∈ I₂, x.val < y.val) ∨ (∀ x ∈ I₁, ∀ y ∈ I₂, y.val < x.val)

theorem intervalDisjoint_symm {a : ℕ} {I₁ I₂ : Finset (Fin a)}
    (h : IntervalDisjoint I₁ I₂) : IntervalDisjoint I₂ I₁ :=
  h.elim (fun h1 => Or.inr fun x hx y hy => h1 y hy x hx)
    (fun h2 => Or.inl fun x hx y hy => h2 y hy x hx)

theorem intervalDisjoint_mono {a : ℕ} {I₁ I₂ I₁' I₂' : Finset (Fin a)}
    (h1 : I₁' ⊆ I₁) (h2 : I₂' ⊆ I₂) (hd : IntervalDisjoint I₁ I₂) :
    IntervalDisjoint I₁' I₂' :=
  hd.elim (fun h => Or.inl fun x hx y hy => h x (h1 hx) y (h2 hy))
    (fun h => Or.inr fun x hx y hy => h x (h1 hx) y (h2 hy))

/-- **Core Recursive Partitioning Lemma (pure `ℕ`):**
If `r ≥ 1`, `|X| + |Y| ≤ N`, and `r * 4^(h+1) * N ≤ bipEdges E X Y + N`, then there exist `2^h`
pairwise interval-disjoint subsets `I_i ⊆ X` and `2^h` pairwise interval-disjoint subsets
`J_i ⊆ Y` such that `r * N ≤ bipEdges E (I_i) (J_i)` for every `i : Fin (2^h)`. -/
theorem bip_partition_rec {a b : ℕ} (E : Fin a → Fin b → Prop) {r N : ℕ} (hr : 1 ≤ r) :
    ∀ (h : ℕ) (X : Finset (Fin a)) (Y : Finset (Fin b)),
      X.card + Y.card ≤ N →
      r * 4 ^ (h + 1) * N ≤ bipEdges E X Y + N →
      ∃ (I : Fin (2 ^ h) → Finset (Fin a)) (J : Fin (2 ^ h) → Finset (Fin b)),
        (∀ i, I i ⊆ X ∧ J i ⊆ Y) ∧
        (∀ i j, i ≠ j → IntervalDisjoint (I i) (I j) ∧ IntervalDisjoint (J i) (J j)) ∧
        (∀ i, r * N ≤ bipEdges E (I i) (J i)) := by
  intro h
  induction h with
  | zero =>
    intro X Y hcard hedge
    refine ⟨fun _ => X, fun _ => Y, fun _ => ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
      fun i j hij => (hij (Fin.ext (by have := i.isLt; have := j.isLt; simp at this; omega))).elim, fun _ => ?_⟩
    simp only [zero_add, pow_one] at hedge
    nlinarith
  | succ h ih =>
    intro X Y hcard hedge
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨fun _ => ∅, fun _ => ∅, fun _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩,
        fun _ _ _ => ⟨Or.inl (by simp), Or.inl (by simp)⟩, fun _ => by simp⟩
    have hNpos : 1 ≤ N := by omega
    have hpow4 : 4 ^ (h + 2) = 4 * 4 ^ (h + 1) := by rw [pow_succ']
    have hge4 : 4 ≤ 4 ^ (h + 1) := by
      have : 1 ≤ 4 ^ h := Nat.one_le_pow h 4 (by omega)
      rw [pow_succ']; omega
    have hne : 0 < bipEdges E X Y := by
      have h1 : 4 ≤ r * 4 ^ (h + 1) := by nlinarith
      have h2 : 4 * N ≤ r * 4 ^ (h + 1) * N := Nat.mul_le_mul_right N h1
      have h3 : r * 4 ^ (h + 1 + 1) * N = 4 * (r * 4 ^ (h + 1) * N) := by rw [hpow4]; ring
      omega
    rcases split_half_left E X Y hne with ⟨s, hsX, hX1_le, hX2_le, hX_sum⟩
    rcases split_half_right E X Y hne with ⟨t, htY, hY1_le, hY2_le, hY_sum⟩
    let X₁ := X.filter (fun x => x.val < s.val)
    let X₂ := X.filter (fun x => s.val < x.val)
    let Y₁ := Y.filter (fun y => y.val < t.val)
    let Y₂ := Y.filter (fun y => t.val < y.val)
    change 2 * bipEdges E X₁ Y ≤ bipEdges E X Y at hX1_le
    change 2 * bipEdges E X₂ Y ≤ bipEdges E X Y at hX2_le
    change bipEdges E X₁ Y + bipEdges E {s} Y + bipEdges E X₂ Y = bipEdges E X Y at hX_sum
    change 2 * bipEdges E X Y₁ ≤ bipEdges E X Y at hY1_le
    change 2 * bipEdges E X Y₂ ≤ bipEdges E X Y at hY2_le
    change bipEdges E X Y₁ + bipEdges E X {t} + bipEdges E X Y₂ = bipEdges E X Y at hY_sum
    -- Bound deg(s) ≤ Y.card and deg(t) ≤ X.card
    have hdegs : bipEdges E {s} Y ≤ Y.card := bipEdges_singleton_left_le E s Y
    have hdegt : bipEdges E X {t} ≤ X.card := bipEdges_singleton_right_le E X t
    have hdeg_sum : bipEdges E {s} Y + bipEdges E X {t} ≤ N := by omega
    -- Split each quadrant's edge counts
    have hY_part : Y = (Y₁ ∪ {t}) ∪ Y₂ := by
      ext y; simp only [Y₁, Y₂, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hyY
        rcases lt_trichotomy y.val t.val with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hyY, hlt⟩)
        · exact Or.inl (Or.inr (Fin.ext heq))
        · exact Or.inr ⟨hyY, hgt⟩
      · rintro ((⟨hyY, _⟩ | rfl) | ⟨hyY, _⟩)
        · exact hyY
        · exact htY
        · exact hyY
    have hX_part : X = (X₁ ∪ {s}) ∪ X₂ := by
      ext x; simp only [X₁, X₂, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hxX
        rcases lt_trichotomy x.val s.val with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hxX, hlt⟩)
        · exact Or.inl (Or.inr (Fin.ext heq))
        · exact Or.inr ⟨hxX, hgt⟩
      · rintro ((⟨hxX, _⟩ | rfl) | ⟨hxX, _⟩)
        · exact hxX
        · exact hsX
        · exact hxX
    have hdY1t : Disjoint Y₁ {t} := Finset.disjoint_singleton_right.mpr (by simp [Y₁])
    have hdY12 : Disjoint (Y₁ ∪ {t}) Y₂ := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hgt := (Finset.mem_filter.mp hy2).2
      rcases Finset.mem_union.mp hy1 with h1 | h2
      · have hlt := (Finset.mem_filter.mp h1).2; omega
      · rw [Finset.mem_singleton.mp h2] at hgt; omega
    have hdX1s : Disjoint X₁ {s} := Finset.disjoint_singleton_right.mpr (by simp [X₁])
    have hdX12 : Disjoint (X₁ ∪ {s}) X₂ := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hgt := (Finset.mem_filter.mp hx2).2
      rcases Finset.mem_union.mp hx1 with h1 | h2
      · have hlt := (Finset.mem_filter.mp h1).2; omega
      · rw [Finset.mem_singleton.mp h2] at hgt; omega
    have hsplit_X1 : bipEdges E X₁ Y₁ + bipEdges E X₁ {t} + bipEdges E X₁ Y₂ = bipEdges E X₁ Y := by
      conv_rhs => rw [hY_part]
      rw [bipEdges_union_right E X₁ hdY12, bipEdges_union_right E X₁ hdY1t]
    have hsplit_X2 : bipEdges E X₂ Y₁ + bipEdges E X₂ {t} + bipEdges E X₂ Y₂ = bipEdges E X₂ Y := by
      conv_rhs => rw [hY_part]
      rw [bipEdges_union_right E X₂ hdY12, bipEdges_union_right E X₂ hdY1t]
    have hsplit_Y1 : bipEdges E X₁ Y₁ + bipEdges E {s} Y₁ + bipEdges E X₂ Y₁ = bipEdges E X Y₁ := by
      conv_rhs => rw [hX_part]
      rw [bipEdges_union_left E hdX12 Y₁, bipEdges_union_left E hdX1s Y₁]
    have hsplit_Y2 : bipEdges E X₁ Y₂ + bipEdges E {s} Y₂ + bipEdges E X₂ Y₂ = bipEdges E X Y₂ := by
      conv_rhs => rw [hX_part]
      rw [bipEdges_union_left E hdX12 Y₂, bipEdges_union_left E hdX1s Y₂]
    -- Monotonicity bounds for singletons
    have hm_X1t : bipEdges E X₁ {t} ≤ bipEdges E X {t} := by
      rw [bipEdges_comm, bipEdges_comm, Finset.sum_singleton, Finset.sum_singleton]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hm_X2t : bipEdges E X₂ {t} ≤ bipEdges E X {t} := by
      rw [bipEdges_comm, bipEdges_comm, Finset.sum_singleton, Finset.sum_singleton]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hm_sY1 : bipEdges E {s} Y₁ ≤ bipEdges E {s} Y := by
      simp only [bipEdges, Finset.sum_singleton]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hm_sY2 : bipEdges E {s} Y₂ ≤ bipEdges E {s} Y := by
      simp only [bipEdges, Finset.sum_singleton]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hm_t_sum : bipEdges E X₁ {t} + bipEdges E X₂ {t} ≤ bipEdges E X {t} := by
      have hdisj_X12 : Disjoint X₁ X₂ := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← bipEdges_union_left E hdisj_X12 {t}, bipEdges_comm, bipEdges_comm,
        Finset.sum_singleton, Finset.sum_singleton]
      exact Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
    -- Let e₁₁, e₁₂, e₂₁, e₂₂ be the 4 quadrant counts
    let e₁₁ := bipEdges E X₁ Y₁
    let e₁₂ := bipEdges E X₁ Y₂
    let e₂₁ := bipEdges E X₂ Y₁
    let e₂₂ := bipEdges E X₂ Y₂
    let etot := bipEdges E X Y
    -- Derive the 4 pair bounds and total bound
    have hb1 : etot ≤ 2 * (e₁₁ + e₁₂) + 2 * N := by omega
    have hb2 : etot ≤ 2 * (e₂₁ + e₂₂) + 2 * N := by omega
    have hb3 : etot ≤ 2 * (e₁₁ + e₂₁) + 2 * N := by omega
    have hb4 : etot ≤ 2 * (e₁₂ + e₂₂) + 2 * N := by omega
    have hu1 : 2 * (e₁₁ + e₁₂) ≤ etot := by omega
    have hu2 : 2 * (e₂₁ + e₂₂) ≤ etot := by omega
    have hu3 : 2 * (e₁₁ + e₂₁) ≤ etot := by omega
    have hu4 : 2 * (e₁₂ + e₂₂) ≤ etot := by omega
    have htot_le : etot ≤ e₁₁ + e₁₂ + e₂₁ + e₂₂ + N := by omega
    -- Interval-disjointness of X₁, X₂ and Y₁, Y₂
    have hX_id : IntervalDisjoint X₁ X₂ := Or.inl fun x hx y hy =>
      lt_trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have hY_id : IntervalDisjoint Y₁ Y₂ := Or.inl fun x hx y hy =>
      lt_trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    -- Helper to combine two recursive solutions on disjoint (A₁, B₁) and (A₂, B₂)
    have hcombine : ∀ (A₁ A₂ : Finset (Fin a)) (B₁ B₂ : Finset (Fin b)),
        A₁ ⊆ X → A₂ ⊆ X → B₁ ⊆ Y → B₂ ⊆ Y →
        IntervalDisjoint A₁ A₂ → IntervalDisjoint B₁ B₂ →
        r * 4 ^ (h + 1) * N ≤ bipEdges E A₁ B₁ + N →
        r * 4 ^ (h + 1) * N ≤ bipEdges E A₂ B₂ + N →
        ∃ (I : Fin (2 ^ (h + 1)) → Finset (Fin a)) (J : Fin (2 ^ (h + 1)) → Finset (Fin b)),
          (∀ i, I i ⊆ X ∧ J i ⊆ Y) ∧
          (∀ i j, i ≠ j → IntervalDisjoint (I i) (I j) ∧ IntervalDisjoint (J i) (J j)) ∧
          (∀ i, r * N ≤ bipEdges E (I i) (J i)) := by
      intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ hAid hBid he1 he2
      have hc1 : A₁.card + B₁.card ≤ N :=
        le_trans (Nat.add_le_add (Finset.card_le_card hA₁) (Finset.card_le_card hB₁)) hcard
      have hc2 : A₂.card + B₂.card ≤ N :=
        le_trans (Nat.add_le_add (Finset.card_le_card hA₂) (Finset.card_le_card hB₂)) hcard
      rcases ih A₁ B₁ hc1 he1 with ⟨I₁, J₁, hsub₁, hdisj₁, hge₁⟩
      rcases ih A₂ B₂ hc2 he2 with ⟨I₂, J₂, hsub₂, hdisj₂, hge₂⟩
      let I : Fin (2 ^ (h + 1)) → Finset (Fin a) := fun i =>
        if hi : i.val < 2 ^ h then I₁ ⟨i.val, hi⟩ else I₂ ⟨i.val - 2 ^ h, by rw [pow_succ'] at i; omega⟩
      let J : Fin (2 ^ (h + 1)) → Finset (Fin b) := fun i =>
        if hi : i.val < 2 ^ h then J₁ ⟨i.val, hi⟩ else J₂ ⟨i.val - 2 ^ h, by rw [pow_succ'] at i; omega⟩
      refine ⟨I, J, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i.val < 2 ^ h
        · simp only [I, J, hi, ↓reduceDIte]
          exact ⟨Finset.Subset.trans (hsub₁ _).1 hA₁, Finset.Subset.trans (hsub₁ _).2 hB₁⟩
        · simp only [I, J, hi, ↓reduceDIte]
          exact ⟨Finset.Subset.trans (hsub₂ _).1 hA₂, Finset.Subset.trans (hsub₂ _).2 hB₂⟩
      · intro i j hij
        by_cases hi : i.val < 2 ^ h <;> by_cases hj : j.val < 2 ^ h
        · simp only [I, J, hi, hj, ↓reduceDIte]
          exact hdisj₁ _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
        · simp only [I, J, hi, hj, ↓reduceDIte]
          exact ⟨intervalDisjoint_mono (hsub₁ _).1 (hsub₂ _).1 hAid,
            intervalDisjoint_mono (hsub₁ _).2 (hsub₂ _).2 hBid⟩
        · simp only [I, J, hi, hj, ↓reduceDIte]
          exact ⟨intervalDisjoint_mono (hsub₂ _).1 (hsub₁ _).1 (intervalDisjoint_symm hAid),
            intervalDisjoint_mono (hsub₂ _).2 (hsub₁ _).2 (intervalDisjoint_symm hBid)⟩
        · simp only [I, J, hi, hj, ↓reduceDIte]
          exact hdisj₂ _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      · intro i
        by_cases hi : i.val < 2 ^ h
        · simp only [I, J, hi, ↓reduceDIte]; exact hge₁ _
        · simp only [I, J, hi, ↓reduceDIte]; exact hge₂ _
    -- Pigeonhole between (X₁,Y₁)+(X₂,Y₂) and (X₁,Y₂)+(X₂,Y₁)
    by_cases hcase : etot ≤ 2 * (e₁₁ + e₂₂) + N
    · apply hcombine X₁ X₂ Y₁ Y₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hX_id hY_id
      · have h4e : 4 * e₁₁ + 3 * N ≥ etot := by omega
        have h4r : r * 4 ^ (h + 1 + 1) * N = 4 * (r * 4 ^ (h + 1) * N) := by rw [hpow4]; ring
        dsimp only [e₁₁, etot] at h4e; omega
      · have h4e : 4 * e₂₂ + 3 * N ≥ etot := by omega
        have h4r : r * 4 ^ (h + 1 + 1) * N = 4 * (r * 4 ^ (h + 1) * N) := by rw [hpow4]; ring
        dsimp only [e₂₂, etot] at h4e; omega
    · have hcase2 : etot ≤ 2 * (e₁₂ + e₂₁) + N := by omega
      apply hcombine X₁ X₂ Y₂ Y₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hX_id (intervalDisjoint_symm hY_id)
      · have h4e : 4 * e₁₂ + 3 * N ≥ etot := by omega
        have h4r : r * 4 ^ (h + 1 + 1) * N = 4 * (r * 4 ^ (h + 1) * N) := by rw [hpow4]; ring
        dsimp only [e₁₂, etot] at h4e; omega
      · have h4e : 4 * e₂₁ + 3 * N ≥ etot := by omega
        have h4r : r * 4 ^ (h + 1 + 1) * N = 4 * (r * 4 ^ (h + 1) * N) := by rw [hpow4]; ring
        dsimp only [e₂₁, etot] at h4e; omega

/-- Threshold for our self-contained Bipartite Segment Partitioning Lemma:
`dP s r = 32 * s^2 * r`. -/
def dP (s r : ℕ) : ℕ := 32 * s * s * r

/-- **Bipartite Segment Partitioning Lemma (Self-Contained MMPRS Lemma 15):**
Given `s ≥ 1`, `r ≥ 1`, a bipartite relation `E : Fin a → Fin b → Prop`, and a non-empty subset
`S ⊆ Fin a ⊕ Fin b` whose bipartite graph has minimum degree `≥ dP s r`, there exist `s`
pairwise interval-disjoint subsets `I_i ⊆ Fin a` and `s` pairwise interval-disjoint subsets
`J_i ⊆ Fin b` such that `r * ((I_i).card + (J_i).card) ≤ 2 * bipEdges E (I_i) (J_i)` (in fact,
`r * ((I_i).card + (J_i).card) ≤ bipEdges E (I_i) (J_i)`) and `I_i`, `J_i` are both non-empty! -/
theorem bipartite_segment_partition {a b s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (E : Fin a → Fin b → Prop)
    (SX : Finset (Fin a)) (SY : Finset (Fin b))
    (hne : SX.Nonempty ∨ SY.Nonempty)
    (hdegX : ∀ x ∈ SX, dP s r ≤ (SY.filter (fun y => E x y)).card)
    (hdegY : ∀ y ∈ SY, dP s r ≤ (SX.filter (fun x => E x y)).card) :
    ∃ (I : Fin s → Finset (Fin a)) (J : Fin s → Finset (Fin b)),
      (∀ i, I i ⊆ SX ∧ J i ⊆ SY) ∧
      (∀ i j, i ≠ j → IntervalDisjoint (I i) (I j) ∧ IntervalDisjoint (J i) (J j)) ∧
      (∀ i, (I i).Nonempty ∧ (J i).Nonempty ∧
        r * ((I i).card + (J i).card) ≤ bipEdges E (I i) (J i)) := by
  let N := SX.card + SY.card
  have hNpos : 1 ≤ N := by
    rcases hne with h | h
    · have := Finset.card_pos.mpr h; omega
    · have := Finset.card_pos.mpr h; omega
  -- 2 * bipEdges E SX SY ≥ dP s r * N
  have hedge_sum : dP s r * N ≤ 2 * bipEdges E SX SY := by
    have h1 : dP s r * SX.card ≤ bipEdges E SX SY := by
      calc dP s r * SX.card = ∑ _x ∈ SX, dP s r := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ SX, (SY.filter (fun y => E x y)).card := Finset.sum_le_sum hdegX
    have h2 : dP s r * SY.card ≤ bipEdges E SX SY := by
      rw [bipEdges_comm]
      calc dP s r * SY.card = ∑ _y ∈ SY, dP s r := by simp [Nat.mul_comm]
        _ ≤ ∑ y ∈ SY, (SX.filter (fun x => E x y)).card := Finset.sum_le_sum hdegY
    dsimp [N]; rw [Nat.mul_add]; omega
  -- Pick minimal h with s ≤ 2^h
  have hex_h : ∃ h : ℕ, s ≤ 2 ^ h := ⟨s, le_of_lt (Nat.lt_two_pow_self)⟩
  let h := Nat.find hex_h
  have hh_ge : s ≤ 2 ^ h := Nat.find_spec hex_h
  have hh_lt : 2 ^ h < 2 * s := by
    by_cases h0 : h = 0
    · rw [h0]; simp; omega
    · have hprev : ¬ (s ≤ 2 ^ (h - 1)) := Nat.find_min hex_h (by omega)
      have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
        have : h = (h - 1) + 1 := by omega
        conv_lhs => rw [this]; rw [pow_succ']
      omega
  -- Check r * 4^(h+1) * N ≤ bipEdges E SX SY + N
  have hpow4_le : 4 ^ (h + 1) ≤ 16 * s * s := by
    have h4 : 4 ^ (h + 1) = 4 * (2 ^ h) * (2 ^ h) := by
      have : (4 : ℕ) ^ (h + 1) = 4 * (2 * 2) ^ h := by rw [pow_succ']
      rw [this, mul_pow]; ring
    nlinarith
  have hcond : r * 4 ^ (h + 1) * N ≤ bipEdges E SX SY + N := by
    have h1 : r * 4 ^ (h + 1) * N ≤ 16 * s * s * r * N := by
      have : r * 4 ^ (h + 1) ≤ 16 * s * s * r := by nlinarith
      exact Nat.mul_le_mul_right N this
    have h2 : dP s r * N = 2 * (16 * s * s * r * N) := by dsimp [dP]; ring
    linarith
  rcases bip_partition_rec E hr h SX SY le_rfl hcond with ⟨I', J', hsub', hdisj', hge'⟩
  refine ⟨fun i => I' ⟨i.val, by omega⟩, fun i => J' ⟨i.val, by omega⟩,
    fun i => hsub' _, fun i j hij => hdisj' _ _ (fun heq => hij (Fin.ext (by simpa using congrArg Fin.val heq))),
    fun i => ?_⟩
  have hedge_i : r * N ≤ bipEdges E (I' ⟨i.val, by omega⟩) (J' ⟨i.val, by omega⟩) := hge' ⟨i.val, by omega⟩
  have hcard_i : (I' ⟨i.val, by omega⟩).card + (J' ⟨i.val, by omega⟩).card ≤ N :=
    Nat.add_le_add (Finset.card_le_card (hsub' _).1) (Finset.card_le_card (hsub' _).2)
  have hpos_e : 0 < bipEdges E (I' ⟨i.val, by omega⟩) (J' ⟨i.val, by omega⟩) := by
    have : 0 < r * N := Nat.mul_pos hr hNpos
    omega
  have hIne : (I' ⟨i.val, by omega⟩).Nonempty := by
    by_contra hIe; rw [Finset.not_nonempty_iff_eq_empty] at hIe
    rw [hIe] at hpos_e; simp [bipEdges] at hpos_e
  have hJne : (J' ⟨i.val, by omega⟩).Nonempty := by
    by_contra hJe; rw [Finset.not_nonempty_iff_eq_empty] at hJe
    rw [hJe] at hpos_e; rw [bipEdges_comm] at hpos_e; simp at hpos_e
  exact ⟨hIne, hJne, le_trans (Nat.mul_le_mul_left r hcard_i) hedge_i⟩

end KawarabayashiKreutzer2007

end
