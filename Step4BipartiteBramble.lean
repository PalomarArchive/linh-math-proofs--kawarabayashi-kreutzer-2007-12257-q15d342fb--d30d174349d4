module

public import Defs
public import DigraphBasics
public import Step1Superadditive
public import Step2Spine
public import Step3Walkages
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Step 4: Extracting a Bipartite Sub-Bramble Linked to `T` (Lemma 5.1) -/

/-- Helper: union of two intersecting strongly connected subdigraphs is strongly connected. -/
theorem union_isStronglyConnected {n : ℕ} {G : Digraph n} {H₁ H₂ : Subdigraph G}
    (h1 : H₁.IsStronglyConnected) (h2 : H₂.IsStronglyConnected)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (Subdigraph.union H₁ H₂).IsStronglyConnected := by
  rcases hinter with ⟨m, hm⟩
  rw [Finset.mem_inter] at hm
  have hsub1 : H₁.IsSubgraphOf (Subdigraph.union H₁ H₂) :=
    ⟨Finset.subset_union_left, fun _ _ h => Or.inl h⟩
  have hsub2 : H₂.IsSubgraphOf (Subdigraph.union H₁ H₂) :=
    ⟨Finset.subset_union_right, fun _ _ h => Or.inr h⟩
  refine ⟨⟨m, Finset.mem_union_left _ hm.1⟩, fun u hu v hv => ?_⟩
  have hum : (Subdigraph.union H₁ H₂).Reach u m := by
    rcases Finset.mem_union.mp hu with h | h
    · exact Subdigraph.reach_mono hsub1 (h1.2 u h m hm.1)
    · exact Subdigraph.reach_mono hsub2 (h2.2 u h m hm.2)
  have hmv : (Subdigraph.union H₁ H₂).Reach m v := by
    rcases Finset.mem_union.mp hv with h | h
    · exact Subdigraph.reach_mono hsub1 (h1.2 m hm.1 v h)
    · exact Subdigraph.reach_mono hsub2 (h2.2 m hm.2 v h)
  exact Subdigraph.reach_trans hum hmv

/-- Helper: `biUnion` of a nonempty family of pairwise-intersecting strongly connected subdigraphs
is strongly connected. -/
theorem biUnion_isStronglyConnected {n : ℕ} {ι : Type*} {G : Digraph n}
    (I : Finset ι) (f : ι → Subdigraph G) (hIne : I.Nonempty)
    (hsc : ∀ i ∈ I, (f i).IsStronglyConnected)
    (hinter : ∀ i ∈ I, ∀ j ∈ I, ((f i).verts ∩ (f j).verts).Nonempty) :
    (Subdigraph.biUnion I f).IsStronglyConnected := by
  rcases hIne with ⟨i₀, hi₀⟩
  rcases (hsc i₀ hi₀).1 with ⟨v₀, hv₀⟩
  refine ⟨⟨v₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hv₀⟩⟩, fun u hu v hv => ?_⟩
  rcases Finset.mem_biUnion.mp hu with ⟨i, hi, hui⟩
  rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
  rcases hinter i hi j hj with ⟨m, hm⟩
  rw [Finset.mem_inter] at hm
  have hsubi : (f i).IsSubgraphOf (Subdigraph.biUnion I f) :=
    ⟨Finset.subset_biUnion_of_mem (fun a => (f a).verts) hi, fun _ _ h => ⟨i, hi, h⟩⟩
  have hsubj : (f j).IsSubgraphOf (Subdigraph.biUnion I f) :=
    ⟨Finset.subset_biUnion_of_mem (fun a => (f a).verts) hj, fun _ _ h => ⟨j, hj, h⟩⟩
  exact Subdigraph.reach_trans
    (Subdigraph.reach_mono hsubi ((hsc i hi).2 u hui m hm.1))
    (Subdigraph.reach_mono hsubj ((hsc j hj).2 m hm.2 v hvj))

/-- Helper: if a subdigraph `H` has a directed odd cycle, lift it to `G` with `vertexSet ⊆ H.verts`. -/
theorem oddCycle_lift_from_subdigraph {n : ℕ} {G : Digraph n} {H : Subdigraph G}
    (h : H.HasOddCycle) : ∃ C : DirectedOddCycle G, C.vertexSet ⊆ H.verts := by
  rcases h with ⟨C⟩
  refine ⟨{
    len := C.len
    hOdd := C.hOdd
    hPos := C.hPos
    verts := C.verts
    hInj := C.hInj
    hAdj := fun i => H.hadj_sub _ _ (C.hAdj i)
  }, fun v hv => ?_⟩
  rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
  exact (H.hadj_mem _ _ (C.hAdj i)).1

/-- **Lemma 5.1 (Bipartite Sub-Bramble and Property `(†_{18k})`):**
Given `k ≥ 2`, `StarProp`-data `T` with separator threshold `s ≥ 18 * k`, a set `A` of size `p ≥ 18 * k + 1`
bidirectionally `p`-linked to every majority subset `Z ⊆ T`, and a congestion-`≤ 2` strong bramble `B0`
of size `78 * k` whose bags all meet `A`, then either:
- `HasHalfIntegralPacking G k`, OR
- there exist a congestion-`≤ 2` strong bramble `B` of size `72 * k` and a proper `2`-coloring
  `c : Fin n → Bool` of `U := Subdigraph.biUnion Finset.univ B.bag` satisfying `(†_{18k})`:
  for every `Y` with `|Y| < 18 * k`, there is `C ∈ nonBipComps G Y` containing every bag of `B`
  disjoint from `Y`. -/
theorem bipartite_subbramble {n k s p : ℕ} {G : Digraph n}
    (hk : 2 ≤ k) (hs18 : 18 * k ≤ s)
    (T : Finset (Fin n))
    (hT_star : ∀ X : Finset (Fin n), X.card ≤ s →
      ∃ C : Finset (Fin n),
        nonBipComps G X = {C} ∧
        T.card ≤ (T ∩ C).card + X.card ∧
        T.card < 2 * (T ∩ C).card)
    (A : Finset (Fin n)) (hAcard : A.card = p)
    (hLink : ∀ Z : Finset (Fin n), Z ⊆ T → T.card ≤ 2 * Z.card →
      HasLinkage G A Z p ∧ HasLinkage G Z A p)
    (B0 : StrongBramble G (78 * k)) (hB0cong : B0.congestionLe 2)
    (hB0meet : ∀ i : Fin (78 * k), ((B0.bag i).verts ∩ A).Nonempty) :
    HasHalfIntegralPacking G k ∨
    ∃ (B : StrongBramble G (72 * k)) (c : Fin n → Bool),
      B.congestionLe 2 ∧
      (∀ u v, (Subdigraph.biUnion Finset.univ B.bag).adj u v → c u ≠ c v) ∧
      (∀ Y : Finset (Fin n), Y.card < 18 * k →
        ∃ C ∈ nonBipComps G Y,
          ∀ i : Fin (72 * k), Disjoint (B.bag i).verts Y → (B.bag i).verts ⊆ C) := by
  -- Part 1: Greedy triple extraction
  have hgreedy : ∀ (m : ℕ) (R : Finset (Fin (78 * k))),
      (∃ idx : Fin m → Finset (Fin (78 * k)),
        (∀ r, idx r ⊆ R) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (idx r₁) (idx r₂)) ∧
        (∀ r, (Subdigraph.biUnion (idx r) B0.bag).HasOddCycle)) ∨
      (∃ R' : Finset (Fin (78 * k)), R' ⊆ R ∧ R.card ≤ R'.card + 3 * m ∧
        ∀ a ∈ R', ∀ b ∈ R', ∀ c ∈ R',
          ¬ (Subdigraph.union (Subdigraph.union (B0.bag a) (B0.bag b)) (B0.bag c)).HasOddCycle) := by
    intro m
    induction m with
    | zero =>
      intro R
      left
      exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    | succ m ih =>
      intro R
      by_cases hex : ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R,
          (Subdigraph.union (Subdigraph.union (B0.bag a) (B0.bag b)) (B0.bag c)).HasOddCycle
      · rcases hex with ⟨a, ha, b, hb, c, hc, hodd⟩
        let tr : Finset (Fin (78 * k)) := {a, b, c}
        have htr_sub : tr ⊆ R := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact ha
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hb
            · rw [Finset.mem_singleton.mp hx2]; exact hc
        have htr_card : tr.card ≤ 3 := by
          calc tr.card ≤ ({b, c} : Finset (Fin (78 * k))).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c} : Finset (Fin (78 * k))).card + 1 + 1 := by
                have := Finset.card_insert_le b {c}; omega
            _ = 3 := by simp
        have htr_odd : (Subdigraph.biUnion tr B0.bag).HasOddCycle := by
          rcases hodd with ⟨C⟩
          refine ⟨{
            len := C.len
            hOdd := C.hOdd
            hPos := C.hPos
            verts := C.verts
            hInj := C.hInj
            hAdj := fun i => by
              rcases C.hAdj i with (h1 | h2) | h3
              · exact ⟨a, by simp [tr], h1⟩
              · exact ⟨b, by simp [tr], h2⟩
              · exact ⟨c, by simp [tr], h3⟩
          }⟩
        rcases ih (R \ tr) with ⟨idx, hsub, hdisj, hcyc⟩ | ⟨R', hR'sub, hR'card, hR'no⟩
        · left
          refine ⟨Fin.cons tr idx, ?_, ?_, ?_⟩
          · intro r; cases r using Fin.cases with
            | zero => exact htr_sub
            | succ r => exact Finset.Subset.trans (hsub r) Finset.sdiff_subset
          · intro r₁ r₂ hne
            cases r₁ using Fin.cases with
            | zero =>
              cases r₂ using Fin.cases with
              | zero => exact (hne rfl).elim
              | succ r₂ =>
                exact Finset.disjoint_of_subset_right (hsub r₂) disjoint_sdiff_self_right
            | succ r₁ =>
              cases r₂ using Fin.cases with
              | zero =>
                exact Finset.disjoint_of_subset_left (hsub r₁) disjoint_sdiff_self_left
              | succ r₂ =>
                exact hdisj r₁ r₂ (fun h => hne (congrArg Fin.succ h))
          · intro r; cases r using Fin.cases with
            | zero => exact htr_odd
            | succ r => exact hcyc r
        · right
          have hR_le : R.card ≤ (R \ tr).card + tr.card := by
            have := Finset.card_sdiff_add_card_eq_card htr_sub
            omega
          exact ⟨R', Finset.Subset.trans hR'sub Finset.sdiff_subset, by omega, hR'no⟩
      · right
        push Not at hex
        exact ⟨R, Finset.Subset.rfl, by omega, hex⟩
  rcases hgreedy k Finset.univ with ⟨idx, _, hdisj, hcyc⟩ | ⟨R', _, hR'card, hR'no⟩
  · left
    have hC_ex : ∀ r : Fin k, ∃ C : DirectedOddCycle G,
        C.vertexSet ⊆ (idx r).biUnion (fun i => (B0.bag i).verts) :=
      fun r => oddCycle_lift_from_subdigraph (hcyc r)
    choose C hCsub using hC_ex
    refine ⟨C, fun v => ?_⟩
    have hpick : ∀ r : Fin k, v ∈ (C r).vertexSet → ∃ i ∈ idx r, v ∈ (B0.bag i).verts :=
      fun r hr => Finset.mem_biUnion.mp (hCsub r hr)
    let f : Fin k → Fin (78 * k) := fun r =>
      if hr : v ∈ (C r).vertexSet then (hpick r hr).choose else ⟨0, by omega⟩
    have hle : (Finset.univ.filter fun r : Fin k => v ∈ (C r).vertexSet).card ≤
        (Finset.univ.filter fun i : Fin (78 * k) => v ∈ (B0.bag i).verts).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro r hr
        have hrm : v ∈ (C r).vertexSet := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
        simp only [f, hrm, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpick r hrm).choose_spec.2
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : v ∈ (C r₁).vertexSet := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
        have h2 : v ∈ (C r₂).vertexSet := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
        simp only [f, h1, h2, ↓reduceDIte] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj r₁ r₂ hne)
          (hpick r₁ h1).choose_spec.1 (heq ▸ (hpick r₂ h2).choose_spec.1)
    exact le_trans hle (hB0cong v)
  · right
    have h72 : 72 * k ≤ R'.card := by
      simp only [Finset.card_univ, Fintype.card_fin] at hR'card; omega
    obtain ⟨sub, hsub, hsub_card⟩ := Finset.exists_subset_card_eq h72
    let e : Fin (72 * k) ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
    let B : StrongBramble G (72 * k) := {
      bag := fun i => B0.bag (e i).val
      hSC := fun i => B0.hSC (e i).val
      hInter := fun i j => B0.hInter (e i).val (e j).val
    }
    have hBcong : B.congestionLe 2 := fun v => by
      have hle : (Finset.univ.filter fun i : Fin (72 * k) => v ∈ (B.bag i).verts).card ≤
          (Finset.univ.filter fun j : Fin (78 * k) => v ∈ (B0.bag j).verts).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin (72 * k) => (e i).val) ?_ ?_
        · intro i hi
          have him := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩)
        · intro i₁ _ i₂ _ heq
          exact e.injective (Subtype.ext heq)
      exact le_trans hle (hB0cong v)
    have hBmeet : ∀ i : Fin (72 * k), ((B.bag i).verts ∩ A).Nonempty := fun i => hB0meet (e i).val
    have hBno3 : ∀ a b c : Fin (72 * k),
        ¬ (Subdigraph.union (Subdigraph.union (B.bag a) (B.bag b)) (B.bag c)).HasOddCycle :=
      fun a b c => hR'no (e a).val (hsub (e a).property) (e b).val (hsub (e b).property)
        (e c).val (hsub (e c).property)
    -- Part 2: Proper 2-coloring of U = biUnion univ B.bag
    let i0 : Fin (72 * k) := ⟨0, by omega⟩
    rcases (B.hSC i0).1 with ⟨r0, hr0⟩
    have hsc2 : ∀ i : Fin (72 * k), (Subdigraph.union (B.bag i0) (B.bag i)).IsStronglyConnected :=
      fun i => union_isStronglyConnected (B.hSC i0) (B.hSC i) (B.hInter i0 i)
    have hsc3 : ∀ i j : Fin (72 * k),
        (Subdigraph.union (Subdigraph.union (B.bag i0) (B.bag i)) (B.bag j)).IsStronglyConnected := by
      intro i j
      refine union_isStronglyConnected (hsc2 i) (B.hSC j) ?_
      rcases B.hInter i0 j with ⟨m, hm⟩
      rw [Finset.mem_inter] at hm
      exact ⟨m, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hm.1, hm.2⟩⟩
    have hcol3 : ∀ i j : Fin (72 * k),
        ∃ c : Fin n → Bool, c r0 = false ∧
          ∀ u v, (Subdigraph.union (Subdigraph.union (B.bag i0) (B.bag i)) (B.bag j)).adj u v → c u ≠ c v := by
      intro i j
      have hbip := (Subdigraph.stronglyConnected_bipartite_iff_no_odd_cycle (hsc3 i j)).mpr (hBno3 i0 i j)
      rcases hbip with ⟨c', hc'⟩
      by_cases h0 : c' r0 = false
      · exact ⟨c', h0, hc'⟩
      · refine ⟨fun v => !(c' v), by cases hval : c' r0 <;> simp_all, fun u v huv heq => ?_⟩
        exact hc' u v huv (by cases h1 : c' u <;> cases h2 : c' v <;> simp_all)
    have hcol2 : ∀ i : Fin (72 * k),
        ∃ c : Fin n → Bool, c r0 = false ∧
          ∀ u v, (Subdigraph.union (B.bag i0) (B.bag i)).adj u v → c u ≠ c v := by
      intro i
      rcases hcol3 i i with ⟨c', h0, hc'⟩
      exact ⟨c', h0, fun u v huv => hc' u v (Or.inl huv)⟩
    choose ci hci0 hci_adj using hcol2
    have hci_agree : ∀ i j : Fin (72 * k), ∀ v, v ∈ (B.bag i).verts → v ∈ (B.bag j).verts →
        ci i v = ci j v := by
      intro i j v hvi hvj
      rcases hcol3 i j with ⟨c3, hc3_0, hc3_adj⟩
      have h1 : ci i v = c3 v :=
        Subdigraph.coloring_unique (hsc2 i) (hci_adj i)
          (fun u w h => hc3_adj u w (Or.inl h))
          (Finset.mem_union_left _ hr0) ((hci0 i).trans hc3_0.symm)
          v (Finset.mem_union_right _ hvi)
      have h2 : ci j v = c3 v :=
        Subdigraph.coloring_unique (hsc2 j) (hci_adj j)
          (fun u w h => hc3_adj u w (by rcases h with h0 | hj; exact Or.inl (Or.inl h0); exact Or.inr hj))
          (Finset.mem_union_left _ hr0) ((hci0 j).trans hc3_0.symm)
          v (Finset.mem_union_right _ hvj)
      exact h1.trans h2.symm
    let c : Fin n → Bool := fun v =>
      if h : ∃ i : Fin (72 * k), v ∈ (B.bag i).verts then ci h.choose v else false
    have hc_eq : ∀ i : Fin (72 * k), ∀ v ∈ (B.bag i).verts, c v = ci i v := by
      intro i v hvi
      have hex : ∃ j : Fin (72 * k), v ∈ (B.bag j).verts := ⟨i, hvi⟩
      simp only [c, hex, ↓reduceDIte]
      exact hci_agree hex.choose i v hex.choose_spec hvi
    have hc_proper : ∀ u v, (Subdigraph.biUnion Finset.univ B.bag).adj u v → c u ≠ c v := by
      intro u v ⟨i, _, huv⟩
      have hm := (B.bag i).hadj_mem u v huv
      rw [hc_eq i u hm.1, hc_eq i v hm.2]
      exact hci_adj i u v (Or.inr huv)
    -- Part 3: Property (†_{18k})
    refine ⟨B, c, hBcong, hc_proper, fun Y hYcard => ?_⟩
    rcases hT_star Y (by omega) with ⟨C, hCeq, _, hChalf⟩
    have hCmem : C ∈ nonBipComps G Y := by rw [hCeq]; exact Finset.mem_singleton_self C
    refine ⟨C, hCmem, ?_⟩
    let BY : Finset (Fin (72 * k)) := Finset.univ.filter fun i => Disjoint (B.bag i).verts Y
    have hBY_card : 36 * k + 2 ≤ BY.card := by
      let hit : Finset (Fin (72 * k)) := Finset.univ \ BY
      have hhit_sub : hit ⊆ Y.biUnion (fun y => Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts) := by
        intro i hi
        have hnot : ¬ Disjoint (B.bag i).verts Y := fun hd =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
        rw [Finset.not_disjoint_iff] at hnot
        rcases hnot with ⟨y, hyi, hyY⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
      have hhit_le : hit.card ≤ 2 * Y.card := by
        calc hit.card ≤ (Y.biUnion fun y => Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts).card :=
              Finset.card_le_card hhit_sub
          _ ≤ ∑ y ∈ Y, (Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Y, 2 := Finset.sum_le_sum fun y _ => hBcong y
          _ = 2 * Y.card := by simp [Nat.mul_comm]
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ BY)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      dsimp [hit] at hhit_le; omega
    let UY : Subdigraph G := Subdigraph.biUnion BY B.bag
    have hBY_ne : BY.Nonempty := Finset.card_pos.mp (by omega)
    have hUY_sc : UY.IsStronglyConnected :=
      biUnion_isStronglyConnected BY B.bag hBY_ne (fun i _ => B.hSC i) (fun i _ j _ => B.hInter i j)
    have hUY_disjY : Disjoint UY.verts Y := by
      rw [Finset.disjoint_left]
      intro v hv hvY
      rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 hvi hvY
    have hUY_sub_del : UY.IsSubgraphOf (Subdigraph.delete G Y) := by
      refine ⟨fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hUY_disjY hv⟩,
        fun u v huv => ?_⟩
      have hm := UY.hadj_mem u v huv
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hUY_disjY hm.1⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hUY_disjY hm.2⟩,
             UY.hadj_sub u v huv⟩
    -- Lower bound |A ∩ UY.verts| ≥ 18k + 1 > |Y|
    have hAUY_card : 18 * k + 1 ≤ (A ∩ UY.verts).card := by
      have hsub : BY ⊆ (A ∩ UY.verts).biUnion
          (fun a => Finset.univ.filter fun i : Fin (72 * k) => a ∈ (B.bag i).verts) := by
        intro i hi
        rcases hBmeet i with ⟨a, ha⟩
        rw [Finset.mem_inter] at ha
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_inter.mpr ⟨ha.2, Finset.mem_biUnion.mpr ⟨i, hi, ha.1⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩⟩
      have hle : BY.card ≤ 2 * (A ∩ UY.verts).card := by
        calc BY.card ≤ ((A ∩ UY.verts).biUnion fun a => Finset.univ.filter fun i : Fin (72 * k) => a ∈ (B.bag i).verts).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ a ∈ A ∩ UY.verts, (Finset.univ.filter fun i : Fin (72 * k) => a ∈ (B.bag i).verts).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ A ∩ UY.verts, 2 := Finset.sum_le_sum fun a _ => hBcong a
          _ = 2 * (A ∩ UY.verts).card := by simp [Nat.mul_comm]
      omega
    -- Use bidirectional p-linkages between A and T ∩ C to get G - Y walks between UY and C!
    rcases hLink (T ∩ C) Finset.inter_subset_left (by omega) with ⟨⟨L1, hL1_1, hL1_2⟩, ⟨L2, hL2_1, hL2_2⟩⟩
    have hwalk_UY_C : ∃ u ∈ UY.verts, ∃ z ∈ C, (Subdigraph.delete G Y).Reach u z := by
      -- Since |A| = p and L1 starts are p distinct vertices of A, L1 starts = A!
      have hst_inj : Function.Injective (fun r : Fin p => (L1 r).start) := fun r₁ r₂ heq => by
        dsimp at heq; by_contra hne
        exact Finset.disjoint_left.mp (hL1_2 r₁ r₂ hne) (L1 r₁).start_mem (heq ▸ (L1 r₂).start_mem)
      have hst_eq : Finset.univ.image (fun r : Fin p => (L1 r).start) = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact (hL1_1 r).2.1
        · rw [Finset.card_image_of_injective _ hst_inj, Finset.card_univ, Fintype.card_fin, hAcard]
      let R1 := Finset.univ.filter fun r : Fin p => (L1 r).start ∈ A ∩ UY.verts
      have hR1_card : (A ∩ UY.verts).card ≤ R1.card := by
        have hsub_img : A ∩ UY.verts ⊆ R1.image (fun r : Fin p => (L1 r).start) := by
          intro a ha
          have haA : a ∈ Finset.univ.image (fun r : Fin p => (L1 r).start) := by
            rw [hst_eq]; exact (Finset.mem_inter.mp ha).1
          rcases Finset.mem_image.mp haA with ⟨r, _, hr⟩
          exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ ha⟩, hr⟩
        exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      have hex_r : ∃ r ∈ R1, Disjoint (L1 r).vset Y := by
        by_contra hall; push Not at hall
        have hpick : ∀ r ∈ R1, ∃ y ∈ Y, y ∈ (L1 r).vset := fun r hr => by
          rcases Finset.not_disjoint_iff.mp (hall r hr) with ⟨y, hy1, hy2⟩; exact ⟨y, hy2, hy1⟩
        let f : Fin p → Fin n := fun r => if hr : r ∈ R1 then (hpick r hr).choose else (L1 r).start
        have hle : R1.card ≤ Y.card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro r hr
            have hr1 : r ∈ R1 := Finset.mem_coe.mp hr
            simp only [f, hr1, ↓reduceDIte, Finset.mem_coe]
            exact (hpick r hr1).choose_spec.1
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ ∈ R1 := Finset.mem_coe.mp hr₁
            have h2 : r₂ ∈ R1 := Finset.mem_coe.mp hr₂
            simp only [f, h1, h2, ↓reduceDIte] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hL1_2 r₁ r₂ hne)
              (hpick r₁ h1).choose_spec.2 (heq ▸ (hpick r₂ h2).choose_spec.2)
        omega
      rcases hex_r with ⟨r, hr, hdisj⟩
      refine ⟨(L1 r).start, (Finset.mem_inter.mp (Finset.mem_filter.mp hr).2).2,
        (L1 r).finish, (Finset.mem_inter.mp (hL1_1 r).2.2).2, ?_⟩
      refine ⟨⟨(L1 r).verts, (L1 r).hne, fun idx hidx => ?_⟩, rfl, rfl⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj ((L1 r).getElem_mem_vset idx (by omega))⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj ((L1 r).getElem_mem_vset (idx + 1) hidx)⟩,
             (L1 r).hstep idx hidx⟩
    have hwalk_C_UY : ∃ z ∈ C, ∃ u ∈ UY.verts, (Subdigraph.delete G Y).Reach z u := by
      have hfn_inj : Function.Injective (fun r : Fin p => (L2 r).finish) := fun r₁ r₂ heq => by
        dsimp at heq; by_contra hne
        exact Finset.disjoint_left.mp (hL2_2 r₁ r₂ hne) (L2 r₁).finish_mem (heq ▸ (L2 r₂).finish_mem)
      have hfn_eq : Finset.univ.image (fun r : Fin p => (L2 r).finish) = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact (hL2_1 r).2.2
        · rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_univ, Fintype.card_fin, hAcard]
      let R2 := Finset.univ.filter fun r : Fin p => (L2 r).finish ∈ A ∩ UY.verts
      have hR2_card : (A ∩ UY.verts).card ≤ R2.card := by
        have hsub_img : A ∩ UY.verts ⊆ R2.image (fun r : Fin p => (L2 r).finish) := by
          intro a ha
          have haA : a ∈ Finset.univ.image (fun r : Fin p => (L2 r).finish) := by
            rw [hfn_eq]; exact (Finset.mem_inter.mp ha).1
          rcases Finset.mem_image.mp haA with ⟨r, _, hr⟩
          exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ ha⟩, hr⟩
        exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      have hex_r : ∃ r ∈ R2, Disjoint (L2 r).vset Y := by
        by_contra hall; push Not at hall
        have hpick : ∀ r ∈ R2, ∃ y ∈ Y, y ∈ (L2 r).vset := fun r hr => by
          rcases Finset.not_disjoint_iff.mp (hall r hr) with ⟨y, hy1, hy2⟩; exact ⟨y, hy2, hy1⟩
        let f : Fin p → Fin n := fun r => if hr : r ∈ R2 then (hpick r hr).choose else (L2 r).finish
        have hle : R2.card ≤ Y.card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro r hr
            have hr2 : r ∈ R2 := Finset.mem_coe.mp hr
            simp only [f, hr2, ↓reduceDIte, Finset.mem_coe]
            exact (hpick r hr2).choose_spec.1
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ ∈ R2 := Finset.mem_coe.mp hr₁
            have h2 : r₂ ∈ R2 := Finset.mem_coe.mp hr₂
            simp only [f, h1, h2, ↓reduceDIte] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hL2_2 r₁ r₂ hne)
              (hpick r₁ h1).choose_spec.2 (heq ▸ (hpick r₂ h2).choose_spec.2)
        omega
      rcases hex_r with ⟨r, hr, hdisj⟩
      refine ⟨(L2 r).start, (Finset.mem_inter.mp (hL2_1 r).2.1).2,
        (L2 r).finish, (Finset.mem_inter.mp (Finset.mem_filter.mp hr).2).2, ?_⟩
      refine ⟨⟨(L2 r).verts, (L2 r).hne, fun idx hidx => ?_⟩, rfl, rfl⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj ((L2 r).getElem_mem_vset idx (by omega))⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj ((L2 r).getElem_mem_vset (idx + 1) hidx)⟩,
             (L2 r).hstep idx hidx⟩
    -- Conclude every bag i ∈ BY lies in C!
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hCmem).1 with ⟨v0, hv0_sdiff, hv0_eq⟩
    rcases hwalk_UY_C with ⟨u1, hu1, z1, hz1, hreach1⟩
    rcases hwalk_C_UY with ⟨z2, hz2, u2, hu2, hreach2⟩
    rw [← hv0_eq] at hz1 hz2 ⊢
    have hz1_info := (Finset.mem_filter.mp hz1).2
    have hz2_info := (Finset.mem_filter.mp hz2).2
    intro i hdisj_i x hx
    have hiBY : i ∈ BY := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_i⟩
    have hxUY : x ∈ UY.verts := Finset.mem_biUnion.mpr ⟨i, hiBY, hx⟩
    have hx_notY : x ∉ Y := Finset.disjoint_left.mp hdisj_i hx
    have hreach_v0_x : (Subdigraph.delete G Y).Reach v0 x :=
      Subdigraph.reach_trans hz2_info.1
        (Subdigraph.reach_trans hreach2 (Subdigraph.reach_mono hUY_sub_del (hUY_sc.2 u2 hu2 x hxUY)))
    have hreach_x_v0 : (Subdigraph.delete G Y).Reach x v0 :=
      Subdigraph.reach_trans (Subdigraph.reach_mono hUY_sub_del (hUY_sc.2 x hxUY u1 hu1))
        (Subdigraph.reach_trans hreach1 hz1_info.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_notY⟩, hreach_v0_x, hreach_x_v0⟩

end KawarabayashiKreutzer2007

end
