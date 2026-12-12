module

public import Defs
public import DigraphBasics
public import Menger
public import Step1Superadditive
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Step 2: DFS-Stack Strong-Bramble Path (Lemma 3.1) & Well-Linked Spine (Lemma 3.2) -/

/-- Helper: a strongly connected subdigraph contained in `D ∪ U` with no arcs from `D` to `U`
lies entirely in `D` or entirely in `U`. -/
private theorem sc_subset_or_of_no_arc {n : ℕ} {G : Digraph n} {H : Subdigraph G}
    (hsc : H.IsStronglyConnected) {D U : Finset (Fin n)}
    (hsub : H.verts ⊆ D ∪ U)
    (hnoarc : ∀ d ∈ D, ∀ u ∈ U, ¬ G.adj d u) :
    H.verts ⊆ D ∨ H.verts ⊆ U := by
  by_cases hD : (H.verts ∩ D).Nonempty
  · left
    rcases hD with ⟨d₀, hd₀⟩
    rw [Finset.mem_inter] at hd₀
    intro v hv
    by_contra hvD
    have hvU : v ∈ U := (Finset.mem_union.mp (hsub hv)).resolve_left hvD
    rcases hsc.2 d₀ hd₀.1 v hv with ⟨w, hws, hwf⟩
    -- Walk from d₀ ∈ D to v ∈ U inside H must cross from D to U
    have hcross : ∀ k (hk : k < w.verts.length), w.verts[k]'hk ∈ D := by
      intro k
      induction k with
      | zero =>
        intro hk
        have : w.verts[0]'hk = d₀ := hws
        rw [this]; exact hd₀.2
      | succ k ih =>
        intro hk
        have hlt : k < w.verts.length := by omega
        have hkD : w.verts[k]'hlt ∈ D := ih hlt
        have hadj := w.hstep k hk
        have hmem_next : w.verts[k + 1]'hk ∈ H.verts := (H.hadj_mem _ _ hadj).2
        rcases Finset.mem_union.mp (hsub hmem_next) with hD' | hU'
        · exact hD'
        · exact (hnoarc _ hkD _ hU' (H.hadj_sub _ _ hadj)).elim
    have hfinD := hcross (w.verts.length - 1) (Nat.sub_lt w.length_pos Nat.one_pos)
    have : w.verts[w.verts.length - 1]'(Nat.sub_lt w.length_pos Nat.one_pos) = v := hwf
    rw [this] at hfinD
    exact hvD hfinD
  · right
    intro v hv
    rcases Finset.mem_union.mp (hsub hv) with hvD | hvU
    · exact (hD ⟨v, Finset.mem_inter.mpr ⟨hv, hvD⟩⟩).elim
    · exact hvU

/-- **Lemma 3.1 (Path Intersecting a Strong Bramble):**
Every non-empty family of pairwise-intersecting strongly connected subdigraphs in `G` is
intersected by some simple directed path `P` in `G`. -/
theorem bramble_intersecting_path {n : ℕ} (G : Digraph n) {ι : Type*} [Nonempty ι]
    (B : ι → Subdigraph G)
    (hSC : ∀ i, (B i).IsStronglyConnected)
    (hInter : ∀ i j, ((B i).verts ∩ (B j).verts).Nonempty) :
    ∃ P : DWalk G, P.isSimple ∧ ∀ i, (P.vset ∩ (B i).verts).Nonempty := by
  -- DFS state induction on `m = 2 * U.card + L.length`
  suffices hrec : ∀ m (L : List (Fin n)) (D U : Finset (Fin n)),
      2 * U.card + L.length ≤ m →
      L.Nodup →
      (∀ k (hk : k + 1 < L.length), G.adj (L[k]'(by omega)) (L[k + 1]'hk)) →
      Disjoint L.toFinset D → Disjoint L.toFinset U → Disjoint D U →
      L.toFinset ∪ D ∪ U = Finset.univ →
      (∀ d ∈ D, ∀ u ∈ U, ¬ G.adj d u) →
      (∀ i, ¬ (B i).verts ⊆ D) →
      ∃ P : DWalk G, P.isSimple ∧ ∀ i, (P.vset ∩ (B i).verts).Nonempty by
    exact hrec (2 * n) [] ∅ Finset.univ (by simp) List.nodup_nil (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun i hsub => by
        rcases (hSC i).1 with ⟨v, hv⟩
        exact Finset.notMem_empty v (hsub hv))
  intro m
  induction m with
  | zero =>
    intro L D U hm _ _ _ _ _ hpart _ hnotD
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hU0, hL0] at hpart
    simp only [List.toFinset_nil, Finset.empty_union, Finset.union_empty] at hpart
    let i₀ : ι := Classical.arbitrary ι
    exact (hnotD i₀ (by rw [hpart]; exact Finset.subset_univ _)).elim
  | succ m ih =>
    intro L D U hm hnd hchain hLD hLU hDU hpart hnoarc hnotD
    cases hL : L with
    | nil =>
      rw [hL] at hm hpart
      have hUne : U.Nonempty := by
        by_contra hUe
        rw [Finset.not_nonempty_iff_eq_empty] at hUe
        rw [hUe] at hpart
        simp only [List.toFinset_nil, Finset.empty_union, Finset.union_empty] at hpart
        let i₀ : ι := Classical.arbitrary ι
        exact hnotD i₀ (by rw [hpart]; exact Finset.subset_univ _)
      rcases hUne with ⟨u, huU⟩
      have hm' : 2 * (U.erase u).card + [u].length ≤ m := by
        rw [Finset.card_erase_of_mem huU, List.length_singleton]
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
        simp only [List.length_nil, add_zero] at hm
        omega
      apply ih [u] D (U.erase u) hm' (List.nodup_singleton u)
        (fun k hk => by simp at hk)
      · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.disjoint_singleton_left]
        exact Finset.disjoint_right.mp hDU huU
      · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.disjoint_singleton_left]
        exact Finset.notMem_erase u U
      · exact Finset.disjoint_of_subset_right (Finset.erase_subset u U) hDU
      · ext v
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, iff_true]
        have hv : v ∈ (∅ : Finset (Fin n)) ∪ D ∪ U := by
          rw [← List.toFinset_nil, hpart]; exact Finset.mem_univ v
        simp only [Finset.empty_union, Finset.mem_union] at hv
        by_cases hvu : v = u
        · exact Or.inl (Or.inl hvu)
        · rcases hv with hvD | hvU
          · exact Or.inl (Or.inr hvD)
          · exact Or.inr ⟨hvu, hvU⟩
      · intro d hd v hv; exact hnoarc d hd v (Finset.mem_of_mem_erase hv)
      · exact hnotD
    | cons a tl =>
      have hne : L ≠ [] := by rw [hL]; simp
      have hpos : 0 < L.length := List.length_pos_iff.mpr hne
      let x := L[L.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
      have hx_in_L : x ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      by_cases hpush : ∃ u ∈ U, G.adj x u
      · -- Push u onto the end of L
        rcases hpush with ⟨u, huU, hxu⟩
        have hu_notL : u ∉ L := fun h =>
          Finset.disjoint_left.mp hLU (List.mem_toFinset.mpr h) huU
        have hm' : 2 * (U.erase u).card + (L ++ [u]).length ≤ m := by
          rw [Finset.card_erase_of_mem huU, List.length_append, List.length_singleton]
          have hUp : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
          omega
        apply ih (L ++ [u]) D (U.erase u) hm'
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton u, fun v hvL v' hv' heq => ?_⟩
          rw [List.mem_singleton.mp hv'] at heq
          exact hu_notL (heq ▸ hvL)
        · intro k hk
          rw [List.length_append, List.length_singleton] at hk
          by_cases hlt : k + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hchain k hlt
          · have hk_eq : k = L.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : k + 1 - L.length = 0 := by omega
            simp only [h0, List.getElem_singleton]
            have hx_eq : L[k]'(by omega) = x := by simp only [x]; congr 1
            rw [hx_eq]; exact hxu
        · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.disjoint_union_left]
          exact ⟨hLD, Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hDU huU)⟩
        · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_of_subset_right (Finset.erase_subset u U) hLU,
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u U)⟩
        · exact Finset.disjoint_of_subset_right (Finset.erase_subset u U) hDU
        · ext v
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, iff_true]
          have hv : v ∈ L.toFinset ∪ D ∪ U := by rw [hpart]; exact Finset.mem_univ v
          simp only [Finset.mem_union] at hv
          by_cases hvu : v = u
          · exact Or.inl (Or.inl (Or.inr hvu))
          · rcases hv with (hvL | hvD) | hvU
            · exact Or.inl (Or.inl (Or.inl hvL))
            · exact Or.inl (Or.inr hvD)
            · exact Or.inr ⟨hvu, hvU⟩
        · intro d hd v hv; exact hnoarc d hd v (Finset.mem_of_mem_erase hv)
        · exact hnotD
      · -- Pop x from L into D' = insert x D
        push Not at hpush
        let D' := insert x D
        have hnoarc' : ∀ d ∈ D', ∀ u ∈ U, ¬ G.adj d u := by
          intro d hd u hu
          rcases Finset.mem_insert.mp hd with rfl | hdD
          · exact hpush u hu
          · exact hnoarc d hdD u hu
        by_cases hhit : ∃ i₀ : ι, (B i₀).verts ⊆ D'
        · -- L itself is our desired simple directed path meeting every B i!
          rcases hhit with ⟨i₀, hi₀⟩
          let P : DWalk G := ⟨L, hne, hchain⟩
          refine ⟨P, hnd, fun i => ?_⟩
          by_contra hmiss
          rw [Finset.not_nonempty_iff_eq_empty] at hmiss
          have hsub_DU : (B i).verts ⊆ D ∪ U := by
            intro v hv
            have hvu : v ∈ L.toFinset ∪ D ∪ U := by rw [hpart]; exact Finset.mem_univ v
            rcases Finset.mem_union.mp hvu with hLDv | hvU
            · rcases Finset.mem_union.mp hLDv with hvL | hvD
              · exfalso
                have : v ∈ P.vset ∩ (B i).verts := Finset.mem_inter.mpr ⟨hvL, hv⟩
                rw [hmiss] at this; exact Finset.notMem_empty v this
              · exact Finset.mem_union_left _ hvD
            · exact Finset.mem_union_right _ hvU
          rcases sc_subset_or_of_no_arc (hSC i) hsub_DU hnoarc with hsubD | hsubU
          · exact hnotD i hsubD
          · rcases hInter i i₀ with ⟨z, hz⟩
            rw [Finset.mem_inter] at hz
            have hzU : z ∈ U := hsubU hz.1
            have hzD' : z ∈ D' := hi₀ hz.2
            rcases Finset.mem_insert.mp hzD' with rfl | hzD
            · exact Finset.disjoint_left.mp hLU hx_in_L hzU
            · exact Finset.disjoint_left.mp hDU hzD hzU
        · -- Recurse on L' = L.dropLast, D' = insert x D, U
          push Not at hhit
          let L' := L.dropLast
          have hL'_eq : L = L' ++ [x] := by
            have := List.dropLast_append_getLast hne
            have hx_gl : L.getLast hne = x := by
              rw [List.getLast_eq_getElem]
            rw [hx_gl] at this
            exact this.symm
          have hx_not_L' : x ∉ L' := by
            rw [hL'_eq, List.nodup_append] at hnd
            intro hx'
            exact hnd.2.2 x hx' x (List.mem_singleton_self x) rfl
          have hL'_nd : L'.Nodup := by
            rw [hL'_eq, List.nodup_append] at hnd; exact hnd.1
          have hL'_len : L'.length = L.length - 1 := List.length_dropLast
          have hm' : 2 * U.card + L'.length ≤ m := by omega
          apply ih L' D' U hm' hL'_nd
          · intro k hk
            have h1 := hchain k (by omega)
            have hg1 : L'[k]'(by omega) = L[k]'(by omega) := by
              have hlen_lt : k < L'.length := by omega
              calc L'[k]'hlen_lt = (L' ++ [x])[k]'(by rw [List.length_append]; omega) :=
                    (List.getElem_append_left hlen_lt).symm
                _ = L[k]'(by omega) := by congr 1; exact hL'_eq.symm
            have hg2 : L'[k + 1]'hk = L[k + 1]'(by omega) := by
              calc L'[k + 1]'hk = (L' ++ [x])[k + 1]'(by rw [List.length_append]; omega) :=
                    (List.getElem_append_left hk).symm
                _ = L[k + 1]'(by omega) := by congr 1; exact hL'_eq.symm
            rw [hg1, hg2]; exact h1
          · rw [Finset.disjoint_left]
            intro v hvL' hvD'
            rcases Finset.mem_insert.mp hvD' with rfl | hvD
            · exact hx_not_L' (List.mem_toFinset.mp hvL')
            · exact Finset.disjoint_left.mp hLD
                (List.mem_toFinset.mpr (by rw [hL'_eq]; exact List.mem_append_left _ (List.mem_toFinset.mp hvL')))
                hvD
          · rw [Finset.disjoint_left]
            intro v hvL' hvU
            exact Finset.disjoint_left.mp hLU
              (List.mem_toFinset.mpr (by rw [hL'_eq]; exact List.mem_append_left _ (List.mem_toFinset.mp hvL')))
              hvU
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.disjoint_left.mp hLU hx_in_L, hDU⟩
          · ext v
            simp only [D', Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            have hv : v ∈ L.toFinset ∪ D ∪ U := by rw [hpart]; exact Finset.mem_univ v
            simp only [Finset.mem_union] at hv
            rcases hv with (hvL | hvD) | hvU
            · have hvmem : v ∈ L' ++ [x] := hL'_eq ▸ List.mem_toFinset.mp hvL
              rcases List.mem_append.mp hvmem with hvL' | hvx
              · exact Or.inl (Or.inl (List.mem_toFinset.mpr hvL'))
              · exact Or.inl (Or.inr (Or.inl (List.mem_singleton.mp hvx)))
            · exact Or.inl (Or.inr (Or.inr hvD))
            · exact Or.inr hvU
          · exact hnoarc'
          · exact hhit

/-! ### Helper: Bramble Order & Greedy Subpath Partition (Lemma 3.2) -/

/-- A vertex set `H` hits a family `ℱ` of vertex sets if every `S ∈ ℱ` intersects `H`. -/
private def HitsFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) (H : Finset (Fin n)) : Prop :=
  ∀ S ∈ ℱ, (S ∩ H).Nonempty

/-- `ℱ` has hitting order at least `r`. -/
private def OrderAtLeast {n : ℕ} (ℱ : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ H : Finset (Fin n), HitsFamily ℱ H → r ≤ H.card

/-- Helper: vertices of a simple path `P` on index range `[a, b]` (inclusive). -/
private def segVerts {n : ℕ} {G : Digraph n} (P : DWalk G) (a b : ℕ) : Finset (Fin n) :=
  ((Finset.range (b + 1)).filter (fun i => a ≤ i ∧ i < P.verts.length)).image
    (fun i => if hi : i < P.verts.length then P.verts[i]'hi else P.start)

private theorem mem_segVerts_iff {n : ℕ} {G : Digraph n} (P : DWalk G) (a b : ℕ) (v : Fin n) :
    v ∈ segVerts P a b ↔ ∃ (i : ℕ) (hi : i < P.verts.length), a ≤ i ∧ i ≤ b ∧ P.verts[i]'hi = v := by
  simp only [segVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hib, hai, hilt⟩, rfl⟩
    exact ⟨i, hilt, hai, by omega, by simp [hilt]⟩
  · rintro ⟨i, hilt, hai, hib, rfl⟩
    exact ⟨i, ⟨by omega, hai, hilt⟩, by simp [hilt]⟩

private theorem segVerts_disjoint {n : ℕ} {G : Digraph n} {P : DWalk G} (hP : P.isSimple)
    {a₁ b₁ a₂ b₂ : ℕ} (hsep : b₁ < a₂) :
    Disjoint (segVerts P a₁ b₁) (segVerts P a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_segVerts_iff] at hv1 hv2
  rcases hv1 with ⟨i₁, hi₁, _, hb₁, rfl⟩
  rcases hv2 with ⟨i₂, hi₂, ha₂, _, heq⟩
  have hinj := List.nodup_iff_injective_getElem.mp hP
  have hfin := hinj (a₁ := ⟨i₁, hi₁⟩) (a₂ := ⟨i₂, hi₂⟩) heq.symm
  have hval : i₁ = i₂ := by simpa using congrArg Fin.val hfin
  omega

/-- Greedy extraction of `m` consecutive disjoint subpaths of `P` whose corresponding sub-families
each have order `≥ q` (consuming order `≤ q` per step). -/
private theorem greedy_subpath_partition {n : ℕ} {G : Digraph n} (P : DWalk G) (q : ℕ) (hq : 1 ≤ q) :
    ∀ (m : ℕ) (startIdx : ℕ) (ℱ : Finset (Finset (Fin n))),
      startIdx ≤ P.verts.length →
      (∀ S ∈ ℱ, (S ∩ segVerts P startIdx (P.verts.length - 1)).Nonempty) →
      OrderAtLeast ℱ (m * q) →
      ∃ (ends : Fin (m + 1) → ℕ),
        ends 0 = startIdx ∧
        (∀ i : Fin m, ends i.castSucc < ends i.succ) ∧
        ends (Fin.last m) ≤ P.verts.length ∧
        ∀ i : Fin m,
          OrderAtLeast
            (ℱ.filter (fun S => (S ∩ segVerts P (ends i.castSucc) (ends i.succ - 1)).Nonempty))
            q := by
  intro m
  induction m with
  | zero =>
    intro startIdx ℱ hstart _ _
    exact ⟨fun _ => startIdx, rfl, fun i => Fin.elim0 i, hstart, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro startIdx ℱ hstart hmeet hord
    -- Find first b ≥ startIdx such that bags meeting segVerts P startIdx b have order ≥ q
    let meetsUpTo (b : ℕ) := ℱ.filter (fun S => (S ∩ segVerts P startIdx b).Nonempty)
    have hall_eq : meetsUpTo (P.verts.length - 1) = ℱ := by
      ext S
      simp only [meetsUpTo, Finset.mem_filter, and_iff_left_iff_imp]
      exact hmeet S
    have hex_b : ∃ b : ℕ, startIdx ≤ b ∧ b < P.verts.length ∧ OrderAtLeast (meetsUpTo b) q := by
      have hlen_pos : startIdx < P.verts.length := by
        by_contra hge
        have hF_empty : ℱ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          rcases hmeet S hS with ⟨v, hv⟩
          rw [Finset.mem_inter, mem_segVerts_iff] at hv
          rcases hv.2 with ⟨i, hi, h1, h2, _⟩
          omega
        have hord1 : (m + 1) * q ≤ (∅ : Finset (Fin n)).card :=
          hord ∅ (fun S hS => by rw [hF_empty] at hS; exact (Finset.notMem_empty S hS).elim)
        have : 1 ≤ (m + 1) * q := Nat.mul_pos (Nat.succ_pos m) hq
        simp at hord1; omega
      refine ⟨P.verts.length - 1, by omega, Nat.sub_lt P.length_pos Nat.one_pos, ?_⟩
      rw [hall_eq]
      intro H hH
      have := hord H hH
      have hle : q ≤ (m + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos m)
      omega
    let b₀ := Nat.find hex_b
    have hb₀_spec := Nat.find_spec hex_b
    have hb₀_ge : startIdx ≤ b₀ := hb₀_spec.1
    have hb₀_lt : b₀ < P.verts.length := hb₀_spec.2.1
    have hb₀_ord : OrderAtLeast (meetsUpTo b₀) q := hb₀_spec.2.2
    -- Show meetsUpTo b₀ has a hitting set of size ≤ q!
    have hhit_le : ∃ H₀ : Finset (Fin n), HitsFamily (meetsUpTo b₀) H₀ ∧ H₀.card ≤ q := by
      by_cases hb0_eq : b₀ = startIdx
      · refine ⟨{P.verts[startIdx]'(by omega)}, fun S hS => ?_, by simp; omega⟩
        rcases (Finset.mem_filter.mp hS).2 with ⟨v, hv⟩
        rw [Finset.mem_inter, mem_segVerts_iff] at hv
        rcases hv.2 with ⟨i, hi, h1, h2, rfl⟩
        have hieq : i = startIdx := by omega
        subst hieq
        exact ⟨P.verts[i]'hi, Finset.mem_inter.mpr ⟨hv.1, Finset.mem_singleton_self _⟩⟩
      · have hb_prev_lt : b₀ - 1 < b₀ := by omega
        have hnot := Nat.find_min hex_b hb_prev_lt
        have hnot_ord : ¬ OrderAtLeast (meetsUpTo (b₀ - 1)) q := by
          intro ho
          exact hnot ⟨by omega, by omega, ho⟩
        unfold OrderAtLeast at hnot_ord
        push Not at hnot_ord
        rcases hnot_ord with ⟨H₁, hH₁_hit, hH₁_card⟩
        refine ⟨insert (P.verts[b₀]'hb₀_lt) H₁, fun S hS => ?_, ?_⟩
        · rcases (Finset.mem_filter.mp hS).2 with ⟨v, hv⟩
          rw [Finset.mem_inter, mem_segVerts_iff] at hv
          rcases hv.2 with ⟨i, hi, h1, h2, rfl⟩
          by_cases hib : i = b₀
          · exact ⟨P.verts[i]'hi, Finset.mem_inter.mpr ⟨hv.1, by
              have : P.verts[i]'hi = P.verts[b₀]'hb₀_lt := by congr 1
              rw [this]; exact Finset.mem_insert_self _ _⟩⟩
          · have hS_prev : S ∈ meetsUpTo (b₀ - 1) := by
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, ?_⟩
              exact ⟨P.verts[i]'hi, Finset.mem_inter.mpr
                ⟨hv.1, (mem_segVerts_iff P startIdx (b₀ - 1) _).mpr ⟨i, hi, h1, by omega, rfl⟩⟩⟩
            rcases hH₁_hit S hS_prev with ⟨z, hz⟩
            rw [Finset.mem_inter] at hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_insert_of_mem hz.2⟩⟩
        · exact le_trans (Finset.card_insert_le _ _) (by omega)
    rcases hhit_le with ⟨H₀, hH₀_hit, hH₀_card⟩
    let ℱ_rem := ℱ \ meetsUpTo b₀
    have hrem_meet : ∀ S ∈ ℱ_rem, (S ∩ segVerts P (b₀ + 1) (P.verts.length - 1)).Nonempty := by
      intro S hS
      rw [Finset.mem_sdiff] at hS
      rcases hmeet S hS.1 with ⟨v, hv⟩
      rw [Finset.mem_inter, mem_segVerts_iff] at hv
      rcases hv.2 with ⟨i, hi, h1, h2, rfl⟩
      have hi_gt : b₀ + 1 ≤ i := by
        by_contra hle
        apply hS.2
        refine Finset.mem_filter.mpr ⟨hS.1, ⟨P.verts[i]'hi, Finset.mem_inter.mpr
          ⟨hv.1, (mem_segVerts_iff P startIdx b₀ _).mpr ⟨i, hi, h1, by omega, rfl⟩⟩⟩⟩
      exact ⟨P.verts[i]'hi, Finset.mem_inter.mpr
        ⟨hv.1, (mem_segVerts_iff P (b₀ + 1) (P.verts.length - 1) _).mpr ⟨i, hi, hi_gt, h2, rfl⟩⟩⟩
    have hrem_ord : OrderAtLeast ℱ_rem (m * q) := by
      intro H hH
      have htot : HitsFamily ℱ (H ∪ H₀) := by
        intro S hS
        by_cases hSm : S ∈ meetsUpTo b₀
        · rcases hH₀_hit S hSm with ⟨z, hz⟩
          rw [Finset.mem_inter] at hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_union_right _ hz.2⟩⟩
        · rcases hH S (Finset.mem_sdiff.mpr ⟨hS, hSm⟩) with ⟨z, hz⟩
          rw [Finset.mem_inter] at hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_union_left _ hz.2⟩⟩
      have hge := hord (H ∪ H₀) htot
      have hu := Finset.card_union_le H H₀
      have hmul : (m + 1) * q = m * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rcases ih (b₀ + 1) ℱ_rem (by omega) hrem_meet hrem_ord with ⟨ends', he0, hinc, hlast, hord'⟩
    -- Prepend startIdx to ends'
    let ends : Fin (m + 2) → ℕ := Fin.cons startIdx ends'
    refine ⟨ends, rfl, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        change startIdx < ends' 0
        rw [he0]; omega
      | succ i =>
        exact hinc i
    · change ends' (Fin.last m) ≤ P.verts.length
      exact hlast
    · intro i
      cases i using Fin.cases with
      | zero =>
        change OrderAtLeast
          (ℱ.filter (fun S => (S ∩ segVerts P startIdx (ends' 0 - 1)).Nonempty)) q
        rw [he0]
        simpa [meetsUpTo] using hb₀_ord
      | succ i =>
        intro H hH
        apply hord' i H
        intro S hS
        rw [Finset.mem_filter] at hS
        exact hH S (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hS.1).1, hS.2⟩)

/-- **Lemma 3.2 (Well-Linked Spine Linked to `T`):**
Suppose `G` satisfies `StarProp` with hitting set `T` and separator threshold `s ≥ 2p(p + 1)`
(`p ≥ 1`). Then there exist a simple directed path `P` in `G` and a subset `A ⊆ P.vset` of size
`p` such that:
1. `A` is well-linked in `G`; and
2. for every `Z ⊆ T` with `T.card ≤ 2 * Z.card`, `HasLinkage G A Z p` and `HasLinkage G Z A p`. -/
theorem well_linked_spine {n : ℕ} (G : Digraph n) {s p : ℕ} (hp : 1 ≤ p)
    (hs : 2 * p * (p + 1) ≤ s)
    {T : Finset (Fin n)} (hT_star : ∀ X : Finset (Fin n), X.card ≤ s →
      ∃ C : Finset (Fin n),
        nonBipComps G X = {C} ∧
        T.card ≤ (T ∩ C).card + X.card ∧
        T.card < 2 * (T ∩ C).card) :
    ∃ (P : DWalk G) (A : Finset (Fin n)),
      P.isSimple ∧ A ⊆ P.vset ∧ A.card = p ∧
      IsWellLinked G A ∧
      ∀ Z : Finset (Fin n), Z ⊆ T → T.card ≤ 2 * Z.card →
        HasLinkage G A Z p ∧ HasLinkage G Z A p := by
  -- Build the strong bramble ℬ_T = {C_X : |X| < 2p(p+1)}
  let Xdom : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun X : Finset (Fin n) => X.card < 2 * p * (p + 1))
  have hXdom_ne : Xdom.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; nlinarith⟩⟩
  have hC_ex : ∀ X : Xdom, ∃ C : Finset (Fin n),
      nonBipComps G X.val = {C} ∧
      T.card ≤ (T ∩ C).card + X.val.card ∧
      T.card < 2 * (T ∩ C).card := by
    intro X
    have hXcard : X.val.card < 2 * p * (p + 1) := (Finset.mem_filter.mp X.property).2
    exact hT_star X.val (by omega)
  choose CX hCX_eq hCX_ge hCX_half using hC_ex
  have hCX_sc : ∀ X : Xdom, (Subdigraph.induced G (CX X)).IsStronglyConnected := by
    intro X
    have hmem : CX X ∈ nonBipComps G X.val := by rw [hCX_eq X]; exact Finset.mem_singleton_self _
    have himg := (Finset.mem_filter.mp hmem).1
    rcases Finset.mem_image.mp himg with ⟨v, hv, hvEq⟩
    rw [← hvEq]
    exact strongComp_isStronglyConnected G X.val (Finset.mem_sdiff.mp hv).2
  have hCX_disjX : ∀ X : Xdom, Disjoint (CX X) X.val := by
    intro X
    have hmem : CX X ∈ nonBipComps G X.val := by rw [hCX_eq X]; exact Finset.mem_singleton_self _
    have himg := (Finset.mem_filter.mp hmem).1
    rcases Finset.mem_image.mp himg with ⟨v, _, hvEq⟩
    rw [← hvEq, Finset.disjoint_left]
    intro u hu huX
    exact (Finset.mem_sdiff.mp (strongComp_subset_sdiff G X.val v hu)).2 huX
  have hCX_inter : ∀ X₁ X₂ : Xdom, (CX X₁ ∩ CX X₂).Nonempty := by
    intro X₁ X₂
    have h1 := hCX_half X₁
    have h2 := hCX_half X₂
    have hu : ((T ∩ CX X₁) ∪ (T ∩ CX X₂)).card ≤ T.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hcard := Finset.card_union_add_card_inter (T ∩ CX X₁) (T ∩ CX X₂)
    have hpos : 0 < ((T ∩ CX X₁) ∩ (T ∩ CX X₂)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hv
    exact ⟨v, Finset.mem_inter.mpr ⟨hv.1.2, hv.2.2⟩⟩
  -- Apply Lemma 3.1 to obtain a simple path P meeting every CX X
  have : Nonempty Xdom := ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; nlinarith⟩⟩⟩
  rcases bramble_intersecting_path G (fun X : Xdom => Subdigraph.induced G (CX X))
    hCX_sc hCX_inter with ⟨P, hP_simple, hP_meet⟩
  -- Form the vertex-set family ℱ = image of CX, which has order ≥ 2p(p+1)
  let ℱ : Finset (Finset (Fin n)) := Finset.univ.image CX
  have hℱ_meet : ∀ S ∈ ℱ, (S ∩ segVerts P 0 (P.verts.length - 1)).Nonempty := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨X, _, rfl⟩
    rcases hP_meet X with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    have hvlist : v ∈ P.verts := (P.mem_vset_iff v).mp hv.1
    rcases List.mem_iff_getElem.mp hvlist with ⟨i, hi, rfl⟩
    exact ⟨P.verts[i]'hi, Finset.mem_inter.mpr
      ⟨hv.2, (mem_segVerts_iff P 0 (P.verts.length - 1) _).mpr
        ⟨i, hi, Nat.zero_le i, Nat.le_sub_one_of_lt hi, rfl⟩⟩⟩
  have hℱ_ord : OrderAtLeast ℱ (2 * p * (p + 1)) := by
    intro H hH
    by_contra hlt
    push Not at hlt
    let XH : Xdom := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    rcases hH (CX XH) (Finset.mem_image_of_mem CX (Finset.mem_univ XH)) with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact Finset.disjoint_left.mp (hCX_disjX XH) hv.1 hv.2
  -- Greedy partition into 2p consecutive subpaths, each with sub-bramble order ≥ p + 1
  rcases greedy_subpath_partition P (p + 1) (by omega) (2 * p) 0 ℱ (Nat.zero_le _) hℱ_meet hℱ_ord with
    ⟨ends, he0, hinc, hlast, hord⟩
  have hend_mono : ∀ i j : Fin (2 * p + 1), i.val ≤ j.val → ends i ≤ ends j := by
    intro i j hij
    have hstep : ∀ d (a : ℕ) (ha : a + d < 2 * p + 1),
        ends ⟨a, by omega⟩ ≤ ends ⟨a + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact le_rfl
      | succ d ih =>
        intro a ha
        have h1 := ih a (by omega)
        have h2 := hinc ⟨a + d, by omega⟩
        exact le_trans h1 (le_of_lt h2)
    have hdiff := hstep (j.val - i.val) i.val (by have := j.isLt; omega)
    have heqj : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin (2 * p + 1)) = j := by
      ext; dsimp; omega
    have heqi : (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * p + 1)) = i := by ext; rfl
    rw [heqi, heqj] at hdiff
    exact hdiff
  have hend_lt_len : ∀ i : Fin (2 * p), ends i.castSucc < P.verts.length := by
    intro i
    have h1 : ends i.castSucc < ends i.succ := hinc i
    have h2 : ends i.succ ≤ ends (Fin.last (2 * p)) :=
      hend_mono i.succ (Fin.last (2 * p)) (by simp [Fin.last]; omega)
    omega
  -- Define a_i = P.verts[ends (2*i + 1)] (first vertex of P_{2i}, 0-indexed: segment 2*i+1)
  let aIdx : Fin p → ℕ := fun i => ends ⟨2 * i.val + 1, by omega⟩
  have haIdx_lt : ∀ i : Fin p, aIdx i < P.verts.length :=
    fun i => hend_lt_len ⟨2 * i.val + 1, by omega⟩
  let aVert : Fin p → Fin n := fun i => P.verts[aIdx i]'(haIdx_lt i)
  have haIdx_strict : ∀ i j : Fin p, i.val < j.val → aIdx i < aIdx j := by
    intro i j hij
    have h1 := hinc ⟨2 * i.val + 1, by omega⟩
    have h2 := hend_mono ⟨2 * i.val + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega)
    exact lt_of_lt_of_le h1 h2
  have haVert_inj : Function.Injective aVert := by
    intro i j heq
    have hinj := List.nodup_iff_injective_getElem.mp hP_simple
    have hfin := hinj (a₁ := ⟨aIdx i, haIdx_lt i⟩) (a₂ := ⟨aIdx j, haIdx_lt j⟩) heq
    have hval : aIdx i = aIdx j := by simpa using congrArg Fin.val hfin
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hval (ne_of_lt (haIdx_strict i j hlt))
    · exact absurd hval (ne_of_gt (haIdx_strict j i hgt))
  let A : Finset (Fin n) := Finset.univ.image aVert
  have hA_sub : A ⊆ P.vset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact P.getElem_mem_vset (aIdx i) (haIdx_lt i)
  have hA_card : A.card = p := by
    rw [Finset.card_image_of_injective _ haVert_inj, Finset.card_univ, Fintype.card_fin]
  -- Out-segment for i: segVerts P (ends (2i+1)) (ends (2i+2) - 1) (starts at aVert i)
  -- In-segment for j: segVerts P (ends (2j)) (ends (2j+1)) (ends at aVert j)
  let outSeg (i : Fin p) : Finset (Fin n) :=
    segVerts P (ends ⟨2 * i.val + 1, by omega⟩) (ends ⟨2 * i.val + 2, by omega⟩ - 1)
  let inSeg (j : Fin p) : Finset (Fin n) :=
    segVerts P (ends ⟨2 * j.val, by omega⟩) (ends ⟨2 * j.val + 1, by omega⟩)
  have houtSeg_disj : ∀ i₁ i₂ : Fin p, i₁ ≠ i₂ → Disjoint (outSeg i₁) (outSeg i₂) := by
    intro i₁ i₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply segVerts_disjoint hP_simple
      have h1 : ends ⟨2 * i₁.val + 1, by omega⟩ < ends ⟨2 * i₁.val + 2, by omega⟩ :=
        hinc ⟨2 * i₁.val + 1, by omega⟩
      have h2 := hend_mono ⟨2 * i₁.val + 2, by omega⟩ ⟨2 * i₂.val + 1, by omega⟩ (by dsimp; omega)
      omega
    · exact (segVerts_disjoint hP_simple (by
        have h1 : ends ⟨2 * i₂.val + 1, by omega⟩ < ends ⟨2 * i₂.val + 2, by omega⟩ :=
          hinc ⟨2 * i₂.val + 1, by omega⟩
        have h2 := hend_mono ⟨2 * i₂.val + 2, by omega⟩ ⟨2 * i₁.val + 1, by omega⟩ (by dsimp; omega)
        omega)).symm
  have hinSeg_disj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (inSeg j₁) (inSeg j₂) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · apply segVerts_disjoint hP_simple
      have h1 := hinc ⟨2 * j₁.val + 1, by omega⟩
      have h2 := hend_mono ⟨2 * j₁.val + 2, by omega⟩ ⟨2 * j₂.val, by omega⟩ (by dsimp; omega)
      exact lt_of_lt_of_le h1 h2
    · exact (segVerts_disjoint hP_simple (by
        have h1 := hinc ⟨2 * j₂.val + 1, by omega⟩
        have h2 := hend_mono ⟨2 * j₂.val + 2, by omega⟩ ⟨2 * j₁.val, by omega⟩ (by dsimp; omega)
        exact lt_of_lt_of_le h1 h2)).symm
  -- Helper: given S of size ≤ p avoiding outSeg i, there is a bag B₁ = CX X₁ avoiding S and
  -- reachable from aVert i in G - S!
  have hout_reach : ∀ (S : Finset (Fin n)) (hS : S.card ≤ p) (i : Fin p)
      (hdisj : Disjoint (outSeg i) S),
      ∃ X₁ : Xdom, Disjoint (CX X₁) S ∧
        ∃ w : DWalk G, w.start = aVert i ∧ w.finish ∈ CX X₁ ∧ Disjoint w.vset S := by
    intro S hS i hdisj
    have hnot_hit : ¬ HitsFamily
        (ℱ.filter (fun B => (B ∩ outSeg i).Nonempty)) S := by
      intro hhit
      have := hord ⟨2 * i.val + 1, by omega⟩ S hhit
      omega
    unfold HitsFamily at hnot_hit
    push Not at hnot_hit
    rcases hnot_hit with ⟨B, hBmem, hBdisj⟩
    rw [Finset.mem_filter] at hBmem
    rcases Finset.mem_image.mp hBmem.1 with ⟨X₁, _, rfl⟩
    have hBdisj' : Disjoint (CX X₁) S := Finset.disjoint_iff_inter_eq_empty.mpr hBdisj
    rcases hBmem.2 with ⟨v, hv⟩
    rw [Finset.mem_inter, mem_segVerts_iff] at hv
    rcases hv.2 with ⟨idx, hidx, hge, hle, rfl⟩
    let w := P.subwalk (aIdx i) idx hge hidx
    refine ⟨X₁, hBdisj', w, DWalk.subwalk_start _ _ _ _ _, by rw [DWalk.subwalk_finish]; exact hv.1, ?_⟩
    rw [Finset.disjoint_left]
    intro u hu huS
    have hulist : u ∈ w.verts := (w.mem_vset_iff u).mp hu
    rcases List.mem_iff_getElem.mp hulist with ⟨k, hk, rfl⟩
    have hlen_w : w.verts.length = idx - aIdx i + 1 := DWalk.subwalk_length P (aIdx i) idx hge hidx
    have hu_seg : w.verts[k]'hk ∈ outSeg i := by
      rw [mem_segVerts_iff]
      refine ⟨aIdx i + k, by dsimp [aIdx] at hlen_w ⊢; omega, by dsimp [aIdx]; omega, by dsimp [aIdx] at hlen_w ⊢; omega, ?_⟩
      simp [w, DWalk.subwalk, List.getElem_take, List.getElem_drop]
    exact Finset.disjoint_left.mp hdisj hu_seg huS
  -- Symmetric helper for inSeg j: bag B₂ = CX X₂ avoiding S that reaches aVert j in G - S!
  have hin_reach : ∀ (S : Finset (Fin n)) (hS : S.card ≤ p) (j : Fin p)
      (hdisj : Disjoint (inSeg j) S),
      ∃ X₂ : Xdom, Disjoint (CX X₂) S ∧
        ∃ w : DWalk G, w.start ∈ CX X₂ ∧ w.finish = aVert j ∧ Disjoint w.vset S := by
    intro S hS j hdisj
    let seg2j := segVerts P (ends ⟨2 * j.val, by omega⟩) (ends ⟨2 * j.val + 1, by omega⟩ - 1)
    have hnot_hit : ¬ HitsFamily (ℱ.filter (fun B => (B ∩ seg2j).Nonempty)) S := by
      intro hhit
      have := hord ⟨2 * j.val, by omega⟩ S hhit
      omega
    unfold HitsFamily at hnot_hit
    push Not at hnot_hit
    rcases hnot_hit with ⟨B, hBmem, hBdisj⟩
    rw [Finset.mem_filter] at hBmem
    rcases Finset.mem_image.mp hBmem.1 with ⟨X₂, _, rfl⟩
    have hBdisj' : Disjoint (CX X₂) S := Finset.disjoint_iff_inter_eq_empty.mpr hBdisj
    rcases hBmem.2 with ⟨v, hv⟩
    rw [Finset.mem_inter, mem_segVerts_iff] at hv
    rcases hv.2 with ⟨idx, hidx, hge, hle, rfl⟩
    have hidx_le : idx ≤ aIdx j := by dsimp [aIdx]; omega
    let w := P.subwalk idx (aIdx j) hidx_le (haIdx_lt j)
    refine ⟨X₂, hBdisj', w, by rw [DWalk.subwalk_start]; exact hv.1,
      DWalk.subwalk_finish _ _ _ _ _, ?_⟩
    rw [Finset.disjoint_left]
    intro u hu huS
    have hulist : u ∈ w.verts := (w.mem_vset_iff u).mp hu
    rcases List.mem_iff_getElem.mp hulist with ⟨k, hk, rfl⟩
    have hlen_w : w.verts.length = aIdx j - idx + 1 := DWalk.subwalk_length P idx (aIdx j) hidx_le (haIdx_lt j)
    have hu_seg : w.verts[k]'hk ∈ inSeg j := by
      rw [mem_segVerts_iff]
      refine ⟨idx + k, by have := haIdx_lt j; omega, by omega, by dsimp [aIdx] at hlen_w ⊢; omega, ?_⟩
      simp [w, DWalk.subwalk, List.getElem_take, List.getElem_drop]
    exact Finset.disjoint_left.mp hdisj hu_seg huS
  -- Helper: lifting a walk inside induced G B to a walk in G avoiding S when Disjoint B S
  have hbag_walk : ∀ (B S : Finset (Fin n)) (hSC : (Subdigraph.induced G B).IsStronglyConnected)
      (hdisj : Disjoint B S) {u v : Fin n} (hu : u ∈ B) (hv : v ∈ B),
      ∃ w : DWalk G, w.start = u ∧ w.finish = v ∧ Disjoint w.vset S := by
    intro B S hSC hdisj u v hu hv
    rcases hSC.2 u hu v hv with ⟨w, hws, hwf⟩
    refine ⟨w.mapMono (G₁ := (Subdigraph.induced G B).toDigraph) (G₂ := G)
      (fun _ _ h => h.2.2), hws, hwf, ?_⟩
    rw [DWalk.mapMono_vset, Finset.disjoint_left]
    intro z hz hzS
    have hzB : z ∈ B := by
      have hzlist : z ∈ w.verts := (w.mem_vset_iff z).mp hz
      rcases List.mem_iff_getElem.mp hzlist with ⟨k, hk, rfl⟩
      by_cases hlen1 : w.verts.length = 1
      · have hk0 : k = 0 := by omega
        subst hk0; change w.start ∈ B; rw [hws]; exact hu
      · by_cases hkl : k + 1 < w.verts.length
        · exact (w.hstep k hkl).1
        · have hkpos : 0 < k := by omega
          have hst := w.hstep (k - 1) (by omega)
          have heq : k - 1 + 1 = k := by omega
          simpa [heq] using hst.2.1
    exact Finset.disjoint_left.mp hdisj hzB hzS
  -- Now prove both claims (1) well-linkedness of A and (2) linkages with Z!
  refine ⟨P, A, hP_simple, hA_sub, hA_card, ?_, ?_⟩
  · -- (1) IsWellLinked G A
    intro X Y hXA hYA hXY
    rcases menger_theorem G X Y X.card with hL | ⟨S, hSsep, hScard⟩
    · exact hL
    · exfalso
      have hXle : X.card ≤ p := by rw [← hA_card]; exact Finset.card_le_card hXA
      -- Find i ∈ Fin p with aVert i ∈ X and Disjoint (outSeg i) S
      let IX : Finset (Fin p) := Finset.univ.filter (fun i => aVert i ∈ X)
      have hIX_card : IX.card = X.card := by
        have himg : IX.image aVert = X := by
          ext v; simp only [IX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hvX
            rcases Finset.mem_image.mp (hXA hvX) with ⟨i, _, rfl⟩
            exact ⟨i, hvX, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ haVert_inj]
      have hex_i : ∃ i ∈ IX, Disjoint (outSeg i) S := by
        by_contra hall
        push Not at hall
        have hmeet_each : ∀ i ∈ IX, ∃ s ∈ S, s ∈ outSeg i := by
          intro i hi
          have hnd := hall i hi
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨s, hsi, hsS⟩
          exact ⟨s, hsS, hsi⟩
        choose pick hpickS hpickSeg using hmeet_each
        have hcard_le : IX.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ IX then pick i hi else P.start)
            (fun i hi => by simp [Finset.mem_coe.mp hi, hpickS i (Finset.mem_coe.mp hi)]) ?_
          intro i₁ hi₁ i₂ hi₂ heq
          have h1 := Finset.mem_coe.mp hi₁
          have h2 := Finset.mem_coe.mp hi₂
          simp only [h1, h2, ↓reduceDIte] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (houtSeg_disj i₁ i₂ hne) (hpickSeg i₁ h1)
            (heq ▸ hpickSeg i₂ h2)
        omega
      -- Symmetrically find j ∈ Fin p with aVert j ∈ Y and Disjoint (inSeg j) S
      let IY : Finset (Fin p) := Finset.univ.filter (fun j => aVert j ∈ Y)
      have hIY_card : IY.card = Y.card := by
        have himg : IY.image aVert = Y := by
          ext v; simp only [IY, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hvY
            rcases Finset.mem_image.mp (hYA hvY) with ⟨j, _, rfl⟩
            exact ⟨j, hvY, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ haVert_inj]
      have hex_j : ∃ j ∈ IY, Disjoint (inSeg j) S := by
        by_contra hall
        push Not at hall
        have hmeet_each : ∀ j ∈ IY, ∃ s ∈ S, s ∈ inSeg j := by
          intro j hj
          have hnd := hall j hj
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨s, hsj, hsS⟩
          exact ⟨s, hsS, hsj⟩
        choose pick hpickS hpickSeg using hmeet_each
        have hcard_le : IY.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun j => if hj : j ∈ IY then pick j hj else P.start)
            (fun j hj => by simp [Finset.mem_coe.mp hj, hpickS j (Finset.mem_coe.mp hj)]) ?_
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 := Finset.mem_coe.mp hj₁
          have h2 := Finset.mem_coe.mp hj₂
          simp only [h1, h2, ↓reduceDIte] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hinSeg_disj j₁ j₂ hne) (hpickSeg j₁ h1)
            (heq ▸ hpickSeg j₂ h2)
        omega
      rcases hex_i with ⟨i, hiIX, hdisj_i⟩
      rcases hex_j with ⟨j, hjIY, hdisj_j⟩
      rcases hout_reach S (by omega) i hdisj_i with ⟨X₁, hX₁S, w₁, hw₁s, hw₁f, hw₁S⟩
      rcases hin_reach S (by omega) j hdisj_j with ⟨X₂, hX₂S, w₂, hw₂s, hw₂f, hw₂S⟩
      rcases hCX_inter X₁ X₂ with ⟨z, hz⟩
      rw [Finset.mem_inter] at hz
      rcases hbag_walk (CX X₁) S (hCX_sc X₁) hX₁S hw₁f hz.1 with ⟨wb₁, hwb₁s, hwb₁f, hwb₁S⟩
      rcases hbag_walk (CX X₂) S (hCX_sc X₂) hX₂S hz.2 hw₂s with ⟨wb₂, hwb₂s, hwb₂f, hwb₂S⟩
      let w12 := w₁.append wb₁ hwb₁s.symm
      let w123 := w12.append wb₂ (by rw [DWalk.append_finish, hwb₁f, hwb₂s])
      let wall := w123.append w₂ (by rw [DWalk.append_finish, hwb₂f])
      have hws : wall.start ∈ X := by
        rw [DWalk.append_start, DWalk.append_start, DWalk.append_start, hw₁s]
        exact (Finset.mem_filter.mp hiIX).2
      have hwf : wall.finish ∈ Y := by
        rw [DWalk.append_finish, hw₂f]
        exact (Finset.mem_filter.mp hjIY).2
      rcases hSsep wall hws hwf with ⟨s, hs⟩
      rw [Finset.mem_inter, DWalk.append_vset, DWalk.append_vset, DWalk.append_vset] at hs
      rcases Finset.mem_union.mp hs.1 with hs123 | hs2
      · rcases Finset.mem_union.mp hs123 with hs12 | hsb2
        · rcases Finset.mem_union.mp hs12 with hs1 | hsb1
          · exact Finset.disjoint_left.mp hw₁S hs1 hs.2
          · exact Finset.disjoint_left.mp hwb₁S hsb1 hs.2
        · exact Finset.disjoint_left.mp hwb₂S hsb2 hs.2
      · exact Finset.disjoint_left.mp hw₂S hs2 hs.2
  · -- (2) Linkages of order p between A and Z (for any Z ⊆ T with |T| ≤ 2|Z|)
    intro Z hZT hZhalf
    have hCX_inter_Z : ∀ X : Xdom, (CX X ∩ Z).Nonempty := by
      intro X
      have h1 := hCX_half X
      have hu : ((T ∩ CX X) ∪ Z).card ≤ T.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hZT)
      have hcard := Finset.card_union_add_card_inter (T ∩ CX X) Z
      have hpos : 0 < ((T ∩ CX X) ∩ Z).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
      rw [Finset.mem_inter, Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.mpr ⟨hv.1.2, hv.2⟩⟩
    constructor
    · -- Linkage A ~> Z of order p
      rcases menger_theorem G A Z p with hL | ⟨S, hSsep, hScard⟩
      · exact hL
      · exfalso
        have hex_i : ∃ i : Fin p, Disjoint (outSeg i) S := by
          by_contra hall
          push Not at hall
          have hmeet_each : ∀ i : Fin p, ∃ s ∈ S, s ∈ outSeg i := by
            intro i
            have hnd := hall i
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨s, hsi, hsS⟩
            exact ⟨s, hsS, hsi⟩
          choose pick hpickS hpickSeg using hmeet_each
          have hcard_le : (Finset.univ : Finset (Fin p)).card ≤ S.card := by
            refine Finset.card_le_card_of_injOn pick (fun i _ => hpickS i) ?_
            intro i₁ _ i₂ _ heq
            by_contra hne
            exact Finset.disjoint_left.mp (houtSeg_disj i₁ i₂ hne) (hpickSeg i₁)
              (heq ▸ hpickSeg i₂)
          simp at hcard_le; omega
        rcases hex_i with ⟨i, hdisj_i⟩
        rcases hout_reach S (by omega) i hdisj_i with ⟨X₁, hX₁S, w₁, hw₁s, hw₁f, hw₁S⟩
        rcases hCX_inter_Z X₁ with ⟨z, hz⟩
        rw [Finset.mem_inter] at hz
        rcases hbag_walk (CX X₁) S (hCX_sc X₁) hX₁S hw₁f hz.1 with ⟨wb, hwbs, hwbf, hwbS⟩
        let wall := w₁.append wb hwbs.symm
        have hws : wall.start ∈ A := by
          rw [DWalk.append_start, hw₁s]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hwf : wall.finish ∈ Z := by rw [DWalk.append_finish, hwbf]; exact hz.2
        rcases hSsep wall hws hwf with ⟨s, hs⟩
        rw [Finset.mem_inter, DWalk.append_vset] at hs
        rcases Finset.mem_union.mp hs.1 with h1 | h2
        · exact Finset.disjoint_left.mp hw₁S h1 hs.2
        · exact Finset.disjoint_left.mp hwbS h2 hs.2
    · -- Linkage Z ~> A of order p
      rcases menger_theorem G Z A p with hL | ⟨S, hSsep, hScard⟩
      · exact hL
      · exfalso
        have hex_j : ∃ j : Fin p, Disjoint (inSeg j) S := by
          by_contra hall
          push Not at hall
          have hmeet_each : ∀ j : Fin p, ∃ s ∈ S, s ∈ inSeg j := by
            intro j
            have hnd := hall j
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨s, hsj, hsS⟩
            exact ⟨s, hsS, hsj⟩
          choose pick hpickS hpickSeg using hmeet_each
          have hcard_le : (Finset.univ : Finset (Fin p)).card ≤ S.card := by
            refine Finset.card_le_card_of_injOn pick (fun j _ => hpickS j) ?_
            intro j₁ _ j₂ _ heq
            by_contra hne
            exact Finset.disjoint_left.mp (hinSeg_disj j₁ j₂ hne) (hpickSeg j₁)
              (heq ▸ hpickSeg j₂)
          simp at hcard_le; omega
        rcases hex_j with ⟨j, hdisj_j⟩
        rcases hin_reach S (by omega) j hdisj_j with ⟨X₂, hX₂S, w₂, hw₂s, hw₂f, hw₂S⟩
        rcases hCX_inter_Z X₂ with ⟨z, hz⟩
        rw [Finset.mem_inter] at hz
        rcases hbag_walk (CX X₂) S (hCX_sc X₂) hX₂S hz.1 hw₂s with ⟨wb, hwbs, hwbf, hwbS⟩
        let wall := wb.append w₂ hwbf
        have hws : wall.start ∈ Z := by rw [DWalk.append_start, hwbs]; exact hz.2
        have hwf : wall.finish ∈ A := by
          rw [DWalk.append_finish, hw₂f]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        rcases hSsep wall hws hwf with ⟨s, hs⟩
        rw [Finset.mem_inter, DWalk.append_vset] at hs
        rcases Finset.mem_union.mp hs.1 with h1 | h2
        · exact Finset.disjoint_left.mp hwbS h1 hs.2
        · exact Finset.disjoint_left.mp hw₂S h2 hs.2

end KawarabayashiKreutzer2007

end

