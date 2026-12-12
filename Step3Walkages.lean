module

public import Defs
public import DigraphBasics
public import KtMinor
public import WalkageBasics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Step 3 (Part 2): Lemmas 4.9–4.11 and Theorem 4.12 -/

/-- Well-linkedness is hereditary on subsets. -/
theorem isWellLinked_mono {n : ℕ} {G : Digraph n} {X Y : Finset (Fin n)}
    (hsub : Y ⊆ X) (hwl : IsWellLinked G X) : IsWellLinked G Y :=
  fun A B hA hB hcard => hwl A B (Finset.Subset.trans hA hsub) (Finset.Subset.trans hB hsub) hcard

/-- Helper: vertex at index `k - i` of `w.subwalk i j` equals `w.verts[k]`. -/
theorem subwalk_mem_of_between {n : ℕ} {G : Digraph n} (w : DWalk G) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) (hj : j < w.verts.length) :
    w.verts[k]'(by omega) ∈ (w.subwalk i j (le_trans hik hkj) hj).vset := by
  have hlen : k - i < (w.subwalk i j (le_trans hik hkj) hj).verts.length := by
    rw [DWalk.subwalk_length]; omega
  have hget : (w.subwalk i j (le_trans hik hkj) hj).verts[k - i]'hlen = w.verts[k]'(by omega) := by
    simp only [DWalk.subwalk, List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← hget]
  exact DWalk.getElem_mem_vset _ _ hlen

/-- Helper: index-preserving transversal across `r` walk families of size `m ≥ lISM d r`
whenever every pairwise bipartite intersection graph has no min-degree `d` subgraph. -/
theorem walkage_transversal_of_low_bip_degen {n r m d : ℕ} {G : Digraph n}
    (F : Fin r → Fin m → DWalk G) (hm : UGraph.lISM d r ≤ m)
    (hlow : ∀ a b : Fin r, a ≠ b → ¬ (bipWalkInterGraph (F a) (F b)).HasMinDeg d) :
    ∃ pick : Fin r → Fin m, IsWalkage (fun a => F a (pick a)) := by
  let H : UGraph (Fin r × Fin m) := {
    adj := fun x y => x.1 ≠ y.1 ∧ ((F x.1 x.2).vset ∩ (F y.1 y.2).vset).Nonempty
    symm := fun x y h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
    loopless := fun x h => h.1 rfl
  }
  let parts : Fin r → Finset (Fin r × Fin m) := fun a => Finset.univ.image (fun q : Fin m => (a, q))
  have hdisj : ∀ a b : Fin r, a ≠ b → Disjoint (parts a) (parts b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rcases Finset.mem_image.mp hxa with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨_, _, h⟩
    exact hab (congrArg Prod.fst h).symm
  have hsize : ∀ a : Fin r, UGraph.lISM d r ≤ (parts a).card := by
    intro a
    rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => (Prod.mk.inj h).2), Finset.card_univ, Fintype.card_fin]
    exact hm
  have hdegen : ∀ a b : Fin r, a ≠ b → ¬ H.HasMinDegIn (parts a ∪ parts b) d := by
    intro a b hab ⟨T, hTsub, hTne, hTdeg⟩
    apply hlow a b hab
    -- Embed T ⊆ parts a ∪ parts b into Fin m ⊕ Fin m
    let emb : Fin r × Fin m → Fin m ⊕ Fin m := fun x =>
      if x.1 = a then Sum.inl x.2 else Sum.inr x.2
    let T' : Finset (Fin m ⊕ Fin m) := T.image emb
    have hemb_inj : Set.InjOn emb (T : Set (Fin r × Fin m)) := by
      intro x hx y hy heq
      have hx' := hTsub hx; have hy' := hTsub hy
      rcases Finset.mem_union.mp hx' with hxa | hxb <;>
        rcases Finset.mem_union.mp hy' with hya | hyb
      · rcases Finset.mem_image.mp hxa with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hya with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte] at heq
        exact Prod.ext rfl (Sum.inl_injective heq)
      · rcases Finset.mem_image.mp hxa with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hyb with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte, hab.symm] at heq; cases heq
      · rcases Finset.mem_image.mp hxb with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hya with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte, hab.symm] at heq; cases heq
      · rcases Finset.mem_image.mp hxb with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hyb with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte, hab.symm] at heq
        exact Prod.ext rfl (Sum.inr_injective heq)
    have hemb_adj : ∀ x ∈ T, ∀ y ∈ T, H.adj x y → (bipWalkInterGraph (F a) (F b)).adj (emb x) (emb y) := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp (hTsub hx) with hxa | hxb <;>
        rcases Finset.mem_union.mp (hTsub hy) with hya | hyb
      · rcases Finset.mem_image.mp hxa with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hya with ⟨q₂, _, rfl⟩
        exact (hxy.1 rfl).elim
      · rcases Finset.mem_image.mp hxa with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hyb with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte, hab.symm]
        exact hxy.2
      · rcases Finset.mem_image.mp hxb with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hya with ⟨q₂, _, rfl⟩
        simp only [emb, ↓reduceIte, hab.symm, bipWalkInterGraph]
        rw [Finset.inter_comm]; exact hxy.2
      · rcases Finset.mem_image.mp hxb with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hyb with ⟨q₂, _, rfl⟩
        exact (hxy.1 rfl).elim
    refine ⟨T', Finset.subset_univ _, hTne.image emb, fun u hu => ?_⟩
    rcases Finset.mem_image.mp hu with ⟨x, hxT, hux⟩
    rw [← hux]
    have hdx := hTdeg x hxT
    have hle : H.degIn T x ≤ (bipWalkInterGraph (F a) (F b)).degIn T' (emb x) := by
      have hdeg1 : H.degIn T x = (T.filter (fun y => H.adj x y)).card := by
        unfold UGraph.degIn; congr 1; ext; simp
      have hdeg2 : (bipWalkInterGraph (F a) (F b)).degIn T' (emb x) =
          (T'.filter (fun z => (bipWalkInterGraph (F a) (F b)).adj (emb x) z)).card := by
        unfold UGraph.degIn; congr 1
      have hinj_sub : Set.InjOn emb ↑(T.filter (fun y => H.adj x y)) :=
        hemb_inj.mono (fun y hy => (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1)
      have hsub_img : (T.filter (fun y => H.adj x y)).image emb ⊆
          T'.filter (fun z => (bipWalkInterGraph (F a) (F b)).adj (emb x) z) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        have hy' := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem emb hy'.1, hemb_adj x hxT y hy'.1 hy'.2⟩
      rw [hdeg1, hdeg2]
      calc (T.filter (fun y => H.adj x y)).card
          = ((T.filter (fun y => H.adj x y)).image emb).card := (Finset.card_image_of_injOn hinj_sub).symm
        _ ≤ (T'.filter (fun z => (bipWalkInterGraph (F a) (F b)).adj (emb x) z)).card :=
            Finset.card_le_card hsub_img
    omega
  rcases UGraph.multipartite_indep_transversal H parts hdisj hsize
      (fun a b hab => by convert hdegen a b hab) with ⟨f, hfmem, hfind⟩
  have hpick_ex : ∀ a : Fin r, ∃ q : Fin m, f a = (a, q) := fun a => by
    rcases Finset.mem_image.mp (hfmem a) with ⟨q, _, hq⟩; exact ⟨q, hq.symm⟩
  choose pick hpick using hpick_ex
  refine ⟨pick, fun a b hab => ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  intro hne
  have hnot := hfind a b hab
  rw [hpick a, hpick b] at hnot
  exact hnot ⟨hab, hne⟩

/-- Helper: given `r` closed walkages of size `m ≥ lISM (dCM t) r` all meeting `A`,
either `G` has a congestion-`≤ 2` strong bramble of size `t` meeting `A`, or we can
select one walk from each family to form a closed walkage of size `r`. -/
theorem closed_walkage_transversal_or_bramble {n r m t : ℕ} {G : Digraph n} (ht : 1 ≤ t)
    (A : Finset (Fin n)) (Z : Fin r → Fin m → DWalk G)
    (hwalk : ∀ a, IsWalkage (Z a))
    (hclosed : ∀ a q, (Z a q).isClosed)
    (hmeet : ∀ a q, ((Z a q).vset ∩ A).Nonempty)
    (hm : UGraph.lISM (UGraph.dCM t) r ≤ m) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty) ∨
    (∃ pick : Fin r → Fin m, IsWalkage (fun a => Z a (pick a))) := by
  by_cases hpair : ∃ a b : Fin r, a ≠ b ∧ (bipWalkInterGraph (Z a) (Z b)).HasMinDeg (UGraph.dCM t)
  · left
    rcases hpair with ⟨a, b, _, hdense⟩
    let Zpair : Fin (m + m) → DWalk G := fun k =>
      if hk : k.val < m then Z a ⟨k.val, hk⟩ else Z b ⟨k.val - m, by omega⟩
    have hZpair_cl : ∀ k, (Zpair k).isClosed := fun k => by
      dsimp [Zpair]; split_ifs <;> exact hclosed _ _
    have hZpair_meet : ∀ k, ((Zpair k).vset ∩ A).Nonempty := fun k => by
      dsimp [Zpair]; split_ifs <;> exact hmeet _ _
    have hZpair_cong : ∀ v : Fin n, (Finset.univ.filter (fun k : Fin (m + m) => v ∈ (Zpair k).vset)).card ≤ 2 := by
      intro v
      let S1 := Finset.univ.filter (fun k : Fin (m + m) => k.val < m ∧ v ∈ (Zpair k).vset)
      let S2 := Finset.univ.filter (fun k : Fin (m + m) => ¬ k.val < m ∧ v ∈ (Zpair k).vset)
      have hsub : Finset.univ.filter (fun k : Fin (m + m) => v ∈ (Zpair k).vset) ⊆ S1 ∪ S2 := by
        intro k hk
        have hv := (Finset.mem_filter.mp hk).2
        by_cases hlt : k.val < m
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hv⟩)
      have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun k₁ h1 k₂ h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨hl1, hv1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨hl2, hv2⟩
        simp only [Zpair, hl1, hl2, ↓reduceDIte] at hv1 hv2
        by_contra hne
        have hne' : (⟨k₁.val, hl1⟩ : Fin m) ≠ ⟨k₂.val, hl2⟩ := fun h =>
          hne (Fin.ext (by simpa using congrArg Fin.val h))
        exact Finset.disjoint_left.mp (hwalk a _ _ hne') hv1 hv2
      have hS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun k₁ h1 k₂ h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨hl1, hv1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨hl2, hv2⟩
        simp only [Zpair, hl1, hl2, ↓reduceDIte] at hv1 hv2
        by_contra hne
        have hne' : (⟨k₁.val - m, by omega⟩ : Fin m) ≠ ⟨k₂.val - m, by omega⟩ := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact Finset.disjoint_left.mp (hwalk b _ _ hne') hv1 hv2
      have hcu := Finset.card_union_le S1 S2
      have hcle := Finset.card_le_card hsub; omega
    have hZpair_dense : (walkInterGraph Zpair).HasMinDeg (UGraph.dCM t) := by
      rcases hdense with ⟨Vsub, _, hVne, hVdeg⟩
      let enc : Fin m ⊕ Fin m → Fin (m + m) := fun x => match x with
        | Sum.inl q => ⟨q.val, by omega⟩
        | Sum.inr q => ⟨m + q.val, by omega⟩
      have henc_inj : Function.Injective enc := by
        intro x y heq
        cases x with
        | inl q₁ =>
          cases y with
          | inl q₂ => exact congrArg Sum.inl (Fin.ext (by simpa [enc] using congrArg Fin.val heq))
          | inr q₂ => have := congrArg Fin.val heq; dsimp [enc] at this; omega
        | inr q₁ =>
          cases y with
          | inl q₂ => have := congrArg Fin.val heq; dsimp [enc] at this; omega
          | inr q₂ => exact congrArg Sum.inr (Fin.ext (by have := congrArg Fin.val heq; dsimp [enc] at this; omega))
      have henc_walk : ∀ x, Zpair (enc x) = match x with | Sum.inl q => Z a q | Sum.inr q => Z b q := by
        intro x; cases x with
        | inl q => simp [Zpair, enc, q.isLt]
        | inr q =>
          have hnot : ¬ (m + q.val < m) := by omega
          simp only [Zpair, enc, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      refine ⟨Vsub.image enc, Finset.subset_univ _, hVne.image enc, fun u hu => ?_⟩
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      have hdx := hVdeg x hx
      have hle : (bipWalkInterGraph (Z a) (Z b)).degIn Vsub x ≤ (walkInterGraph Zpair).degIn (Vsub.image enc) (enc x) := by
        unfold UGraph.degIn
        refine Finset.card_le_card_of_injOn enc ?_ (fun _ _ _ _ h => henc_inj h)
        intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_image_of_mem enc hy.1, ?_, ?_⟩
        · intro heq; exact (bipWalkInterGraph (Z a) (Z b)).loopless x (henc_inj heq ▸ hy.2)
        · rw [henc_walk x, henc_walk y]
          cases x with
          | inl q₁ => cases y with
            | inl _ => exact hy.2.elim
            | inr q₂ => exact hy.2
          | inr q₁ => cases y with
            | inl q₂ => rw [Finset.inter_comm]; exact hy.2
            | inr _ => exact hy.2.elim
      omega
    exact dense_closed_walks_to_bramble ht A Zpair hZpair_cl hZpair_cong hZpair_meet hZpair_dense
  · right
    push Not at hpair
    exact walkage_transversal_of_low_bip_degen Z hm hpair

/-! ### Lemma 4.9: Untangled to Cyclic Well-Linked Walkage -/

def sCWS (t w : ℕ) : ℕ := UGraph.lISM (UGraph.dCM t) w
def uCWS (t w : ℕ) : ℕ := UGraph.lISM (dCE t (sCWS t w)) w
def D0CWS (t w : ℕ) : ℕ := dCE t (2 * w)
def sPrimeCWS (t w : ℕ) : ℕ := sCWS t w + 2 * D0CWS t w * (2 * w)
def uPrimeCWS (t w : ℕ) : ℕ := uCWS t w + 2 * D0CWS t w * (2 * w)
def lCWS (t ℓ w : ℕ) : ℕ := ℓ + 2 * wSW t (sPrimeCWS t w) (uPrimeCWS t w)
def wCWS (t w : ℕ) : ℕ := (2 * uPrimeCWS t w + 1) * (2 * w) + 1

private theorem sCWS_le_uCWS (t w : ℕ) : sCWS t w ≤ uCWS t w := by
  have hdCM : UGraph.dCM t ≤ dCE t (sCWS t w) := by
    have hs1 : 1 ≤ sCWS t w := by dsimp [sCWS, UGraph.lISM]; omega
    have hd1 : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    have h1 : UGraph.dCM t ≤ wCW t (sCWS t w) := by dsimp [wCW]; nlinarith
    have h2 : wCW t (sCWS t w) ≤ dCE t (sCWS t w) := by dsimp [dCE, dP]; nlinarith
    omega
  change 8 * UGraph.dCM t * w * w + 2 ≤ 8 * dCE t (sCWS t w) * w * w + 2
  have : 8 * UGraph.dCM t * w * w ≤ 8 * dCE t (sCWS t w) * w * w := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left 8 hdCM
  omega

/-- **Lemma 4.9 (Untangled to Cyclic Well-Linked Walkage):**
Given an untangled walkage `W` of size `w' ≥ wCWS t w` (`t ≥ 1, ℓ ≥ 1, w ≥ 1`), where each `W i`
carries `ℓ' ≥ lCWS t ℓ w` distinct vertices in `A` at strictly increasing canonical positions
`pos i : Fin ℓ' → ℕ` whose total union is well-linked, then either:
(a) `G` contains a strong bramble of size `t` and congestion `≤ 2` meeting `A`; or
(b) there is a closed walkage `W'' : Fin w → DWalk G` and injective `jIdx : Fin w → Fin w'` together
with offsets `off : Fin w → ℕ` (`off r + ℓ ≤ ℓ'`) such that each `W'' r` contains the consecutive
block `{(W (jIdx r)).verts[pos (jIdx r) (off r + k)] : k < ℓ}`. -/
theorem untangled_to_cyclic_well_linked {n w' ℓ' t ℓ w : ℕ} {G : Digraph n}
    (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (hw : 1 ≤ w)
    (hw' : wCWS t w ≤ w') (hℓ' : lCWS t ℓ w ≤ ℓ')
    (A : Finset (Fin n)) {W : Fin w' → DWalk G} (hWunt : HasUntangled W)
    (pos : Fin w' → Fin ℓ' → ℕ)
    (hpos_lt : ∀ i k, pos i k < (W i).verts.length)
    (hpos_mono : ∀ i (k₁ k₂ : Fin ℓ'), k₁.val < k₂.val → pos i k₁ < pos i k₂)
    (hpos_memA : ∀ i k, (W i).verts[pos i k]'(hpos_lt i k) ∈ A)
    (hpos_inj : ∀ i, Function.Injective (fun k : Fin ℓ' => (W i).verts[pos i k]'(hpos_lt i k)))
    (hwl : IsWellLinked G (Finset.univ.biUnion fun i : Fin w' =>
      Finset.univ.image fun k : Fin ℓ' => (W i).verts[pos i k]'(hpos_lt i k))) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty) ∨
    (∃ (W'' : Fin w → DWalk G) (jIdx : Fin w → Fin w') (off : Fin w → ℕ),
      IsWalkage W'' ∧ Function.Injective jIdx ∧
      (∀ r : Fin w, (W'' r).isClosed ∧ ∃ hoff : off r + ℓ ≤ ℓ',
        ∀ (k : ℕ) (hk : k < ℓ),
          (W (jIdx r)).verts[pos (jIdx r) ⟨off r + k, by omega⟩]'(hpos_lt _ _) ∈ (W'' r).vset)) := by
  let s := sCWS t w
  let u := uCWS t w
  let D0 := D0CWS t w
  let s' := sPrimeCWS t w
  let u' := uPrimeCWS t w
  let m := wSW t s' u'
  have hs_pos : 1 ≤ s := by dsimp [s, sCWS, UGraph.lISM]; omega
  have hu_pos : 1 ≤ u := by dsimp [u, uCWS, UGraph.lISM]; omega
  have hs'_pos : 1 ≤ s' := by dsimp [s', sPrimeCWS]; omega
  have hu'_pos : 1 ≤ u' := by dsimp [u', uPrimeCWS]; omega
  have hs'_le_u' : s' ≤ u' := by
    have := sCWS_le_uCWS t w
    dsimp [s', u', sPrimeCWS, uPrimeCWS]; omega
  have hD0_pos : 1 ≤ D0 := by
    have : 1 ≤ UGraph.dCM t := le_trans (by decide) (le_max_left 2 (48 * t * t))
    have : 1 ≤ wCW t (2 * w) := by dsimp [wCW]; nlinarith
    dsimp [D0, D0CWS, dCE, dP]; nlinarith
  have hm_le : ℓ + 2 * m ≤ ℓ' := hℓ'
  have hWmeet : MeetsA A W := fun i =>
    ⟨(W i).verts[pos i ⟨0, by omega⟩]'(hpos_lt i _),
     Finset.mem_inter.mpr ⟨DWalk.getElem_mem_vset _ _ _, hpos_memA i _⟩⟩
  let vert (i : Fin w') (k : Fin ℓ') : Fin n := (W i).verts[pos i k]'(hpos_lt i k)
  let Aall : Finset (Fin n) := Finset.univ.biUnion fun i : Fin w' => Finset.univ.image (vert i)
  let Afirst (i : Fin w') : Finset (Fin n) :=
    (Finset.univ : Finset (Fin m)).image fun r => vert i ⟨r.val, by omega⟩
  let Alast (i : Fin w') : Finset (Fin n) :=
    (Finset.univ : Finset (Fin m)).image fun r => vert i ⟨ℓ' - m + r.val, by omega⟩
  have hAfirst_card : ∀ i, (Afirst i).card = m := fun i => by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := congrArg Fin.val (hpos_inj i h); exact Fin.ext (by simpa using this)),
      Finset.card_univ, Fintype.card_fin]
  have hAlast_card : ∀ i, (Alast i).card = m := fun i => by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := congrArg Fin.val (hpos_inj i h); dsimp at this; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hAfirst_sub : ∀ i, Afirst i ⊆ Aall := fun i v hv => by
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hAlast_sub : ∀ i, Alast i ⊆ Aall := fun i v hv => by
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  -- For each i, obtain a linkage Q_i of size m from Alast i to Afirst i, and apply Lemma 4.8!
  have hQstep : ∀ i : Fin w',
      (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty) ∨
      (∃ (sz : ℕ) (Q' : Fin sz → DWalk G),
        IsWalkage Q' ∧ MeetsA A Q' ∧
        ((sz = s' ∧ IsCyclic Q') ∨ (sz = u' ∧ HasUntangled Q')) ∧
        ∀ q : Fin sz, (Q' q).start ∈ Alast i ∧ (Q' q).finish ∈ Afirst i) := by
    intro i
    have hlink := hwl (Alast i) (Afirst i) (hAlast_sub i) (hAfirst_sub i)
      ((hAlast_card i).trans (hAfirst_card i).symm)
    rw [hAlast_card i] at hlink
    rcases hlink with ⟨Q, hQ1, hQ2⟩
    have hQmeet : MeetsA A Q := fun q => by
      rcases Finset.mem_image.mp (hQ1 q).2.1 with ⟨r, _, hr⟩
      exact ⟨(Q q).start, Finset.mem_inter.mpr ⟨(Q q).start_mem, hr ▸ hpos_memA i _⟩⟩
    have hQwl : IsWellLinked G (Finset.univ.image (fun q => (Q q).start) ∪
                                Finset.univ.image (fun q => (Q q).finish)) := by
      apply isWellLinked_mono _ hwl
      refine Finset.union_subset ?_ ?_
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact hAlast_sub i (hQ1 q).2.1
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact hAfirst_sub i (hQ1 q).2.2
    rcases structure_well_linked_walkage ht hs'_pos hu'_pos le_rfl A hQ2 hQmeet hQwl with
      hB | ⟨idx, hidx, hcyc⟩ | ⟨idx, hidx, hunt⟩
    · exact Or.inl hB
    · right
      refine ⟨s', fun q => Q (idx q), fun q₁ q₂ hne => hQ2 _ _ (fun h => hne (hidx h)),
        fun q => hQmeet (idx q), Or.inl ⟨rfl, hcyc⟩, fun q => ⟨(hQ1 (idx q)).2.1, (hQ1 (idx q)).2.2⟩⟩
    · right
      refine ⟨u', fun q => Q (idx q), fun q₁ q₂ hne => hQ2 _ _ (fun h => hne (hidx h)),
        fun q => hQmeet (idx q), Or.inr ⟨rfl, hunt⟩, fun q => ⟨(hQ1 (idx q)).2.1, (hQ1 (idx q)).2.2⟩⟩
  by_cases hB1 : ∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty
  · exact Or.inl hB1
  have hQ'_ex : ∀ i : Fin w', ∃ (sz : ℕ) (Q' : Fin sz → DWalk G),
      IsWalkage Q' ∧ MeetsA A Q' ∧
      ((sz = s' ∧ IsCyclic Q') ∨ (sz = u' ∧ HasUntangled Q')) ∧
      ∀ q : Fin sz, (Q' q).start ∈ Alast i ∧ (Q' q).finish ∈ Afirst i :=
    fun i => (hQstep i).resolve_left hB1
  choose sz Q' hQ'walk hQ'meet hQ'str hQ'end using hQ'_ex
  -- Check if any bipWalkInterGraph W (Q' i) has min-degree ≥ D0
  by_cases hD0hit : ∃ i : Fin w', (bipWalkInterGraph W (Q' i)).HasMinDeg D0
  · rcases hD0hit with ⟨i, hdense⟩
    have hSstr : IsStructured (Q' i) := by
      rcases hQ'str i with ⟨_, hc⟩ | ⟨_, hu⟩
      · exact Or.inl hc
      · exact Or.inr hu
    rcases bowtie_lemma ht (by omega : 1 ≤ 2 * w) A hWunt hWmeet hSstr hdense with
      hB | ⟨Z, idxW, _, hZwalk, hidxW, _, hZprop⟩
    · exact Or.inl hB
    · right
      refine ⟨fun r => Z ⟨r.val, by omega⟩, fun r => idxW ⟨r.val, by omega⟩, fun _ => 0,
        fun r₁ r₂ hne => hZwalk _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))),
        fun r₁ r₂ heq => Fin.ext (by simpa using congrArg Fin.val (hidxW heq)),
        fun r => ⟨(hZprop ⟨r.val, by omega⟩).1, by dsimp; omega, fun k hk =>
          (hZprop ⟨r.val, by omega⟩).2.1 (DWalk.getElem_mem_vset _ _ _)⟩⟩
  · push Not at hD0hit
    -- Heavy sets T_i = { b ≠ i : b meets ≥ 2*D0 walks of Q' i }
    let Ti (i : Fin w') : Finset (Fin w') :=
      Finset.univ.filter fun b => b ≠ i ∧
        2 * D0 ≤ (Finset.univ.filter fun q : Fin (sz i) => ((W b).vset ∩ (Q' i q).vset).Nonempty).card
    have hsz_bounds : ∀ i, s' ≤ sz i ∧ sz i ≤ u' := fun i => by
      rcases hQ'str i with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hTi_lt : ∀ i : Fin w', (Ti i).card < u' := by
      intro i
      by_contra hge
      have hsz_le : sz i ≤ (Ti i).card := by have := (hsz_bounds i).2; omega
      obtain ⟨Tsub, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hsz_le
      let H := bipWalkInterGraph W (Q' i)
      let Vsub : Finset (Fin w' ⊕ Fin (sz i)) := Tsub.image Sum.inl ∪ (Finset.univ : Finset (Fin (sz i))).image Sum.inr
      have hVdisj : Disjoint (Tsub.image Sum.inl) ((Finset.univ : Finset (Fin (sz i))).image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hVcard : Vsub.card = 2 * sz i := by
        rw [Finset.card_union_of_disjoint hVdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin, hTcard]; omega
      have hVne : Vsub.Nonempty := Finset.card_pos.mp (by have := (hsz_bounds i).1; omega)
      -- Count edges in Vsub: both halves sum to the same number ≥ 2 * D0 * sz i!
      have hsumL : ∑ b ∈ Tsub, H.degIn Vsub (Sum.inl b) ≥ 2 * D0 * sz i := by
        have hterm : ∀ b ∈ Tsub, 2 * D0 ≤ H.degIn Vsub (Sum.inl b) := fun b hb => by
          have hbT := (Finset.mem_filter.mp (hTsub hb)).2.2
          have hbij : (Finset.univ.filter fun q : Fin (sz i) => ((W b).vset ∩ (Q' i q).vset).Nonempty).card =
              H.degIn Vsub (Sum.inl b) := by
            unfold UGraph.degIn
            refine Finset.card_bij (fun q _ => Sum.inr q) ?_ (fun _ _ _ _ h => Sum.inr_injective h) ?_
            · intro q hq
              exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)),
                (Finset.mem_filter.mp hq).2⟩
            · intro y hy
              rw [Finset.mem_filter] at hy
              cases y with
              | inl _ => exact hy.2.elim
              | inr q => exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
          omega
        calc 2 * D0 * sz i = ∑ _b ∈ Tsub, (2 * D0) := by simp [hTcard, Nat.mul_comm]
          _ ≤ ∑ b ∈ Tsub, H.degIn Vsub (Sum.inl b) := Finset.sum_le_sum hterm
      have hsumR : ∑ q : Fin (sz i), H.degIn Vsub (Sum.inr q) = ∑ b ∈ Tsub, H.degIn Vsub (Sum.inl b) := by
        have h1 : ∀ b ∈ Tsub, H.degIn Vsub (Sum.inl b) =
            ∑ q : Fin (sz i), if ((W b).vset ∩ (Q' i q).vset).Nonempty then 1 else 0 := by
          intro b _
          rw [Finset.sum_boole, Nat.cast_id]
          unfold UGraph.degIn
          refine Finset.card_bij (fun y hy => match y with | Sum.inr q => q | Sum.inl _ => ⟨0, by
              have : False := (Finset.mem_filter.mp hy).2; exact this.elim⟩) ?_ ?_ ?_
          · intro y hy; cases y with
            | inl _ => exact ((Finset.mem_filter.mp hy).2).elim
            | inr q => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
          · intro y₁ hy₁ y₂ hy₂ heq; cases y₁ with
            | inl _ => exact ((Finset.mem_filter.mp hy₁).2).elim
            | inr _ => cases y₂ with
              | inl _ => exact ((Finset.mem_filter.mp hy₂).2).elim
              | inr _ => exact congrArg Sum.inr heq
          · intro q hq; rw [Finset.mem_filter] at hq
            exact ⟨Sum.inr q, Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)), hq.2⟩, rfl⟩
        have h2 : ∀ q : Fin (sz i), H.degIn Vsub (Sum.inr q) =
            ∑ b ∈ Tsub, if ((W b).vset ∩ (Q' i q).vset).Nonempty then 1 else 0 := by
          intro q
          rw [Finset.sum_boole, Nat.cast_id]
          unfold UGraph.degIn
          refine Finset.card_bij (fun x hx => match x with | Sum.inl b => b | Sum.inr _ => ⟨0, by
              have : False := (Finset.mem_filter.mp hx).2; exact this.elim⟩) ?_ ?_ ?_
          · intro x hx; cases x with
            | inr _ => exact ((Finset.mem_filter.mp hx).2).elim
            | inl b =>
              rw [Finset.mem_filter] at hx ⊢
              rcases Finset.mem_union.mp hx.1 with hL | hR
              · rcases Finset.mem_image.mp hL with ⟨b', hb', h⟩
                cases Sum.inl_injective h; exact ⟨hb', hx.2⟩
              · rcases Finset.mem_image.mp hR with ⟨_, _, h⟩; cases h
          · intro x₁ hx₁ x₂ hx₂ heq; cases x₁ with
            | inr _ => exact ((Finset.mem_filter.mp hx₁).2).elim
            | inl _ => cases x₂ with
              | inr _ => exact ((Finset.mem_filter.mp hx₂).2).elim
              | inl _ => exact congrArg Sum.inl heq
          · intro b hb; rw [Finset.mem_filter] at hb
            exact ⟨Sum.inl b, Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb.1), hb.2⟩, rfl⟩
        rw [Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_congr rfl h1, Finset.sum_comm]
      have hedge : H.edgeCount2 Vsub = 2 * ∑ b ∈ Tsub, H.degIn Vsub (Sum.inl b) := by
        unfold UGraph.edgeCount2
        rw [Finset.sum_union hVdisj,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl_injective h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr_injective h), hsumR]
        omega
      have havg : (2 * D0) * Vsub.card ≤ H.edgeCount2 Vsub := by
        rw [hVcard, hedge]; nlinarith
      rcases UGraph.avg_deg_to_min_deg H (by omega : 1 ≤ 2 * D0) hVne havg with ⟨T, hTsub', hTne', hTdeg'⟩
      exact hD0hit i ⟨T, Finset.subset_univ _, hTne', fun v hv => by
        have := hTdeg' v hv; dsimp [H] at this; omega⟩
    -- Undirected heavy graph Uheavy on Fin w'
    let Uheavy : UGraph (Fin w') := {
      adj := fun a b => a ≠ b ∧ (b ∈ Ti a ∨ a ∈ Ti b)
      symm := fun a b h => ⟨h.1.symm, h.2.symm⟩
      loopless := fun a h => h.1 rfl
    }
    have hUheavy_nd : ¬ Uheavy.HasMinDeg (2 * u' + 1) := by
      rintro ⟨S, _, hSne, hSdeg⟩
      have hlower : (2 * u' + 1) * S.card ≤ Uheavy.edgeCount2 S := by
        calc (2 * u' + 1) * S.card = ∑ _a ∈ S, (2 * u' + 1) := by simp [Nat.mul_comm]
          _ ≤ ∑ a ∈ S, Uheavy.degIn S a := Finset.sum_le_sum hSdeg
          _ = Uheavy.edgeCount2 S := rfl
      have hupper : Uheavy.edgeCount2 S ≤ 2 * u' * S.card := by
        have hstep1 : ∀ a ∈ S, Uheavy.degIn S a ≤
            (S.filter fun b => b ∈ Ti a).card + (S.filter fun b => a ∈ Ti b).card := by
          intro a _
          have hsub : S.filter (fun b => Uheavy.adj a b) ⊆
              (S.filter fun b => b ∈ Ti a) ∪ (S.filter fun b => a ∈ Ti b) := by
            intro b hb
            rw [Finset.mem_filter] at hb
            rcases hb.2.2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb.1, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb.1, h2⟩)
          have hdeg : Uheavy.degIn S a = (S.filter (fun b => Uheavy.adj a b)).card := by
            unfold UGraph.degIn; congr 1; ext; simp
          rw [hdeg]
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hsum_swap : ∑ a ∈ S, (S.filter fun b => a ∈ Ti b).card =
            ∑ b ∈ S, (S.filter fun a => a ∈ Ti b).card := by
          have h1 : ∀ a ∈ S, (S.filter fun b => a ∈ Ti b).card = ∑ b ∈ S, if a ∈ Ti b then 1 else 0 :=
            fun a _ => by rw [Finset.sum_boole, Nat.cast_id]
          have h2 : ∀ b ∈ S, (S.filter fun a => a ∈ Ti b).card = ∑ a ∈ S, if a ∈ Ti b then 1 else 0 :=
            fun b _ => by rw [Finset.sum_boole, Nat.cast_id]
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
        have hbound : ∑ a ∈ S, (S.filter fun b => b ∈ Ti a).card ≤ u' * S.card := by
          calc ∑ a ∈ S, (S.filter fun b => b ∈ Ti a).card
              ≤ ∑ a ∈ S, (Ti a).card := Finset.sum_le_sum fun a _ =>
                  Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).2)
            _ ≤ ∑ _a ∈ S, u' := Finset.sum_le_sum fun a _ => le_of_lt (hTi_lt a)
            _ = u' * S.card := by simp [Nat.mul_comm]
        calc Uheavy.edgeCount2 S = ∑ a ∈ S, Uheavy.degIn S a := rfl
          _ ≤ ∑ a ∈ S, ((S.filter fun b => b ∈ Ti a).card + (S.filter fun b => a ∈ Ti b).card) :=
              Finset.sum_le_sum hstep1
          _ = ∑ a ∈ S, (S.filter fun b => b ∈ Ti a).card + ∑ a ∈ S, (S.filter fun b => a ∈ Ti b).card :=
              Finset.sum_add_distrib
          _ = 2 * ∑ a ∈ S, (S.filter fun b => b ∈ Ti a).card := by rw [hsum_swap]; omega
          _ ≤ 2 * (u' * S.card) := Nat.mul_le_mul_left 2 hbound
          _ = 2 * u' * S.card := by ring
      have hpos : 0 < S.card := Finset.card_pos.mpr hSne
      nlinarith
    rcases UGraph.greedy_indep_of_not_hasMinDegIn Uheavy (by omega : 1 ≤ 2 * u' + 1) hUheavy_nd with
      ⟨Ind, _, hInd, hIndCard⟩
    have h2w_le : 2 * w ≤ Ind.card := by
      have hw1 : (2 * u' + 1) * (2 * w) + 1 ≤ (2 * u' + 1) * Ind.card := by
        rw [Finset.card_univ, Fintype.card_fin] at hIndCard
        dsimp [wCWS] at hw'
        change (2 * u' + 1) * (2 * w) + 1 ≤ w' at hw'
        omega
      by_contra hlt
      have : Ind.card + 1 ≤ 2 * w := by omega
      have : (2 * u' + 1) * Ind.card ≤ (2 * u' + 1) * (2 * w) := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨subI, hsubI, hsubI_card⟩ := Finset.exists_subset_card_eq h2w_le
    let eI : Fin (2 * w) ≃ subI := (Fintype.equivFinOfCardEq (by simp [hsubI_card])).symm
    let jMap : Fin (2 * w) → Fin w' := fun a => (eI a).val
    have hjMap_inj : Function.Injective jMap := fun a b h => eI.injective (Subtype.ext h)
    -- For each a : Fin (2*w), trim Q' (jMap a) to walks disjoint from all W (jMap b) (b ≠ a)!
    have htrim : ∀ a : Fin (2 * w), ∃ (sz2 : ℕ) (Q2 : Fin sz2 → DWalk G),
        IsWalkage Q2 ∧ MeetsA A Q2 ∧
        ((sz2 = s ∧ IsCyclic Q2) ∨ (sz2 = u ∧ HasUntangled Q2)) ∧
        (∀ q : Fin sz2, (Q2 q).start ∈ Alast (jMap a) ∧ (Q2 q).finish ∈ Afirst (jMap a)) ∧
        (∀ q : Fin sz2, ∀ b : Fin (2 * w), b ≠ a → Disjoint (Q2 q).vset (W (jMap b)).vset) := by
      intro a
      let bad : Finset (Fin (sz (jMap a))) :=
        (Finset.univ.erase a).biUnion fun b =>
          Finset.univ.filter fun q => ((W (jMap b)).vset ∩ (Q' (jMap a) q).vset).Nonempty
      have hbad_le : bad.card ≤ 2 * D0 * (2 * w) := by
        have hstep : ∀ b ∈ Finset.univ.erase a,
            (Finset.univ.filter fun q : Fin (sz (jMap a)) =>
              ((W (jMap b)).vset ∩ (Q' (jMap a) q).vset).Nonempty).card ≤ 2 * D0 := by
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hnot_adj := hInd (jMap a) (hsubI (eI a).property) (jMap b) (hsubI (eI b).property)
          have hnot_Ti : jMap b ∉ Ti (jMap a) := fun hmem =>
            hnot_adj ⟨fun h => hba (hjMap_inj h.symm), Or.inl hmem⟩
          by_contra hgt
          exact hnot_Ti (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hba (hjMap_inj h), by omega⟩)
        calc bad.card ≤ ∑ b ∈ Finset.univ.erase a,
              (Finset.univ.filter fun q => ((W (jMap b)).vset ∩ (Q' (jMap a) q).vset).Nonempty).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ Finset.univ.erase a, (2 * D0) := Finset.sum_le_sum hstep
          _ = (Finset.univ.erase a).card * (2 * D0) := by simp
          _ ≤ (2 * w) * (2 * D0) := by
              have : (Finset.univ.erase a).card ≤ (Finset.univ : Finset (Fin (2 * w))).card :=
                Finset.card_le_card (Finset.erase_subset _ _)
              simp only [Finset.card_univ, Fintype.card_fin] at this
              exact Nat.mul_le_mul_right _ this
          _ = 2 * D0 * (2 * w) := Nat.mul_comm _ _
      let good := (Finset.univ : Finset (Fin (sz (jMap a)))) \ bad
      have hgood_card : sz (jMap a) - 2 * D0 * (2 * w) ≤ good.card := by
        have h1 : good.card = sz (jMap a) - bad.card := by
          dsimp [good]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hgood_disj : ∀ q ∈ good, ∀ b : Fin (2 * w), b ≠ a → Disjoint (Q' (jMap a) q).vset (W (jMap b)).vset := by
        intro q hq b hba
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne
        have hmem_bad : q ∈ bad := Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.inter_comm]; exact hne⟩⟩
        exact (Finset.mem_sdiff.mp hq).2 hmem_bad
      rcases hQ'str (jMap a) with ⟨hsz_eq, hcyc⟩ | ⟨hsz_eq, hunt⟩
      · have hs_le : s ≤ good.card := by
          have hdef : s' = s + 2 * D0 * (2 * w) := rfl
          omega
        obtain ⟨subG, hsubG, hsubG_card⟩ := Finset.exists_subset_card_eq hs_le
        let emb := subG.orderEmbOfFin hsubG_card
        rcases hcyc with ⟨Z, hZwalk, hZprop⟩
        refine ⟨s, fun q => Q' (jMap a) (emb q),
          fun q₁ q₂ hne => hQ'walk _ _ _ (fun h => hne (emb.injective h)),
          fun q => hQ'meet _ (emb q),
          Or.inl ⟨rfl, ⟨fun q => Z (emb q), fun q₁ q₂ hne => hZwalk _ _ (fun h => hne (emb.injective h)),
            fun q => hZprop (emb q)⟩⟩,
          fun q => hQ'end _ (emb q),
          fun q b hba => hgood_disj (emb q) (hsubG (Finset.orderEmbOfFin_mem subG hsubG_card q)) b hba⟩
      · have hu_le : u ≤ good.card := by
          have hdef : u' = u + 2 * D0 * (2 * w) := rfl
          omega
        obtain ⟨subG, hsubG, hsubG_card⟩ := Finset.exists_subset_card_eq hu_le
        let emb := subG.orderEmbOfFin hsubG_card
        have hmono : ∀ q₁ q₂ : Fin u, q₁.val < q₂.val → (emb q₁).val < (emb q₂).val :=
          fun q₁ q₂ h => emb.strictMono h
        refine ⟨u, fun q => Q' (jMap a) (emb q),
          fun q₁ q₂ hne => hQ'walk _ _ _ (fun h => hne (emb.injective h)),
          fun q => hQ'meet _ (emb q),
          Or.inr ⟨rfl, untangled_subwalkage hunt (fun q => emb q) hmono⟩,
          fun q => hQ'end _ (emb q),
          fun q b hba => hgood_disj (emb q) (hsubG (Finset.orderEmbOfFin_mem subG hsubG_card q)) b hba⟩
    choose sz2 Q2 hQ2walk hQ2meet hQ2str hQ2end hQ2disj using htrim
    -- Partition Fin (2*w) into Zcyc (contains a cyclic subwalkage of size s) and Zunt (complement)
    let Zcyc : Finset (Fin (2 * w)) := Finset.univ.filter fun a =>
      ∃ sub : Fin s → Fin (sz2 a), Function.Injective sub ∧ IsCyclic (fun q => Q2 a (sub q))
    let Zunt : Finset (Fin (2 * w)) := Finset.univ \ Zcyc
    -- Helper: once we pick w indices `sel : Fin w → Fin (2*w)` (injective) and pairwise disjoint walks
    -- `Qpick : Fin w → DWalk G` with Qpick r ∈ Q2 (sel r), close them along W (jMap (sel r))!
    have hclose : ∀ (sel : Fin w → Fin (2 * w)) (hsel : Function.Injective sel)
        (qPick : ∀ r : Fin w, Fin (sz2 (sel r))),
        IsWalkage (fun r => Q2 (sel r) (qPick r)) →
        ∃ (W'' : Fin w → DWalk G) (jIdx : Fin w → Fin w') (off : Fin w → ℕ),
          IsWalkage W'' ∧ Function.Injective jIdx ∧
          (∀ r : Fin w, (W'' r).isClosed ∧ ∃ hoff : off r + ℓ ≤ ℓ',
            ∀ (k : ℕ) (hk : k < ℓ),
              (W (jIdx r)).verts[pos (jIdx r) ⟨off r + k, by omega⟩]'(hpos_lt _ _) ∈ (W'' r).vset) := by
      intro sel hsel qPick hQpick_walk
      have hmk : ∀ r : Fin w, ∃ Wc : DWalk G,
          Wc.isClosed ∧
          Wc.vset ⊆ (Q2 (sel r) (qPick r)).vset ∪ (W (jMap (sel r))).vset ∧
          ∀ (k : ℕ) (hk : k < ℓ),
            (W (jMap (sel r))).verts[pos (jMap (sel r)) ⟨m + k, by omega⟩]'(hpos_lt _ _) ∈ Wc.vset := by
        intro r
        have hend := hQ2end (sel r) (qPick r)
        rcases Finset.mem_image.mp hend.1 with ⟨kLast, _, hkLast⟩
        rcases Finset.mem_image.mp hend.2 with ⟨kFirst, _, hkFirst⟩
        let i := jMap (sel r)
        let idx1 : Fin ℓ' := ⟨kFirst.val, by omega⟩
        let idx2 : Fin ℓ' := ⟨ℓ' - m + kLast.val, by omega⟩
        have hlt12 : pos i idx1 < pos i idx2 := hpos_mono i idx1 idx2 (by dsimp [idx1, idx2]; omega)
        let S := (W i).subwalk (pos i idx1) (pos i idx2) (le_of_lt hlt12) (hpos_lt i idx2)
        have hjoin : (Q2 (sel r) (qPick r)).finish = S.start := by
          rw [DWalk.subwalk_start]; exact hkFirst.symm
        let Wc := (Q2 (sel r) (qPick r)).append S hjoin
        refine ⟨Wc, ?_, ?_, ?_⟩
        · rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish, DWalk.subwalk_finish]
          exact hkLast.symm
        · rw [DWalk.append_vset]
          exact Finset.union_subset_union Finset.Subset.rfl (DWalk.subwalk_vset_subset _ _ _ _ _)
        · intro k hk
          rw [DWalk.append_vset]
          apply Finset.mem_union_right
          let idxM : Fin ℓ' := ⟨m + k, by omega⟩
          have hle1 : pos i idx1 ≤ pos i idxM := le_of_lt (hpos_mono i idx1 idxM (by dsimp [idx1, idxM]; omega))
          have hle2 : pos i idxM ≤ pos i idx2 := le_of_lt (hpos_mono i idxM idx2 (by dsimp [idxM, idx2]; omega))
          exact subwalk_mem_of_between (W i) hle1 hle2 (hpos_lt i idx2)
      choose W'' hW''cl hW''sub hW''mid using hmk
      refine ⟨W'', fun r => jMap (sel r), fun _ => m, ?_, hjMap_inj.comp hsel,
        fun r => ⟨hW''cl r, by dsimp; omega, hW''mid r⟩⟩
      intro r₁ r₂ hne
      apply Finset.disjoint_of_subset_left (hW''sub r₁)
      apply Finset.disjoint_of_subset_right (hW''sub r₂)
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hQpick_walk r₁ r₂ hne, hQ2disj (sel r₁) (qPick r₁) (sel r₂) (fun h => hne (hsel h.symm))⟩,
             ⟨(hQ2disj (sel r₂) (qPick r₂) (sel r₁) (fun h => hne (hsel h))).symm,
              hWunt.choose_spec.1.1 (jMap (sel r₁)) (jMap (sel r₂)) (fun h => hne (hsel (hjMap_inj h)))⟩⟩
    -- Case split on whether |Zcyc| ≥ w or |Zunt| ≥ w!
    have hcard_sum : Zcyc.card + Zunt.card = 2 * w := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Zcyc)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      dsimp [Zunt]; omega
    by_cases hcyc_big : w ≤ Zcyc.card
    · obtain ⟨subC, hsubC, hsubC_card⟩ := Finset.exists_subset_card_eq hcyc_big
      let eC : Fin w ≃ subC := (Fintype.equivFinOfCardEq (by simp [hsubC_card])).symm
      let sel : Fin w → Fin (2 * w) := fun r => (eC r).val
      have hsel_inj : Function.Injective sel := fun r₁ r₂ h => eC.injective (Subtype.ext h)
      have hZ_ex : ∀ r : Fin w, ∃ (sub : Fin s → Fin (sz2 (sel r))) (Z : Fin s → DWalk G),
          Function.Injective sub ∧ IsWalkage Z ∧
          ∀ q : Fin s, (Z q).isClosed ∧ (Q2 (sel r) (sub q)).vset ⊆ (Z q).vset := by
        intro r
        rcases (Finset.mem_filter.mp (hsubC (eC r).property)).2 with ⟨sub, hsub, Z, hZw, hZp⟩
        exact ⟨sub, Z, hsub, hZw, hZp⟩
      choose subZ Zfam _ hZfam_walk hZfam_prop using hZ_ex
      have hZfam_meet : ∀ r q, ((Zfam r q).vset ∩ A).Nonempty := fun r q => by
        rcases hQ2meet (sel r) (subZ r q) with ⟨a, ha⟩
        rw [Finset.mem_inter] at ha
        exact ⟨a, Finset.mem_inter.mpr ⟨(hZfam_prop r q).2 ha.1, ha.2⟩⟩
      rcases closed_walkage_transversal_or_bramble ht A Zfam hZfam_walk
          (fun r q => (hZfam_prop r q).1) hZfam_meet le_rfl with hB | ⟨pick, hpick_walk⟩
      · exact Or.inl hB
      · right
        refine hclose sel hsel_inj (fun r => subZ r (pick r)) fun r₁ r₂ hne => ?_
        exact Finset.disjoint_of_subset_left (hZfam_prop r₁ (pick r₁)).2
          (Finset.disjoint_of_subset_right (hZfam_prop r₂ (pick r₂)).2 (hpick_walk r₁ r₂ hne))
    · have hunt_big : w ≤ Zunt.card := by omega
      -- Every a ∈ Zunt MUST have sz2 a = u and HasUntangled (Q2 a)!
      have hunt_str : ∀ a ∈ Zunt, sz2 a = u ∧ HasUntangled (Q2 a) := by
        intro a ha
        rcases hQ2str a with ⟨hsz, hcyc⟩ | ⟨hsz, hunt⟩
        · exfalso
          have hmem : a ∈ Zcyc := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun q => ⟨q.val, by omega⟩, fun q₁ q₂ h => Fin.ext (by simpa using congrArg Fin.val h),
            by rcases hcyc with ⟨Z, hZw, hZp⟩
               exact ⟨fun q => Z ⟨q.val, by omega⟩,
                 fun q₁ q₂ hne => hZw _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))),
                 fun q => hZp ⟨q.val, by omega⟩⟩⟩
          exact (Finset.mem_sdiff.mp ha).2 hmem
        · exact ⟨hsz, hunt⟩
      -- If any two distinct a, b ∈ Zunt have dense intersection ≥ dCE t s, Bowtie yields bramble or contradiction!
      by_cases hpairU : ∃ a ∈ Zunt, ∃ b ∈ Zunt, a ≠ b ∧ (bipWalkInterGraph (Q2 a) (Q2 b)).HasMinDeg (dCE t s)
      · rcases hpairU with ⟨a, ha, b, hb, _, hdense⟩
        rcases bowtie_lemma ht hs_pos A (hunt_str a ha).2 (hQ2meet a) (Or.inr (hunt_str b hb).2) hdense with
          hB | ⟨Z, idxW, _, hZwalk, hidxW, _, hZprop⟩
        · exact Or.inl hB
        · exfalso
          have hmem : a ∈ Zcyc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, idxW, hidxW,
            ⟨Z, hZwalk, fun q => ⟨(hZprop q).1, (hZprop q).2.1⟩⟩⟩
          exact (Finset.mem_sdiff.mp ha).2 hmem
      · push Not at hpairU
        right
        obtain ⟨subU, hsubU, hsubU_card⟩ := Finset.exists_subset_card_eq hunt_big
        let eU : Fin w ≃ subU := (Fintype.equivFinOfCardEq (by simp [hsubU_card])).symm
        let sel : Fin w → Fin (2 * w) := fun r => (eU r).val
        have hsel_inj : Function.Injective sel := fun r₁ r₂ h => eU.injective (Subtype.ext h)
        let F : Fin w → Fin u → DWalk G := fun r q =>
          Q2 (sel r) ⟨q.val, by rw [(hunt_str (sel r) (hsubU (eU r).property)).1]; exact q.isLt⟩
        have hlow : ∀ r₁ r₂ : Fin w, r₁ ≠ r₂ → ¬ (bipWalkInterGraph (F r₁) (F r₂)).HasMinDeg (dCE t s) := by
          intro r₁ r₂ hne hdense
          have h1 := hsubU (eU r₁).property
          have h2 := hsubU (eU r₂).property
          apply hpairU (sel r₁) h1 (sel r₂) h2 (fun h => hne (hsel_inj h))
          -- Cast Fin u ≃ Fin (sz2 (sel r))
          have hsz1 : u = sz2 (sel r₁) := (hunt_str (sel r₁) h1).1.symm
          have hsz2 : u = sz2 (sel r₂) := (hunt_str (sel r₂) h2).1.symm
          rcases hdense with ⟨Vsub, _, hVne, hVdeg⟩
          let castF : Fin u ⊕ Fin u → Fin (sz2 (sel r₁)) ⊕ Fin (sz2 (sel r₂)) := fun x => match x with
            | Sum.inl q => Sum.inl ⟨q.val, hsz1 ▸ q.isLt⟩
            | Sum.inr q => Sum.inr ⟨q.val, hsz2 ▸ q.isLt⟩
          have hcast_inj : Function.Injective castF := by
            intro x y heq; cases x <;> cases y <;> simp [castF] at heq
            · exact congrArg Sum.inl (Fin.ext heq)
            · exact congrArg Sum.inr (Fin.ext heq)
          refine ⟨Vsub.image castF, Finset.subset_univ _, hVne.image castF, fun u0 hu0 => ?_⟩
          rcases Finset.mem_image.mp hu0 with ⟨x, hx, rfl⟩
          have hdx := hVdeg x hx
          have hle : (bipWalkInterGraph (F r₁) (F r₂)).degIn Vsub x ≤
              (bipWalkInterGraph (Q2 (sel r₁)) (Q2 (sel r₂))).degIn (Vsub.image castF) (castF x) := by
            unfold UGraph.degIn
            refine Finset.card_le_card_of_injOn castF ?_ (fun _ _ _ _ h => hcast_inj h)
            intro y hy
            rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
            refine ⟨Finset.mem_image_of_mem castF hy.1, ?_⟩
            cases x <;> cases y <;> exact hy.2
          omega
        rcases walkage_transversal_of_low_bip_degen F le_rfl hlow with ⟨pick, hpick_walk⟩
        exact hclose sel hsel_inj
          (fun r => ⟨(pick r).val, by rw [(hunt_str (sel r) (hsubU (eU r).property)).1]; exact (pick r).isLt⟩)
          hpick_walk

/-! ### Helper: Block-Concatenation with Alternating Endpoint Positions (for Lemma 4.10) -/

/-- Concatenating `b` walks of a threaded walkage `(W, T)` where each `W r` starts in `X` and ends in `Y`
with `Disjoint X Y` produces a walk carrying `2 * b` strictly increasing positions alternating between `X` and `Y`. -/
private theorem threadConcat_alternating_pos {n m : ℕ} {G : Digraph n}
    {W : Fin m → DWalk G} {T : Fin (m - 1) → DWalk G} (hth : IsThreaded W T)
    (X Y : Finset (Fin n)) (hXY : Disjoint X Y)
    (hstart : ∀ r : Fin m, (W r).start ∈ X) (hfinish : ∀ r : Fin m, (W r).finish ∈ Y)
    (a b : ℕ) (hb : 1 ≤ b) (hab : a + b ≤ m) :
    ∃ (w : DWalk G) (pos : Fin (2 * b) → ℕ),
      w.start = (W ⟨a, by omega⟩).start ∧
      w.finish = (W ⟨a + b - 1, by omega⟩).finish ∧
      w.vset = segUnion W T a (a + b - 1) ∧
      (∃ hlt : ∀ k : Fin (2 * b), pos k < w.verts.length,
        (∀ k₁ k₂ : Fin (2 * b), k₁.val < k₂.val → pos k₁ < pos k₂) ∧
        (∀ k : Fin b,
          w.verts[pos ⟨2 * k.val, by omega⟩]'(hlt _) = (W ⟨a + k.val, by omega⟩).start ∧
          w.verts[pos ⟨2 * k.val + 1, by omega⟩]'(hlt _) = (W ⟨a + k.val, by omega⟩).finish)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      let w0 := W ⟨a, by omega⟩
      have hne_sf : w0.start ≠ w0.finish := fun heq =>
        Finset.disjoint_left.mp hXY (hstart ⟨a, by omega⟩) (heq ▸ hfinish ⟨a, by omega⟩)
      have hlen2 : 2 ≤ w0.verts.length := by
        by_contra hlt
        have hlen1 : w0.verts.length = 1 := by have := w0.length_pos; omega
        apply hne_sf
        simp only [DWalk.start, DWalk.finish]
        congr 1; omega
      let pos : Fin (2 * 1) → ℕ := fun k => if k.val = 0 then 0 else w0.verts.length - 1
      refine ⟨w0, pos, rfl, rfl, ?_, ?_⟩
      · ext v
        simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hv; exact Or.inl ⟨⟨a, by omega⟩, ⟨le_rfl, by dsimp; omega⟩, hv⟩
        · rintro (⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, _⟩)
          · have hr : r = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
            dsimp [w0]; rwa [← hr]
          · omega
      · refine ⟨fun k => by dsimp [pos]; split_ifs <;> omega, ?_, ?_⟩
        · intro k₁ k₂ hlt
          have h1 : k₁.val = 0 := by omega
          have h2 : k₂.val = 1 := by omega
          dsimp [pos]; simp only [h1, h2, ↓reduceIte, Nat.one_ne_zero]; omega
        · intro k
          have hk0 : k.val = 0 := by omega
          refine ⟨?_, ?_⟩
          · dsimp [pos]; simp only [hk0, Nat.mul_zero, ↓reduceIte]; rfl
          · dsimp [pos]; simp only [hk0]; rfl
    | succ b =>
      let b' := b + 1
      rcases ih (by omega) (by omega) with ⟨w1, pos1, hw1s, hw1f, hw1v, hlt1, hmono1, hvals1⟩
      let Tstep := T ⟨a + b' - 1, by omega⟩
      let Wlast := W ⟨a + b', by omega⟩
      have hjoin1 : w1.finish = Tstep.start := hw1f.trans (hth.2.2 (a + b' - 1) (by omega)).1.symm
      have hjoin2 : Tstep.finish = Wlast.start := by
        have h2 := (hth.2.2 (a + b' - 1) (by omega)).2
        have heq : (⟨a + b' - 1 + 1, by omega⟩ : Fin m) = ⟨a + b', by omega⟩ := Fin.ext (by dsimp; omega)
        simpa [heq] using h2
      let w2 := w1.append Tstep hjoin1
      let w3 := w2.append Wlast (by rw [DWalk.append_finish]; exact hjoin2)
      -- Lengths of Tstep and Wlast are both ≥ 2 because start and finish lie in disjoint X, Y!
      have hTlen2 : 2 ≤ Tstep.verts.length := by
        have hTst : Tstep.start ∈ Y := by
          rw [(hth.2.2 (a + b' - 1) (by omega)).1]
          exact hfinish ⟨a + b' - 1, by omega⟩
        have hTfn : Tstep.finish ∈ X := by
          rw [hjoin2]; exact hstart ⟨a + b', by omega⟩
        have hne : Tstep.start ≠ Tstep.finish := fun heq =>
          Finset.disjoint_left.mp hXY hTfn (heq ▸ hTst)
        by_contra hlt
        have h1 : Tstep.verts.length = 1 := by have := Tstep.length_pos; omega
        apply hne; simp only [DWalk.start, DWalk.finish]; congr 1; omega
      have hWlen2 : 2 ≤ Wlast.verts.length := by
        have hne : Wlast.start ≠ Wlast.finish := fun heq =>
          Finset.disjoint_left.mp hXY (hstart ⟨a + b', by omega⟩) (heq ▸ hfinish ⟨a + b', by omega⟩)
        by_contra hlt
        have h1 : Wlast.verts.length = 1 := by have := Wlast.length_pos; omega
        apply hne; simp only [DWalk.start, DWalk.finish]; congr 1; omega
      have hw2_len : w2.verts.length = w1.verts.length + Tstep.verts.length - 1 := by
        simp only [w2, DWalk.append, List.length_append, List.length_tail]
        have := w1.length_pos; have := Tstep.length_pos; omega
      have hw3_len : w3.verts.length = w2.verts.length + Wlast.verts.length - 1 := by
        simp only [w3, DWalk.append, List.length_append, List.length_tail]
        have := w2.length_pos; have := Wlast.length_pos; omega
      -- New positions: keep pos1 for k < 2*b', put w2.verts.length - 1 for 2*b', put w3.verts.length - 1 for 2*b' + 1!
      let pos3 : Fin (2 * (b' + 1)) → ℕ := fun k =>
        if hk : k.val < 2 * b' then pos1 ⟨k.val, hk⟩
        else if k.val = 2 * b' then w2.verts.length - 1
        else w3.verts.length - 1
      have hlt3 : ∀ k : Fin (2 * (b' + 1)), pos3 k < w3.verts.length := by
        intro k; dsimp [pos3]
        split_ifs with h1 h2
        · have := hlt1 ⟨k.val, h1⟩; omega
        · omega
        · omega
      refine ⟨w3, pos3, by rw [DWalk.append_start, DWalk.append_start, hw1s],
        by rw [DWalk.append_finish]; congr 1, ?_, ?_⟩
      · rw [DWalk.append_vset, DWalk.append_vset, hw1v]
        ext v
        simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (((⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, hv⟩) | hvT) | hvW)
          · exact Or.inl ⟨r, ⟨h1, by dsimp [b'] at *; omega⟩, hv⟩
          · exact Or.inr ⟨c, ⟨h1, by dsimp [b'] at *; omega⟩, hv⟩
          · exact Or.inr ⟨⟨a + b' - 1, by omega⟩, ⟨by dsimp [b']; omega, by dsimp [b']; omega⟩, hvT⟩
          · exact Or.inl ⟨⟨a + b', by omega⟩, ⟨by dsimp [b']; omega, by dsimp [b']; omega⟩, hvW⟩
        · rintro (⟨r, ⟨h1, h2⟩, hv⟩ | ⟨c, ⟨h1, h2⟩, hv⟩)
          · by_cases hle : r.val ≤ a + b' - 1
            · exact Or.inl (Or.inl (Or.inl ⟨r, ⟨h1, hle⟩, hv⟩))
            · have hr : r = ⟨a + b', by omega⟩ := Fin.ext (by dsimp [b'] at *; omega)
              exact Or.inr (by dsimp [Wlast]; rwa [← hr])
          · by_cases hlt : c.val < a + b' - 1
            · exact Or.inl (Or.inl (Or.inr ⟨c, ⟨h1, hlt⟩, hv⟩))
            · have hc : c = ⟨a + b' - 1, by omega⟩ := Fin.ext (by dsimp [b'] at *; omega)
              exact Or.inl (Or.inr (by dsimp [Tstep]; rwa [← hc]))
      · refine ⟨hlt3, ?_, ?_⟩
        · intro k₁ k₂ hlt
          dsimp [pos3]
          split_ifs with h1 h2 h3 h4 h5
          · exact hmono1 ⟨k₁.val, h1⟩ ⟨k₂.val, h2⟩ hlt
          · have := hlt1 ⟨k₁.val, h1⟩; omega
          · have := hlt1 ⟨k₁.val, h1⟩; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
        · intro k
          by_cases hk : k.val < b'
          · have h2k : 2 * k.val < 2 * b' := by omega
            have h2k1 : 2 * k.val + 1 < 2 * b' := by omega
            have hget_left : ∀ (idx : ℕ) (hidx : idx < w1.verts.length),
                w3.verts[idx]'(by omega) = w1.verts[idx]'hidx := by
              intro idx hidx
              have hidx2 : idx < w2.verts.length := by omega
              have h1 : w3.verts[idx]'(by omega) = w2.verts[idx]'hidx2 := by
                simp only [w3, DWalk.append]; exact List.getElem_append_left hidx2
              have h2 : w2.verts[idx]'hidx2 = w1.verts[idx]'hidx := by
                simp only [w2, DWalk.append]; exact List.getElem_append_left hidx
              exact h1.trans h2
            refine ⟨?_, ?_⟩
            · simp only [pos3, h2k, ↓reduceDIte]
              rw [hget_left _ (hlt1 ⟨2 * k.val, h2k⟩)]
              exact (hvals1 ⟨k.val, hk⟩).1
            · simp only [pos3, h2k1, ↓reduceDIte]
              rw [hget_left _ (hlt1 ⟨2 * k.val + 1, h2k1⟩)]
              exact (hvals1 ⟨k.val, hk⟩).2
          · have hkeq : k.val = b' := by dsimp [b']; omega
            refine ⟨?_, ?_⟩
            · have hpos_eq : pos3 ⟨2 * k.val, by omega⟩ = w2.verts.length - 1 := by
                dsimp [pos3]; split_ifs <;> omega
              have hw2pos : w2.verts.length - 1 < w2.verts.length := by omega
              have hget : w3.verts[w2.verts.length - 1]'(by omega) = w2.finish := by
                simp only [w3, DWalk.append, DWalk.finish]
                exact List.getElem_append_left hw2pos
              have hidx_eq : w3.verts[pos3 ⟨2 * k.val, by omega⟩]'(hlt3 _) = w3.verts[w2.verts.length - 1]'(by omega) := by
                congr 1
              rw [hidx_eq, hget, DWalk.append_finish, hjoin2]
              dsimp [Wlast]; congr 2; exact Fin.ext (by dsimp [b']; omega)
            · have hpos_eq : pos3 ⟨2 * k.val + 1, by omega⟩ = w3.verts.length - 1 := by
                dsimp [pos3]; split_ifs <;> omega
              have hidx_eq : w3.verts[pos3 ⟨2 * k.val + 1, by omega⟩]'(hlt3 _) = w3.finish := by
                simp only [DWalk.finish]; congr 1
              rw [hidx_eq, DWalk.append_finish]
              dsimp [Wlast]; congr 2; exact Fin.ext (by dsimp [b']; omega)

/-! ### Lemma 4.10: Cyclic Walkage to Strong System -/

/-- Helper for Lemma 4.10 untangled branch, parameterized over opaque `b0, w0'` so Lean never
unfolds the large polynomial thresholds `lCWS`/`wCWS` during `Fin (b0 * w0')` unification. -/
private theorem untangled_bip_linkage_to_closed {n b0 w0' t ℓ : ℕ} {G : Digraph n}
    (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (hb_pos : 1 ≤ b0) (hb_ge : lCWS t 2 ℓ ≤ 2 * b0) (hw0_ge : wCWS t ℓ ≤ w0')
    (A Wi Wj Si Sj : Finset (Fin n))
    (hSi : Si ⊆ Wi ∩ A) (hSj : Sj ⊆ Wj ∩ A) (hXY : Disjoint Si Sj)
    (hwl : IsWellLinked G (Si ∪ Sj))
    {P : Fin (b0 * w0') → DWalk G} {T0 : Fin (b0 * w0' - 1) → DWalk G}
    (hT0 : IsUntangled P T0)
    (hPst : ∀ r, (P r).start ∈ Si) (hPfn : ∀ r, (P r).finish ∈ Sj) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty) ∨
    (∃ L : Fin ℓ → DWalk G, IsWalkage L ∧
      ∀ q : Fin ℓ, (L q).isClosed ∧ ((L q).vset ∩ A).Nonempty ∧
        ((L q).vset ∩ Wi).Nonempty ∧ ((L q).vset ∩ Wj).Nonempty) := by
  have hblock : ∀ m : Fin w0', ∃ (w : DWalk G) (pos : Fin (2 * b0) → ℕ),
      w.start = (P ⟨b0 * m.val, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).start ∧
      w.finish = (P ⟨b0 * m.val + b0 - 1, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).finish ∧
      w.vset = segUnion P T0 (b0 * m.val) (b0 * m.val + b0 - 1) ∧
      (∃ hlt : ∀ k : Fin (2 * b0), pos k < w.verts.length,
        (∀ k₁ k₂ : Fin (2 * b0), k₁.val < k₂.val → pos k₁ < pos k₂) ∧
        (∀ k : Fin b0,
          w.verts[pos ⟨2 * k.val, by omega⟩]'(hlt _) = (P ⟨b0 * m.val + k.val, by
            have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).start ∧
          w.verts[pos ⟨2 * k.val + 1, by omega⟩]'(hlt _) = (P ⟨b0 * m.val + k.val, by
            have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).finish)) := by
    intro m
    have hab : b0 * m.val + b0 ≤ b0 * w0' := by nlinarith [m.isLt]
    exact threadConcat_alternating_pos hT0.1 Si Sj hXY hPst hPfn (b0 * m.val) b0 hb_pos hab
  choose U posU hUs hUf hUv hUpos using hblock
  let T' : Fin (w0' - 1) → DWalk G := fun r => T0 ⟨b0 * r.val + b0 - 1, by
    have hr : r.val + 2 ≤ w0' := by have := r.isLt; omega
    have : b0 * r.val + 2 * b0 ≤ b0 * w0' := by nlinarith
    omega⟩
  have hUunt : HasUntangled U := by
    refine ⟨T', ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m₁ m₂ hne
      rw [hUv m₁, hUv m₂]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact untangled_segUnion_disjoint hT0 (by have := (by nlinarith : b0 * m₁.val + b0 ≤ b0 * m₂.val); omega)
      · exact (untangled_segUnion_disjoint hT0 (by have := (by nlinarith : b0 * m₂.val + b0 ≤ b0 * m₁.val); omega)).symm
    · intro r₁ r₂ hne
      apply hT0.1.2.1; intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < b0) (by omega : b0 * r₁.val = b0 * r₂.val)))
    · intro r hr
      have hr_bw : b0 * r + b0 - 1 + 1 < b0 * w0' := by
        have : b0 * r + 2 * b0 ≤ b0 * w0' := by nlinarith
        omega
      have hlink := hT0.1.2.2 (b0 * r + b0 - 1) hr_bw
      have heq1 : b0 * r + b0 - 1 + 1 = b0 * (r + 1) := by ring_nf; omega
      refine ⟨by dsimp [T']; rw [hUf ⟨r, by omega⟩]; exact hlink.1,
              by dsimp [T']; rw [hUs ⟨r + 1, hr⟩]; simpa [heq1] using hlink.2⟩
    · intro r hr m hm1 hm2
      rw [hUv m, Finset.disjoint_right]
      intro v hv hvT
      simp only [segUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv
      rcases hv with ⟨r', ⟨h1, h2⟩, hvW⟩ | ⟨c', ⟨h1, h2⟩, hvC⟩
      · have hne1 : r'.val ≠ b0 * r + b0 - 1 := by
          intro heq
          by_cases hlt : m.val < r
          · have : b0 * m.val + b0 ≤ b0 * r := by nlinarith
            omega
          · have hgt : r < m.val := by omega
            have : b0 * r + b0 ≤ b0 * m.val := by nlinarith
            omega
        have hne2 : r'.val ≠ b0 * r + b0 - 1 + 1 := by
          intro heq
          by_cases hlt : m.val < r + 1
          · have : b0 * m.val + b0 ≤ b0 * (r + 1) := by nlinarith
            have : b0 * (r + 1) = b0 * r + b0 := by ring
            omega
          · have hgt : r + 1 < m.val := by omega
            have : b0 * (r + 1) + b0 ≤ b0 * m.val := by nlinarith
            have : b0 * (r + 1) = b0 * r + b0 := by ring
            omega
        have hr_bw : b0 * r + b0 - 1 + 1 < b0 * w0' := by
          have : b0 * r + 2 * b0 ≤ b0 * w0' := by nlinarith
          omega
        exact Finset.disjoint_left.mp (hT0.2 (b0 * r + b0 - 1) hr_bw r' hne1 hne2) hvT hvW
      · have hcne : (⟨b0 * r + b0 - 1, by
          have : b0 * r + 2 * b0 ≤ b0 * w0' := by nlinarith
          omega⟩ : Fin (b0 * w0' - 1)) ≠ c' := by
          intro heq; have hval := congrArg Fin.val heq; dsimp at hval
          by_cases hlt : m.val < r
          · have : b0 * m.val + b0 ≤ b0 * r := by nlinarith
            omega
          · by_cases hgt : r < m.val
            · have : b0 * r + b0 ≤ b0 * m.val := by nlinarith
              omega
            · have : m.val = r := by omega
              rw [this] at h2; omega
        exact Finset.disjoint_left.mp (hT0.1.2.1 _ _ hcne) hvT hvC
  have hpos_lt : ∀ m k, posU m k < (U m).verts.length := fun m => (hUpos m).choose
  have hpos_mono : ∀ m k₁ k₂, k₁.val < k₂.val → posU m k₁ < posU m k₂ := fun m => (hUpos m).choose_spec.1
  have hpos_vals : ∀ m (k : Fin b0),
      (U m).verts[posU m ⟨2 * k.val, by omega⟩]'(hpos_lt m _) = (P ⟨b0 * m.val + k.val, by
        have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).start ∧
      (U m).verts[posU m ⟨2 * k.val + 1, by omega⟩]'(hpos_lt m _) = (P ⟨b0 * m.val + k.val, by
        have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).finish :=
    fun m => (hUpos m).choose_spec.2
  have hpos_mem : ∀ m (k : Fin (2 * b0)),
      (k.val % 2 = 0 → (U m).verts[posU m k]'(hpos_lt m k) ∈ Si) ∧
      (k.val % 2 = 1 → (U m).verts[posU m k]'(hpos_lt m k) ∈ Sj) := by
    intro m k
    let q : Fin b0 := ⟨k.val / 2, by omega⟩
    constructor
    · intro hev
      have hkeq : k = ⟨2 * q.val, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      have hval : (U m).verts[posU m k]'(hpos_lt m k) =
          (U m).verts[posU m ⟨2 * q.val, by omega⟩]'(hpos_lt m _) := by congr 2
      rw [hval, (hpos_vals m q).1]; exact hPst _
    · intro hodd
      have hkeq : k = ⟨2 * q.val + 1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      have hval : (U m).verts[posU m k]'(hpos_lt m k) =
          (U m).verts[posU m ⟨2 * q.val + 1, by omega⟩]'(hpos_lt m _) := by congr 2
      rw [hval, (hpos_vals m q).2]; exact hPfn _
  have hpos_memA : ∀ m k, (U m).verts[posU m k]'(hpos_lt m k) ∈ A := fun m k => by
    by_cases hev : k.val % 2 = 0
    · exact (Finset.mem_inter.mp (hSi ((hpos_mem m k).1 hev))).2
    · exact (Finset.mem_inter.mp (hSj ((hpos_mem m k).2 (by omega)))).2
  have hpos_inj : ∀ m, Function.Injective (fun k : Fin (2 * b0) => (U m).verts[posU m k]'(hpos_lt m k)) := by
    intro m k₁ k₂ heq; dsimp at heq
    by_cases h1 : k₁.val % 2 = 0 <;> by_cases h2 : k₂.val % 2 = 0
    · let q₁ : Fin b0 := ⟨k₁.val / 2, by omega⟩
      let q₂ : Fin b0 := ⟨k₂.val / 2, by omega⟩
      have hk1 : k₁ = ⟨2 * q₁.val, by omega⟩ := Fin.ext (by dsimp [q₁]; omega)
      have hk2 : k₂ = ⟨2 * q₂.val, by omega⟩ := Fin.ext (by dsimp [q₂]; omega)
      have hv1 : (U m).verts[posU m k₁]'(hpos_lt m k₁) = (P ⟨b0 * m.val + q₁.val, by
          have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).start := by
        have : (U m).verts[posU m k₁]'(hpos_lt m k₁) = (U m).verts[posU m ⟨2 * q₁.val, by omega⟩]'(hpos_lt m _) := by congr 2
        rw [this]; exact (hpos_vals m q₁).1
      have hv2 : (U m).verts[posU m k₂]'(hpos_lt m k₂) = (P ⟨b0 * m.val + q₂.val, by
          have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).start := by
        have : (U m).verts[posU m k₂]'(hpos_lt m k₂) = (U m).verts[posU m ⟨2 * q₂.val, by omega⟩]'(hpos_lt m _) := by congr 2
        rw [this]; exact (hpos_vals m q₂).1
      rw [hv1, hv2] at heq
      by_contra hne
      have hqne : q₁ ≠ q₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [q₁, q₂] at this; omega))
      have hpne : (⟨b0 * m.val + q₁.val, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩ : Fin (b0 * w0')) ≠
                  ⟨b0 * m.val + q₂.val, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩ :=
        fun h => hqne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Finset.disjoint_left.mp (hT0.1.1 _ _ hpne) (P _).start_mem (heq ▸ (P _).start_mem)
    · exact (Finset.disjoint_left.mp hXY ((hpos_mem m k₁).1 h1) (heq ▸ (hpos_mem m k₂).2 (by omega))).elim
    · exact (Finset.disjoint_left.mp hXY ((hpos_mem m k₂).1 h2) (heq.symm ▸ (hpos_mem m k₁).2 (by omega))).elim
    · let q₁ : Fin b0 := ⟨k₁.val / 2, by omega⟩
      let q₂ : Fin b0 := ⟨k₂.val / 2, by omega⟩
      have hk1 : k₁ = ⟨2 * q₁.val + 1, by omega⟩ := Fin.ext (by dsimp [q₁]; omega)
      have hk2 : k₂ = ⟨2 * q₂.val + 1, by omega⟩ := Fin.ext (by dsimp [q₂]; omega)
      have hv1 : (U m).verts[posU m k₁]'(hpos_lt m k₁) = (P ⟨b0 * m.val + q₁.val, by
          have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).finish := by
        have : (U m).verts[posU m k₁]'(hpos_lt m k₁) = (U m).verts[posU m ⟨2 * q₁.val + 1, by omega⟩]'(hpos_lt m _) := by congr 2
        rw [this]; exact (hpos_vals m q₁).2
      have hv2 : (U m).verts[posU m k₂]'(hpos_lt m k₂) = (P ⟨b0 * m.val + q₂.val, by
          have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩).finish := by
        have : (U m).verts[posU m k₂]'(hpos_lt m k₂) = (U m).verts[posU m ⟨2 * q₂.val + 1, by omega⟩]'(hpos_lt m _) := by congr 2
        rw [this]; exact (hpos_vals m q₂).2
      rw [hv1, hv2] at heq
      by_contra hne
      have hqne : q₁ ≠ q₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [q₁, q₂] at this; omega))
      have hpne : (⟨b0 * m.val + q₁.val, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩ : Fin (b0 * w0')) ≠
                  ⟨b0 * m.val + q₂.val, by have := (by nlinarith [m.isLt] : b0 * m.val + b0 ≤ b0 * w0'); omega⟩ :=
        fun h => hqne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Finset.disjoint_left.mp (hT0.1.1 _ _ hpne) (P _).finish_mem (heq ▸ (P _).finish_mem)
  have hUwl : IsWellLinked G (Finset.univ.biUnion fun m : Fin w0' =>
      Finset.univ.image fun k : Fin (2 * b0) => (U m).verts[posU m k]'(hpos_lt m k)) := by
    apply isWellLinked_mono _ hwl
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨m, _, hvm⟩
    rcases Finset.mem_image.mp hvm with ⟨k, _, rfl⟩
    by_cases hev : k.val % 2 = 0
    · exact Finset.mem_union_left _ ((hpos_mem m k).1 hev)
    · exact Finset.mem_union_right _ ((hpos_mem m k).2 (by omega))
  rcases untangled_to_cyclic_well_linked ht (by decide : 1 ≤ 2) hℓ hw0_ge hb_ge
      A hUunt posU hpos_lt hpos_mono hpos_memA hpos_inj hUwl with
    hBr | ⟨W'', jIdx, off, hW''walk, _, hW''prop⟩
  · exact Or.inl hBr
  · right
    refine ⟨W'', hW''walk, fun r => ?_⟩
    rcases hW''prop r with ⟨hcl, hoff, hcov⟩
    let k0 : Fin (2 * b0) := ⟨off r, by omega⟩
    let k1 : Fin (2 * b0) := ⟨off r + 1, by omega⟩
    have hv0 : (U (jIdx r)).verts[posU (jIdx r) k0]'(hpos_lt _ _) ∈ (W'' r).vset := hcov 0 (by decide)
    have hv1 : (U (jIdx r)).verts[posU (jIdx r) k1]'(hpos_lt _ _) ∈ (W'' r).vset := hcov 1 (by decide)
    by_cases hev : off r % 2 = 0
    · have h0Si := hSi ((hpos_mem (jIdx r) k0).1 hev)
      have h1Sj := hSj ((hpos_mem (jIdx r) k1).2 (by dsimp [k1]; omega))
      rw [Finset.mem_inter] at h0Si h1Sj
      exact ⟨hcl,
        ⟨_, Finset.mem_inter.mpr ⟨hv0, h0Si.2⟩⟩,
        ⟨_, Finset.mem_inter.mpr ⟨hv0, h0Si.1⟩⟩,
        ⟨_, Finset.mem_inter.mpr ⟨hv1, h1Sj.1⟩⟩⟩
    · have h0Sj := hSj ((hpos_mem (jIdx r) k0).2 (by dsimp [k0]; omega))
      have h1Si := hSi ((hpos_mem (jIdx r) k1).1 (by dsimp [k1]; omega))
      rw [Finset.mem_inter] at h0Sj h1Si
      exact ⟨hcl,
        ⟨_, Finset.mem_inter.mpr ⟨hv1, h1Si.2⟩⟩,
        ⟨_, Finset.mem_inter.mpr ⟨hv1, h1Si.1⟩⟩,
        ⟨_, Finset.mem_inter.mpr ⟨hv0, h0Sj.1⟩⟩⟩

def lFCWS (t ℓ : ℕ) : ℕ := wSW t ℓ (lCWS t 2 ℓ * wCWS t ℓ)

/-- **Lemma 4.10 (Cyclic Walkage to Strong System):**
Given a closed walkage `W : Fin w → DWalk G` with vertex subsets `Ai i ⊆ (W i).vset ∩ A` of size
`≥ lFCWS t ℓ` (`t ≥ 1, ℓ ≥ 1`) whose union is well-linked, then either:
(a) `G` has a strong bramble of size `t` and congestion `≤ 2` meeting `A`; or
(b) for every pair `i j : Fin w` with `i.val < j.val`, there exists a closed walkage `L : Fin ℓ → DWalk G`
whose every walk meets `A`, meets `W i`, and meets `W j`. -/
theorem cyclic_to_strong_system {n w t ℓ : ℕ} {G : Digraph n}
    (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (A : Finset (Fin n))
    {W : Fin w → DWalk G} (hWwalk : IsWalkage W)
    (Ai : Fin w → Finset (Fin n))
    (hAi_sub : ∀ i, Ai i ⊆ (W i).vset ∩ A)
    (hAi_card : ∀ i, lFCWS t ℓ ≤ (Ai i).card)
    (hwl : IsWellLinked G (Finset.univ.biUnion Ai)) :
    (∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty) ∨
    (∀ i j : Fin w, i.val < j.val →
      ∃ L : Fin ℓ → DWalk G, IsWalkage L ∧
        ∀ q : Fin ℓ, (L q).isClosed ∧ ((L q).vset ∩ A).Nonempty ∧
          ((L q).vset ∩ (W i).vset).Nonempty ∧ ((L q).vset ∩ (W j).vset).Nonempty) := by
  by_cases hB : ∃ B : StrongBramble G t, B.congestionLe 2 ∧ ∀ x : Fin t, ((B.bag x).verts ∩ A).Nonempty
  · exact Or.inl hB
  right
  intro i j hij
  have hij_ne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  let b := lCWS t 2 ℓ
  let w0 := wCWS t ℓ
  have hb_pos : 1 ≤ b := by dsimp [b, lCWS]; omega
  have hw0_pos : 1 ≤ w0 := by dsimp [w0, wCWS]; omega
  obtain ⟨Si, hSi_sub, hSi_card⟩ := Finset.exists_subset_card_eq (hAi_card i)
  obtain ⟨Sj, hSj_sub, hSj_card⟩ := Finset.exists_subset_card_eq (hAi_card j)
  have hSi_all : Si ⊆ Finset.univ.biUnion Ai :=
    Finset.Subset.trans hSi_sub (Finset.subset_biUnion_of_mem Ai (Finset.mem_univ i))
  have hSj_all : Sj ⊆ Finset.univ.biUnion Ai :=
    Finset.Subset.trans hSj_sub (Finset.subset_biUnion_of_mem Ai (Finset.mem_univ j))
  have hlink := hwl Si Sj hSi_all hSj_all (hSi_card.trans hSj_card.symm)
  rw [hSi_card] at hlink
  rcases hlink with ⟨L0, hL0_1, hL0_2⟩
  have hL0_meet : MeetsA A L0 := fun q => by
    have hmem := hAi_sub i (hSi_sub (hL0_1 q).2.1)
    exact ⟨(L0 q).start, Finset.mem_inter.mpr ⟨(L0 q).start_mem, (Finset.mem_inter.mp hmem).2⟩⟩
  have hL0_wl : IsWellLinked G (Finset.univ.image (fun q => (L0 q).start) ∪
                                Finset.univ.image (fun q => (L0 q).finish)) := by
    apply isWellLinked_mono _ hwl
    refine Finset.union_subset ?_ ?_
    · intro v hv; rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact hSi_all (hL0_1 q).2.1
    · intro v hv; rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩; exact hSj_all (hL0_1 q).2.2
  rcases structure_well_linked_walkage ht hℓ (by nlinarith : 1 ≤ b * w0) le_rfl A hL0_2 hL0_meet hL0_wl with
    hBr | ⟨idx, _, ⟨Z, hZwalk, hZprop⟩⟩ | ⟨idx, _, ⟨T0, hT0⟩⟩
  · exact (hB hBr).elim
  · refine ⟨Z, hZwalk, fun q => ?_⟩
    have hst := hAi_sub i (hSi_sub (hL0_1 (idx q)).2.1)
    have hfn := hAi_sub j (hSj_sub (hL0_1 (idx q)).2.2)
    rw [Finset.mem_inter] at hst hfn
    exact ⟨(hZprop q).1,
      ⟨(L0 (idx q)).start, Finset.mem_inter.mpr ⟨(hZprop q).2 (L0 (idx q)).start_mem, hst.2⟩⟩,
      ⟨(L0 (idx q)).start, Finset.mem_inter.mpr ⟨(hZprop q).2 (L0 (idx q)).start_mem, hst.1⟩⟩,
      ⟨(L0 (idx q)).finish, Finset.mem_inter.mpr ⟨(hZprop q).2 (L0 (idx q)).finish_mem, hfn.1⟩⟩⟩
  · have hXY : Disjoint Si Sj := by
      apply Finset.disjoint_of_subset_left (Finset.Subset.trans hSi_sub (Finset.Subset.trans (hAi_sub i) Finset.inter_subset_left))
      apply Finset.disjoint_of_subset_right (Finset.Subset.trans hSj_sub (Finset.Subset.trans (hAi_sub j) Finset.inter_subset_left))
      exact hWwalk i j hij_ne
    have hSiSj_wl : IsWellLinked G (Si ∪ Sj) := isWellLinked_mono (Finset.union_subset hSi_all hSj_all) hwl
    rcases untangled_bip_linkage_to_closed ht hℓ hb_pos (by omega) le_rfl A (W i).vset (W j).vset Si Sj
        (Finset.Subset.trans hSi_sub (hAi_sub i)) (Finset.Subset.trans hSj_sub (hAi_sub j))
        hXY hSiSj_wl hT0 (fun r => (hL0_1 (idx r)).2.1) (fun r => (hL0_1 (idx r)).2.2) with
      hBr | hL
    · exact (hB hBr).elim
    · exact hL

/-! ### Lemma 4.11: Strong System to Congestion-2 Strong Bramble -/

def lB (w : ℕ) : ℕ := max 2 (UGraph.lISM (UGraph.dCM w) (w * w))

/-- **Lemma 4.11 (Strong System to Congestion-2 Strong Bramble):**
Given an `(ℓ, w)`-strong system meeting `A` with `ℓ ≥ lB w` (`w ≥ 2`), `G` contains a strong
bramble of size `w` and congestion `≤ 2` whose bags all meet `A`. -/
theorem strong_system_to_bramble {n w ℓ : ℕ} {G : Digraph n} (hw : 2 ≤ w) (hℓ : lB w ≤ ℓ)
    (A : Finset (Fin n)) (W : Fin w → DWalk G)
    (hWwalk : IsWalkage W) (hWcl : ∀ i, (W i).isClosed) (hWmeet : MeetsA A W)
    (hsys : ∀ i j : Fin w, i.val < j.val →
      ∃ L : Fin ℓ → DWalk G, IsWalkage L ∧
        ∀ q : Fin ℓ, (L q).isClosed ∧ ((L q).vset ∩ A).Nonempty ∧
          ((L q).vset ∩ (W i).vset).Nonempty ∧ ((L q).vset ∩ (W j).vset).Nonempty) :
    ∃ B : StrongBramble G w, B.congestionLe 2 ∧ ∀ r : Fin w, ((B.bag r).verts ∩ A).Nonempty := by
  let pairs : Finset (Fin w × Fin w) := Finset.univ.filter fun p => p.1.val < p.2.val
  let eP : Fin pairs.card ≃ pairs := (Fintype.equivFinOfCardEq (by simp)).symm
  have hpairs_le : pairs.card ≤ w * w := by
    calc pairs.card ≤ (Finset.univ : Finset (Fin w × Fin w)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = w * w := by simp
  have hℓ_ism : UGraph.lISM (UGraph.dCM w) pairs.card ≤ ℓ := by
    have h1 : UGraph.lISM (UGraph.dCM w) pairs.card ≤ UGraph.lISM (UGraph.dCM w) (w * w) := by
      dsimp [UGraph.lISM]
      have : pairs.card * pairs.card ≤ (w * w) * (w * w) := Nat.mul_le_mul hpairs_le hpairs_le
      nlinarith
    have h2 : UGraph.lISM (UGraph.dCM w) (w * w) ≤ lB w := le_max_right _ _
    omega
  have hL_ex : ∀ a : Fin pairs.card, ∃ L : Fin ℓ → DWalk G, IsWalkage L ∧
      ∀ q : Fin ℓ, (L q).isClosed ∧ ((L q).vset ∩ A).Nonempty ∧
        ((L q).vset ∩ (W (eP a).val.1).vset).Nonempty ∧ ((L q).vset ∩ (W (eP a).val.2).vset).Nonempty :=
    fun a => hsys (eP a).val.1 (eP a).val.2 (Finset.mem_filter.mp (eP a).property).2
  choose Lfam hLwalk hLprop using hL_ex
  rcases closed_walkage_transversal_or_bramble (by omega : 1 ≤ w) A Lfam hLwalk
      (fun a q => (hLprop a q).1) (fun a q => (hLprop a q).2.1) hℓ_ism with
    hBr | ⟨pick, hpick_walk⟩
  · exact hBr
  · -- Define Z(a) = Lfam a (pick a) and bag i = ofWalk (W i) ⊔ biUnion_{a : (eP a).1 = i} ofWalk (Z a)
    let Z : Fin pairs.card → DWalk G := fun a => Lfam a (pick a)
    let myPairs (i : Fin w) : Finset (Fin pairs.card) :=
      Finset.univ.filter fun a => (eP a).val.1 = i
    let bag : Fin w → Subdigraph G := fun i =>
      Subdigraph.union (Subdigraph.ofWalk (W i)) (Subdigraph.biUnion (myPairs i) (fun a => Subdigraph.ofWalk (Z a)))
    have hbag_sc : ∀ i : Fin w, (bag i).IsStronglyConnected := by
      intro i
      have hWsc := Subdigraph.ofWalk_stronglyConnected (W i) (hWcl i)
      refine ⟨⟨(W i).start, Finset.mem_union_left _ (W i).start_mem⟩, fun u hu v hv => ?_⟩
      -- Every vertex in bag i can reach (W i).start and be reached from (W i).start!
      have hWsub : (Subdigraph.ofWalk (W i)).IsSubgraphOf (bag i) :=
        ⟨Finset.subset_union_left, fun _ _ h => Or.inl h⟩
      have hto : ∀ x ∈ (bag i).verts, (bag i).Reach x (W i).start ∧ (bag i).Reach (W i).start x := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxW | hxZ
        · exact ⟨Subdigraph.reach_mono hWsub (hWsc.2 x hxW _ (W i).start_mem),
                 Subdigraph.reach_mono hWsub (hWsc.2 _ (W i).start_mem x hxW)⟩
        · rcases Finset.mem_biUnion.mp hxZ with ⟨a, ha, hxa⟩
          have ha1 : (eP a).val.1 = i := (Finset.mem_filter.mp ha).2
          have hZa_sc := Subdigraph.ofWalk_stronglyConnected (Z a) (hLprop a (pick a)).1
          have hZa_sub : (Subdigraph.ofWalk (Z a)).IsSubgraphOf (bag i) :=
            ⟨fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, hy⟩),
             fun y₁ y₂ hy => Or.inr ⟨a, ha, hy⟩⟩
          rcases (hLprop a (pick a)).2.2.1 with ⟨m, hm⟩
          rw [Finset.mem_inter, ha1] at hm
          have hxm := Subdigraph.reach_mono hZa_sub (hZa_sc.2 x hxa m hm.1)
          have hmx := Subdigraph.reach_mono hZa_sub (hZa_sc.2 m hm.1 x hxa)
          have hms := Subdigraph.reach_mono hWsub (hWsc.2 m hm.2 _ (W i).start_mem)
          have hsm := Subdigraph.reach_mono hWsub (hWsc.2 _ (W i).start_mem m hm.2)
          exact ⟨Subdigraph.reach_trans hxm hms, Subdigraph.reach_trans hsm hmx⟩
      exact Subdigraph.reach_trans (hto u hu).1 (hto v hv).2
    have hbag_inter : ∀ i j : Fin w, ((bag i).verts ∩ (bag j).verts).Nonempty := by
      intro i j
      by_cases heq : i = j
      · subst heq; exact ⟨(W i).start, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (W i).start_mem, Finset.mem_union_left _ (W i).start_mem⟩⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
        · let p : pairs := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          let a := eP.symm p
          have ha_eq : (eP a).val = (i, j) := by simp [a, p]
          rcases (hLprop a (pick a)).2.2.2 with ⟨v, hv⟩
          rw [Finset.mem_inter, ha_eq] at hv
          exact ⟨v, Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha_eq]⟩, hv.1⟩),
             Finset.mem_union_left _ hv.2⟩⟩
        · let p : pairs := ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
          let a := eP.symm p
          have ha_eq : (eP a).val = (j, i) := by simp [a, p]
          rcases (hLprop a (pick a)).2.2.2 with ⟨v, hv⟩
          rw [Finset.mem_inter, ha_eq] at hv
          exact ⟨v, Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ hv.2,
             Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha_eq]⟩, hv.1⟩)⟩⟩
    refine ⟨⟨bag, hbag_sc, hbag_inter⟩, ?_, ?_⟩
    · intro v
      let S1 := Finset.univ.filter fun i : Fin w => v ∈ (W i).vset
      let S2 := Finset.univ.filter fun i : Fin w => ∃ a ∈ myPairs i, v ∈ (Z a).vset
      have hsub : Finset.univ.filter (fun i : Fin w => v ∈ (bag i).verts) ⊆ S1 ∪ S2 := by
        intro i hi
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · rcases Finset.mem_biUnion.mp h2 with ⟨a, ha, hva⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hva⟩)
      have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun i h1 j h2 => by
        by_contra hne
        exact Finset.disjoint_left.mp (hWwalk i j hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun i h1 j h2 => by
        rcases (Finset.mem_filter.mp h1).2 with ⟨a₁, ha₁, hv₁⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨a₂, ha₂, hv₂⟩
        by_contra hne
        have hane : a₁ ≠ a₂ := fun h => hne (by
          rw [← (Finset.mem_filter.mp ha₁).2, ← (Finset.mem_filter.mp ha₂).2, h])
        exact Finset.disjoint_left.mp (hpick_walk a₁ a₂ hane) hv₁ hv₂
      have hcu := Finset.card_union_le S1 S2
      have hcle := Finset.card_le_card hsub
      change (Finset.univ.filter (fun i : Fin w => v ∈ (bag i).verts)).card ≤ 2; omega
    · intro i
      rcases hWmeet i with ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ha.1, ha.2⟩⟩

/-! ### Theorem 4.12: Well-Linked Path Spine to Congestion-2 Strong Bramble Meeting `A` -/

def pBramble (w : ℕ) : ℕ := wCWS w w * lCWS w (lFCWS w (lB w)) w

/-- **Theorem 4.12 (Well-Linked Path Spine to Congestion-2 Strong Bramble Meeting `A`):**
If `P` is a simple directed path in `G` and `A ⊆ P.vset` is well-linked with `|A| ≥ pBramble w` (`w ≥ 2`),
then `G` contains a strong bramble `B` of size `w` and congestion `≤ 2` whose bags all meet `A`. -/
theorem spine_to_cong2_bramble {n w : ℕ} {G : Digraph n} (hw : 2 ≤ w)
    (P : DWalk G) (hPsimple : P.isSimple) (A : Finset (Fin n))
    (hAsub : A ⊆ P.vset) (hAcard : pBramble w ≤ A.card) (hAwl : IsWellLinked G A) :
    ∃ B : StrongBramble G w, B.congestionLe 2 ∧ ∀ r : Fin w, ((B.bag r).verts ∩ A).Nonempty := by
  let wTilde := wCWS w w
  let lTilde := lCWS w (lFCWS w (lB w)) w
  have hwTilde_pos : 1 ≤ wTilde := by dsimp [wTilde, wCWS]; omega
  have hlTilde_pos : 1 ≤ lTilde := by dsimp [lTilde, lCWS, lFCWS, wSW]; omega
  -- Collect indices in P.verts whose vertices lie in A
  let idxSet : Finset ℕ := (Finset.range P.verts.length).filter fun idx =>
    ∃ h : idx < P.verts.length, P.verts[idx]'h ∈ A
  have hidx_card : pBramble w ≤ idxSet.card := by
    have hle : A.card ≤ idxSet.card := by
      have hex : ∀ a ∈ A, ∃ idx, ∃ h : idx < P.verts.length, P.verts[idx]'h = a := fun a ha => by
        rcases List.mem_iff_getElem.mp ((P.mem_vset_iff a).mp (hAsub ha)) with ⟨idx, hidx, heq⟩
        exact ⟨idx, hidx, heq⟩
      let f : Fin n → ℕ := fun a => if ha : a ∈ A then (hex a ha).choose else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro a ha
        have haA : a ∈ A := Finset.mem_coe.mp ha
        simp only [f, haA, ↓reduceDIte, Finset.mem_coe, idxSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨(hex a haA).choose_spec.choose, (hex a haA).choose_spec.choose,
          (hex a haA).choose_spec.choose_spec.symm ▸ haA⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ ∈ A := Finset.mem_coe.mp ha₁
        have h2 : a₂ ∈ A := Finset.mem_coe.mp ha₂
        simp only [f, h1, h2, ↓reduceDIte] at heq
        have hv1 := (hex a₁ h1).choose_spec.choose_spec
        have hv2 := (hex a₂ h2).choose_spec.choose_spec
        rw [← hv1, ← hv2]; congr 1
    omega
  obtain ⟨subIdx, hsubIdx, hsubIdx_card⟩ := Finset.exists_subset_card_eq hidx_card
  have hsubIdx_card' : subIdx.card = wTilde * lTilde := hsubIdx_card
  let emb := subIdx.orderEmbOfFin hsubIdx_card'
  have hemb_lt : ∀ k : Fin (wTilde * lTilde), emb k < P.verts.length := fun k =>
    (Finset.mem_filter.mp (hsubIdx (Finset.orderEmbOfFin_mem subIdx hsubIdx_card' k))).2.1
  have hemb_memA : ∀ k : Fin (wTilde * lTilde), P.verts[emb k]'(hemb_lt k) ∈ A := fun k =>
    (Finset.mem_filter.mp (hsubIdx (Finset.orderEmbOfFin_mem subIdx hsubIdx_card' k))).2.2
  have hemb_mono : ∀ k₁ k₂ : Fin (wTilde * lTilde), k₁.val < k₂.val → emb k₁ < emb k₂ :=
    fun k₁ k₂ h => emb.strictMono h
  -- Split P into wTilde consecutive subwalks W i with threads T i
  let aStart (i : Fin wTilde) : ℕ := emb ⟨lTilde * i.val, by
    have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩
  let aEnd (i : Fin wTilde) : ℕ := emb ⟨lTilde * i.val + lTilde - 1, by
    have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩
  have haSE : ∀ i : Fin wTilde, aStart i ≤ aEnd i := fun i => by
    dsimp [aStart, aEnd]
    by_cases h1 : lTilde = 1
    · exact le_of_eq (congrArg emb (Fin.ext (by dsimp; omega)))
    · exact le_of_lt (hemb_mono _ _ (by dsimp; omega))
  have haEnd_lt : ∀ i : Fin wTilde, aEnd i < P.verts.length := fun i => hemb_lt _
  let W : Fin wTilde → DWalk G := fun i => P.subwalk (aStart i) (aEnd i) (haSE i) (haEnd_lt i)
  let T : Fin (wTilde - 1) → DWalk G := fun i =>
    P.subwalk (aEnd ⟨i.val, by omega⟩) (aStart ⟨i.val + 1, by omega⟩)
      (le_of_lt (hemb_mono _ _ (by
        dsimp; have hring : lTilde * (i.val + 1) = lTilde * i.val + lTilde := by ring
        omega)))
      (hemb_lt _)
  -- Helper: disjoint index ranges in simple path P yield disjoint vertex sets!
  have hsub_disj : ∀ (l₁ r₁ l₂ r₂ : ℕ) (h1 : l₁ ≤ r₁) (hr1 : r₁ < P.verts.length)
      (h2 : l₂ ≤ r₂) (hr2 : r₂ < P.verts.length),
      r₁ < l₂ → Disjoint (P.subwalk l₁ r₁ h1 hr1).vset (P.subwalk l₂ r₂ h2 hr2).vset := by
    intro l₁ r₁ l₂ r₂ h1 hr1 h2 hr2 hsep
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [DWalk.mem_vset_iff] at hv1 hv2
    rcases List.mem_iff_getElem.mp hv1 with ⟨p₁, hp₁, heq1⟩
    rcases List.mem_iff_getElem.mp hv2 with ⟨p₂, hp₂, heq2⟩
    have hp₁' : p₁ < r₁ - l₁ + 1 := by rwa [DWalk.subwalk_length] at hp₁
    have hp₂' : p₂ < r₂ - l₂ + 1 := by rwa [DWalk.subwalk_length] at hp₂
    simp only [DWalk.subwalk, List.getElem_take, List.getElem_drop] at heq1 heq2
    have heq_idx := (List.Nodup.getElem_inj_iff hPsimple).mp (heq1.trans heq2.symm)
    omega
  have hWunt : HasUntangled W := by
    refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp; have : lTilde * i.val + lTilde ≤ lTilde * j.val := by nlinarith
          omega))
      · exact (hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp; have : lTilde * j.val + lTilde ≤ lTilde * i.val := by nlinarith
          omega))).symm
    · intro i j hne
      have hl2 : 2 ≤ lTilde := by
        have : 1 ≤ wSW w (sPrimeCWS w w) (uPrimeCWS w w) := by dsimp [wSW]; omega
        dsimp [lTilde, lCWS]; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp
          have : lTilde * (i.val + 1) ≤ lTilde * j.val := by nlinarith
          omega))
      · exact (hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp
          have : lTilde * (j.val + 1) ≤ lTilde * i.val := by nlinarith
          omega))).symm
    · intro i hi
      refine ⟨by dsimp [T, W]; rw [DWalk.subwalk_start, DWalk.subwalk_finish],
              by dsimp [T, W]; rw [DWalk.subwalk_finish, DWalk.subwalk_start]⟩
    · intro i hi r hr1 hr2
      by_cases hlt : r.val < i
      · exact (hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp; have : lTilde * r.val + lTilde ≤ lTilde * i := by nlinarith
          omega))).symm
      · have hgt : i + 1 < r.val := by omega
        exact hsub_disj _ _ _ _ _ _ _ _ (hemb_mono _ _ (by
          dsimp; have : lTilde * (i + 1) + lTilde ≤ lTilde * r.val := by nlinarith
          omega))
  -- Marked positions pos i k along W i
  let pos : Fin wTilde → Fin lTilde → ℕ := fun i k =>
    emb ⟨lTilde * i.val + k.val, by
      have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩ - aStart i
  have hpos_ge : ∀ (i : Fin wTilde) (k : Fin lTilde), aStart i ≤ emb ⟨lTilde * i.val + k.val, by
      have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩ := fun i k => by
    by_cases hk0 : k.val = 0
    · exact le_of_eq (congrArg emb (Fin.ext (by dsimp; omega)))
    · exact le_of_lt (hemb_mono _ _ (by dsimp; omega))
  have hpos_le : ∀ (i : Fin wTilde) (k : Fin lTilde), emb ⟨lTilde * i.val + k.val, by
      have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩ ≤ aEnd i := fun i k => by
    by_cases hkl : k.val = lTilde - 1
    · exact le_of_eq (congrArg emb (Fin.ext (by dsimp; omega)))
    · exact le_of_lt (hemb_mono _ _ (by dsimp; omega))
  have hpos_lt : ∀ i k, pos i k < (W i).verts.length := fun i k => by
    dsimp [W, pos]; rw [DWalk.subwalk_length]
    have := hpos_ge i k; have := hpos_le i k; omega
  have hpos_get : ∀ i k, (W i).verts[pos i k]'(hpos_lt i k) =
      P.verts[emb ⟨lTilde * i.val + k.val, by
        have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩]'(hemb_lt _) := by
    intro i k
    dsimp [W, pos]
    simp only [DWalk.subwalk, List.getElem_take, List.getElem_drop]
    congr 1; have := hpos_ge i k; omega
  have hpos_mono : ∀ i (k₁ k₂ : Fin lTilde), k₁.val < k₂.val → pos i k₁ < pos i k₂ := by
    intro i k₁ k₂ hlt
    have h1 := hemb_mono ⟨lTilde * i.val + k₁.val, by
      have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩
      ⟨lTilde * i.val + k₂.val, by
      have := (by nlinarith [i.isLt] : lTilde * i.val + lTilde ≤ wTilde * lTilde); omega⟩
      (by dsimp; omega)
    have h2 := hpos_ge i k₁
    dsimp [pos]; omega
  have hpos_memA : ∀ i k, (W i).verts[pos i k]'(hpos_lt i k) ∈ A := fun i k => by
    rw [hpos_get i k]; exact hemb_memA _
  have hpos_inj : ∀ i, Function.Injective (fun k : Fin lTilde => (W i).verts[pos i k]'(hpos_lt i k)) := by
    intro i k₁ k₂ heq; dsimp at heq
    rw [hpos_get i k₁, hpos_get i k₂] at heq
    have hidx_eq := (List.Nodup.getElem_inj_iff hPsimple).mp heq
    have hf_eq := emb.injective hidx_eq
    have hval := congrArg Fin.val hf_eq; dsimp at hval
    exact Fin.ext (by omega)
  have hWwl : IsWellLinked G (Finset.univ.biUnion fun i : Fin wTilde =>
      Finset.univ.image fun k : Fin lTilde => (W i).verts[pos i k]'(hpos_lt i k)) := by
    apply isWellLinked_mono _ hAwl
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨k, _, rfl⟩
    exact hpos_memA i k
  -- Step 1: Apply Lemma 4.9 to get closed walkage W' of size w
  have hlFCWS_pos : 1 ≤ lFCWS w (lB w) := by dsimp [lFCWS, wSW]; omega
  rcases untangled_to_cyclic_well_linked (by omega : 1 ≤ w) hlFCWS_pos (by omega : 1 ≤ w)
      le_rfl le_rfl A hWunt pos hpos_lt hpos_mono hpos_memA hpos_inj hWwl with
    hBr | ⟨W', jIdx, off, hW'walk, _, hW'prop⟩
  · exact hBr
  -- Step 2: Apply Lemma 4.10 to W' with blocks Ai r := { (W (jIdx r)).verts[pos (jIdx r) (off r + k)] }
  let Ai (r : Fin w) : Finset (Fin n) :=
    (Finset.univ : Finset (Fin (lFCWS w (lB w)))).image fun k =>
      (W (jIdx r)).verts[pos (jIdx r) ⟨off r + k.val, by have := (hW'prop r).2.choose; omega⟩]'(hpos_lt _ _)
  have hAi_sub : ∀ r, Ai r ⊆ (W' r).vset ∩ A := fun r v hv => by
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    exact Finset.mem_inter.mpr ⟨(hW'prop r).2.choose_spec k.val k.isLt, hpos_memA _ _⟩
  have hAi_card : ∀ r, lFCWS w (lB w) ≤ (Ai r).card := fun r => by
    have hinj : Function.Injective (fun k : Fin (lFCWS w (lB w)) =>
        (W (jIdx r)).verts[pos (jIdx r) ⟨off r + k.val, by have := (hW'prop r).2.choose; omega⟩]'(hpos_lt _ _)) := by
      intro k₁ k₂ heq
      have h1 := congrArg Fin.val (hpos_inj (jIdx r) heq); dsimp at h1
      exact Fin.ext (by omega)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hAi_wl : IsWellLinked G (Finset.univ.biUnion Ai) := by
    apply isWellLinked_mono _ hAwl
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
    exact (Finset.mem_inter.mp (hAi_sub r hvr)).2
  have hlB_pos : 1 ≤ lB w := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  rcases cyclic_to_strong_system (by omega : 1 ≤ w) hlB_pos A hW'walk Ai hAi_sub hAi_card hAi_wl with
    hBr | hsys
  · exact hBr
  -- Step 3: Apply Lemma 4.11 to get the congestion-2 strong bramble!
  have hW'meet : MeetsA A W' := fun r => by
    have hne : (Ai r).Nonempty := Finset.card_pos.mp (by have := hAi_card r; omega)
    rcases hne with ⟨a, ha⟩
    exact ⟨a, hAi_sub r ha⟩
  exact strong_system_to_bramble hw le_rfl A W' hW'walk (fun r => (hW'prop r).1) hW'meet hsys

end KawarabayashiKreutzer2007

end
