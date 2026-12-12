module

public import Defs
public import DigraphBasics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Göring's Inductive Proof of Directed Vertex-Menger's Theorem -/

private noncomputable def edgeSet {n : ℕ} (G : Digraph n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => G.adj p.1 p.2)

private def deleteArc {n : ℕ} (G : Digraph n) (u v : Fin n) : Digraph n where
  adj a b := G.adj a b ∧ ¬ (a = u ∧ b = v)
  loopless a h := G.loopless a h.1

private theorem edgeSet_deleteArc_card_lt {n : ℕ} (G : Digraph n) {u v : Fin n} (huv : G.adj u v) :
    (edgeSet (deleteArc G u v)).card < (edgeSet G).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩
  · intro heq
    have hmem : (u, v) ∈ edgeSet G := by
      simp [edgeSet, huv]
    rw [← heq] at hmem
    simp [edgeSet, deleteArc] at hmem

/-- **Directed Vertex-Menger Theorem** (proved via Göring's edge-deletion induction):
for any finite digraph `G`, vertex subsets `X, Y`, and `k : ℕ`, either `G` has a linkage of
order `k` from `X` to `Y`, or there is an `(X, Y)`-separator `S` with `|S| < k`. -/
theorem menger_theorem {n : ℕ} (G : Digraph n) (X Y : Finset (Fin n)) (k : ℕ) :
    HasLinkage G X Y k ∨ ∃ S : Finset (Fin n), IsSep G X Y S ∧ S.card < k := by
  suffices ∀ m (G : Digraph n), (edgeSet G).card ≤ m → ∀ X Y : Finset (Fin n), ∀ k : ℕ,
      HasLinkage G X Y k ∨ ∃ S : Finset (Fin n), IsSep G X Y S ∧ S.card < k from
    this (edgeSet G).card G le_rfl X Y k
  intro m
  induction m with
  | zero =>
    intro G hm X Y k
    have hnoedge : ∀ a b : Fin n, ¬ G.adj a b := by
      intro a b hab
      have hmem : (a, b) ∈ edgeSet G := by simp [edgeSet, hab]
      have hpos : 0 < (edgeSet G).card := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    by_cases hlt : (X ∩ Y).card < k
    · right
      refine ⟨X ∩ Y, fun w hwx hwy => ?_, hlt⟩
      have hlen1 : w.verts.length = 1 := by
        have hpos := w.length_pos
        by_contra hne
        exact hnoedge _ _ (w.hstep 0 (by omega))
      have hsf : w.start = w.finish := by
        simp only [DWalk.start, DWalk.finish]; congr 1; omega
      refine ⟨w.start, Finset.mem_inter.mpr ⟨w.start_mem, Finset.mem_inter.mpr ⟨hwx, ?_⟩⟩⟩
      rw [hsf]; exact hwy
    · left
      push Not at hlt
      obtain ⟨sub, hsub, hcard⟩ := Finset.exists_subset_card_eq hlt
      let e : Fin k ≃ sub := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
      refine ⟨fun i => DWalk.single G (e i).val, ?_, ?_⟩
      · intro i
        have hm := Finset.mem_inter.mp (hsub (e i).property)
        exact ⟨DWalk.single_isSimple _, hm.1, hm.2⟩
      · intro i j hij
        rw [DWalk.single_vset, DWalk.single_vset, Finset.disjoint_singleton]
        intro heq
        exact hij (e.injective (Subtype.ext heq))
  | succ m ih =>
    intro G hm X Y k
    by_cases hsepG : ∃ S : Finset (Fin n), IsSep G X Y S ∧ S.card < k
    · exact Or.inr hsepG
    push Not at hsepG
    by_cases hemp : (edgeSet G).Nonempty
    · rcases hemp with ⟨⟨u, v⟩, huv_mem⟩
      have huv : G.adj u v := (Finset.mem_filter.mp huv_mem).2
      let G' := deleteArc G u v
      have hsubG' : ∀ a b, G'.adj a b → G.adj a b := fun _ _ h => h.1
      have hm' : (edgeSet G').card ≤ m := by
        have hlt : (edgeSet G').card < (edgeSet G).card := edgeSet_deleteArc_card_lt G huv
        omega
      rcases ih G' hm' X Y k with ⟨P, hP1, hP2⟩ | ⟨S, hSsep, hScard⟩
      · left
        refine ⟨fun i => (P i).mapMono hsubG', fun i => ?_, fun i j hij => ?_⟩
        · exact ⟨(DWalk.mapMono_isSimple hsubG' _).mpr (hP1 i).1, (hP1 i).2.1, (hP1 i).2.2⟩
        · simpa using hP2 i j hij
      · left
        -- S separates X from Y in G', with |S| < k, while G has no separator of size < k.
        -- First show u ∉ S and v ∉ S.
        have huS : u ∉ S := by
          intro hu
          have hsep_in_G : IsSep G X Y S := by
            intro w hwx hwy
            by_cases huses : ∃ i, ∃ hi : i + 1 < w.verts.length,
                w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi = v
            · rcases huses with ⟨i, hi, hui, _⟩
              exact ⟨u, Finset.mem_inter.mpr ⟨by rw [← hui]; exact w.getElem_mem_vset i (by omega), hu⟩⟩
            · push Not at huses
              let w' : DWalk G' := ⟨w.verts, w.hne, fun i hi =>
                ⟨w.hstep i hi, fun ⟨h1, h2⟩ => huses i hi h1 h2⟩⟩
              exact hSsep w' hwx hwy
          have := hsepG S hsep_in_G
          omega
        have hvS : v ∉ S := by
          intro hv
          have hsep_in_G : IsSep G X Y S := by
            intro w hwx hwy
            by_cases huses : ∃ i, ∃ hi : i + 1 < w.verts.length,
                w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi = v
            · rcases huses with ⟨i, hi, _, hvi⟩
              exact ⟨v, Finset.mem_inter.mpr ⟨by rw [← hvi]; exact w.getElem_mem_vset (i + 1) hi, hv⟩⟩
            · push Not at huses
              let w' : DWalk G' := ⟨w.verts, w.hne, fun i hi =>
                ⟨w.hstep i hi, fun ⟨h1, h2⟩ => huses i hi h1 h2⟩⟩
              exact hSsep w' hwx hwy
          have := hsepG S hsep_in_G
          omega
        have hSu_sep : IsSep G X Y (insert u S) := by
          intro w hwx hwy
          by_cases huses : ∃ i, ∃ hi : i + 1 < w.verts.length,
              w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi = v
          · rcases huses with ⟨i, hi, hui, _⟩
            exact ⟨u, Finset.mem_inter.mpr ⟨by rw [← hui]; exact w.getElem_mem_vset i (by omega),
              Finset.mem_insert_self u S⟩⟩
          · push Not at huses
            let w' : DWalk G' := ⟨w.verts, w.hne, fun i hi =>
              ⟨w.hstep i hi, fun ⟨h1, h2⟩ => huses i hi h1 h2⟩⟩
            rcases hSsep w' hwx hwy with ⟨z, hz⟩
            rw [Finset.mem_inter] at hz
            exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, Finset.mem_insert_of_mem hz.2⟩⟩
        have hcard_Su : (insert u S).card = k := by
          have hge := hsepG (insert u S) hSu_sep
          rw [Finset.card_insert_of_notMem huS] at hge ⊢
          omega
        have hcard_Sv : (insert v S).card = k := by
          rw [Finset.card_insert_of_notMem hvS]
          rw [Finset.card_insert_of_notMem huS] at hcard_Su
          omega
        -- G' has no (X, insert u S)-separator of size < k
        have hP_ex : HasLinkage G' X (insert u S) k := by
          rcases ih G' hm' X (insert u S) k with hL | ⟨R, hRsep, hRcard⟩
          · exact hL
          · exfalso
            have hR_G : IsSep G X Y R := by
              intro w hwx hwy
              -- Find minimum index i where w[i] ∈ S or (w[i] = u ∧ w[i+1] = v)
              let bad : ℕ → Prop := fun i =>
                ∃ hi : i < w.verts.length,
                  w.verts[i]'hi ∈ S ∨
                    (∃ hi1 : i + 1 < w.verts.length,
                      w.verts[i]'hi = u ∧ w.verts[i + 1]'hi1 = v)
              have hbad_ex : ∃ i, bad i := by
                by_cases huses : ∃ i, ∃ hi1 : i + 1 < w.verts.length,
                    w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi1 = v
                · rcases huses with ⟨i, hi1, hu1, hv1⟩
                  exact ⟨i, by omega, Or.inr ⟨hi1, hu1, hv1⟩⟩
                · push Not at huses
                  let w' : DWalk G' := ⟨w.verts, w.hne, fun i hi =>
                    ⟨w.hstep i hi, fun ⟨h1, h2⟩ => huses i hi h1 h2⟩⟩
                  rcases hSsep w' hwx hwy with ⟨z, hz⟩
                  rw [Finset.mem_inter] at hz
                  have hzmem : z ∈ w.verts := (w.mem_vset_iff z).mp hz.1
                  rcases List.mem_iff_getElem.mp hzmem with ⟨i, hi, rfl⟩
                  exact ⟨i, hi, Or.inl hz.2⟩
              let i₀ := Nat.find hbad_ex
              have hi₀_spec : bad i₀ := Nat.find_spec hbad_ex
              rcases hi₀_spec with ⟨hi₀_lt, hi₀_prop⟩
              let preG := w.subwalk 0 i₀ (Nat.zero_le i₀) hi₀_lt
              have hpre_len : preG.verts.length = i₀ + 1 := by
                simpa [preG] using DWalk.subwalk_length w 0 i₀ (Nat.zero_le i₀) hi₀_lt
              let preG' : DWalk G' :=
                { verts := preG.verts
                  hne := preG.hne
                  hstep := fun j hj => by
                    refine ⟨preG.hstep j hj, fun ⟨hj1, hj2⟩ => ?_⟩
                    have hj_lt : j < i₀ := by omega
                    have hnotbad := Nat.find_min hbad_ex hj_lt
                    apply hnotbad
                    refine ⟨by omega, Or.inr ⟨by omega, ?_, ?_⟩⟩
                    · simpa [preG, DWalk.subwalk, List.getElem_take, List.getElem_drop] using hj1
                    · simpa [preG, DWalk.subwalk, List.getElem_take, List.getElem_drop] using hj2 }
              have hpre_start : preG'.start ∈ X := by
                change preG.start ∈ X
                rw [DWalk.subwalk_start]; exact hwx
              have hpre_finish : preG'.finish ∈ insert u S := by
                change preG.finish ∈ insert u S
                rw [DWalk.subwalk_finish]
                rcases hi₀_prop with hSmem | ⟨_, hu_eq, _⟩
                · exact Finset.mem_insert_of_mem hSmem
                · rw [hu_eq]; exact Finset.mem_insert_self u S
              rcases hRsep preG' hpre_start hpre_finish with ⟨z, hz⟩
              rw [Finset.mem_inter] at hz
              exact ⟨z, Finset.mem_inter.mpr
                ⟨DWalk.subwalk_vset_subset w 0 i₀ (Nat.zero_le i₀) hi₀_lt hz.1, hz.2⟩⟩
            have := hsepG R hR_G
            omega
        -- Symmetrically, G' has no (insert v S, Y)-separator of size < k
        have hQ_ex : HasLinkage G' (insert v S) Y k := by
          rcases ih G' hm' (insert v S) Y k with hL | ⟨R, hRsep, hRcard⟩
          · exact hL
          · exfalso
            have hR_G : IsSep G X Y R := by
              intro w hwx hwy
              -- Find maximum index j where w[j] ∈ S or (j > 0 ∧ w[j-1] = u ∧ w[j] = v)
              let goodIdx : Finset (Fin w.verts.length) :=
                Finset.univ.filter (fun j =>
                  w.verts[j.val]'j.isLt ∈ S ∨
                    (∃ hj0 : 0 < j.val,
                      w.verts[j.val - 1]'(by omega) = u ∧ w.verts[j.val]'j.isLt = v))
              have hgood_ne : goodIdx.Nonempty := by
                by_cases huses : ∃ i, ∃ hi1 : i + 1 < w.verts.length,
                    w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi1 = v
                · rcases huses with ⟨i, hi1, hu1, hv1⟩
                  refine ⟨⟨i + 1, hi1⟩, ?_⟩
                  simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Or.inr ⟨Nat.succ_pos i, hu1, hv1⟩
                · push Not at huses
                  let w' : DWalk G' := ⟨w.verts, w.hne, fun i hi =>
                    ⟨w.hstep i hi, fun ⟨h1, h2⟩ => huses i hi h1 h2⟩⟩
                  rcases hSsep w' hwx hwy with ⟨z, hz⟩
                  rw [Finset.mem_inter] at hz
                  have hzmem : z ∈ w.verts := (w.mem_vset_iff z).mp hz.1
                  rcases List.mem_iff_getElem.mp hzmem with ⟨i, hi, rfl⟩
                  refine ⟨⟨i, hi⟩, ?_⟩
                  simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Or.inl hz.2
              let j₀ := goodIdx.max' hgood_ne
              have hj₀_mem := Finset.max'_mem goodIdx hgood_ne
              have hj₀_prop := (Finset.mem_filter.mp hj₀_mem).2
              let sufG := w.subwalk j₀.val (w.verts.length - 1)
                (Nat.le_sub_one_of_lt j₀.isLt) (Nat.sub_lt w.length_pos Nat.one_pos)
              have hsuf_len : sufG.verts.length = w.verts.length - 1 - j₀.val + 1 := by
                simpa [sufG] using DWalk.subwalk_length w j₀.val (w.verts.length - 1)
                  (Nat.le_sub_one_of_lt j₀.isLt) (Nat.sub_lt w.length_pos Nat.one_pos)
              let sufG' : DWalk G' :=
                { verts := sufG.verts
                  hne := sufG.hne
                  hstep := fun t ht => by
                    refine ⟨sufG.hstep t ht, fun ⟨ht1, ht2⟩ => ?_⟩
                    have hjt_lt : j₀.val + t + 1 < w.verts.length := by omega
                    have hmem_gt : (⟨j₀.val + t + 1, hjt_lt⟩ : Fin w.verts.length) ∈ goodIdx := by
                      simp only [goodIdx, Finset.mem_filter, Finset.mem_univ, true_and]
                      right
                      refine ⟨by omega, ?_, ?_⟩
                      · simpa [sufG, DWalk.subwalk, List.getElem_take, List.getElem_drop,
                          Nat.add_sub_cancel] using ht1
                      · have hidx : j₀.val + (t + 1) = j₀.val + t + 1 := by omega
                        simpa [sufG, DWalk.subwalk, List.getElem_take, List.getElem_drop, hidx] using ht2
                    have hle := Finset.le_max' goodIdx _ hmem_gt
                    have hle_val : j₀.val + t + 1 ≤ j₀.val := hle
                    omega }
              have hsuf_start : sufG'.start ∈ insert v S := by
                change sufG.start ∈ insert v S
                rw [DWalk.subwalk_start]
                rcases hj₀_prop with hSmem | ⟨_, _, hv_eq⟩
                · exact Finset.mem_insert_of_mem hSmem
                · rw [hv_eq]; exact Finset.mem_insert_self v S
              have hsuf_finish : sufG'.finish ∈ Y := by
                change sufG.finish ∈ Y
                rw [DWalk.subwalk_finish]; exact hwy
              rcases hRsep sufG' hsuf_start hsuf_finish with ⟨z, hz⟩
              rw [Finset.mem_inter] at hz
              exact ⟨z, Finset.mem_inter.mpr
                ⟨DWalk.subwalk_vset_subset w j₀.val (w.verts.length - 1)
                  (Nat.le_sub_one_of_lt j₀.isLt) (Nat.sub_lt w.length_pos Nat.one_pos) hz.1, hz.2⟩⟩
            have := hsepG R hR_G
            omega
        -- Now glue P (X ~> insert u S) and Q (insert v S ~> Y) in G!
        rcases hP_ex with ⟨P, hP1, hP2⟩
        rcases hQ_ex with ⟨Q, hQ1, hQ2⟩
        -- Endpoints of P biject onto insert u S; starts of Q biject onto insert v S.
        have hPfin_inj : Function.Injective (fun i : Fin k => (P i).finish) := by
          intro i₁ i₂ heq
          dsimp at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hP2 i₁ i₂ hne) (P i₁).finish_mem
            (by rw [heq]; exact (P i₂).finish_mem)
        have hQst_inj : Function.Injective (fun j : Fin k => (Q j).start) := by
          intro j₁ j₂ heq
          dsimp at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hQ2 j₁ j₂ hne) (Q j₁).start_mem
            (by rw [heq]; exact (Q j₂).start_mem)
        have hPfin_surj : ∀ x ∈ insert u S, ∃ i : Fin k, (P i).finish = x := by
          have hsub_img : Finset.univ.image (fun i : Fin k => (P i).finish) ⊆ insert u S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact (hP1 i).2.2
          have hcard_img : (Finset.univ.image (fun i : Fin k => (P i).finish)).card =
              (insert u S).card := by
            rw [Finset.card_image_of_injective _ hPfin_inj, Finset.card_univ, Fintype.card_fin,
              hcard_Su]
          have hEq := Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
          intro x hx
          rw [← hEq] at hx
          rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        have hQst_surj : ∀ x ∈ insert v S, ∃ j : Fin k, (Q j).start = x := by
          have hsub_img : Finset.univ.image (fun j : Fin k => (Q j).start) ⊆ insert v S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
            exact (hQ1 j).2.1
          have hcard_img : (Finset.univ.image (fun j : Fin k => (Q j).start)).card =
              (insert v S).card := by
            rw [Finset.card_image_of_injective _ hQst_inj, Finset.card_univ, Fintype.card_fin,
              hcard_Sv]
          have hEq := Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
          intro x hx
          rw [← hEq] at hx
          rcases Finset.mem_image.mp hx with ⟨j, _, hj⟩
          exact ⟨j, hj⟩
        -- P i meets insert u S only at (P i).finish; Q j meets insert v S only at (Q j).start
        have hP_only_fin : ∀ i x, x ∈ (P i).vset → x ∈ insert u S → x = (P i).finish := by
          intro i x hxv hxS
          rcases hPfin_surj x hxS with ⟨i', hi'⟩
          by_cases heq : i' = i
          · rw [← hi', heq]
          · exfalso
            exact Finset.disjoint_left.mp (hP2 i i' (Ne.symm heq)) hxv
              (by rw [← hi']; exact (P i').finish_mem)
        have hQ_only_st : ∀ j x, x ∈ (Q j).vset → x ∈ insert v S → x = (Q j).start := by
          intro j x hxv hxS
          rcases hQst_surj x hxS with ⟨j', hj'⟩
          by_cases heq : j' = j
          · rw [← hj', heq]
          · exfalso
            exact Finset.disjoint_left.mp (hQ2 j j' (Ne.symm heq)) hxv
              (by rw [← hj']; exact (Q j').start_mem)
        -- Key claim: V(P i) ∩ V(Q j) ⊆ S
        have hPQ_inter_sub_S : ∀ i j x, x ∈ (P i).vset → x ∈ (Q j).vset → x ∈ S := by
          intro i j x hxP hxQ
          by_contra hxnotS
          have hxmP : x ∈ (P i).verts := ((P i).mem_vset_iff x).mp hxP
          have hxmQ : x ∈ (Q j).verts := ((Q j).mem_vset_iff x).mp hxQ
          rcases List.mem_iff_getElem.mp hxmP with ⟨a, ha, rfl⟩
          rcases List.mem_iff_getElem.mp hxmQ with ⟨b, hb, hba⟩
          let pPre := (P i).subwalk 0 a (Nat.zero_le a) ha
          let qSuf := (Q j).subwalk b ((Q j).verts.length - 1)
            (Nat.le_sub_one_of_lt hb) (Nat.sub_lt (Q j).length_pos Nat.one_pos)
          have hjoin : pPre.finish = qSuf.start := by
            rw [DWalk.subwalk_finish, DWalk.subwalk_start]; exact hba.symm
          let wXY := pPre.append qSuf hjoin
          have hwX : wXY.start ∈ X := by
            rw [DWalk.append_start, DWalk.subwalk_start]; exact (hP1 i).2.1
          have hwY : wXY.finish ∈ Y := by
            rw [DWalk.append_finish, DWalk.subwalk_finish]; exact (hQ1 j).2.2
          rcases hSsep wXY hwX hwY with ⟨s, hs⟩
          rw [Finset.mem_inter, DWalk.append_vset] at hs
          rcases Finset.mem_union.mp hs.1 with hsP | hsQ
          · have hs_in_Pi : s ∈ (P i).vset := DWalk.subwalk_vset_subset _ _ _ _ _ hsP
            have hs_fin : s = (P i).finish := hP_only_fin i s hs_in_Pi (Finset.mem_insert_of_mem hs.2)
            -- s occurs in pPre = take (a + 1), and also at index len - 1; since P i is Nodup, a = len - 1
            have hs_in_take : s ∈ (P i).verts.take (a + 1) := by
              simpa [pPre, DWalk.subwalk] using (pPre.mem_vset_iff s).mp hsP
            rcases List.mem_iff_getElem.mp hs_in_take with ⟨c, hc, hcs⟩
            have hc_le : c ≤ a := by simp at hc; omega
            have hc_lt : c < (P i).verts.length := by omega
            have hvc : (P i).verts[c]'hc_lt = (P i).verts[(P i).verts.length - 1]'(Nat.sub_lt (P i).length_pos Nat.one_pos) := by
              have h1 : (P i).verts[c]'hc_lt = s := by simpa [List.getElem_take] using hcs
              exact h1.trans hs_fin
            have hc_eq : c = (P i).verts.length - 1 := by
              have hinj := List.nodup_iff_injective_getElem.mp (hP1 i).1
              have hfin := hinj (a₁ := ⟨c, hc_lt⟩) (a₂ := ⟨(P i).verts.length - 1, Nat.sub_lt (P i).length_pos Nat.one_pos⟩) hvc
              simpa using congrArg Fin.val hfin
            have ha_last : a = (P i).verts.length - 1 := by omega
            have hx_eq_s : (P i).verts[a]'ha = s := by
              rw [hs_fin]; simp only [DWalk.finish]; congr 1
            exact hxnotS (hx_eq_s ▸ hs.2)
          · have hs_in_Qj : s ∈ (Q j).vset := DWalk.subwalk_vset_subset _ _ _ _ _ hsQ
            have hs_st : s = (Q j).start := hQ_only_st j s hs_in_Qj (Finset.mem_insert_of_mem hs.2)
            have hs_in_drop : s ∈ (Q j).verts.drop b := by
              have := (qSuf.mem_vset_iff s).mp hsQ
              exact List.mem_of_mem_take this
            rcases List.mem_iff_getElem.mp hs_in_drop with ⟨c, hc, hcs⟩
            have hbc_lt : b + c < (Q j).verts.length := by simp at hc; omega
            have hvbc : (Q j).verts[b + c]'hbc_lt = (Q j).verts[0]'(Q j).length_pos := by
              have h1 : (Q j).verts[b + c]'hbc_lt = s := by simpa [List.getElem_drop] using hcs
              exact h1.trans hs_st
            have hbc_eq : b + c = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp (hQ1 j).1
              have hfin := hinj (a₁ := ⟨b + c, hbc_lt⟩) (a₂ := ⟨0, (Q j).length_pos⟩) hvbc
              simpa using congrArg Fin.val hfin
            have hb0 : b = 0 := by omega
            have hx_eq_s : (P i).verts[a]'ha = s := by
              rw [← hba, hs_st]; simp only [DWalk.start]; congr 1
            exact hxnotS (hx_eq_s ▸ hs.2)
        -- Match each P i to its unique partner Q (partner i)
        have hmatch : ∀ i : Fin k, ∃ j : Fin k,
            ((P i).finish ∈ S ∧ (Q j).start = (P i).finish) ∨
            ((P i).finish = u ∧ (Q j).start = v) := by
          intro i
          rcases Finset.mem_insert.mp (hP1 i).2.2 with hu_eq | hS_mem
          · rcases hQst_surj v (Finset.mem_insert_self v S) with ⟨j, hj⟩
            exact ⟨j, Or.inr ⟨hu_eq, hj⟩⟩
          · rcases hQst_surj (P i).finish (Finset.mem_insert_of_mem hS_mem) with ⟨j, hj⟩
            exact ⟨j, Or.inl ⟨hS_mem, hj⟩⟩
        choose partner hpartner using hmatch
        have hpartner_inj : Function.Injective partner := by
          intro i₁ i₂ heq
          rcases hpartner i₁ with ⟨h1S, h1eq⟩ | ⟨h1u, h1v⟩ <;>
            rcases hpartner i₂ with ⟨h2S, h2eq⟩ | ⟨h2u, h2v⟩
          · apply hPfin_inj; dsimp; rw [← h1eq, ← h2eq, heq]
          · exfalso; rw [heq] at h1eq; rw [h2v] at h1eq; exact hvS (h1eq ▸ h1S)
          · exfalso; rw [heq] at h1v; rw [h1v] at h2eq; exact hvS (h2eq ▸ h2S)
          · apply hPfin_inj; dsimp; rw [h1u, h2u]
        -- Build glued walks in G and shortcut them to simple paths
        have hglue : ∀ i : Fin k, ∃ r : DWalk G,
            r.isSimple ∧ r.start ∈ X ∧ r.finish ∈ Y ∧
            r.vset ⊆ (P i).vset ∪ (Q (partner i)).vset := by
          intro i
          rcases hpartner i with ⟨_, heq⟩ | ⟨hu_eq, hv_eq⟩
          · let w := ((P i).mapMono hsubG').append ((Q (partner i)).mapMono hsubG')
              (by simpa using heq.symm)
            rcases w.toSimple with ⟨r, hrs, hrst, hrfn, hrv, _⟩
            refine ⟨r, hrs, ?_, ?_, ?_⟩
            · rw [hrst, DWalk.append_start]; exact (hP1 i).2.1
            · rw [hrfn, DWalk.append_finish]; exact (hQ1 (partner i)).2.2
            · refine Finset.Subset.trans hrv ?_
              rw [DWalk.append_vset]; simp
          · let w1 := ((P i).mapMono hsubG').append (DWalk.edge huv)
              (by simpa [DWalk.edge_start] using hu_eq)
            let w := w1.append ((Q (partner i)).mapMono hsubG')
              (by rw [DWalk.append_finish, DWalk.edge_finish]; exact hv_eq.symm)
            rcases w.toSimple with ⟨r, hrs, hrst, hrfn, hrv, _⟩
            refine ⟨r, hrs, ?_, ?_, ?_⟩
            · rw [hrst, DWalk.append_start, DWalk.append_start]; exact (hP1 i).2.1
            · rw [hrfn, DWalk.append_finish]; exact (hQ1 (partner i)).2.2
            · refine Finset.Subset.trans hrv ?_
              rw [DWalk.append_vset, DWalk.append_vset, DWalk.edge_vset]
              intro z hz
              rcases Finset.mem_union.mp hz with hz1 | hzQ
              · rcases Finset.mem_union.mp hz1 with hzP | hze
                · exact Finset.mem_union_left _ (by simpa using hzP)
                · rcases Finset.mem_insert.mp hze with rfl | hzv
                  · exact Finset.mem_union_left _ (by rw [← hu_eq]; exact (P i).finish_mem)
                  · rw [Finset.mem_singleton.mp hzv]
                    exact Finset.mem_union_right _ (by rw [← hv_eq]; exact (Q (partner i)).start_mem)
              · exact Finset.mem_union_right _ (by simpa using hzQ)
        choose R hR using hglue
        refine ⟨R, fun i => ⟨(hR i).1, (hR i).2.1, (hR i).2.2.1⟩, fun i₁ i₂ hne => ?_⟩
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hz1' := (hR i₁).2.2.2 hz1
        have hz2' := (hR i₂).2.2.2 hz2
        rcases Finset.mem_union.mp hz1' with hzP1 | hzQ1 <;>
          rcases Finset.mem_union.mp hz2' with hzP2 | hzQ2
        · exact Finset.disjoint_left.mp (hP2 i₁ i₂ hne) hzP1 hzP2
        · have hzS := hPQ_inter_sub_S i₁ (partner i₂) z hzP1 hzQ2
          have hz_P1 := hP_only_fin i₁ z hzP1 (Finset.mem_insert_of_mem hzS)
          have hz_Q2 := hQ_only_st (partner i₂) z hzQ2 (Finset.mem_insert_of_mem hzS)
          rcases hpartner i₁ with ⟨_, heq1⟩ | ⟨hu1, _⟩
          · have hst_eq : (Q (partner i₁)).start = (Q (partner i₂)).start := by
              rw [heq1, ← hz_P1, hz_Q2]
            exact hne (hpartner_inj (hQst_inj hst_eq))
          · exact huS (hu1 ▸ hz_P1 ▸ hzS)
        · have hzS := hPQ_inter_sub_S i₂ (partner i₁) z hzP2 hzQ1
          have hz_P2 := hP_only_fin i₂ z hzP2 (Finset.mem_insert_of_mem hzS)
          have hz_Q1 := hQ_only_st (partner i₁) z hzQ1 (Finset.mem_insert_of_mem hzS)
          rcases hpartner i₂ with ⟨_, heq2⟩ | ⟨hu2, _⟩
          · have hst_eq : (Q (partner i₂)).start = (Q (partner i₁)).start := by
              rw [heq2, ← hz_P2, hz_Q1]
            exact hne.symm (hpartner_inj (hQst_inj hst_eq))
          · exact huS (hu2 ▸ hz_P2 ▸ hzS)
        · exact Finset.disjoint_left.mp
            (hQ2 (partner i₁) (partner i₂) (fun h => hne (hpartner_inj h))) hzQ1 hzQ2
    · -- No edges: edgeSet G is empty, handled by m = 0 logic!
      have hcard0 : (edgeSet G).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
      exact ih G (by omega) X Y k

end KawarabayashiKreutzer2007

end
