module

public import Defs
public import DigraphBasics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Undirected Graphs, Degeneracy, Greedy Transversals, and Quadratic `K_t`-Minors -/

/-- Lightweight finite simple undirected graph on vertex type `V`. -/
structure UGraph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬ adj v v

namespace UGraph

variable {V : Type*}

/-- Degree of `v` inside vertex subset `S`. -/
noncomputable def degIn (H : UGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (fun u => H.adj v u)).card

/-- Twice the number of edges induced on `S`. -/
noncomputable def edgeCount2 (H : UGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, H.degIn S v

/-- `H` has a non-empty subgraph of minimum degree at least `d` inside `S`. -/
def HasMinDegIn (H : UGraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v ∈ T, d ≤ H.degIn T v

/-- `H` has a non-empty subgraph of minimum degree at least `d`. -/
def HasMinDeg [Fintype V] (H : UGraph V) (d : ℕ) : Prop :=
  H.HasMinDegIn Finset.univ d

/-- Undirected walk inside vertex subset `S`. -/
structure UWalk (H : UGraph V) (S : Finset V) where
  verts : List V
  hne : verts ≠ []
  hmem : ∀ v ∈ verts, v ∈ S
  hstep : ∀ i (hi : i + 1 < verts.length), H.adj (verts[i]'(by omega)) (verts[i + 1]'hi)

def UWalk.start {H : UGraph V} {S : Finset V} (w : H.UWalk S) : V :=
  w.verts[0]'(List.length_pos_iff.mpr w.hne)

def UWalk.finish {H : UGraph V} {S : Finset V} (w : H.UWalk S) : V :=
  w.verts[w.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos)

def UWalk.len {H : UGraph V} {S : Finset V} (w : H.UWalk S) : ℕ :=
  w.verts.length - 1

def ReachIn (H : UGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ w : H.UWalk S, w.start = u ∧ w.finish = v

def IsConnectedOn (H : UGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, H.ReachIn S u v

theorem reachIn_refl (H : UGraph V) {S : Finset V} {u : V} (hu : u ∈ S) : H.ReachIn S u u :=
  ⟨⟨[u], by simp, fun v hv => by simpa [List.mem_singleton.mp hv] using hu,
    fun i hi => by simp at hi⟩, rfl, rfl⟩

theorem reachIn_edge (H : UGraph V) {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hadj : H.adj u v) : H.ReachIn S u v :=
  ⟨⟨[u, v], by simp, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact (List.mem_singleton.mp hx') ▸ hv,
    fun i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using hadj⟩, rfl, rfl⟩

theorem reachIn_trans (H : UGraph V) {S : Finset V} {u v z : V}
    (h1 : H.ReachIn S u v) (h2 : H.ReachIn S v z) : H.ReachIn S u z := by
  rcases h1 with ⟨w₁, hs₁, hf₁⟩
  rcases h2 with ⟨w₂, hs₂, hf₂⟩
  have h1pos : 0 < w₁.verts.length := List.length_pos_iff.mpr w₁.hne
  have h2pos : 0 < w₂.verts.length := List.length_pos_iff.mpr w₂.hne
  have hjoin : w₁.finish = w₂.start := hf₁.trans hs₂.symm
  refine ⟨⟨w₁.verts ++ w₂.verts.tail, by simp [w₁.hne], fun x hx => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact w₁.hmem x h
    · exact w₂.hmem x (List.mem_of_mem_tail h)
  · rw [List.length_append, List.length_tail] at hi
    by_cases hlt : i + 1 < w₁.verts.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact w₁.hstep i hlt
    · by_cases heq : i + 1 = w₁.verts.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have h0 : i + 1 - w₁.verts.length = 0 := by omega
        simp only [h0, List.getElem_tail]
        have hst : w₁.verts[i]'(by omega) = w₂.verts[0]'h2pos := by
          have : w₁.verts[i]'(by omega) = w₁.finish := by simp only [UWalk.finish]; congr 1; omega
          rw [this, hjoin]; rfl
        rw [hst]; exact w₂.hstep 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have ha : i + 1 - w₁.verts.length + 1 = i - w₁.verts.length + 1 + 1 := by omega
        simpa [ha] using w₂.hstep (i - w₁.verts.length + 1) (by omega)
  · simp only [UWalk.start]
    rw [List.getElem_append_left h1pos]; exact hs₁
  · simp only [UWalk.finish]
    by_cases htail : w₂.verts.tail = []
    · have hlen2 : w₂.verts.length = 1 := by
        have := congrArg List.length htail; rw [List.length_tail, List.length_nil] at this; omega
      have h1 : (w₁.verts ++ w₂.verts.tail)[(w₁.verts ++ w₂.verts.tail).length - 1]'(by simp [h1pos]) =
          w₁.finish := by simp only [htail, List.append_nil]; rfl
      rw [h1, hjoin]
      have : w₂.start = w₂.finish := by simp only [UWalk.start, UWalk.finish]; congr 1; omega
      rw [this]; exact hf₂
    · have htlen : 0 < w₂.verts.tail.length := List.length_pos_iff.mpr htail
      rw [List.getElem_append_right (by rw [List.length_append]; omega)]
      simp only [List.getElem_tail]
      have hlen_tail : w₂.verts.tail.length = w₂.verts.length - 1 := List.length_tail
      dsimp only [UWalk.finish] at hf₂
      convert hf₂ using 2
      rw [List.length_append, hlen_tail]
      omega

theorem reachIn_symm (H : UGraph V) {S : Finset V} {u v : V} (h : H.ReachIn S u v) :
    H.ReachIn S v u := by
  rcases h with ⟨w, hs, hf⟩
  have hpos : 0 < w.verts.length := List.length_pos_iff.mpr w.hne
  dsimp only [UWalk.start] at hs
  dsimp only [UWalk.finish] at hf
  refine ⟨⟨w.verts.reverse, by simp [w.hne], fun x hx => w.hmem x (List.mem_reverse.mp hx),
    fun i hi => ?_⟩, ?_, ?_⟩
  · rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    apply H.symm
    have hidx : w.verts.length - 1 - (i + 1) + 1 = w.verts.length - 1 - i := by omega
    simpa [hidx] using w.hstep (w.verts.length - 1 - (i + 1)) (by omega)
  · simp only [UWalk.start, List.getElem_reverse]; simpa using hf
  · simp only [UWalk.finish, List.length_reverse, List.getElem_reverse]
    have h0 : w.verts.length - 1 - (w.verts.length - 1) = 0 := by omega
    simpa [h0] using hs

theorem reachIn_mono (H : UGraph V) {S T : Finset V} (hsub : S ⊆ T) {u v : V}
    (h : H.ReachIn S u v) : H.ReachIn T u v := by
  rcases h with ⟨w, hs, hf⟩
  exact ⟨⟨w.verts, w.hne, fun x hx => hsub (w.hmem x hx), w.hstep⟩, hs, hf⟩

/-- Deleting a vertex `v` from `S` decreases `edgeCount2` by `2 * degIn S v`. -/
theorem edgeCount2_erase (H : UGraph V) {S : Finset V} {v : V} (hv : v ∈ S) :
    H.edgeCount2 (S.erase v) + 2 * H.degIn S v = H.edgeCount2 S := by
  unfold edgeCount2 degIn
  rw [← Finset.add_sum_erase S (fun u => (S.filter (fun x => H.adj u x)).card) hv]
  have hterm : ∀ u ∈ S.erase v,
      ((S.erase v).filter (fun x => H.adj u x)).card + (if H.adj v u then 1 else 0) =
      (S.filter (fun x => H.adj u x)).card := by
    intro u hu
    have hvu : u ≠ v := (Finset.mem_erase.mp hu).1
    have hfilt : (S.erase v).filter (fun x => H.adj u x) = (S.filter (fun x => H.adj u x)).erase v := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt]
    by_cases hadj : H.adj v u
    · have huv : H.adj u v := H.symm v u hadj
      have hv_mem : v ∈ S.filter (fun x => H.adj u x) := Finset.mem_filter.mpr ⟨hv, huv⟩
      simp only [hadj, ↓reduceIte]
      rw [Finset.card_erase_of_mem hv_mem]
      have hpos : 0 < (S.filter (fun x => H.adj u x)).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
      omega
    · have huv : ¬ H.adj u v := fun h => hadj (H.symm u v h)
      have hv_not : v ∉ S.filter (fun x => H.adj u x) := by simp [huv]
      simp only [hadj, ↓reduceIte]
      rw [Finset.erase_eq_of_notMem hv_not, add_zero]
  have hsum_eq : ∑ u ∈ S.erase v, ((S.erase v).filter (fun x => H.adj u x)).card +
      ∑ u ∈ S.erase v, (if H.adj v u then 1 else 0) =
      ∑ u ∈ S.erase v, (S.filter (fun x => H.adj u x)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hdeg_v : ∑ u ∈ S.erase v, (if H.adj v u then 1 else 0) =
      (S.filter (fun x => H.adj v x)).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hxS⟩, h⟩ => ⟨hxS, h⟩, fun ⟨hxS, h⟩ => ⟨⟨fun heq => H.loopless v (heq ▸ h), hxS⟩, h⟩⟩
  rw [hdeg_v] at hsum_eq
  omega

/-- `edgeCount2 H S` is always even. -/
theorem edgeCount2_even (H : UGraph V) (S : Finset V) : Even (H.edgeCount2 S) := by
  induction S using Finset.induction with
  | empty => simp [edgeCount2]
  | @insert v S hv ih =>
    have h := edgeCount2_erase H (S := insert v S) (Finset.mem_insert_self v S)
    rw [Finset.erase_insert hv] at h
    rcases ih with ⟨k, hk⟩
    refine ⟨k + H.degIn (insert v S) v, ?_⟩
    omega

/-- **Lemma 4.1 (Average Degree to Minimum Degree):**
If `r ≥ 1` and `r * |S| ≤ edgeCount2 H S` (on non-empty `S`), then some non-empty `T ⊆ S`
has `r < 2 * degIn T v` for every `v ∈ T`. -/
theorem avg_deg_to_min_deg (H : UGraph V) {S : Finset V} {r : ℕ} (hr : 1 ≤ r)
    (hS : S.Nonempty) (havg : r * S.card ≤ H.edgeCount2 S) :
    ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v ∈ T, r < 2 * H.degIn T v := by
  suffices ∀ m (S : Finset V), S.card ≤ m → S.Nonempty → r * S.card ≤ H.edgeCount2 S →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧ ∀ v ∈ T, r < 2 * H.degIn T v from
    this S.card S le_rfl hS havg
  intro m
  induction m with
  | zero =>
    intro S hm hne _
    have := Finset.card_pos.mpr hne; omega
  | succ m ih =>
    intro S hm hne havg
    by_cases hall : ∀ v ∈ S, r < 2 * H.degIn S v
    · exact ⟨S, Finset.Subset.rfl, hne, hall⟩
    · push Not at hall
      rcases hall with ⟨v, hvS, hdeg_le⟩
      have hcard_ge2 : 2 ≤ S.card := by
        by_contra hlt
        have h1 : S.card = 1 := by have := Finset.card_pos.mpr hne; omega
        rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
        have h0 : H.edgeCount2 {u} = 0 := by
          simp [edgeCount2, degIn, Finset.filter_singleton, H.loopless u]
        rw [h0, Finset.card_singleton] at havg
        omega
      let S' := S.erase v
      have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have her : H.edgeCount2 S' + 2 * H.degIn S v = H.edgeCount2 S := edgeCount2_erase H hvS
      have havg' : r * S'.card ≤ H.edgeCount2 S' := by
        have hmul : r * S.card = r * S'.card + r := by
          rw [hS'_card]; have : S.card = (S.card - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add, Nat.mul_one]
        omega
      rcases ih S' (by omega) hS'_ne havg' with ⟨T, hTsub, hTne, hTdeg⟩
      exact ⟨T, Finset.Subset.trans hTsub (Finset.erase_subset v S), hTne, hTdeg⟩

/-- If `H` has no non-empty subgraph in `S` of minimum degree `≥ d`, then
`edgeCount2 H S ≤ 2 * (d - 1) * S.card`. -/
theorem edgeCount2_le_of_not_hasMinDegIn (H : UGraph V) {S : Finset V} {d : ℕ}
    (hnd : ¬ H.HasMinDegIn S d) : H.edgeCount2 S ≤ 2 * (d - 1) * S.card := by
  suffices ∀ m (S : Finset V), S.card ≤ m → ¬ H.HasMinDegIn S d →
      H.edgeCount2 S ≤ 2 * (d - 1) * S.card from this S.card S le_rfl hnd
  intro m
  induction m with
  | zero =>
    intro S hm _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0; simp [edgeCount2]
  | succ m ih =>
    intro S hm hnd
    by_cases hne : S.Nonempty
    · have hex : ∃ v ∈ S, H.degIn S v < d := by
        by_contra hall
        push Not at hall
        exact hnd ⟨S, Finset.Subset.rfl, hne, hall⟩
      rcases hex with ⟨v, hvS, hdeg⟩
      have hnd' : ¬ H.HasMinDegIn (S.erase v) d := fun ⟨T, hTsub, hTne, hTd⟩ =>
        hnd ⟨T, Finset.Subset.trans hTsub (Finset.erase_subset v S), hTne, hTd⟩
      have hcard' : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hih := ih (S.erase v) (by omega) hnd'
      have her := edgeCount2_erase H hvS
      have hmul : 2 * (d - 1) * S.card = 2 * (d - 1) * (S.erase v).card + 2 * (d - 1) := by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
        rw [hcard']
        have : S.card = (S.card - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hS0; simp [edgeCount2]

/-- Greedy independent set under bounded degeneracy (`¬ HasMinDegIn S d`, `d ≥ 1`):
there exists an independent set `I ⊆ S` with `S.card ≤ d * I.card`. -/
theorem greedy_indep_of_not_hasMinDegIn (H : UGraph V) {S : Finset V} {d : ℕ} (_hd : 1 ≤ d)
    (hnd : ¬ H.HasMinDegIn S d) :
    ∃ I : Finset V, I ⊆ S ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ H.adj u v) ∧ S.card ≤ d * I.card := by
  suffices ∀ m (S : Finset V), S.card ≤ m → ¬ H.HasMinDegIn S d →
      ∃ I : Finset V, I ⊆ S ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ H.adj u v) ∧ S.card ≤ d * I.card from
    this S.card S le_rfl hnd
  intro m
  induction m with
  | zero =>
    intro S hm _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0; exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ m ih =>
    intro S hm hnd
    by_cases hne : S.Nonempty
    · have hex : ∃ v ∈ S, H.degIn S v < d := by
        by_contra hall; push Not at hall
        exact hnd ⟨S, Finset.Subset.rfl, hne, hall⟩
      rcases hex with ⟨v, hvS, hdeg⟩
      let closedN := insert v (S.filter (fun u => H.adj v u))
      let S' := S \ closedN
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hv_not_S' : v ∉ S' := by simp [S', closedN]
      have hS'_lt : S'.card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨hS'_sub, fun heq => hv_not_S' (heq ▸ hvS)⟩
      have hnd' : ¬ H.HasMinDegIn S' d := fun ⟨T, hTsub, hTne, hTd⟩ =>
        hnd ⟨T, Finset.Subset.trans hTsub hS'_sub, hTne, hTd⟩
      rcases ih S' (by omega) hnd' with ⟨I', hI'sub, hI'ind, hI'card⟩
      have hv_not_I' : v ∉ I' := fun h => hv_not_S' (hI'sub h)
      refine ⟨insert v I', Finset.insert_subset hvS (Finset.Subset.trans hI'sub hS'_sub), ?_, ?_⟩
      · intro a ha b hb hadj
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact H.loopless _ hadj
        · have hbS' := hI'sub hb'
          rw [Finset.mem_sdiff] at hbS'
          exact hbS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbS'.1, hadj⟩))
        · have haS' := hI'sub ha'
          rw [Finset.mem_sdiff] at haS'
          exact haS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haS'.1, H.symm _ _ hadj⟩))
        · exact hI'ind a ha' b hb' hadj
      · rw [Finset.card_insert_of_notMem hv_not_I', Nat.mul_add, Nat.mul_one]
        have hS_le : S.card ≤ S'.card + closedN.card := by
          have : S ⊆ S' ∪ closedN := fun x hx => by
            by_cases hxc : x ∈ closedN
            · exact Finset.mem_union_right _ hxc
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
          exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
        have hclosedN_le : closedN.card ≤ d := by
          have : closedN.card ≤ (S.filter (fun u => H.adj v u)).card + 1 := Finset.card_insert_le _ _
          dsimp [degIn] at hdeg; omega
        omega
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hS0; exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

/-! ### Lemma 4.2: Deterministic Greedy Multipartite Independent Transversal -/

/-- Part-size threshold for Lemma 4.2 (deterministic greedy version):
`ℓ_ISM(d, r) = 8 * d * r^2 + 2`. -/
def lISM (d r : ℕ) : ℕ := 8 * d * r * r + 2

/-- **Lemma 4.2 (Multipartite Independent Transversal under Pairwise Bounded Degeneracy):**
If `parts : Fin r → Finset V` are pairwise disjoint with `|(parts i)| ≥ lISM d r` and
`¬ H.HasMinDegIn (parts i ∪ parts j) d` for all `i ≠ j`, then there is an independent transversal
`f : Fin r → V` with `f i ∈ parts i` and `¬ H.adj (f i) (f j)` for all `i ≠ j`. -/
theorem multipartite_indep_transversal (H : UGraph V) {r d : ℕ}
    (parts : Fin r → Finset V)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (parts i) (parts j))
    (hsize : ∀ i : Fin r, lISM d r ≤ (parts i).card)
    (hdegen : ∀ i j : Fin r, i ≠ j → ¬ H.HasMinDegIn (parts i ∪ parts j) d) :
    ∃ f : Fin r → V, (∀ i, f i ∈ parts i) ∧ (∀ i j, i ≠ j → ¬ H.adj (f i) (f j)) := by
  let M := lISM d r
  have htrim : ∀ i : Fin r, ∃ U : Finset V, U ⊆ parts i ∧ U.card = M :=
    fun i => Finset.exists_subset_card_eq (hsize i)
  choose U hU_sub hU_card using htrim
  have hU_disj : ∀ i j : Fin r, i ≠ j → Disjoint (U i) (U j) :=
    fun i j hne => Finset.disjoint_of_subset_left (hU_sub i)
      (Finset.disjoint_of_subset_right (hU_sub j) (hdisj i j hne))
  -- For each i, filter to vertices with cross-degree ≤ 4 * d * r into ⋃_{j ≠ i} U j
  let other (i : Fin r) : Finset V := (Finset.univ.erase i).biUnion U
  let crossDeg (i : Fin r) (v : V) : ℕ := ((other i).filter (fun u => H.adj v u)).card
  let good (i : Fin r) : Finset V := (U i).filter (fun v => crossDeg i v ≤ 4 * d * r)
  have hgood_card : ∀ i : Fin r, 4 * d * r * r + 1 ≤ (good i).card := by
    intro i
    -- Bound ∑_{v ∈ U i} crossDeg i v ≤ 2 * d * r * M
    have hsum_le : ∑ v ∈ U i, crossDeg i v ≤ 2 * d * r * M := by
      have hstep1 : ∀ v ∈ U i,
          crossDeg i v ≤ ∑ j ∈ Finset.univ.erase i, ((U j).filter (fun u => H.adj v u)).card := by
        intro v _
        have hsub : (other i).filter (fun u => H.adj v u) ⊆
            (Finset.univ.erase i).biUnion (fun j => (U j).filter (fun u => H.adj v u)) := by
          intro u hu
          rw [Finset.mem_filter, Finset.mem_biUnion] at hu
          rcases hu.1 with ⟨j, hj, huj⟩
          exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨huj, hu.2⟩⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hstep2 : ∑ v ∈ U i, crossDeg i v ≤
          ∑ j ∈ Finset.univ.erase i, ∑ v ∈ U i, ((U j).filter (fun u => H.adj v u)).card := by
        calc ∑ v ∈ U i, crossDeg i v
            ≤ ∑ v ∈ U i, ∑ j ∈ Finset.univ.erase i, ((U j).filter (fun u => H.adj v u)).card :=
              Finset.sum_le_sum hstep1
          _ = _ := Finset.sum_comm
      have hpair : ∀ j ∈ Finset.univ.erase i,
          ∑ v ∈ U i, ((U j).filter (fun u => H.adj v u)).card ≤ 2 * d * M := by
        intro j hj
        have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        have hnd_U : ¬ H.HasMinDegIn (U i ∪ U j) d := fun ⟨T, hTsub, hTne, hTd⟩ =>
          hdegen i j hne ⟨T, Finset.Subset.trans hTsub (Finset.union_subset_union (hU_sub i) (hU_sub j)),
            hTne, hTd⟩
        have hedge := edgeCount2_le_of_not_hasMinDegIn H hnd_U
        have hcard_u : (U i ∪ U j).card = 2 * M := by
          rw [Finset.card_union_of_disjoint (hU_disj i j hne), hU_card i, hU_card j]; omega
        -- Sum over v ∈ U i of deg into U j is ≤ (1/2) edgeCount2(U i ∪ U j) ≤ 2 * d * M!
        -- In fact, each edge between U i and U j is counted twice in edgeCount2(U i ∪ U j)
        have hdouble : 2 * ∑ v ∈ U i, ((U j).filter (fun u => H.adj v u)).card ≤
            H.edgeCount2 (U i ∪ U j) := by
          have hsym_sum : ∑ v ∈ U i, ((U j).filter (fun u => H.adj v u)).card =
              ∑ u ∈ U j, ((U i).filter (fun v => H.adj u v)).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            by_cases h : H.adj v u
            · simp [h, H.symm v u h]
            · have h' : ¬ H.adj u v := fun h1 => h (H.symm u v h1)
              simp [h, h']
          unfold edgeCount2 degIn
          rw [Finset.sum_union (hU_disj i j hne)]
          have h1 : ∑ v ∈ U i, ((U j).filter (fun u => H.adj v u)).card ≤
              ∑ v ∈ U i, ((U i ∪ U j).filter (fun u => H.adj v u)).card :=
            Finset.sum_le_sum fun v _ => Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.subset_union_right)
          have h2 : ∑ u ∈ U j, ((U i).filter (fun v => H.adj u v)).card ≤
              ∑ u ∈ U j, ((U i ∪ U j).filter (fun v => H.adj u v)).card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.subset_union_left)
          omega
        rw [hcard_u] at hedge
        have hdm : 2 * (d - 1) * (2 * M) ≤ 4 * d * M := by
          have : d - 1 ≤ d := Nat.sub_le d 1
          nlinarith
        have h4 : 4 * d * M = 2 * (2 * d * M) := by ring
        omega
      calc ∑ v ∈ U i, crossDeg i v
          ≤ ∑ j ∈ Finset.univ.erase i, (2 * d * M) := le_trans hstep2 (Finset.sum_le_sum hpair)
        _ = (Finset.univ.erase i : Finset (Fin r)).card * (2 * d * M) := by simp
        _ ≤ r * (2 * d * M) := by
            apply Nat.mul_le_mul_right
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
        _ = 2 * d * r * M := by ring
    let bad := (U i).filter (fun v => 4 * d * r < crossDeg i v)
    have hbad_bound : (4 * d * r + 1) * bad.card ≤ ∑ v ∈ U i, crossDeg i v := by
      calc (4 * d * r + 1) * bad.card
          = ∑ _v ∈ bad, (4 * d * r + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ bad, crossDeg i v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v ∈ U i, crossDeg i v :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hpart_card : (good i).card + bad.card = M := by
      rw [← hU_card i]
      have hdisj_gb : Disjoint (good i) bad := by
        rw [Finset.disjoint_left]
        intro v hg hb
        have h1 := (Finset.mem_filter.mp hg).2
        have h2 := (Finset.mem_filter.mp hb).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj_gb]
      congr 1; ext v
      simp only [good, bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro h; by_cases hc : crossDeg i v ≤ 4 * d * r
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, by omega⟩
    have h2bad : 2 * bad.card ≤ M := by
      by_cases hdr : d * r = 0
      · have h0 : ∑ v ∈ U i, crossDeg i v = 0 := by
          have : 2 * d * r * M = 0 := by
            calc 2 * d * r * M = 2 * (d * r) * M := by ring
              _ = 0 := by rw [hdr]; ring
          omega
        have hbad0 : bad.card = 0 := by nlinarith
        omega
      · have hpos : 0 < 4 * d * r := by
          have : 0 < d * r := Nat.pos_of_ne_zero hdr
          linarith
        have : (4 * d * r) * (2 * bad.card) ≤ (4 * d * r) * M := by
          nlinarith
        exact Nat.le_of_mul_le_mul_left this hpos
    have hM_def : M = 8 * d * r * r + 2 := rfl
    have h2 : 8 * d * r * r + 2 = 2 * (4 * d * r * r + 1) := by ring
    omega
  -- Greedily pick f 0 ∈ good 0, ..., f (r-1) ∈ good (r-1)
  suffices hrec : ∀ k (hk : k ≤ r),
      ∃ f : Fin k → V,
        (∀ i : Fin k, f i ∈ good ⟨i.val, by omega⟩) ∧
        (∀ i j : Fin k, i ≠ j → ¬ H.adj (f i) (f j)) by
    rcases hrec r le_rfl with ⟨f, hf1, hf2⟩
    exact ⟨f, fun i => hU_sub i (Finset.mem_filter.mp (hf1 i)).1, hf2⟩
  intro k
  induction k with
  | zero => intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨f, hf1, hf2⟩
    let i₀ : Fin r := ⟨k, by omega⟩
    let forb : Finset V := Finset.univ.biUnion (fun j : Fin k =>
      (good i₀).filter (fun u => H.adj (f j) u))
    have hforb_le : forb.card ≤ k * (4 * d * r) := by
      calc forb.card
          ≤ ∑ j : Fin k, ((good i₀).filter (fun u => H.adj (f j) u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin k, (4 * d * r) := by
            refine Finset.sum_le_sum fun j _ => ?_
            let j' : Fin r := ⟨j.val, by omega⟩
            have hjne : i₀ ≠ j' := fun h => by have := congrArg Fin.val h; dsimp [i₀, j'] at this; omega
            have hsub : (good i₀).filter (fun u => H.adj (f j) u) ⊆
                (other j').filter (fun u => H.adj (f j) u) := by
              intro u hu
              rw [Finset.mem_filter] at hu ⊢
              refine ⟨Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩,
                (Finset.mem_filter.mp hu.1).1⟩, hu.2⟩
            exact le_trans (Finset.card_le_card hsub) (Finset.mem_filter.mp (hf1 j)).2
        _ = k * (4 * d * r) := by simp
    have hrem_ne : (good i₀ \ forb).Nonempty := by
      have hge := hgood_card i₀
      have hcard_sdiff : (good i₀ \ forb).card ≥ (good i₀).card - forb.card :=
        Finset.le_card_sdiff forb (good i₀)
      have hlt : k * (4 * d * r) < 4 * d * r * r + 1 := by
        have hklt : k < r := by omega
        have : k * (4 * d * r) ≤ r * (4 * d * r) := Nat.mul_le_mul_right _ (le_of_lt hklt)
        nlinarith
      exact Finset.card_pos.mp (by omega)
    rcases hrem_ne with ⟨v, hv⟩
    rw [Finset.mem_sdiff] at hv
    refine ⟨Fin.snoc f v, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [i₀] using hv.1
      | cast j => simpa using hf1 j
    · intro a b hab
      cases a using Fin.lastCases with
      | last =>
        cases b using Fin.lastCases with
        | last => exact (hab rfl).elim
        | cast j =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          intro hadj
          exact hv.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_filter.mpr ⟨hv.1, H.symm _ _ hadj⟩⟩)
      | cast i =>
        cases b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          intro hadj
          exact hv.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨hv.1, hadj⟩⟩)
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact hf2 i j (fun h => hab (congrArg Fin.castSucc h))

/-! ### Elementary Quadratic `K_t`-Minor Theorem (`minDeg ≥ 48 t^2 → K_t minor`) -/

/-- `H` contains `G'` (on `Fin m`) as a minor: `m` pairwise disjoint nonempty connected branch
sets `M : Fin m → Finset V` such that every edge of `G'` has an edge between its branch sets. -/
def IsMinorOf {m : ℕ} (G' : UGraph (Fin m)) (H : UGraph V) : Prop :=
  ∃ M : Fin m → Finset V,
    (∀ i, H.IsConnectedOn (M i)) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    (∀ i j, G'.adj i j → ∃ u ∈ M i, ∃ v ∈ M j, H.adj u v)

/-- `H` contains the complete graph `K_t` as a minor. -/
def HasKtMinor (H : UGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Finset V,
    (∀ i, H.IsConnectedOn (B i)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, H.adj u v)

/-- Transitivity: a `K_t`-minor of a minor `G'` of `H` is a `K_t`-minor of `H`. -/
theorem hasKtMinor_of_isMinorOf {m t : ℕ} {G' : UGraph (Fin m)} {H : UGraph V}
    (hmin : G'.IsMinorOf H) (hkt : G'.HasKtMinor t) : H.HasKtMinor t := by
  rcases hmin with ⟨M, hMconn, hMdisj, hMadj⟩
  rcases hkt with ⟨B, hBconn, hBdisj, hBadj⟩
  refine ⟨fun i => (B i).biUnion M, ?_, ?_, ?_⟩
  · intro i
    rcases (hBconn i).1 with ⟨a₀, ha₀⟩
    rcases (hMconn a₀).1 with ⟨v₀, hv₀⟩
    refine ⟨⟨v₀, Finset.mem_biUnion.mpr ⟨a₀, ha₀, hv₀⟩⟩, fun u hu v hv => ?_⟩
    rcases Finset.mem_biUnion.mp hu with ⟨a, ha, hua⟩
    rcases Finset.mem_biUnion.mp hv with ⟨b, hb, hvb⟩
    rcases (hBconn i).2 a ha b hb with ⟨w, hws, hwf⟩
    -- Lift walk w in G'[B i] to a walk in H[(B i).biUnion M]
    have hlift : ∀ k (hk : k < w.verts.length),
        ∃ x ∈ M (w.verts[k]'hk), H.ReachIn ((B i).biUnion M) u x := by
      intro k
      induction k with
      | zero =>
        intro hk
        have heq : w.verts[0]'hk = a := hws
        rw [heq]
        exact ⟨u, hua, reachIn_refl H (Finset.mem_biUnion.mpr ⟨a, ha, hua⟩)⟩
      | succ k ih =>
        intro hk
        have hlt : k < w.verts.length := by omega
        rcases ih hlt with ⟨x, hx, hux⟩
        have hadj := w.hstep k hk
        rcases hMadj _ _ hadj with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
        have hsub1 : M (w.verts[k]'hlt) ⊆ (B i).biUnion M :=
          Finset.subset_biUnion_of_mem M (w.hmem _ (List.getElem_mem hlt))
        have hsub2 : M (w.verts[k + 1]'hk) ⊆ (B i).biUnion M :=
          Finset.subset_biUnion_of_mem M (w.hmem _ (List.getElem_mem hk))
        have hxy1 := reachIn_mono H hsub1 ((hMconn _).2 x hx y₁ hy₁)
        have hy1y2 := reachIn_edge H (hsub1 hy₁) (hsub2 hy₂) hy12
        exact ⟨y₂, hy₂, reachIn_trans H (reachIn_trans H hux hxy1) hy1y2⟩
    rcases hlift (w.verts.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos) with
      ⟨x, hx, hux⟩
    have hfin_eq : w.verts[w.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos) = b := hwf
    rw [hfin_eq] at hx
    have hsubb : M b ⊆ (B i).biUnion M := Finset.subset_biUnion_of_mem M hb
    exact reachIn_trans H hux (reachIn_mono H hsubb ((hMconn b).2 x hx v hvb))
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_biUnion.mp hxi with ⟨a, ha, hxa⟩
    rcases Finset.mem_biUnion.mp hxj with ⟨b, hb, hxb⟩
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp (hBdisj i j hij) ha (h ▸ hb)
    exact Finset.disjoint_left.mp (hMdisj a b hab) hxa hxb
  · intro i j hij
    rcases hBadj i j hij with ⟨a, ha, b, hb, hab⟩
    rcases hMadj a b hab with ⟨u, hu, v, hv, huv⟩
    exact ⟨u, Finset.mem_biUnion.mpr ⟨a, ha, hu⟩, v, Finset.mem_biUnion.mpr ⟨b, hb, hv⟩, huv⟩

/-- Shortest-path diameter bound: in a connected subgraph `S` with `|S| ≤ 2 * d` and
`degIn S v > d / 3` (`3 ∣ d`), any two vertices of `S` are connected by a walk of length `≤ 14`. -/
private theorem connected_short_walk {m : ℕ} (G : UGraph (Fin m)) {S : Finset (Fin m)} {k : ℕ}
    (hconn : G.IsConnectedOn S) (hcard : S.card ≤ 6 * k) (hdeg : ∀ v ∈ S, k < G.degIn S v)
    {u v : Fin m} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ w : G.UWalk S, w.start = u ∧ w.finish = v ∧ w.len ≤ 14 := by
  have hex : ∃ l : ℕ, ∃ w : G.UWalk S, w.start = u ∧ w.finish = v ∧ w.len = l := by
    rcases hconn.2 u hu v hv with ⟨w, hs, hf⟩
    exact ⟨w.len, w, hs, hf, rfl⟩
  let l₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨w, hws, hwf, hwlen⟩
  refine ⟨w, hws, hwf, ?_⟩
  by_contra hgt
  push Not at hgt
  -- Take 6 vertices v_0, v_3, v_6, v_9, v_12, v_15 along w (since w.len ≥ 15, length ≥ 16)
  have hlen_ge : 16 ≤ w.verts.length := by
    have h1 : w.len = w.verts.length - 1 := rfl
    omega
  let pt : Fin 6 → Fin m := fun r => w.verts[3 * r.val]'(by omega)
  let ball : Fin 6 → Finset (Fin m) := fun r => insert (pt r) (S.filter (fun x => G.adj (pt r) x))
  have hball_sub : ∀ r : Fin 6, ball r ⊆ S := fun r =>
    Finset.insert_subset (w.hmem _ (List.getElem_mem _)) (Finset.filter_subset _ _)
  have hball_card : ∀ r : Fin 6, k + 2 ≤ (ball r).card := by
    intro r
    have hnot : pt r ∉ S.filter (fun x => G.adj (pt r) x) := by simp [G.loopless]
    rw [Finset.card_insert_of_notMem hnot]
    have hd := hdeg (pt r) (w.hmem _ (List.getElem_mem _))
    dsimp [degIn] at hd; omega
  have hball_disj : ∀ r₁ r₂ : Fin 6, r₁ ≠ r₂ → Disjoint (ball r₁) (ball r₂) := by
    intro r₁ r₂ hne
    wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · exact (this r₂ r₁ hne.symm (by have := Fin.val_ne_of_ne hne; omega)).symm
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzS : z ∈ S := hball_sub r₁ hz1
    have hpre : ∃ p : G.UWalk S, p.start = u ∧ p.finish = pt r₁ ∧ p.len = 3 * r₁.val := by
      refine ⟨⟨w.verts.take (3 * r₁.val + 1), by
        intro hnil; have := congrArg List.length hnil; rw [List.length_take, List.length_nil] at this; omega,
        fun x hx => w.hmem x (List.mem_of_mem_take hx),
        fun i hi => by
          simp only [List.length_take] at hi
          simp only [List.getElem_take]
          exact w.hstep i (by omega)⟩, ?_, ?_, ?_⟩
      · dsimp only [UWalk.start] at hws ⊢; simpa using hws
      · simp only [UWalk.finish, List.length_take, List.getElem_take]
        have hmin : min (3 * r₁.val + 1) w.verts.length = 3 * r₁.val + 1 := Nat.min_eq_left (by omega)
        simp [pt, hmin]
      · simp only [UWalk.len, List.length_take]
        have hmin : min (3 * r₁.val + 1) w.verts.length = 3 * r₁.val + 1 := Nat.min_eq_left (by omega)
        omega
    have hsuf : ∃ q : G.UWalk S, q.start = pt r₂ ∧ q.finish = v ∧ q.len = w.len - 3 * r₂.val := by
      refine ⟨⟨w.verts.drop (3 * r₂.val), by
        intro hnil; have := congrArg List.length hnil; rw [List.length_drop, List.length_nil] at this; omega,
        fun x hx => w.hmem x (List.mem_of_mem_drop hx),
        fun i hi => by
          simp only [List.length_drop] at hi
          simp only [List.getElem_drop]
          have hst := w.hstep (3 * r₂.val + i) (by omega)
          simpa [Nat.add_assoc] using hst⟩, ?_, ?_, ?_⟩
      · simp [UWalk.start, pt]
      · simp only [UWalk.finish, List.length_drop, List.getElem_drop]
        dsimp only [UWalk.finish] at hwf
        have hidx : 3 * r₂.val + (w.verts.length - 3 * r₂.val - 1) = w.verts.length - 1 := by omega
        simpa [hidx] using hwf
      · simp only [UWalk.len, List.length_drop]; omega
    have hmid1 : ∃ b₁ : G.UWalk S, b₁.start = pt r₁ ∧ b₁.finish = z ∧ b₁.len ≤ 1 := by
      rcases Finset.mem_insert.mp hz1 with rfl | hfilt
      · exact ⟨⟨[pt r₁], by simp, fun x hx => by simpa [List.mem_singleton.mp hx] using hzS,
          fun i hi => by simp at hi⟩, rfl, rfl, by simp [UWalk.len]⟩
      · have hadj := (Finset.mem_filter.mp hfilt).2
        refine ⟨⟨[pt r₁, z], by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact w.hmem _ (List.getElem_mem _)
            · exact (List.mem_singleton.mp hx') ▸ hzS,
          fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simpa using hadj⟩, rfl, rfl, by simp [UWalk.len]⟩
    have hmid2 : ∃ b₂ : G.UWalk S, b₂.start = z ∧ b₂.finish = pt r₂ ∧ b₂.len ≤ 1 := by
      rcases Finset.mem_insert.mp hz2 with rfl | hfilt
      · exact ⟨⟨[pt r₂], by simp, fun x hx => by simpa [List.mem_singleton.mp hx] using hzS,
          fun i hi => by simp at hi⟩, rfl, rfl, by simp [UWalk.len]⟩
      · have hadj := G.symm _ _ (Finset.mem_filter.mp hfilt).2
        refine ⟨⟨[z, pt r₂], by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hzS
            · exact (List.mem_singleton.mp hx') ▸ w.hmem _ (List.getElem_mem _),
          fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simpa using hadj⟩, rfl, rfl, by simp [UWalk.len]⟩
    -- Helper: append two UWalks tracking length
    have happ : ∀ (w₁ w₂ : G.UWalk S), w₁.finish = w₂.start →
        ∃ w₃ : G.UWalk S, w₃.start = w₁.start ∧ w₃.finish = w₂.finish ∧
          w₃.len = w₁.len + w₂.len := by
      intro w₁ w₂ hj
      have h1p : 0 < w₁.verts.length := List.length_pos_iff.mpr w₁.hne
      have h2p : 0 < w₂.verts.length := List.length_pos_iff.mpr w₂.hne
      refine ⟨⟨w₁.verts ++ w₂.verts.tail, by simp [w₁.hne], fun x hx =>
        (List.mem_append.mp hx).elim (w₁.hmem x) (fun h => w₂.hmem x (List.mem_of_mem_tail h)),
        fun i hi => by
          rw [List.length_append, List.length_tail] at hi
          by_cases hlt' : i + 1 < w₁.verts.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']; exact w₁.hstep i hlt'
          · by_cases heq : i + 1 = w₁.verts.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h0 : i + 1 - w₁.verts.length = 0 := by omega
              simp only [h0, List.getElem_tail]
              have hst : w₁.verts[i]'(by omega) = w₂.verts[0]'h2p := by
                have : w₁.verts[i]'(by omega) = w₁.finish := by simp only [UWalk.finish]; congr 1; omega
                rw [this, hj]; rfl
              rw [hst]; exact w₂.hstep 0 (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_tail]
              have ha : i + 1 - w₁.verts.length + 1 = i - w₁.verts.length + 1 + 1 := by omega
              simpa [ha] using w₂.hstep (i - w₁.verts.length + 1) (by omega)⟩, ?_, ?_, ?_⟩
      · simp only [UWalk.start]; rw [List.getElem_append_left h1p]
      · simp only [UWalk.finish]
        by_cases htail : w₂.verts.tail = []
        · have hlen2 : w₂.verts.length = 1 := by
            have := congrArg List.length htail; rw [List.length_tail, List.length_nil] at this; omega
          have h1 : (w₁.verts ++ w₂.verts.tail)[(w₁.verts ++ w₂.verts.tail).length - 1]'(by simp [h1p]) =
              w₁.finish := by simp only [htail, List.append_nil]; rfl
          rw [h1, hj]; simp only [UWalk.start]; congr 1; omega
        · have htlen : 0 < w₂.verts.tail.length := List.length_pos_iff.mpr htail
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp only [List.getElem_tail]
          have hlen_tail : w₂.verts.tail.length = w₂.verts.length - 1 := List.length_tail
          congr 1; rw [List.length_append]; omega
      · simp only [UWalk.len, List.length_append, List.length_tail]; omega
    rcases hpre with ⟨p, hps, hpf, hplen⟩
    rcases hsuf with ⟨q, hqs, hqf, hqlen⟩
    rcases hmid1 with ⟨b₁, hb₁s, hb₁f, hb₁l⟩
    rcases hmid2 with ⟨b₂, hb₂s, hb₂f, hb₂l⟩
    rcases happ p b₁ (hpf.trans hb₁s.symm) with ⟨w1, hw1s, hw1f, hw1l⟩
    rcases happ w1 b₂ (hw1f.trans (hb₁f.trans hb₂s.symm)) with ⟨w2, hw2s, hw2f, hw2l⟩
    rcases happ w2 q (hw2f.trans (hb₂f.trans hqs.symm)) with ⟨w3, hw3s, hw3f, hw3l⟩
    have hw3_lt : w3.len < l₀ := by omega
    exact Nat.find_min hex hw3_lt ⟨w3, hw3s.trans (hw2s.trans (hw1s.trans hps)), hw3f.trans hqf, rfl⟩
  -- 6 pairwise disjoint subsets of S each of size ≥ k + 2 contradict |S| ≤ 6 * k!
  have hsum_card : (Finset.univ.biUnion ball).card = ∑ r : Fin 6, (ball r).card :=
    Finset.card_biUnion (fun r₁ _ r₂ _ hne => hball_disj r₁ r₂ hne)
  have hle_S : (Finset.univ.biUnion ball).card ≤ S.card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ => hball_sub r)
  have hge_sum : 6 * (k + 2) ≤ ∑ r : Fin 6, (ball r).card := by
    calc 6 * (k + 2) = ∑ _r : Fin 6, (k + 2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ => hball_card r
  omega

/-- Threshold for our elementary quadratic `K_t`-minor theorem: `dCM(t) = max 2 (48 * t^2)`. -/
def dCM (t : ℕ) : ℕ := max 2 (48 * t * t)

/-- **Elementary Quadratic `K_t`-Minor Theorem:**
Every finite simple undirected graph `H` containing a non-empty subgraph of minimum degree at
least `dCM t` (`t ≥ 1`) contains `K_t` as a minor. -/
theorem hasKtMinor_of_hasMinDeg [Fintype V] (H : UGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hdeg : H.HasMinDeg (dCM t)) : H.HasKtMinor t := by
  let d := 24 * t * t
  have hd_pos : 24 ≤ d := by dsimp [d]; nlinarith
  have hd_2 : 2 * d ≤ dCM t := by
    have h48 : 2 * d = 48 * t * t := by dsimp [d]; ring
    dsimp [dCM]; rw [h48]; exact le_max_right 2 (48 * t * t)
  -- Start with a minor G₀ of H with m₀ ≥ 1 and 2*d*m₀ ≤ edgeCount2 G₀ univ
  have hex_minor : ∃ score : ℕ, ∃ (m : ℕ) (G' : UGraph (Fin m)),
      1 ≤ m ∧ G'.IsMinorOf H ∧ 2 * d * m ≤ G'.edgeCount2 Finset.univ ∧
      2 * m + G'.edgeCount2 Finset.univ = score := by
    rcases hdeg with ⟨S, _, hSne, hSdeg⟩
    let m := S.card
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let G₀ : UGraph (Fin m) :=
      { adj := fun i j => H.adj (e i).val (e j).val
        symm := fun i j h => H.symm _ _ h
        loopless := fun i h => H.loopless _ h }
    have hmin₀ : G₀.IsMinorOf H := by
      refine ⟨fun i => {(e i).val}, fun i => ⟨⟨(e i).val, Finset.mem_singleton_self _⟩,
        fun u hu v hv => by
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
          exact reachIn_refl H (Finset.mem_singleton_self _)⟩,
        fun i j hij => Finset.disjoint_singleton.mpr (fun h => hij (e.injective (Subtype.ext h))),
        fun i j hij => ⟨(e i).val, Finset.mem_singleton_self _, (e j).val,
          Finset.mem_singleton_self _, hij⟩⟩
    have havg₀ : 2 * d * m ≤ G₀.edgeCount2 Finset.univ := by
      have hdeg_eq : ∀ i : Fin m, 2 * d ≤ G₀.degIn Finset.univ i := by
        intro i
        have h1 := le_trans hd_2 (hSdeg (e i).val (e i).property)
        have hbij : (Finset.univ.filter (fun j : Fin m => G₀.adj i j)).card =
            (S.filter (fun u => H.adj (e i).val u)).card := by
          refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨(e j).property, hj.2⟩
          · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro u hu
            rw [Finset.mem_filter] at hu
            refine ⟨e.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp [G₀]; simpa using hu.2
            · simp
        dsimp [degIn] at h1 ⊢; omega
      calc 2 * d * m = ∑ _i : Fin m, (2 * d) := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin m, G₀.degIn Finset.univ i := Finset.sum_le_sum fun i _ => hdeg_eq i
    exact ⟨2 * m + G₀.edgeCount2 Finset.univ, m, G₀, Finset.card_pos.mpr hSne, hmin₀, havg₀, rfl⟩
  -- Pick a minimal minor G' minimizing 2*m + edgeCount2 G' univ
  let score₀ := Nat.find hex_minor
  rcases Nat.find_spec hex_minor with ⟨m, G', hm1, hmin, havg, hscore⟩
  have hminimal : ∀ (m' : ℕ) (G'' : UGraph (Fin m')),
      1 ≤ m' → G''.IsMinorOf H → 2 * d * m' ≤ G''.edgeCount2 Finset.univ →
      score₀ ≤ 2 * m' + G''.edgeCount2 Finset.univ := by
    intro m' G'' hm' hmin' havg'
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex_minor hlt ⟨m', G'', hm', hmin', havg', rfl⟩
  -- Note m ≥ 2 (if m = 1, edgeCount2 = 0 < 2*d)
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1' : m = 1 := by omega
    subst hm1'
    have h0 : G'.edgeCount2 Finset.univ = 0 := by
      unfold edgeCount2 degIn
      rw [Finset.sum_eq_zero]
      intro v _
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ hadj
      have huv : v = u := Subsingleton.elim v u
      exact G'.loopless v (huv ▸ hadj)
    rw [h0] at havg; omega
  -- Claim A: edgeCount2 G' univ = 2 * d * m (deleting any edge breaks density)
  have hedge_eq : G'.edgeCount2 Finset.univ = 2 * d * m := by
    by_contra hne
    have hgt : 2 * d * m + 2 ≤ G'.edgeCount2 Finset.univ := by
      rcases G'.edgeCount2_even Finset.univ with ⟨k, hk⟩
      have h2m : 2 * d * m = 2 * (d * m) := by ring
      omega
    -- Pick any edge (a, b) of G'
    have hex_e : ∃ a b : Fin m, G'.adj a b := by
      by_contra hno; push Not at hno
      have h0 : G'.edgeCount2 Finset.univ = 0 := by
        unfold edgeCount2 degIn
        rw [Finset.sum_eq_zero]
        intro v _; simp [hno v]
      omega
    rcases hex_e with ⟨a, b, hab⟩
    let G'' : UGraph (Fin m) :=
      { adj := fun x y => G'.adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
        symm := fun x y h => ⟨G'.symm _ _ h.1, fun h' => h.2 (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩)⟩
        loopless := fun x h => G'.loopless x h.1 }
    have hmin'' : G''.IsMinorOf H := by
      rcases hmin with ⟨M, h1, h2, h3⟩
      exact ⟨M, h1, h2, fun i j hij => h3 i j hij.1⟩
    have hedge'' : G''.edgeCount2 Finset.univ + 2 = G'.edgeCount2 Finset.univ := by
      have hab_ne : a ≠ b := fun h => G'.loopless a (h ▸ hab)
      have hdeg_a : G''.degIn Finset.univ a + 1 = G'.degIn Finset.univ a := by
        have hfilt : Finset.univ.filter (fun u => G''.adj a u) =
            (Finset.univ.filter (fun u => G'.adj a u)).erase b := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          change (G'.adj a u ∧ ¬ ((a = a ∧ u = b) ∨ (a = b ∧ u = a))) ↔ (u ≠ b ∧ G'.adj a u)
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨fun hu => h2 (Or.inl ⟨rfl, hu⟩), h1⟩
          · rintro ⟨hne, h1⟩; refine ⟨h1, ?_⟩
            rintro (⟨_, hu⟩ | ⟨hba, _⟩)
            · exact hne hu
            · exact hab_ne hba
        have hdeg1 : G''.degIn Finset.univ a = (Finset.univ.filter (fun u => G''.adj a u)).card := by
          unfold degIn; congr 1; ext; simp
        have hdeg2 : G'.degIn Finset.univ a = (Finset.univ.filter (fun u => G'.adj a u)).card := by
          unfold degIn; congr 1
        rw [hdeg1, hdeg2, hfilt]
        exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
      have hdeg_b : G''.degIn Finset.univ b + 1 = G'.degIn Finset.univ b := by
        have hfilt : Finset.univ.filter (fun u => G''.adj b u) =
            (Finset.univ.filter (fun u => G'.adj b u)).erase a := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          change (G'.adj b u ∧ ¬ ((b = a ∧ u = b) ∨ (b = b ∧ u = a))) ↔ (u ≠ a ∧ G'.adj b u)
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨fun hu => h2 (Or.inr ⟨rfl, hu⟩), h1⟩
          · rintro ⟨hne, h1⟩; refine ⟨h1, ?_⟩
            rintro (⟨hba, _⟩ | ⟨_, hu⟩)
            · exact hab_ne hba.symm
            · exact hne hu
        have hdeg1 : G''.degIn Finset.univ b = (Finset.univ.filter (fun u => G''.adj b u)).card := by
          unfold degIn; congr 1; ext; simp
        have hdeg2 : G'.degIn Finset.univ b = (Finset.univ.filter (fun u => G'.adj b u)).card := by
          unfold degIn; congr 1
        rw [hdeg1, hdeg2, hfilt]
        exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G'.symm _ _ hab⟩)
      have hdeg_other : ∀ x : Fin m, x ≠ a → x ≠ b →
          G''.degIn Finset.univ x = G'.degIn Finset.univ x := by
        intro x hxa hxb
        unfold degIn; congr 1; ext y
        simp [G'', hxa, hxb]
      unfold edgeCount2
      have h1 := Finset.add_sum_erase Finset.univ (fun x => G''.degIn Finset.univ x) (Finset.mem_univ a)
      have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun x => G''.degIn Finset.univ x)
        (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)
      have h1' := Finset.add_sum_erase Finset.univ (fun x => G'.degIn Finset.univ x) (Finset.mem_univ a)
      have h2' := Finset.add_sum_erase (Finset.univ.erase a) (fun x => G'.degIn Finset.univ x)
        (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩)
      have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, G''.degIn Finset.univ x =
          ∑ x ∈ (Finset.univ.erase a).erase b, G'.degIn Finset.univ x :=
        Finset.sum_congr rfl fun x hx =>
          hdeg_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
      omega
    have := hminimal m G'' hm1 hmin'' (by omega)
    omega
  -- Claim B: Every vertex of G' has degree ≥ d + 1 (deleting a vertex of deg ≤ d breaks minimality)
  have hmin_deg_G' : ∀ v : Fin m, d + 1 ≤ G'.degIn Finset.univ v := by
    intro v
    by_contra hlt; push Not at hlt
    let S' := (Finset.univ : Finset (Fin m)).erase v
    have hS'_card : S'.card = m - 1 := by simp [S']
    let e : Fin (m - 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'_card])).symm
    let G'' : UGraph (Fin (m - 1)) :=
      { adj := fun i j => G'.adj (e i).val (e j).val
        symm := fun i j h => G'.symm _ _ h
        loopless := fun i h => G'.loopless _ h }
    have hmin'' : G''.IsMinorOf H := by
      rcases hmin with ⟨M, h1, h2, h3⟩
      exact ⟨fun i => M (e i).val, fun i => h1 _,
        fun i j hij => h2 _ _ (fun h => hij (e.injective (Subtype.ext h))),
        fun i j hij => h3 _ _ hij⟩
    have hedge'' : G''.edgeCount2 Finset.univ = G'.edgeCount2 S' := by
      unfold edgeCount2
      rw [← Finset.sum_coe_sort S']
      refine Fintype.sum_equiv e (fun i => G''.degIn Finset.univ i)
        (fun x => G'.degIn S' x.val) (fun i => ?_)
      unfold degIn
      refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro u hu
        rw [Finset.mem_filter] at hu
        exact ⟨e.symm ⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G''] using hu.2⟩, by simp⟩
    have her : G'.edgeCount2 S' + 2 * G'.degIn Finset.univ v = G'.edgeCount2 Finset.univ := by
      have h := edgeCount2_erase G' (Finset.mem_univ v)
      have hEq : (@Finset.erase (Fin m) (fun a b => propDecidable (a = b)) Finset.univ v) = S' := by
        ext x; simp [S']
      rwa [hEq] at h
    have havg'' : 2 * d * (m - 1) ≤ G''.edgeCount2 Finset.univ := by
      have hmul : 2 * d * m = 2 * d * (m - 1) + 2 * d := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
      omega
    have hmin_bd := hminimal (m - 1) G'' (by omega) hmin'' havg''
    dsimp only [score₀] at hmin_bd
    omega
  -- Claim C: Every edge (a, b) of G' has ≥ d common neighbors in G' (else contracting breaks minimality)
  have htri_G' : ∀ a b : Fin m, G'.adj a b →
      d ≤ (Finset.univ.filter (fun z : Fin m => G'.adj a z ∧ G'.adj b z)).card := by
    intro a b hab
    by_contra hlt; push Not at hlt
    have hab_ne : a ≠ b := fun h => G'.loopless a (h ▸ hab)
    -- Contract b into a: vertices are S' = univ.erase b (size m - 1), where a represents {a, b}
    let S' := (Finset.univ : Finset (Fin m)).erase b
    have hS'_card : S'.card = m - 1 := by simp [S']
    let e : Fin (m - 1) ≃ S' := (Fintype.equivFinOfCardEq (by simp [hS'_card])).symm
    let G'' : UGraph (Fin (m - 1)) :=
      { adj := fun i j =>
          i ≠ j ∧
          (if (e i).val = a then (G'.adj a (e j).val ∨ G'.adj b (e j).val)
           else if (e j).val = a then (G'.adj (e i).val a ∨ G'.adj (e i).val b)
           else G'.adj (e i).val (e j).val)
        symm := fun i j ⟨hne, h⟩ => by
          refine ⟨hne.symm, ?_⟩
          by_cases hi : (e i).val = a <;> by_cases hj : (e j).val = a
          · exact (hne (e.injective (Subtype.ext (hi.trans hj.symm)))).elim
          · simp only [hi, hj, ↓reduceIte] at h ⊢
            exact h.elim (fun h1 => Or.inl (G'.symm _ _ h1)) (fun h2 => Or.inr (G'.symm _ _ h2))
          · simp only [hi, hj, ↓reduceIte] at h ⊢
            exact h.elim (fun h1 => Or.inl (G'.symm _ _ h1)) (fun h2 => Or.inr (G'.symm _ _ h2))
          · simp only [hi, hj, ↓reduceIte] at h ⊢
            exact G'.symm _ _ h
        loopless := fun i h => h.1 rfl }
    have hmin'' : G''.IsMinorOf H := by
      rcases hmin with ⟨M, hMconn, hMdisj, hMadj⟩
      let M' : Fin (m - 1) → Finset V := fun i =>
        if (e i).val = a then M a ∪ M b else M (e i).val
      refine ⟨M', ?_, ?_, ?_⟩
      · intro i
        by_cases hi : (e i).val = a
        · simp only [M', hi, ↓reduceIte]
          rcases hMadj a b hab with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
          refine ⟨⟨u₀, Finset.mem_union_left _ hu₀⟩, fun x hx y hy => ?_⟩
          have hx_u : H.ReachIn (M a ∪ M b) x u₀ := by
            rcases Finset.mem_union.mp hx with hxa | hxb
            · exact reachIn_mono H Finset.subset_union_left ((hMconn a).2 x hxa u₀ hu₀)
            · exact reachIn_trans H
                (reachIn_mono H Finset.subset_union_right ((hMconn b).2 x hxb v₀ hv₀))
                (reachIn_edge H (Finset.mem_union_right _ hv₀) (Finset.mem_union_left _ hu₀)
                  (H.symm _ _ huv₀))
          have hu_y : H.ReachIn (M a ∪ M b) u₀ y := by
            rcases Finset.mem_union.mp hy with hya | hyb
            · exact reachIn_mono H Finset.subset_union_left ((hMconn a).2 u₀ hu₀ y hya)
            · exact reachIn_trans H
                (reachIn_edge H (Finset.mem_union_left _ hu₀) (Finset.mem_union_right _ hv₀) huv₀)
                (reachIn_mono H Finset.subset_union_right ((hMconn b).2 v₀ hv₀ y hyb))
          exact reachIn_trans H hx_u hu_y
        · simp only [M', hi, ↓reduceIte]; exact hMconn _
      · intro i j hij
        have he_ne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
        have hi_neb : (e i).val ≠ b := (Finset.mem_erase.mp (e i).property).1
        have hj_neb : (e j).val ≠ b := (Finset.mem_erase.mp (e j).property).1
        by_cases hi : (e i).val = a <;> by_cases hj : (e j).val = a
        · exact (he_ne (hi.trans hj.symm)).elim
        · simp only [M', hi, hj, ↓reduceIte, Finset.disjoint_union_left]
          exact ⟨hMdisj a (e j).val (Ne.symm hj), hMdisj b (e j).val (Ne.symm hj_neb)⟩
        · simp only [M', hi, hj, ↓reduceIte, Finset.disjoint_union_right]
          exact ⟨hMdisj (e i).val a hi, hMdisj (e i).val b hi_neb⟩
        · simp only [M', hi, hj, ↓reduceIte]
          exact hMdisj (e i).val (e j).val he_ne
      · intro i j ⟨hne, hadj⟩
        by_cases hi : (e i).val = a <;> by_cases hj : (e j).val = a
        · exact (hne (e.injective (Subtype.ext (hi.trans hj.symm)))).elim
        · simp only [M', hi, hj, ↓reduceIte] at hadj ⊢
          rcases hadj with h1 | h2
          · rcases hMadj a (e j).val h1 with ⟨u, hu, v, hv, huv⟩
            exact ⟨u, Finset.mem_union_left _ hu, v, hv, huv⟩
          · rcases hMadj b (e j).val h2 with ⟨u, hu, v, hv, huv⟩
            exact ⟨u, Finset.mem_union_right _ hu, v, hv, huv⟩
        · simp only [M', hi, hj, ↓reduceIte] at hadj ⊢
          rcases hadj with h1 | h2
          · rcases hMadj (e i).val a h1 with ⟨u, hu, v, hv, huv⟩
            exact ⟨u, hu, v, Finset.mem_union_left _ hv, huv⟩
          · rcases hMadj (e i).val b h2 with ⟨u, hu, v, hv, huv⟩
            exact ⟨u, hu, v, Finset.mem_union_right _ hv, huv⟩
        · simp only [M', hi, hj, ↓reduceIte] at hadj ⊢
          exact hMadj (e i).val (e j).val hadj
    -- Compute edgeCount2 G'' univ = edgeCount2 G' univ - 2 * (1 + |N(a) ∩ N(b)|)
    let common := Finset.univ.filter (fun z : Fin m => G'.adj a z ∧ G'.adj b z)
    have hedge_drop : G''.edgeCount2 Finset.univ + 2 * (1 + common.card) =
        G'.edgeCount2 Finset.univ := by
      let ia : Fin (m - 1) := e.symm ⟨a, Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ _⟩⟩
      have hia_val : (e ia).val = a := by simp [ia]
      let Na := (Finset.univ.filter (fun z => G'.adj a z)).erase b
      let Nb := (Finset.univ.filter (fun z => G'.adj b z)).erase a
      have hcommon_eq : Na ∩ Nb = common := by
        ext z
        simp only [Na, Nb, common, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨fun hz => G'.loopless b (hz ▸ h2), h1⟩,
            ⟨fun hz => G'.loopless a (hz ▸ h1), h2⟩⟩⟩
      have hdeg_ia : G''.degIn Finset.univ ia = (Na ∪ Nb).card := by
        have hdeg_eq : G''.degIn Finset.univ ia =
            (Finset.univ.filter (fun j : Fin (m - 1) => G''.adj ia j)).card := by
          unfold degIn; congr 1; ext; simp
        rw [hdeg_eq]
        refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
        · intro j hj
          have h1 : G''.adj ia j := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ ia := Ne.symm h1.1
          have hej_nea : (e j).val ≠ a := fun h => hjne (e.injective (Subtype.ext (h.trans hia_val.symm)))
          have hej_neb : (e j).val ≠ b := (Finset.mem_erase.mp (e j).property).1
          have h2 : G'.adj a (e j).val ∨ G'.adj b (e j).val := by
            have h2' := h1.2
            simp only [hia_val, ↓reduceIte] at h2'
            exact h2'
          rcases h2 with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hej_neb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hej_nea, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
        · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
        · intro z hz
          have hz_neb : z ≠ b := by
            rcases Finset.mem_union.mp hz with h | h
            · exact (Finset.mem_erase.mp h).1
            · intro hzb; rw [hzb] at h; exact G'.loopless b (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
          have hz_nea : z ≠ a := by
            rcases Finset.mem_union.mp hz with h | h
            · intro hza; rw [hza] at h; exact G'.loopless a (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
            · exact (Finset.mem_erase.mp h).1
          let j := e.symm ⟨z, Finset.mem_erase.mpr ⟨hz_neb, Finset.mem_univ _⟩⟩
          have hadj_ia_j : G''.adj ia j := by
            refine ⟨?_, ?_⟩
            · intro heq; apply hz_nea; have := congrArg (fun x => (e x).val) heq; simp [j, hia_val] at this; exact this.symm
            · simp only [hia_val, ↓reduceIte, j, Equiv.apply_symm_apply]
              rcases Finset.mem_union.mp hz with h | h
              · exact Or.inl (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
              · exact Or.inr (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_ia_j⟩, by simp [j]⟩
      have hdeg_ia_sum : G''.degIn Finset.univ ia + common.card + 2 =
          G'.degIn Finset.univ a + G'.degIn Finset.univ b := by
        rw [hdeg_ia, ← hcommon_eq, Finset.card_union_add_card_inter]
        have hNa : Na.card + 1 = G'.degIn Finset.univ a := by
          dsimp only [Na, degIn]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
        have hNb : Nb.card + 1 = G'.degIn Finset.univ b := by
          dsimp only [Nb, degIn]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, G'.symm _ _ hab⟩)
        omega
      -- For every i ≠ ia, deg_{G''}(i) + (if (e i).val ∈ common then 1 else 0) = deg_{G'}((e i).val)
      have hdeg_other : ∀ i : Fin (m - 1), i ≠ ia →
          G''.degIn Finset.univ i + (if (e i).val ∈ common then 1 else 0) =
          G'.degIn Finset.univ (e i).val := by
        intro i hi
        have hei_nea : (e i).val ≠ a := fun h => hi (e.injective (Subtype.ext (h.trans hia_val.symm)))
        have hei_neb : (e i).val ≠ b := (Finset.mem_erase.mp (e i).property).1
        -- Neighbors of i in G'' excluding ia biject with neighbors of (e i).val in G' excluding {a, b}
        have hno_ab : ((Finset.univ.filter (fun u => G''.adj i u)).erase ia).card =
            (((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).erase b).card := by
          refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_erase, Finset.mem_filter] at hj
            have hej_nea : (e j).val ≠ a := fun h => hj.1 (e.injective (Subtype.ext (h.trans hia_val.symm)))
            have hej_neb : (e j).val ≠ b := (Finset.mem_erase.mp (e j).property).1
            have hadj := hj.2.2.2
            simp only [hei_nea, hej_nea, ↓reduceIte] at hadj
            exact Finset.mem_erase.mpr ⟨hej_neb, Finset.mem_erase.mpr ⟨hej_nea,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩⟩
          · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro z hz
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_filter] at hz
            let j := e.symm ⟨z, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩⟩
            have hjne_ia : j ≠ ia := fun h => hz.2.1 (by have := congrArg (fun x => (e x).val) h; simp [j, hia_val] at this; exact this)
            have hjne_i : i ≠ j := fun h => G'.loopless z (by
              have : (e i).val = z := by rw [h]; simp [j]
              rw [this] at hz; exact hz.2.2.2)
            refine ⟨j, Finset.mem_erase.mpr ⟨hjne_ia, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne_i, ?_⟩⟩, by simp [j]⟩
            simp only [hei_nea, j, Equiv.apply_symm_apply, hz.2.1, ↓reduceIte]
            exact hz.2.2.2
        have hia_adj : ia ∈ Finset.univ.filter (fun u => G''.adj i u) ↔
            G'.adj (e i).val a ∨ G'.adj (e i).val b := by
          simp [G'', hi, hei_nea, hia_val]
        have ha_mem : a ∈ Finset.univ.filter (fun u => G'.adj (e i).val u) ↔ G'.adj (e i).val a := by simp
        have hb_mem : b ∈ (Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a ↔ G'.adj (e i).val b := by
          simp [hab_ne.symm]
        have hcomm_iff : (e i).val ∈ common ↔ G'.adj (e i).val a ∧ G'.adj (e i).val b := by
          simp only [common, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h1, h2⟩ => ⟨G'.symm _ _ h1, G'.symm _ _ h2⟩,
            fun ⟨h1, h2⟩ => ⟨G'.symm _ _ h1, G'.symm _ _ h2⟩⟩
        have hdeg_g2 : G''.degIn Finset.univ i = (Finset.univ.filter (fun u => G''.adj i u)).card := by
          unfold degIn; congr 1; ext; simp
        have hdeg_g1 : G'.degIn Finset.univ (e i).val =
            (Finset.univ.filter (fun u => G'.adj (e i).val u)).card := by
          unfold degIn; congr 1
        rw [hdeg_g2, hdeg_g1]
        by_cases h1 : G'.adj (e i).val a <;> by_cases h2 : G'.adj (e i).val b
        · have hia_m : ia ∈ Finset.univ.filter (fun u => G''.adj i u) := hia_adj.mpr (Or.inl h1)
          have hcm : (e i).val ∈ common := hcomm_iff.mpr ⟨h1, h2⟩
          simp only [hcm, ↓reduceIte]
          have c1 := Finset.card_erase_add_one hia_m
          have c2 := Finset.card_erase_add_one (ha_mem.mpr h1)
          have c3 := Finset.card_erase_add_one (hb_mem.mpr h2)
          linarith
        · have hia_m : ia ∈ Finset.univ.filter (fun u => G''.adj i u) := hia_adj.mpr (Or.inl h1)
          have hcm : (e i).val ∉ common := fun h => h2 (hcomm_iff.mp h).2
          simp only [hcm, ↓reduceIte, add_zero]
          have c1 := Finset.card_erase_add_one hia_m
          have c2 := Finset.card_erase_add_one (ha_mem.mpr h1)
          have c3 : (((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).erase b).card =
              ((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).card := by
            rw [Finset.erase_eq_of_notMem (mt hb_mem.mp h2)]
          linarith
        · have hia_m : ia ∈ Finset.univ.filter (fun u => G''.adj i u) := hia_adj.mpr (Or.inr h2)
          have hcm : (e i).val ∉ common := fun h => h1 (hcomm_iff.mp h).1
          simp only [hcm, ↓reduceIte, add_zero]
          have c1 := Finset.card_erase_add_one hia_m
          have c2 : ((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).card =
              (Finset.univ.filter (fun u => G'.adj (e i).val u)).card := by
            rw [Finset.erase_eq_of_notMem (mt ha_mem.mp h1)]
          have c3 := Finset.card_erase_add_one (hb_mem.mpr h2)
          linarith
        · have hia_nm : ia ∉ Finset.univ.filter (fun u => G''.adj i u) := by
            rw [hia_adj]; rintro (h | h); exact h1 h; exact h2 h
          have hcm : (e i).val ∉ common := fun h => h1 (hcomm_iff.mp h).1
          simp only [hcm, ↓reduceIte, add_zero]
          have c1 : ((Finset.univ.filter (fun u => G''.adj i u)).erase ia).card =
              (Finset.univ.filter (fun u => G''.adj i u)).card := by
            rw [Finset.erase_eq_of_notMem hia_nm]
          have c2 : ((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).card =
              (Finset.univ.filter (fun u => G'.adj (e i).val u)).card := by
            rw [Finset.erase_eq_of_notMem (mt ha_mem.mp h1)]
          have c3 : (((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).erase b).card =
              ((Finset.univ.filter (fun u => G'.adj (e i).val u)).erase a).card := by
            rw [Finset.erase_eq_of_notMem (mt hb_mem.mp h2)]
          linarith
      -- Sum over Fin (m - 1) and compare with Fin m
      have hsum_other : ∑ i ∈ Finset.univ.erase ia, G''.degIn Finset.univ i + common.card =
          ∑ z ∈ (Finset.univ.erase b).erase a, G'.degIn Finset.univ z := by
        have hcomm_sum : ∑ i ∈ Finset.univ.erase ia, (if (e i).val ∈ common then 1 else 0) = common.card := by
          rw [Finset.sum_boole]
          refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
          · intro i hi; exact (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro z hz
            have hz_nea : z ≠ a := fun h => G'.loopless a (h ▸ (Finset.mem_filter.mp hz).2.1)
            have hz_neb : z ≠ b := fun h => G'.loopless b (h ▸ (Finset.mem_filter.mp hz).2.2)
            let i := e.symm ⟨z, Finset.mem_erase.mpr ⟨hz_neb, Finset.mem_univ _⟩⟩
            have hine : i ≠ ia := fun h => hz_nea (by have := congrArg (fun x => (e x).val) h; simp [i, hia_val] at this; exact this)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hine, Finset.mem_univ _⟩, by simpa [i] using hz⟩, by simp [i]⟩
        have hbij_sum : ∑ i ∈ Finset.univ.erase ia, G'.degIn Finset.univ (e i).val =
            ∑ z ∈ (Finset.univ.erase b).erase a, G'.degIn Finset.univ z := by
          refine Finset.sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi
            have hine := (Finset.mem_erase.mp hi).1
            have hnea : (e i).val ≠ a := fun h => hine (e.injective (Subtype.ext (h.trans hia_val.symm)))
            exact Finset.mem_erase.mpr ⟨hnea, (e i).property⟩
          · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro z hz
            rw [Finset.mem_erase] at hz
            let i := e.symm ⟨z, hz.2⟩
            have hine : i ≠ ia := fun h => hz.1 (by have := congrArg (fun x => (e x).val) h; simp [i, hia_val] at this; exact this)
            exact ⟨i, Finset.mem_erase.mpr ⟨hine, Finset.mem_univ _⟩, by simp [i]⟩
        rw [← hcomm_sum, ← Finset.sum_add_distrib, ← hbij_sum]
        exact Finset.sum_congr rfl fun i hi => hdeg_other i (Finset.mem_erase.mp hi).1
      unfold edgeCount2
      have hs1 := Finset.add_sum_erase Finset.univ (fun i => G''.degIn Finset.univ i) (Finset.mem_univ ia)
      have hs2 := Finset.add_sum_erase Finset.univ (fun z => G'.degIn Finset.univ z) (Finset.mem_univ b)
      have hs3 := Finset.add_sum_erase (Finset.univ.erase b) (fun z => G'.degIn Finset.univ z)
        (Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩)
      omega
    have havg'' : 2 * d * (m - 1) ≤ G''.edgeCount2 Finset.univ := by
      have hmul : 2 * d * m = 2 * d * (m - 1) + 2 * d := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
      have hclt : common.card < d := hlt
      omega
    have hmin_bd := hminimal (m - 1) G'' (by omega) hmin'' havg''
    dsimp only [score₀] at hmin_bd
    omega
  -- Pick a vertex v₀ of G' with degree ≤ 2*d (since ∑ deg = 2*d*m and m ≥ 1)
  have hex_v0 : ∃ v₀ : Fin m, G'.degIn Finset.univ v₀ ≤ 2 * d := by
    by_contra hall; push Not at hall
    have hgt : (2 * d + 1) * m ≤ G'.edgeCount2 Finset.univ := by
      calc (2 * d + 1) * m = ∑ _v : Fin m, (2 * d + 1) := by simp [Nat.mul_comm]
        _ ≤ ∑ v : Fin m, G'.degIn Finset.univ v := Finset.sum_le_sum fun v _ => hall v
    nlinarith
  rcases hex_v0 with ⟨v₀, hv₀_deg⟩
  let Nv := Finset.univ.filter (fun u : Fin m => G'.adj v₀ u)
  have hNv_card_le : Nv.card ≤ 2 * d := hv₀_deg
  have hNv_card_ge : d + 1 ≤ Nv.card := hmin_deg_G' v₀
  have hNv_deg : ∀ u ∈ Nv, d ≤ G'.degIn Nv u := by
    intro u hu
    have huv₀ : G'.adj v₀ u := (Finset.mem_filter.mp hu).2
    have htri := htri_G' v₀ u huv₀
    have hfilt : Nv.filter (fun z => G'.adj u z) =
        Finset.univ.filter (fun z => G'.adj v₀ z ∧ G'.adj u z) := by
      ext z; simp [Nv]
    dsimp [degIn]; rw [hfilt]; exact htri
  -- Extract H₀ = G'[V₀] with V₀ ⊆ Nv, |V₀| ≤ 2*d, δ(H₀) ≥ 2*d/3 = 16*t²,
  -- and for every U ⊆ V₀ with |U| < d/3 = 8*t², G'[V₀ \ U] is connected!
  let k := 8 * t * t
  have hd_eq : d = 3 * k := by dsimp [d, k]; ring
  have hV0_ex : ∃ V₀ : Finset (Fin m),
      V₀ ⊆ Nv ∧ V₀.card ≤ 6 * k ∧ (∀ u ∈ V₀, 2 * k ≤ G'.degIn V₀ u) ∧
      (∀ U : Finset (Fin m), U.card < k → G'.IsConnectedOn (V₀ \ U)) := by
    by_cases hconn_all : ∀ U : Finset (Fin m), U.card < k → G'.IsConnectedOn (Nv \ U)
    · exact ⟨Nv, Finset.Subset.rfl, by omega, fun u hu => by have := hNv_deg u hu; omega, hconn_all⟩
    · push Not at hconn_all
      rcases hconn_all with ⟨S, hScard, hnotconn⟩
      have hrem_ne : (Nv \ S).Nonempty := by
        have h1 := Finset.le_card_sdiff S Nv
        exact Finset.card_pos.mp (by omega)
      -- Since G'[Nv \ S] is not connected, pick a vertex x₀ and split into reachable A and unreachable B
      rcases hrem_ne with ⟨x₀, hx₀⟩
      let A := (Nv \ S).filter (fun u => G'.ReachIn (Nv \ S) x₀ u)
      let B := (Nv \ S) \ A
      have hAne : A.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, reachIn_refl G' hx₀⟩⟩
      have hBne : B.Nonempty := by
        by_contra hBe
        rw [Finset.not_nonempty_iff_eq_empty] at hBe
        apply hnotconn
        refine ⟨⟨x₀, hx₀⟩, fun u hu v hv => ?_⟩
        have huA : u ∈ A := by
          by_contra h; exact Finset.notMem_empty u (hBe ▸ Finset.mem_sdiff.mpr ⟨hu, h⟩)
        have hvA : v ∈ A := by
          by_contra h; exact Finset.notMem_empty v (hBe ▸ Finset.mem_sdiff.mpr ⟨hv, h⟩)
        exact reachIn_trans G' (reachIn_symm G' (Finset.mem_filter.mp huA).2)
          (Finset.mem_filter.mp hvA).2
      have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G'.adj a b := by
        intro a ha b hb hadj
        have hb' := Finset.mem_sdiff.mp hb
        apply hb'.2
        exact Finset.mem_filter.mpr ⟨hb'.1, reachIn_trans G' (Finset.mem_filter.mp ha).2
          (reachIn_edge G' (Finset.mem_filter.mp ha).1 hb'.1 hadj)⟩
      -- Pick the smaller of A and B as V₀
      have hA_sub : A ⊆ Nv \ S := Finset.filter_subset _ _
      have hB_sub : B ⊆ Nv \ S := Finset.sdiff_subset
      have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
      have hAB_sum : A.card + B.card ≤ 6 * k := by
        rw [← Finset.card_union_of_disjoint hAB_disj]
        exact le_trans (Finset.card_le_card (Finset.union_subset hA_sub hB_sub))
          (le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega))
      -- Helper for whichever side has size ≤ 3*k
      have hside : ∀ (W : Finset (Fin m)), W.Nonempty → W ⊆ Nv \ S → W.card ≤ 3 * k →
          (∀ w ∈ W, ∀ z ∈ (Nv \ S) \ W, ¬ G'.adj w z) →
          W ⊆ Nv ∧ W.card ≤ 6 * k ∧ (∀ u ∈ W, 2 * k ≤ G'.degIn W u) ∧
          (∀ U : Finset (Fin m), U.card < k → G'.IsConnectedOn (W \ U)) := by
        intro W hWne hWsub hWcard hno
        have hWsub_Nv : W ⊆ Nv := Finset.Subset.trans hWsub Finset.sdiff_subset
        have hWdeg : ∀ u ∈ W, 2 * k + 1 ≤ G'.degIn W u := by
          intro u hu
          have h1 := hNv_deg u (hWsub_Nv hu)
          have hsub : Nv.filter (fun z => G'.adj u z) ⊆
              (W.filter (fun z => G'.adj u z)) ∪ S := by
            intro z hz
            rw [Finset.mem_filter] at hz
            by_cases hzS : z ∈ S
            · exact Finset.mem_union_right _ hzS
            · apply Finset.mem_union_left
              refine Finset.mem_filter.mpr ⟨?_, hz.2⟩
              by_contra hzW
              exact hno u hu z (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.1, hzS⟩, hzW⟩) hz.2
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          dsimp [degIn] at h1 ⊢; omega
        refine ⟨hWsub_Nv, by omega, fun u hu => by have := hWdeg u hu; omega, fun U hUcard => ?_⟩
        have hWU_ne : (W \ U).Nonempty := by
          rcases hWne with ⟨w₀, hw₀⟩
          have hWge : 2 * k + 1 ≤ W.card := by
            have := hWdeg w₀ hw₀
            have hle : G'.degIn W w₀ ≤ W.card := Finset.card_le_card (Finset.filter_subset _ _)
            omega
          have hs := Finset.le_card_sdiff U W
          exact Finset.card_pos.mp (by omega)
        refine ⟨hWU_ne, fun x hx y hy => ?_⟩
        have hxW := (Finset.mem_sdiff.mp hx).1
        have hyW := (Finset.mem_sdiff.mp hy).1
        let Nx := W.filter (fun z => G'.adj x z)
        let Ny := W.filter (fun z => G'.adj y z)
        have hNx_ge : 2 * k + 1 ≤ Nx.card := hWdeg x hxW
        have hNy_ge : 2 * k + 1 ≤ Ny.card := hWdeg y hyW
        have hu_le : (Nx ∪ Ny).card ≤ 3 * k :=
          le_trans (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) hWcard
        have hinter_ge : k + 2 ≤ (Nx ∩ Ny).card := by
          have := Finset.card_union_add_card_inter Nx Ny; omega
        have hrem_common : ((Nx ∩ Ny) \ U).Nonempty := by
          have hs := Finset.le_card_sdiff U (Nx ∩ Ny)
          exact Finset.card_pos.mp (by omega)
        rcases hrem_common with ⟨z, hz⟩
        rw [Finset.mem_sdiff, Finset.mem_inter] at hz
        have hzWU : z ∈ W \ U := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz.1.1).1, hz.2⟩
        exact reachIn_trans G'
          (reachIn_edge G' hx hzWU (Finset.mem_filter.mp hz.1.1).2)
          (reachIn_edge G' hzWU hy (G'.symm _ _ (Finset.mem_filter.mp hz.1.2).2))
      by_cases hAB : A.card ≤ B.card
      · refine ⟨A, hside A hAne hA_sub (by omega) hnoAB⟩
      · refine ⟨B, hside B hBne hB_sub (by omega) fun b hb a ha hadj => ?_⟩
        have haA : a ∈ A := by
          rw [Finset.mem_sdiff] at ha
          by_contra ha'
          exact ha.2 (Finset.mem_sdiff.mpr ⟨ha.1, ha'⟩)
        exact hnoAB a haA b hb (G'.symm _ _ hadj)
  rcases hV0_ex with ⟨V₀, _, hV0_card, hV0_deg, hV0_conn⟩
  -- Greedily build t branch sets B_0, ..., B_{t-1} inside V₀, with |B_j| ≤ 1 + 14 * j
  have hbuild : ∀ r (hr : r ≤ t),
      ∃ B : Fin r → Finset (Fin m),
        (∀ i, B i ⊆ V₀ ∧ G'.IsConnectedOn (B i) ∧ (B i).card ≤ 1 + 14 * i.val) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G'.adj u v) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨B, hB1, hB2, hB3⟩
      let U : Finset (Fin m) := Finset.univ.biUnion B
      have hU_card : U.card < k := by
        have hsum : U.card ≤ ∑ i : Fin r, (1 + 14 * i.val) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ => (hB1 i).2.2)
        have hbound : ∑ i : Fin r, (1 + 14 * i.val) ≤ r + 7 * r * r := by
          have h1 : ∀ i : Fin r, 1 + 14 * i.val ≤ 1 + 14 * r := fun i => by omega
          -- Better exact bound by induction on r: ∑_{i < r} (1 + 14*i) = r + 7 * r * (r - 1) ≤ 7 * r * r + r
          suffices ∀ s, ∑ i : Fin s, (1 + 14 * i.val) ≤ s + 7 * s * s from this r
          intro s
          induction s with
          | zero => simp
          | succ s ihs =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            nlinarith
        dsimp [k]
        have hrt : r ≤ t - 1 := by omega
        nlinarith
      let Vrem := V₀ \ U
      have hVrem_conn : G'.IsConnectedOn Vrem := hV0_conn U hU_card
      have hVrem_deg : ∀ v ∈ Vrem, k < G'.degIn Vrem v := by
        intro v hv
        have hvV0 := (Finset.mem_sdiff.mp hv).1
        have h1 := hV0_deg v hvV0
        have hsub : V₀.filter (fun u => G'.adj v u) ⊆ (Vrem.filter (fun u => G'.adj v u)) ∪ U := by
          intro u hu
          rw [Finset.mem_filter] at hu
          by_cases huU : u ∈ U
          · exact Finset.mem_union_right _ huU
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu.1, huU⟩, hu.2⟩)
        have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        dsimp [degIn] at h1 ⊢; omega
      -- Construct B_new ⊆ Vrem
      have hBnew_ex : ∃ Bnew : Finset (Fin m),
          Bnew ⊆ Vrem ∧ G'.IsConnectedOn Bnew ∧ Bnew.card ≤ 1 + 14 * r ∧
          ∀ j : Fin r, ∃ u ∈ B j, ∃ v ∈ Bnew, G'.adj u v := by
        cases r with
        | zero =>
          rcases hVrem_conn.1 with ⟨x, hx⟩
          exact ⟨{x}, Finset.singleton_subset_iff.mpr hx,
            ⟨⟨x, Finset.mem_singleton_self x⟩, fun u hu v hv => by
              rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
              exact reachIn_refl G' (Finset.mem_singleton_self x)⟩,
            by simp, fun j => Fin.elim0 j⟩
        | succ r' =>
          -- For each j : Fin (r' + 1), pick u_j ∈ B j and a neighbor w_j ∈ Vrem
          have hpick : ∀ j : Fin (r' + 1), ∃ u ∈ B j, ∃ w ∈ Vrem, G'.adj u w := by
            intro j
            rcases (hB1 j).2.1.1 with ⟨u, hu⟩
            have huV0 : u ∈ V₀ := (hB1 j).1 hu
            have hdeg_u := hV0_deg u huV0
            have hsub : V₀.filter (fun w => G'.adj u w) ⊆ (Vrem.filter (fun w => G'.adj u w)) ∪ U := by
              intro w hw
              rw [Finset.mem_filter] at hw
              by_cases hwU : w ∈ U
              · exact Finset.mem_union_right _ hwU
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, hwU⟩, hw.2⟩)
            have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hne : (Vrem.filter (fun w => G'.adj u w)).Nonempty := by
              dsimp [degIn] at hdeg_u; exact Finset.card_pos.mp (by omega)
            rcases hne with ⟨w, hw⟩
            rw [Finset.mem_filter] at hw
            exact ⟨u, hu, w, hw.1, hw.2⟩
          choose uPick huPick wPick hwPick hadjPick using hpick
          -- Connect wPick 0 to each wPick j (j : Fin (r' + 1)) by a walk Q j in Vrem of len ≤ 14
          have hpath : ∀ j : Fin (r' + 1), ∃ Q : G'.UWalk Vrem,
              Q.start = wPick 0 ∧ Q.finish = wPick j ∧ Q.len ≤ 14 := by
            intro j
            exact connected_short_walk G' hVrem_conn
              (le_trans (Finset.card_le_card Finset.sdiff_subset) hV0_card)
              hVrem_deg (hwPick 0) (hwPick j)
          choose Q hQs hQf hQlen using hpath
          -- Take Bnew = {wPick 0} ∪ ⋃_{j ≠ 0} (Q j).verts.toFinset
          let Bnew : Finset (Fin m) :=
            insert (wPick 0) ((Finset.univ.erase (0 : Fin (r' + 1))).biUnion (fun j => (Q j).verts.toFinset))
          refine ⟨Bnew, ?_, ?_, ?_, ?_⟩
          · refine Finset.insert_subset (hwPick 0) (Finset.biUnion_subset.mpr fun j _ x hx => ?_)
            exact (Q j).hmem x (List.mem_toFinset.mp hx)
          · refine ⟨⟨wPick 0, Finset.mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
            -- Every vertex in Bnew is reachable from wPick 0 inside Bnew
            have hreach0 : ∀ z ∈ Bnew, G'.ReachIn Bnew (wPick 0) z := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hbi
              · exact reachIn_refl G' (Finset.mem_insert_self _ _)
              · rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hzj⟩
                have hzlist := List.mem_toFinset.mp hzj
                rcases List.mem_iff_getElem.mp hzlist with ⟨idx, hidx, rfl⟩
                have hQsub : (Q j).verts.toFinset ⊆ Bnew := fun a ha =>
                  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)
                refine ⟨⟨(Q j).verts.take (idx + 1), by
                  intro hnil; have := congrArg List.length hnil
                  rw [List.length_take, List.length_nil] at this; omega,
                  fun a ha => hQsub (List.mem_toFinset.mpr (List.mem_of_mem_take ha)),
                  fun t ht => by
                    simp only [List.length_take] at ht
                    simp only [List.getElem_take]
                    exact (Q j).hstep t (by omega)⟩, ?_, ?_⟩
                · dsimp only [UWalk.start]; simpa [UWalk.start] using hQs j
                · simp only [UWalk.finish, List.length_take, List.getElem_take]
                  have hmin : min (idx + 1) (Q j).verts.length = idx + 1 := Nat.min_eq_left (by omega)
                  simp [hmin]
            exact reachIn_trans G' (reachIn_symm G' (hreach0 x hx)) (hreach0 y hy)
          · -- Card ≤ 1 + 14 * r' ≤ 1 + 14 * (r' + 1)!
            -- Actually each (Q j).verts.toFinset contains wPick 0, so erasing wPick 0 leaves ≤ 14 vertices!
            have hsub_erase : Bnew ⊆ insert (wPick 0)
                ((Finset.univ.erase (0 : Fin (r' + 1))).biUnion
                  (fun j => (Q j).verts.toFinset.erase (wPick 0))) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hbi
              · exact Finset.mem_insert_self _ _
              · by_cases hz0 : z = wPick 0
                · rw [hz0]; exact Finset.mem_insert_self _ _
                · rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hzj⟩
                  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                    ⟨j, hj, Finset.mem_erase.mpr ⟨hz0, hzj⟩⟩)
            have hcard_each : ∀ j : Fin (r' + 1),
                ((Q j).verts.toFinset.erase (wPick 0)).card ≤ 14 := by
              intro j
              have h0mem : wPick 0 ∈ (Q j).verts.toFinset := by
                rw [← hQs j, List.mem_toFinset]; exact List.getElem_mem _
              rw [Finset.card_erase_of_mem h0mem]
              have hle := List.toFinset_card_le (Q j).verts
              have hq := hQlen j
              dsimp [UWalk.len] at hq; omega
            calc Bnew.card
                ≤ (insert (wPick 0) ((Finset.univ.erase (0 : Fin (r' + 1))).biUnion
                    (fun j => (Q j).verts.toFinset.erase (wPick 0)))).card := Finset.card_le_card hsub_erase
              _ ≤ 1 + ((Finset.univ.erase (0 : Fin (r' + 1))).biUnion
                    (fun j => (Q j).verts.toFinset.erase (wPick 0))).card := by
                  have := Finset.card_insert_le (wPick 0)
                    ((Finset.univ.erase (0 : Fin (r' + 1))).biUnion
                      (fun j => (Q j).verts.toFinset.erase (wPick 0)))
                  omega
              _ ≤ 1 + ∑ j ∈ Finset.univ.erase (0 : Fin (r' + 1)),
                    ((Q j).verts.toFinset.erase (wPick 0)).card := Nat.add_le_add_left Finset.card_biUnion_le 1
              _ ≤ 1 + ∑ _j ∈ Finset.univ.erase (0 : Fin (r' + 1)), 14 :=
                  Nat.add_le_add_left (Finset.sum_le_sum fun j _ => hcard_each j) 1
              _ ≤ 1 + 14 * (r' + 1) := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega
          · intro j
            refine ⟨uPick j, huPick j, wPick j, ?_, hadjPick j⟩
            by_cases hj0 : j = 0
            · rw [hj0]; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩, ?_⟩)
              rw [← hQf j, List.mem_toFinset]; exact List.getElem_mem _
      rcases hBnew_ex with ⟨Bnew, hBnew_sub, hBnew_conn, hBnew_card, hBnew_adj⟩
      refine ⟨Fin.snoc B Bnew, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last =>
          simpa using ⟨Finset.Subset.trans hBnew_sub Finset.sdiff_subset, hBnew_conn, hBnew_card⟩
        | cast j => simpa using hB1 j
      · intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => exact (hab rfl).elim
          | cast j =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp (hBnew_sub hx1)).2
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx2⟩)
        | cast i =>
          cases b using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp (hBnew_sub hx1)).2
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx2⟩)
          | cast j =>
            simp only [Fin.snoc_castSucc]
            exact hB2 i j (fun h => hab (congrArg Fin.castSucc h))
      · intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => exact (hab rfl).elim
          | cast j =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rcases hBnew_adj j with ⟨u, hu, v, hv, huv⟩
            exact ⟨v, hv, u, hu, G'.symm _ _ huv⟩
        | cast i =>
          cases b using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hBnew_adj i
          | cast j =>
            simp only [Fin.snoc_castSucc]
            exact hB3 i j (fun h => hab (congrArg Fin.castSucc h))
  rcases hbuild t le_rfl with ⟨B, hB1, hB2, hB3⟩
  exact hasKtMinor_of_isMinorOf hmin ⟨B, fun i => (hB1 i).2.1, hB2, hB3⟩

end UGraph

/-! ### Lemma 4.3: Dense Closed-Walk Family to Strong Bramble Meeting `A` -/

/-- Intersection graph of an indexed family of directed walks. -/
def walkInterGraph {n m : ℕ} {G : Digraph n} (Z : Fin m → DWalk G) : UGraph (Fin m) where
  adj i j := i ≠ j ∧ ((Z i).vset ∩ (Z j).vset).Nonempty
  symm _ _ h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless _ h := h.1 rfl

/-- **Lemma 4.3 (Dense Closed-Walk Family to Strong Bramble):**
If `Z : Fin m → DWalk G` is a family of closed walks of vertex congestion `≤ c`, each meeting `A`,
and `walkInterGraph Z` has minimum-degree subgraph `≥ dCM t` (`t ≥ 1`), then `G` contains a
strong bramble of size `t` and congestion `≤ c` whose bags all meet `A`. -/
theorem dense_closed_walks_to_bramble {n m t c : ℕ} {G : Digraph n} (ht : 1 ≤ t)
    (A : Finset (Fin n)) (Z : Fin m → DWalk G)
    (hclosed : ∀ i, (Z i).isClosed)
    (hcong : ∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ (Z i).vset)).card ≤ c)
    (hmeetA : ∀ i, ((Z i).vset ∩ A).Nonempty)
    (hdense : (walkInterGraph Z).HasMinDeg (UGraph.dCM t)) :
    ∃ B : StrongBramble G t, B.congestionLe c ∧ ∀ r : Fin t, ((B.bag r).verts ∩ A).Nonempty := by
  rcases UGraph.hasKtMinor_of_hasMinDeg (walkInterGraph Z) ht hdense with ⟨M, hMconn, hMdisj, hMadj⟩
  let bag : Fin t → Subdigraph G := fun r =>
    Subdigraph.biUnion (M r) (fun i => Subdigraph.ofWalk (Z i))
  have hbag_verts : ∀ r : Fin t, (bag r).verts = (M r).biUnion (fun i => (Z i).vset) :=
    fun _ => rfl
  have hbag_sc : ∀ r : Fin t, (bag r).IsStronglyConnected := by
    intro r
    rcases (hMconn r).1 with ⟨i₀, hi₀⟩
    refine ⟨⟨(Z i₀).start, Finset.mem_biUnion.mpr ⟨i₀, hi₀, (Z i₀).start_mem⟩⟩, fun u hu v hv => ?_⟩
    rcases Finset.mem_biUnion.mp hu with ⟨a, ha, hua⟩
    rcases Finset.mem_biUnion.mp hv with ⟨b, hb, hvb⟩
    rcases (hMconn r).2 a ha b hb with ⟨w, hws, hwf⟩
    have hsub_walk : ∀ i ∈ M r, (Subdigraph.ofWalk (Z i)).IsSubgraphOf (bag r) :=
      fun i hi => ⟨Finset.subset_biUnion_of_mem (fun j => (Z j).vset) hi,
        fun x y hxy => ⟨i, hi, hxy⟩⟩
    have hlift : ∀ k (hk : k < w.verts.length),
        ∃ x ∈ (Z (w.verts[k]'hk)).vset, (bag r).Reach u x := by
      intro k
      induction k with
      | zero =>
        intro hk
        have heq : w.verts[0]'hk = a := hws
        rw [heq]; exact ⟨u, hua, Subdigraph.reach_refl (bag r) u⟩
      | succ k ih =>
        intro hk
        have hlt : k < w.verts.length := by omega
        rcases ih hlt with ⟨x, hx, hux⟩
        have hadj := w.hstep k hk
        rcases hadj.2 with ⟨y, hy⟩
        rw [Finset.mem_inter] at hy
        have hsc_k := Subdigraph.ofWalk_stronglyConnected (Z (w.verts[k]'hlt)) (hclosed _)
        have hxy := Subdigraph.reach_mono (hsub_walk _ (w.hmem _ (List.getElem_mem hlt)))
          (hsc_k.2 x hx y hy.1)
        exact ⟨y, hy.2, Subdigraph.reach_trans hux hxy⟩
    rcases hlift (w.verts.length - 1) (Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos) with
      ⟨x, hx, hux⟩
    have hfin_eq : w.verts[w.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos) = b := hwf
    rw [hfin_eq] at hx
    have hsc_b := Subdigraph.ofWalk_stronglyConnected (Z b) (hclosed b)
    exact Subdigraph.reach_trans hux (Subdigraph.reach_mono (hsub_walk b hb) (hsc_b.2 x hx v hvb))
  have hbag_inter : ∀ r₁ r₂ : Fin t, ((bag r₁).verts ∩ (bag r₂).verts).Nonempty := by
    intro r₁ r₂
    by_cases heq : r₁ = r₂
    · subst heq; rcases (hbag_sc r₁).1 with ⟨v, hv⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hv, hv⟩⟩
    · rcases hMadj r₁ r₂ heq with ⟨a, ha, b, hb, hab⟩
      rcases hab.2 with ⟨v, hv⟩
      rw [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a, ha, hv.1⟩, Finset.mem_biUnion.mpr ⟨b, hb, hv.2⟩⟩⟩
  refine ⟨⟨bag, hbag_sc, hbag_inter⟩, ?_, ?_⟩
  · intro v
    have hpick : ∀ r : Fin t, v ∈ (bag r).verts → ∃ i ∈ M r, v ∈ (Z i).vset := by
      intro r hr; exact Finset.mem_biUnion.mp hr
    let hitR := Finset.univ.filter (fun r : Fin t => v ∈ (bag r).verts)
    have hle : hitR.card ≤ (Finset.univ.filter (fun i : Fin m => v ∈ (Z i).vset)).card := by
      let f : Fin t → Fin m := fun r =>
        if hr : v ∈ (bag r).verts then (hpick r hr).choose else
          (hMconn r).1.choose
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro r hr
        have hrm : v ∈ (bag r).verts := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
        simp only [f, hrm, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpick r hrm).choose_spec.2
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : v ∈ (bag r₁).verts := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).2
        have h2 : v ∈ (bag r₂).verts := (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).2
        simp only [f, h1, h2, ↓reduceDIte] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hMdisj r₁ r₂ hne)
          (hpick r₁ h1).choose_spec.1 (heq ▸ (hpick r₂ h2).choose_spec.1)
    exact le_trans hle (hcong v)
  · intro r
    rcases (hMconn r).1 with ⟨i, hi⟩
    rcases hmeetA i with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, ha.1⟩, ha.2⟩⟩

end KawarabayashiKreutzer2007

end
