module

public import Defs
public import DigraphBasics
public import Menger
public import KtMinor
public import Step4BipartiteBramble
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Step 5: Two-Phase Menger + `ℬ`-Minimality Half-Integral Odd Cycle Theorem (Theorem 6.1) -/

/-! #### Part A: Bipartite Double Cover `G × K₂` -/

def dcEnc {n : ℕ} (v : Fin n) (b : Bool) : Fin (2 * n) :=
  ⟨2 * v.val + if b then 1 else 0, by split_ifs <;> omega⟩

def dcProj {n : ℕ} (x : Fin (2 * n)) : Fin n :=
  ⟨x.val / 2, by omega⟩

def dcBit {n : ℕ} (x : Fin (2 * n)) : Bool :=
  decide (x.val % 2 = 1)

@[simp] theorem dcProj_dcEnc {n : ℕ} (v : Fin n) (b : Bool) : dcProj (dcEnc v b) = v := by
  ext; dsimp [dcProj, dcEnc]
  cases b with
  | false => simp
  | true => simp; omega

@[simp] theorem dcBit_dcEnc {n : ℕ} (v : Fin n) (b : Bool) : dcBit (dcEnc v b) = b := by
  dsimp [dcBit, dcEnc]; cases b <;> simp

@[simp] theorem dcEnc_dcProj_dcBit {n : ℕ} (x : Fin (2 * n)) : dcEnc (dcProj x) (dcBit x) = x := by
  ext; dsimp [dcEnc, dcProj, dcBit]
  by_cases h : x.val % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

theorem dcEnc_injective {n : ℕ} {u v : Fin n} {a b : Bool} (h : dcEnc u a = dcEnc v b) :
    u = v ∧ a = b :=
  ⟨by have := congrArg dcProj h; simpa using this,
   by have := congrArg dcBit h; simpa using this⟩

/-- Bipartite double cover `G × K₂` on `Fin (2 * n)`. -/
def doubleCover {n : ℕ} (G : Digraph n) : Digraph (2 * n) where
  adj x y := G.adj (dcProj x) (dcProj y) ∧ dcBit y = !(dcBit x)
  loopless _ h := G.loopless _ h.1

/-- Walk parity in any spanning subgraph of `doubleCover G`. -/
theorem dcWalk_parity {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) :
    dcBit w.finish = xor (dcBit w.start) (w.len % 2 == 1) := by
  have hstep : ∀ k (hk : k < w.verts.length),
      dcBit (w.verts[k]'hk) = xor (dcBit w.start) (k % 2 == 1) := by
    intro k
    induction k with
    | zero => intro _; simp [DWalk.start]
    | succ k ih =>
      intro hk
      have hlt : k < w.verts.length := by omega
      have hbit := (hsub _ _ (w.hstep k hk)).2
      have ihk := ih hlt
      cases h0 : dcBit w.start <;>
        cases h1 : dcBit (w.verts[k + 1]'hk) <;>
        cases h2 : dcBit (w.verts[k]'hlt) <;>
        (have : k % 2 = 0 ∨ k % 2 = 1 := by omega) <;>
        rcases this with hk2 | hk2 <;>
        simp_all [Nat.add_mod]
  exact hstep (w.verts.length - 1) (Nat.sub_lt w.length_pos Nat.one_pos)

/-- Project a walk in any spanning subgraph of `doubleCover G` down to `G`. -/
def dcWalk_proj {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) : DWalk G where
  verts := w.verts.map dcProj
  hne := by simp [w.hne]
  hstep i hi := by
    rw [List.length_map] at hi
    rw [List.getElem_map, List.getElem_map]
    exact (hsub _ _ (w.hstep i hi)).1

@[simp] theorem dcWalk_proj_start {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) :
    (dcWalk_proj hsub w).start = dcProj w.start := by
  simp [dcWalk_proj, DWalk.start]

@[simp] theorem dcWalk_proj_finish {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) :
    (dcWalk_proj hsub w).finish = dcProj w.finish := by
  simp [dcWalk_proj, DWalk.finish]

@[simp] theorem dcWalk_proj_len {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) :
    (dcWalk_proj hsub w).len = w.len := by
  simp [dcWalk_proj, DWalk.len]

theorem dcWalk_proj_vset {n : ℕ} {G : Digraph n} {H : Digraph (2 * n)}
    (hsub : ∀ x y, H.adj x y → (doubleCover G).adj x y) (w : DWalk H) :
    (dcWalk_proj hsub w).vset = w.vset.image dcProj := by
  ext v
  simp only [dcWalk_proj, DWalk.vset, Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- Lift any walk `w` in `G` with initial parity bit `b0` to a walk in `doubleCover G`. -/
def dcLiftWalk {n : ℕ} {G : Digraph n} (w : DWalk G) (b0 : Bool) : DWalk (doubleCover G) where
  verts := (List.range w.verts.length).map fun k =>
    dcEnc (if hk : k < w.verts.length then w.verts[k]'hk else w.start) (xor b0 (k % 2 == 1))
  hne := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_map, List.length_range, List.length_nil] at this
    have := w.length_pos; omega
  hstep i hi := by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    have hi0 : i < w.verts.length := by omega
    simp only [hi0, hi, ↓reduceDIte, doubleCover, dcProj_dcEnc, dcBit_dcEnc]
    refine ⟨w.hstep i hi, ?_⟩
    cases b0 <;> (have : i % 2 = 0 ∨ i % 2 = 1 := by omega) <;>
      rcases this with h | h <;> simp [Nat.add_mod, h]

theorem dcLiftWalk_start {n : ℕ} {G : Digraph n} (w : DWalk G) (b0 : Bool) :
    (dcLiftWalk w b0).start = dcEnc w.start b0 := by
  have hpos := w.length_pos
  simp [dcLiftWalk, DWalk.start, hpos]

theorem dcLiftWalk_finish {n : ℕ} {G : Digraph n} (w : DWalk G) (b0 : Bool) :
    (dcLiftWalk w b0).finish = dcEnc w.finish (xor b0 (w.len % 2 == 1)) := by
  have hpos := w.length_pos
  have hlt : w.verts.length - 1 < w.verts.length := by omega
  simp only [dcLiftWalk, DWalk.finish, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
  rfl

theorem dcLiftWalk_vset_proj {n : ℕ} {G : Digraph n} (w : DWalk G) (b0 : Bool)
    {x : Fin (2 * n)} (hx : x ∈ (dcLiftWalk w b0).vset) :
    dcProj x ∈ w.vset := by
  rw [DWalk.mem_vset_iff] at hx
  simp only [dcLiftWalk, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨k, hk, rfl⟩
  simp only [hk, ↓reduceDIte, dcProj_dcEnc]
  exact w.getElem_mem_vset k hk

/-- In a non-bipartite strong component `C ∈ nonBipComps G Y`, any two lifted vertices in
`C × {false, true}` are connected by a walk in `doubleCover G` whose projection stays inside `C`. -/
theorem nonBip_strongComp_dc_reach {n : ℕ} {G : Digraph n} {Y C : Finset (Fin n)}
    (hC : C ∈ nonBipComps G Y) {u v : Fin n} (hu : u ∈ C) (hv : v ∈ C) (b₁ b₂ : Bool) :
    ∃ w : DWalk (doubleCover G),
      w.start = dcEnc u b₁ ∧ w.finish = dcEnc v b₂ ∧
      ∀ x ∈ w.vset, dcProj x ∈ C := by
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨v0, hv0, hv0eq⟩
  have hsc : (Subdigraph.induced G C).IsStronglyConnected := by
    rw [← hv0eq]; exact strongComp_isStronglyConnected G Y (Finset.mem_sdiff.mp hv0).2
  rcases (Finset.mem_filter.mp hC).2 with ⟨O⟩
  let r := O.verts ⟨0, O.hPos⟩
  have hrC : r ∈ C := (O.hAdj ⟨0, O.hPos⟩).1
  rcases hsc.2 u hu r hrC with ⟨w1, hw1s, hw1f⟩
  rcases hsc.2 r hrC v hv with ⟨w2, hw2s, hw2f⟩
  let wO := DWalk.ofOddCycle O
  have hw_lift : ∀ w : DWalk (Subdigraph.induced G C).toDigraph,
      w.start = u → w.finish = v → xor b₁ (w.len % 2 == 1) = b₂ →
      ∃ wd : DWalk (doubleCover G),
        wd.start = dcEnc u b₁ ∧ wd.finish = dcEnc v b₂ ∧ ∀ x ∈ wd.vset, dcProj x ∈ C := by
    intro w hws hwf hpar
    let wG : DWalk G := DWalk.mapMono (G₁ := (Subdigraph.induced G C).toDigraph) (G₂ := G)
      (fun _ _ h => h.2.2) w
    let wd := dcLiftWalk wG b₁
    refine ⟨wd, ?_, ?_, ?_⟩
    · rw [dcLiftWalk_start, DWalk.mapMono_start, hws]
    · rw [dcLiftWalk_finish, DWalk.mapMono_finish, DWalk.mapMono_len, hwf, hpar]
    · intro x hx
      have hp := dcLiftWalk_vset_proj wG b₁ hx
      rw [DWalk.mem_vset_iff, DWalk.mapMono_verts] at hp
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hget⟩
      rw [← hget]
      by_cases h1 : w.verts.length = 1
      · have hk0 : k = 0 := by omega
        subst hk0
        have : w.verts[0]'hk = u := hws
        rw [this]; exact hu
      · by_cases hkl : k + 1 < w.verts.length
        · exact (w.hstep k hkl).1
        · have hst := w.hstep (k - 1) (by omega)
          have heq : k - 1 + 1 = k := by omega
          simpa [heq] using hst.2.1
  have hwO_st : wO.start = r := by simp [wO, DWalk.ofOddCycle, DWalk.start, r]
  have hwO_fn : wO.finish = r := (DWalk.ofOddCycle_isClosed O).symm.trans hwO_st
  let wEven := w1.append w2 (hw1f.trans hw2s.symm)
  by_cases hpar : xor b₁ (wEven.len % 2 == 1) = b₂
  · exact hw_lift wEven (by rw [DWalk.append_start, hw1s]) (by rw [DWalk.append_finish, hw2f]) hpar
  · let wOdd := (w1.append wO (hw1f.trans hwO_st.symm)).append w2
      (by rw [DWalk.append_finish, hwO_fn]; exact hw2s.symm)
    refine hw_lift wOdd (by rw [DWalk.append_start, DWalk.append_start, hw1s])
      (by rw [DWalk.append_finish, hw2f]) ?_
    have hlenE := DWalk.append_len w1 w2 (hw1f.trans hw2s.symm)
    have hlenO : wOdd.len = w1.len + O.len + w2.len := by
      simp only [wOdd, DWalk.append_len, wO, DWalk.ofOddCycle_len]
    rw [show wEven.len = w1.len + w2.len from hlenE] at hpar
    rcases O.hOdd with ⟨t, ht⟩
    cases b₁ <;> cases b₂ <;>
      (have : (w1.len + w2.len) % 2 = 0 ∨ (w1.len + w2.len) % 2 = 1 := by omega) <;>
      rcases this with hm | hm <;>
      (have : wOdd.len % 2 = 1 - (w1.len + w2.len) % 2 := by omega) <;>
      simp_all

/-! #### Part B: Reusable Bag-to-Bag Menger Helper -/

/-- Auxiliary Menger theorem for bag-to-bag linkages in a digraph `H` on `Fin V`:
either there are `q` pairwise vertex-disjoint simple paths in `H` from `X (hPos i)` to `Y (hNeg i)`
with injective `hPos, hNeg`, or there exist `B1 ⊆ Fin m₁`, `B2 ⊆ Fin m₂`, `S ⊆ Fin V` with
`B1.card + B2.card + S.card < q` blocking every walk in `H` from `X a` (`a ∉ B1`) to `Y b` (`b ∉ B2`). -/
theorem bag_menger {V m₁ m₂ : ℕ} (H : Digraph V)
    (X : Fin m₁ → Finset (Fin V)) (Y : Fin m₂ → Finset (Fin V)) (q : ℕ) :
    (∃ (P : Fin q → DWalk H) (hPos : Fin q → Fin m₁) (hNeg : Fin q → Fin m₂),
      Function.Injective hPos ∧ Function.Injective hNeg ∧
      (∀ i, (P i).isSimple ∧ (P i).start ∈ X (hPos i) ∧ (P i).finish ∈ Y (hNeg i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vset (P j).vset)) ∨
    (∃ (B1 : Finset (Fin m₁)) (B2 : Finset (Fin m₂)) (S : Finset (Fin V)),
      B1.card + B2.card + S.card < q ∧
      ∀ a ∉ B1, ∀ b ∉ B2, ∀ w : DWalk H, w.start ∈ X a → w.finish ∈ Y b → (w.vset ∩ S).Nonempty) := by
  let N := V + m₁ + m₂
  let encV (v : Fin V) : Fin N := ⟨v.val, by omega⟩
  let encA (a : Fin m₁) : Fin N := ⟨V + a.val, by omega⟩
  let encB (b : Fin m₂) : Fin N := ⟨V + m₁ + b.val, by omega⟩
  let M : Digraph N := {
    adj := fun x y =>
      (∃ (hx : x.val < V) (hy : y.val < V), H.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩) ∨
      (∃ (a : Fin m₁) (hy : y.val < V), x = encA a ∧ ⟨y.val, hy⟩ ∈ X a) ∨
      (∃ (hx : x.val < V) (b : Fin m₂), y = encB b ∧ ⟨x.val, hx⟩ ∈ Y b)
    loopless := fun x h => by
      rcases h with ⟨hx, _, hH⟩ | ⟨a, hy, hx, _⟩ | ⟨hx, b, hy, _⟩
      · exact H.loopless _ hH
      · have := congrArg Fin.val hx; dsimp [encA] at this; omega
      · have := congrArg Fin.val hy; dsimp [encB] at this; omega
  }
  let Ssrc : Finset (Fin N) := Finset.univ.image encA
  let Tsnk : Finset (Fin N) := Finset.univ.image encB
  rcases menger_theorem M Ssrc Tsnk q with ⟨L, hL1, hL2⟩ | ⟨W, hWsep, hWcard⟩
  · left
    -- Strip first (source) and last (sink) vertex from each L i
    have hstrip : ∀ i : Fin q, ∃ (p : DWalk H) (a : Fin m₁) (b : Fin m₂),
        p.isSimple ∧ p.start ∈ X a ∧ p.finish ∈ Y b ∧
        (L i).start = encA a ∧ (L i).finish = encB b ∧
        ∀ v ∈ p.vset, encV v ∈ (L i).vset := by
      intro i
      rcases Finset.mem_image.mp (hL1 i).2.1 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp (hL1 i).2.2 with ⟨b, _, hb⟩
      have hlen3 : 3 ≤ (L i).verts.length := by
        have hpos := (L i).length_pos
        have hne_sf : (L i).start ≠ (L i).finish := by
          rw [← ha, ← hb]; intro heq; have := congrArg Fin.val heq; dsimp [encA, encB] at this; omega
        have hge2 : 2 ≤ (L i).verts.length := by
          by_contra hlt; have h1 : (L i).verts.length = 1 := by omega
          apply hne_sf; simp only [DWalk.start, DWalk.finish]; congr 1; omega
        by_contra hlt
        have h2 : (L i).verts.length = 2 := by omega
        have hst := (L i).hstep 0 (by omega)
        have h0 : (L i).verts[0]'(by omega) = encA a := ha.symm
        have h1 : (L i).verts[1]'(by omega) = encB b := by
          have : (L i).verts[1]'(by omega) = (L i).finish := by
            simp only [DWalk.finish]; congr 1; omega
          exact this.trans hb.symm
        rw [h0, h1] at hst
        rcases hst with ⟨hx, _, _⟩ | ⟨_, hy, _, _⟩ | ⟨hx, _, _, _⟩
        · dsimp [encA] at hx; omega
        · dsimp [encB] at hy; omega
        · dsimp [encA] at hx; omega
      -- Every internal vertex (1 ≤ k ≤ length - 2) has val < V!
      have hint_lt : ∀ k (hk : 1 ≤ k) (hk2 : k + 1 < (L i).verts.length),
          ((L i).verts[k]'(by omega)).val < V := by
        intro k hk hk2
        have hprev := (L i).hstep (k - 1) (by omega)
        have heq : k - 1 + 1 = k := by omega
        simp only [heq] at hprev
        rcases hprev with ⟨_, hy, _⟩ | ⟨_, hy, _, _⟩ | ⟨_, b', hy, _⟩
        · exact hy
        · exact hy
        · exfalso
          have hnext := (L i).hstep k hk2
          rw [hy] at hnext
          rcases hnext with ⟨hx, _, _⟩ | ⟨a', _, hx, _⟩ | ⟨hx, _, _, _⟩
          · dsimp [encB] at hx; omega
          · have := congrArg Fin.val hx; dsimp [encA, encB] at this; omega
          · dsimp [encB] at hx; omega
      let mid := (L i).subwalk 1 ((L i).verts.length - 2) (by omega) (by omega)
      have hmid_len : mid.verts.length = (L i).verts.length - 2 := by
        rw [DWalk.subwalk_length]; omega
      have hmid_get : ∀ k (hk : k < mid.verts.length),
          mid.verts[k]'hk = (L i).verts[k + 1]'(by omega) := by
        intro k hk
        simp only [mid, DWalk.subwalk, List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hmid_lt : ∀ k (hk : k < mid.verts.length), (mid.verts[k]'hk).val < V := fun k hk => by
        rw [hmid_get k hk]; exact hint_lt (k + 1) (by omega) (by omega)
      let p : DWalk H := {
        verts := (List.range mid.verts.length).map fun k =>
          if hk : k < mid.verts.length then ⟨(mid.verts[k]'hk).val, hmid_lt k hk⟩ else ⟨0, by
            have := hmid_lt 0 mid.length_pos; omega⟩
        hne := by
          intro hnil; have := congrArg List.length hnil
          simp only [List.length_map, List.length_range, List.length_nil] at this
          have := mid.length_pos; omega
        hstep := fun k hk => by
          simp only [List.length_map, List.length_range] at hk
          have hk0 : k < mid.verts.length := by omega
          simp only [List.getElem_map, List.getElem_range, hk0, hk, ↓reduceDIte]
          have hst := mid.hstep k hk
          have h1 := hmid_lt k hk0
          have h2 := hmid_lt (k + 1) hk
          rcases hst with ⟨hx, hy, hH⟩ | ⟨a', _, hx, _⟩ | ⟨_, b', hy, _⟩
          · exact hH
          · have := congrArg Fin.val hx; dsimp [encA] at this; omega
          · have := congrArg Fin.val hy; dsimp [encB] at this; omega
      }
      have hp_simp : p.isSimple := by
        have hmid_nd : mid.verts.Nodup := DWalk.subwalk_isSimple _ (hL1 i).1 _ _ _ _
        rw [DWalk.isSimple, List.nodup_iff_injective_getElem]
        intro k₁ k₂ heq
        have hk1 : k₁.val < mid.verts.length := by simpa [p] using k₁.isLt
        have hk2 : k₂.val < mid.verts.length := by simpa [p] using k₂.isLt
        simp only [p, List.getElem_map, List.getElem_range, hk1, hk2, ↓reduceDIte] at heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have heqm : mid.verts[k₁.val]'hk1 = mid.verts[k₂.val]'hk2 := Fin.ext hval
        have hidx := (List.Nodup.getElem_inj_iff hmid_nd).mp heqm
        exact Fin.ext hidx
      have hp_start : p.start ∈ X a := by
        have hst := (L i).hstep 0 (by omega)
        have h0 : (L i).verts[0]'(by omega) = encA a := ha.symm
        rw [h0] at hst
        rcases hst with ⟨hx, _, _⟩ | ⟨a', hy, hxa, hmem⟩ | ⟨hx, _, _, _⟩
        · dsimp [encA] at hx; omega
        · have ha' : a = a' := Fin.ext (by have := congrArg Fin.val hxa; dsimp [encA] at this; omega)
          subst ha'
          have hpeq : p.start = ⟨((L i).verts[1]'(by omega)).val, hy⟩ := by
            ext; simp only [p, DWalk.start, List.getElem_map, List.getElem_range, mid.length_pos, ↓reduceDIte]
            exact congrArg Fin.val (hmid_get 0 mid.length_pos)
          rwa [hpeq]
        · dsimp [encA] at hx; omega
      have hp_fin : p.finish ∈ Y b := by
        have hst := (L i).hstep ((L i).verts.length - 2) (by omega)
        have hlast_eq : (L i).verts.length - 2 + 1 = (L i).verts.length - 1 := by omega
        have h1 : (L i).verts[(L i).verts.length - 2 + 1]'(by omega) = encB b := by
          have : (L i).verts[(L i).verts.length - 2 + 1]'(by omega) = (L i).finish := by
            simp only [DWalk.finish]; congr 1
          exact this.trans hb.symm
        rw [h1] at hst
        rcases hst with ⟨_, hy, _⟩ | ⟨_, hy, _, _⟩ | ⟨hx, b', hyb, hmem⟩
        · dsimp [encB] at hy; omega
        · dsimp [encB] at hy; omega
        · have hb' : b = b' := Fin.ext (by have := congrArg Fin.val hyb; dsimp [encB] at this; omega)
          subst hb'
          have hpeq : p.finish = ⟨((L i).verts[(L i).verts.length - 2]'(by omega)).val, hx⟩ := by
            ext
            have hmpos : mid.verts.length - 1 < mid.verts.length := by omega
            simp only [p, DWalk.finish, List.length_map, List.length_range,
              List.getElem_map, List.getElem_range, hmpos, ↓reduceDIte]
            have hg := hmid_get (mid.verts.length - 1) hmpos
            have heq : mid.verts.length - 1 + 1 = (L i).verts.length - 2 := by omega
            simpa [heq] using congrArg Fin.val hg
          rwa [hpeq]
      have hp_vset : ∀ v ∈ p.vset, encV v ∈ (L i).vset := by
        intro v hv
        rw [DWalk.mem_vset_iff] at hv
        simp only [p, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨k, hk, rfl⟩
        simp only [hk, ↓reduceDIte]
        have heq : encV ⟨(mid.verts[k]'hk).val, hmid_lt k hk⟩ = mid.verts[k]'hk := Fin.ext rfl
        rw [heq]
        exact DWalk.subwalk_vset_subset _ _ _ _ _ (mid.getElem_mem_vset k hk)
      exact ⟨p, a, b, hp_simp, hp_start, hp_fin, ha.symm, hb.symm, hp_vset⟩
    choose P hPos hNeg hPsimp hPst hPfn hLst hLfn hPvset using hstrip
    refine ⟨P, hPos, hNeg, ?_, ?_, fun i => ⟨hPsimp i, hPst i, hPfn i⟩, ?_⟩
    · intro i j heq; by_contra hne
      exact Finset.disjoint_left.mp (hL2 i j hne) (L i).start_mem
        (by rw [hLst i, heq, ← hLst j]; exact (L j).start_mem)
    · intro i j heq; by_contra hne
      exact Finset.disjoint_left.mp (hL2 i j hne) (L i).finish_mem
        (by rw [hLfn i, heq, ← hLfn j]; exact (L j).finish_mem)
    · intro i j hne
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact Finset.disjoint_left.mp (hL2 i j hne) (hPvset i v hvi) (hPvset j v hvj)
  · right
    let B1 : Finset (Fin m₁) := Finset.univ.filter fun a => encA a ∈ W
    let B2 : Finset (Fin m₂) := Finset.univ.filter fun b => encB b ∈ W
    let S : Finset (Fin V) := Finset.univ.filter fun v => encV v ∈ W
    have hcard : B1.card + B2.card + S.card ≤ W.card := by
      let W1 := B1.image encA
      let W2 := B2.image encB
      let W3 := S.image encV
      have hd12 : Disjoint W1 W2 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
        have := congrArg Fin.val h; dsimp [encA, encB] at this; omega
      have hd12_3 : Disjoint (W1 ∪ W2) W3 := by
        rw [Finset.disjoint_left]; intro x h12 h3
        rcases Finset.mem_image.mp h3 with ⟨v, _, rfl⟩
        rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, _, h⟩
          have := congrArg Fin.val h; dsimp [encA, encV] at this; omega
        · rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
          have := congrArg Fin.val h; dsimp [encB, encV] at this; omega
      have hsub : W1 ∪ W2 ∪ W3 ⊆ W := by
        intro x hx
        rcases Finset.mem_union.mp hx with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩; exact (Finset.mem_filter.mp ha).2
          · rcases Finset.mem_image.mp h2 with ⟨b, hb, rfl⟩; exact (Finset.mem_filter.mp hb).2
        · rcases Finset.mem_image.mp h3 with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
      have h1 : W1.card = B1.card := Finset.card_image_of_injective _ (fun a₁ a₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [encA] at this; omega))
      have h2 : W2.card = B2.card := Finset.card_image_of_injective _ (fun b₁ b₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [encB] at this; omega))
      have h3 : W3.card = S.card := Finset.card_image_of_injective _ (fun v₁ v₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [encV] at this; omega))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, h1, h2, h3] at hle
      exact hle
    refine ⟨B1, B2, S, by omega, fun a ha b hb w hws hwf => ?_⟩
    -- Lift w to M and prepend encA a, append encB b
    let wM : DWalk M := {
      verts := encA a :: (w.verts.map encV ++ [encB b])
      hne := by simp
      hstep := fun k hk => by
        simp only [List.length_cons, List.length_append, List.length_map, List.length_nil] at hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_append_left (by rw [List.length_map]; exact w.length_pos), List.getElem_map]
          exact Or.inr (Or.inl ⟨a, w.start.isLt, rfl, hws⟩)
        | succ k =>
          simp only [List.getElem_cons_succ]
          by_cases hkl : k + 1 = w.verts.length
          · have h1 : (w.verts.map encV ++ [encB b])[k]'(by simp; omega) = encV w.finish := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map]
              congr 1; simp only [DWalk.finish]; congr 1; omega
            have h2 : (w.verts.map encV ++ [encB b])[k + 1]'(by simp; omega) = encB b := by
              rw [List.getElem_append_right (by simp; omega)]; simp [hkl]
            rw [h1, h2]
            exact Or.inr (Or.inr ⟨w.finish.isLt, b, rfl, hwf⟩)
          · have h1 : (w.verts.map encV ++ [encB b])[k]'(by simp; omega) = encV (w.verts[k]'(by omega)) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map]
            have h2 : (w.verts.map encV ++ [encB b])[k + 1]'(by simp; omega) = encV (w.verts[k + 1]'(by omega)) := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_map]
            rw [h1, h2]
            exact Or.inl ⟨(w.verts[k]'(by omega)).isLt, (w.verts[k + 1]'(by omega)).isLt, w.hstep k (by omega)⟩
    }
    have hwM_st : wM.start ∈ Ssrc := Finset.mem_image_of_mem encA (Finset.mem_univ a)
    have hwM_fn : wM.finish ∈ Tsnk := by
      have hfin : wM.finish = encB b := by
        have hlen : wM.verts.length - 1 = w.verts.length + 1 := by simp [wM]
        simp only [DWalk.finish]
        have hget : wM.verts[wM.verts.length - 1]'(Nat.sub_lt wM.length_pos Nat.one_pos) =
            (encA a :: (w.verts.map encV ++ [encB b]))[w.verts.length + 1]'(by simp) := by
          congr 1
        rw [hget, List.getElem_cons_succ, List.getElem_append_right (by simp)]; simp
      rw [hfin]; exact Finset.mem_image_of_mem encB (Finset.mem_univ b)
    rcases hWsep wM hwM_st hwM_fn with ⟨x, hx⟩
    rw [Finset.mem_inter, DWalk.mem_vset_iff] at hx
    rcases hx with ⟨hxw, hxW⟩
    simp only [wM, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hxw
    rcases hxw with h1 | (⟨v, hv, h2⟩ | h3)
    · exact (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hxW⟩)).elim
    · exact ⟨v, Finset.mem_inter.mpr ⟨(w.mem_vset_iff v).mpr hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm ▸ hxW⟩⟩⟩
    · exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3 ▸ hxW⟩)).elim

/-! #### Part C: Helpers and Theorem 6.1 -/

private def bagPlus {n m : ℕ} {G : Digraph n} (B : StrongBramble G m) (c : Fin n → Bool)
    (i : Fin m) : Finset (Fin (2 * n)) :=
  (B.bag i).verts.image fun v => dcEnc v (c v)

private def bagMinus {n m : ℕ} {G : Digraph n} (B : StrongBramble G m) (c : Fin n → Bool)
    (i : Fin m) : Finset (Fin (2 * n)) :=
  (B.bag i).verts.image fun v => dcEnc v !(c v)

private theorem bagPlus_bagMinus_disjoint {n m : ℕ} {G : Digraph n} (B : StrongBramble G m)
    (c : Fin n → Bool) (i j : Fin m) : Disjoint (bagPlus B c i) (bagMinus B c j) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v, _, heq⟩
  rcases dcEnc_injective heq with ⟨rfl, hbit⟩
  cases hcv : c v <;> simp_all

private theorem lift_walk_in_bag {n m : ℕ} {G : Digraph n} (B : StrongBramble G m)
    (c : Fin n → Bool) (hc : ∀ u v, (Subdigraph.biUnion Finset.univ B.bag).adj u v → c u ≠ c v)
    (flip : Bool) (i : Fin m) {u v : Fin n} (hu : u ∈ (B.bag i).verts) (hv : v ∈ (B.bag i).verts) :
    ∃ w : DWalk (doubleCover G),
      w.start = dcEnc u (xor (c u) flip) ∧
      w.finish = dcEnc v (xor (c v) flip) ∧
      w.vset ⊆ (B.bag i).verts.image (fun z => dcEnc z (xor (c z) flip)) := by
  rcases (B.hSC i).2 u hu v hv with ⟨w, hws, hwf⟩
  have hpar : ∀ idx (hidx : idx < w.verts.length),
      xor (c (w.verts[idx]'hidx)) flip = xor (xor (c u) flip) (idx % 2 == 1) := by
    intro idx
    induction idx with
    | zero => intro _; simp [DWalk.start] at hws; rw [hws]; simp
    | succ idx ih =>
      intro hidx
      have hlt : idx < w.verts.length := by omega
      have hne := hc _ _ ⟨i, Finset.mem_univ i, w.hstep idx hidx⟩
      have ihk := ih hlt
      cases flip <;> cases h0 : c u <;> cases h1 : c (w.verts[idx + 1]'hidx) <;>
        cases h2 : c (w.verts[idx]'hlt) <;>
        (have : idx % 2 = 0 ∨ idx % 2 = 1 := by omega) <;>
        rcases this with h | h <;> simp_all [Nat.add_mod]
  let wG : DWalk G := DWalk.mapMono (G₁ := (B.bag i).toDigraph) (G₂ := G)
    (fun _ _ h => (B.bag i).hadj_sub _ _ h) w
  let wd := dcLiftWalk wG (xor (c u) flip)
  refine ⟨wd, ?_, ?_, ?_⟩
  · rw [dcLiftWalk_start, DWalk.mapMono_start, hws]
  · rw [dcLiftWalk_finish, DWalk.mapMono_finish, DWalk.mapMono_len, hwf]
    have hfl := hpar (w.verts.length - 1) (Nat.sub_lt w.length_pos Nat.one_pos)
    have hvf : w.verts[w.verts.length - 1]'(Nat.sub_lt w.length_pos Nat.one_pos) = v := hwf
    rw [hvf] at hfl
    dsimp [DWalk.len]; rw [← hfl]
  · intro z hz
    rw [DWalk.mem_vset_iff] at hz
    simp only [wd, dcLiftWalk, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨idx, hidx, rfl⟩
    have hidx' : idx < w.verts.length := by simpa [wG] using hidx
    simp only [hidx, ↓reduceDIte]
    have hget : wG.verts[idx]'hidx = w.verts[idx]'hidx' := rfl
    have hbit := hpar idx hidx'
    rw [hget, ← hbit]
    apply Finset.mem_image_of_mem
    by_cases h1 : w.verts.length = 1
    · have : idx = 0 := by omega
      subst this; have : w.verts[0]'hidx' = u := hws; rw [this]; exact hu
    · by_cases hkl : idx + 1 < w.verts.length
      · exact ((B.bag i).hadj_mem _ _ (w.hstep idx hkl)).1
      · have hst := ((B.bag i).hadj_mem _ _ (w.hstep (idx - 1) (by omega))).2
        have heq : idx - 1 + 1 = idx := by omega
        simpa [heq] using hst

/-- Phase 1 + `ℬ`-minimal shortening: extracts `18 * k` pairwise vertex-disjoint simple paths in
`doubleCover G` between disjoint subfamilies `hP(i), hN(i)` with no internal vertex in `B_rem±`. -/
private theorem phase1_bmin {n k : ℕ} {G : Digraph n} (_hk : 1 ≤ k)
    (B : StrongBramble G (72 * k)) (hBcong : B.congestionLe 2) (c : Fin n → Bool)
    (hdag : ∀ Y : Finset (Fin n), Y.card < 18 * k →
      ∃ C ∈ nonBipComps G Y,
        ∀ i : Fin (72 * k), Disjoint (B.bag i).verts Y → (B.bag i).verts ⊆ C) :
    ∃ (P : Fin (18 * k) → DWalk (doubleCover G)) (hP hN : Fin (18 * k) → Fin (72 * k)),
      Function.Injective hP ∧ Function.Injective hN ∧ (∀ i j, hP i ≠ hN j) ∧
      (∀ i, (P i).isSimple ∧ (P i).start ∈ bagPlus B c (hP i) ∧ (P i).finish ∈ bagMinus B c (hN i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vset (P j).vset) ∧
      (∀ i : Fin (18 * k), ∀ idx : ℕ, 0 < idx → ∀ hidx : idx < (P i).len,
        ∀ b : Fin (72 * k), b ∉ Finset.univ.image hP ∪ Finset.univ.image hN →
          (P i).verts[idx]'(by have := (P i).length_eq; omega) ∉ bagPlus B c b ∧
          (P i).verts[idx]'(by have := (P i).length_eq; omega) ∉ bagMinus B c b) := by
  let D := doubleCover G
  let BA (a : Fin (36 * k)) : Fin (72 * k) := ⟨a.val, by omega⟩
  let BB (b : Fin (36 * k)) : Fin (72 * k) := ⟨36 * k + b.val, by omega⟩
  have hphase1 : ∃ (P : Fin (18 * k) → DWalk D) (hP hN : Fin (18 * k) → Fin (72 * k)),
      Function.Injective hP ∧ Function.Injective hN ∧ (∀ i j, hP i ≠ hN j) ∧
      (∀ i, (P i).isSimple ∧ (P i).start ∈ bagPlus B c (hP i) ∧ (P i).finish ∈ bagMinus B c (hN i)) ∧
      (∀ i j, i ≠ j → Disjoint (P i).vset (P j).vset) := by
    rcases bag_menger D (fun a => bagPlus B c (BA a)) (fun b => bagMinus B c (BB b)) (18 * k) with
      ⟨P, hP0, hN0, hP0inj, hN0inj, hPprop, hPdisj⟩ | ⟨B1, B2, S, hcard, hblock⟩
    · refine ⟨P, fun i => BA (hP0 i), fun i => BB (hN0 i),
        fun i j h => hP0inj (Fin.ext (by simpa [BA] using congrArg Fin.val h)),
        fun i j h => hN0inj (Fin.ext (by have := congrArg Fin.val h; dsimp [BB] at this; omega)),
        fun i j h => by have := congrArg Fin.val h; dsimp [BA, BB] at this; omega,
        hPprop, hPdisj⟩
    · exfalso
      let Y : Finset (Fin n) := S.image dcProj
      have hYcard : Y.card < 18 * k := lt_of_le_of_lt Finset.card_image_le (by omega)
      have hhitY_le : (Finset.univ.filter fun i : Fin (72 * k) => ¬ Disjoint (B.bag i).verts Y).card ≤ 2 * S.card := by
        have hsub : (Finset.univ.filter fun i : Fin (72 * k) => ¬ Disjoint (B.bag i).verts Y) ⊆
            Y.biUnion (fun y => Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts) := by
          intro i hi
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨y, hyi, hyY⟩
          exact Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
        calc _ ≤ (Y.biUnion fun y => Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ y ∈ Y, (Finset.univ.filter fun i : Fin (72 * k) => y ∈ (B.bag i).verts).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ Y, 2 := Finset.sum_le_sum fun y _ => hBcong y
          _ = 2 * Y.card := by simp [Nat.mul_comm]
          _ ≤ 2 * S.card := Nat.mul_le_mul_left 2 Finset.card_image_le
      have hexA : ∃ a : Fin (36 * k), a ∉ B1 ∧ Disjoint (B.bag (BA a)).verts Y := by
        let badA := B1 ∪ Finset.univ.filter (fun a : Fin (36 * k) => ¬ Disjoint (B.bag (BA a)).verts Y)
        have hbadA_le : badA.card < 36 * k := by
          have hf_le : (Finset.univ.filter fun a : Fin (36 * k) => ¬ Disjoint (B.bag (BA a)).verts Y).card ≤ 2 * S.card := by
            refine le_trans ?_ hhitY_le
            refine Finset.card_le_card_of_injOn BA ?_ (fun a₁ _ a₂ _ h =>
              Fin.ext (by simpa [BA] using congrArg Fin.val h))
            intro a ha
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2⟩)
          have hu := Finset.card_union_le B1 (Finset.univ.filter fun a : Fin (36 * k) => ¬ Disjoint (B.bag (BA a)).verts Y)
          dsimp [badA]; omega
        have hne : (Finset.univ \ badA).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
        rcases hne with ⟨a, ha⟩
        have hnot := (Finset.mem_sdiff.mp ha).2
        refine ⟨a, fun h => hnot (Finset.mem_union_left _ h), ?_⟩
        by_contra hnd
        exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩))
      have hexB : ∃ b : Fin (36 * k), b ∉ B2 ∧ Disjoint (B.bag (BB b)).verts Y := by
        let badB := B2 ∪ Finset.univ.filter (fun b : Fin (36 * k) => ¬ Disjoint (B.bag (BB b)).verts Y)
        have hbadB_le : badB.card < 36 * k := by
          have hf_le : (Finset.univ.filter fun b : Fin (36 * k) => ¬ Disjoint (B.bag (BB b)).verts Y).card ≤ 2 * S.card := by
            refine le_trans ?_ hhitY_le
            refine Finset.card_le_card_of_injOn BB ?_ (fun b₁ _ b₂ _ h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp [BB] at this; omega))
            intro b hb
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2⟩)
          have hu := Finset.card_union_le B2 (Finset.univ.filter fun b : Fin (36 * k) => ¬ Disjoint (B.bag (BB b)).verts Y)
          dsimp [badB]; omega
        have hne : (Finset.univ \ badB).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
        rcases hne with ⟨b, hb⟩
        have hnot := (Finset.mem_sdiff.mp hb).2
        refine ⟨b, fun h => hnot (Finset.mem_union_left _ h), ?_⟩
        by_contra hnd
        exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩))
      rcases hexA with ⟨a, haB1, haY⟩
      rcases hexB with ⟨b, hbB2, hbY⟩
      rcases hdag Y hYcard with ⟨C, hCmem, hCcov⟩
      rcases (B.hSC (BA a)).1 with ⟨u, hu⟩
      rcases (B.hSC (BB b)).1 with ⟨v, hv⟩
      rcases nonBip_strongComp_dc_reach hCmem (hCcov (BA a) haY hu) (hCcov (BB b) hbY hv) (c u) (!(c v)) with
        ⟨w, hws, hwf, hwC⟩
      rcases hblock a haB1 b hbB2 w (hws.symm ▸ Finset.mem_image_of_mem _ hu)
          (hwf.symm ▸ Finset.mem_image_of_mem _ hv) with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      have hprojC : dcProj x ∈ C := hwC x hx.1
      have hprojY : dcProj x ∈ Y := Finset.mem_image_of_mem dcProj hx.2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hCmem).1 with ⟨v0, _, hv0eq⟩
      rw [← hv0eq] at hprojC
      exact (Finset.mem_sdiff.mp (strongComp_subset_sdiff G Y v0 hprojC)).2 hprojY
  suffices hrec : ∀ L : ℕ,
      ∀ (P : Fin (18 * k) → DWalk D) (hP hN : Fin (18 * k) → Fin (72 * k)),
        ∑ i : Fin (18 * k), (P i).len ≤ L →
        Function.Injective hP → Function.Injective hN → (∀ i j, hP i ≠ hN j) →
        (∀ i, (P i).isSimple ∧ (P i).start ∈ bagPlus B c (hP i) ∧ (P i).finish ∈ bagMinus B c (hN i)) →
        (∀ i j, i ≠ j → Disjoint (P i).vset (P j).vset) →
        ∃ (P' : Fin (18 * k) → DWalk D) (hP' hN' : Fin (18 * k) → Fin (72 * k)),
          Function.Injective hP' ∧ Function.Injective hN' ∧ (∀ i j, hP' i ≠ hN' j) ∧
          (∀ i, (P' i).isSimple ∧ (P' i).start ∈ bagPlus B c (hP' i) ∧ (P' i).finish ∈ bagMinus B c (hN' i)) ∧
          (∀ i j, i ≠ j → Disjoint (P' i).vset (P' j).vset) ∧
          (∀ i : Fin (18 * k), ∀ idx : ℕ, 0 < idx → ∀ hidx : idx < (P' i).len,
            ∀ b : Fin (72 * k), b ∉ Finset.univ.image hP' ∪ Finset.univ.image hN' →
              (P' i).verts[idx]'(by have := (P' i).length_eq; omega) ∉ bagPlus B c b ∧
              (P' i).verts[idx]'(by have := (P' i).length_eq; omega) ∉ bagMinus B c b) by
    rcases hphase1 with ⟨P, hP, hN, h1, h2, h3, h4, h5⟩
    exact hrec (∑ i, (P i).len) P hP hN le_rfl h1 h2 h3 h4 h5
  intro L
  induction L with
  | zero =>
    intro P hP hN hsum h1 h2 h3 h4 h5
    refine ⟨P, hP, hN, h1, h2, h3, h4, h5, fun i idx hpos hlt => ?_⟩
    have hle0 : (P i).len ≤ 0 :=
      le_trans (Finset.single_le_sum (f := fun j => (P j).len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
    omega
  | succ L ih =>
    intro P hP hN hsum h1 h2 h3 h4 h5
    by_cases hgood : ∀ i : Fin (18 * k), ∀ idx : ℕ, 0 < idx → ∀ hidx : idx < (P i).len,
        ∀ b : Fin (72 * k), b ∉ Finset.univ.image hP ∪ Finset.univ.image hN →
          (P i).verts[idx]'(by have := (P i).length_eq; omega) ∉ bagPlus B c b ∧
          (P i).verts[idx]'(by have := (P i).length_eq; omega) ∉ bagMinus B c b
    · exact ⟨P, hP, hN, h1, h2, h3, h4, h5, hgood⟩
    · push Not at hgood
      rcases hgood with ⟨i0, idx, hpos, hlt, b, hbRem, hhit⟩
      have hbP : ∀ j, hP j ≠ b := fun j heq =>
        hbRem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩))
      have hbN : ∀ j, hN j ≠ b := fun j heq =>
        hbRem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩))
      have hlen_eq := (P i0).length_eq
      by_cases hhitP : (P i0).verts[idx]'(by omega) ∈ bagPlus B c b
      · let Psuf := (P i0).subwalk idx (P i0).len (le_of_lt hlt) (by omega)
        let P' : Fin (18 * k) → DWalk D := fun i => if i = i0 then Psuf else P i
        let hP' : Fin (18 * k) → Fin (72 * k) := fun i => if i = i0 then b else hP i
        have hsum' : ∑ i : Fin (18 * k), (P' i).len ≤ L := by
          have hPsuf_lt : Psuf.len < (P i0).len := by rw [DWalk.subwalk_len]; omega
          have h1s := Finset.add_sum_erase Finset.univ (fun i => (P i).len) (Finset.mem_univ i0)
          have h2s := Finset.add_sum_erase Finset.univ (fun i => (P' i).len) (Finset.mem_univ i0)
          have hPi0 : (P' i0).len = Psuf.len := by simp [P']
          have hrest : ∑ i ∈ Finset.univ.erase i0, (P' i).len = ∑ i ∈ Finset.univ.erase i0, (P i).len :=
            Finset.sum_congr rfl fun i hi => by simp [P', (Finset.mem_erase.mp hi).1]
          rw [hPi0, hrest] at h2s; omega
        refine ih P' hP' hN hsum' ?_ h2 ?_ ?_ ?_
        · intro a₁ a₂ heq; dsimp [hP'] at heq
          split_ifs at heq with ha1 ha2 ha2
          · exact ha1.trans ha2.symm
          · exact (hbP a₂ heq.symm).elim
          · exact (hbP a₁ heq).elim
          · exact h1 heq
        · intro a₁ a₂; dsimp [hP']
          split_ifs
          · exact (hbN a₂).symm
          · exact h3 a₁ a₂
        · intro i; dsimp [P', hP']
          split_ifs with hi
          · subst hi
            refine ⟨DWalk.subwalk_isSimple _ (h4 i).1 _ _ _ _, ?_, ?_⟩
            · rw [DWalk.subwalk_start]; exact hhitP
            · rw [DWalk.subwalk_finish]; exact (h4 i).2.2
          · exact h4 i
        · intro i j hne; dsimp [P']
          split_ifs with hi hj hj
          · exact (hne (hi.trans hj.symm)).elim
          · subst hi; exact Finset.disjoint_of_subset_left (DWalk.subwalk_vset_subset _ _ _ _ _) (h5 i j hne)
          · subst hj; exact Finset.disjoint_of_subset_right (DWalk.subwalk_vset_subset _ _ _ _ _) (h5 i j hne)
          · exact h5 i j hne
      · have hhitM : (P i0).verts[idx]'(by omega) ∈ bagMinus B c b := hhit hhitP
        let Ppre := (P i0).subwalk 0 idx (Nat.zero_le idx) (by omega)
        let P' : Fin (18 * k) → DWalk D := fun i => if i = i0 then Ppre else P i
        let hN' : Fin (18 * k) → Fin (72 * k) := fun i => if i = i0 then b else hN i
        have hsum' : ∑ i : Fin (18 * k), (P' i).len ≤ L := by
          have hPpre_lt : Ppre.len < (P i0).len := by rw [DWalk.subwalk_len]; omega
          have h1s := Finset.add_sum_erase Finset.univ (fun i => (P i).len) (Finset.mem_univ i0)
          have h2s := Finset.add_sum_erase Finset.univ (fun i => (P' i).len) (Finset.mem_univ i0)
          have hPi0 : (P' i0).len = Ppre.len := by simp [P']
          have hrest : ∑ i ∈ Finset.univ.erase i0, (P' i).len = ∑ i ∈ Finset.univ.erase i0, (P i).len :=
            Finset.sum_congr rfl fun i hi => by simp [P', (Finset.mem_erase.mp hi).1]
          rw [hPi0, hrest] at h2s; omega
        refine ih P' hP hN' hsum' h1 ?_ ?_ ?_ ?_
        · intro a₁ a₂ heq; dsimp [hN'] at heq
          split_ifs at heq with ha1 ha2 ha2
          · exact ha1.trans ha2.symm
          · exact (hbN a₂ heq.symm).elim
          · exact (hbN a₁ heq).elim
          · exact h2 heq
        · intro a₁ a₂; dsimp [hN']
          split_ifs
          · exact hbP a₁
          · exact h3 a₁ a₂
        · intro i; dsimp [P', hN']
          split_ifs with hi
          · subst hi
            refine ⟨DWalk.subwalk_isSimple _ (h4 i).1 _ _ _ _, ?_, ?_⟩
            · rw [DWalk.subwalk_start]; exact (h4 i).2.1
            · rw [DWalk.subwalk_finish]; exact hhitM
          · exact h4 i
        · intro i j hne; dsimp [P']
          split_ifs with hi hj hj
          · exact (hne (hi.trans hj.symm)).elim
          · subst hi; exact Finset.disjoint_of_subset_left (DWalk.subwalk_vset_subset _ _ _ _ _) (h5 i j hne)
          · subst hj; exact Finset.disjoint_of_subset_right (DWalk.subwalk_vset_subset _ _ _ _ _) (h5 i j hne)
          · exact h5 i j hne

private theorem odd_of_xor_flip (a b : Bool) (p q : ℕ)
    (h1 : (!b) = xor a (p % 2 == 1)) (h2 : a = xor b (q % 2 == 1)) : (p + q) % 2 = 1 := by
  have hp : p % 2 = 0 ∨ p % 2 = 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  cases a <;> cases b <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    (rw [hp] at h1; rw [hq] at h2; first | omega | (exfalso; revert h1 h2; decide))

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

/-- **Theorem 6.1 (Bipartite Linked Congestion-2 Strong Bramble Forces `k` Half-Integral Odd Cycles):**
If `k ≥ 1`, `B` is a congestion-`≤ 2` strong bramble of size `72 * k` whose union `U` admits a
proper `2`-coloring `c`, and `B` satisfies `(†_{18k})`, then `HasHalfIntegralPacking G k`. -/
theorem bipartite_bramble_to_packing {n k : ℕ} {G : Digraph n} (hk : 1 ≤ k)
    (B : StrongBramble G (72 * k)) (hBcong : B.congestionLe 2)
    (c : Fin n → Bool)
    (hc : ∀ u v, (Subdigraph.biUnion Finset.univ B.bag).adj u v → c u ≠ c v)
    (hdag : ∀ Y : Finset (Fin n), Y.card < 18 * k →
      ∃ C ∈ nonBipComps G Y,
        ∀ i : Fin (72 * k), Disjoint (B.bag i).verts Y → (B.bag i).verts ⊆ C) :
    HasHalfIntegralPacking G k := by
  let D := doubleCover G
  let bagP := bagPlus B c
  let bagM := bagMinus B c
  have hPM_disj : ∀ i j : Fin (72 * k), Disjoint (bagP i) (bagM j) := bagPlus_bagMinus_disjoint B c
  have hP_inter : ∀ i j : Fin (72 * k), (bagP i ∩ bagP j).Nonempty := fun i j => by
    rcases B.hInter i j with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact ⟨dcEnc v (c v), Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩⟩
  have hM_inter : ∀ i j : Fin (72 * k), (bagM i ∩ bagM j).Nonempty := fun i j => by
    rcases B.hInter i j with ⟨v, hv⟩
    rw [Finset.mem_inter] at hv
    exact ⟨dcEnc v !(c v), Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩⟩
  have hlift_bagP : ∀ (i : Fin (72 * k)) {x y : Fin (2 * n)}, x ∈ bagP i → y ∈ bagP i →
      ∃ w : DWalk D, w.start = x ∧ w.finish = y ∧ w.vset ⊆ bagP i := by
    intro i x y hx hy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases lift_walk_in_bag B c hc false i hu hv with ⟨w, hws, hwf, hwv⟩
    refine ⟨w, by simpa only [Bool.xor_false] using hws, by simpa only [Bool.xor_false] using hwf,
      by simpa only [Bool.xor_false, bagP, bagPlus] using hwv⟩
  have hlift_bagM : ∀ (i : Fin (72 * k)) {x y : Fin (2 * n)}, x ∈ bagM i → y ∈ bagM i →
      ∃ w : DWalk D, w.start = x ∧ w.finish = y ∧ w.vset ⊆ bagM i := by
    intro i x y hx hy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases lift_walk_in_bag B c hc true i hu hv with ⟨w, hws, hwf, hwv⟩
    refine ⟨w, by simpa only [Bool.xor_true] using hws, by simpa only [Bool.xor_true] using hwf,
      by simpa only [Bool.xor_true, bagM, bagMinus] using hwv⟩
  rcases phase1_bmin hk B hBcong c hdag with
    ⟨P, hP, hN, hPinj, hNinj, hPNdisj, hPprop, hPdisj, hPmin⟩
  -- Pruning D to D'
  let Bstart : Finset (Fin (72 * k)) := Finset.univ.image hP
  let Bend : Finset (Fin (72 * k)) := Finset.univ.image hN
  let Brem : Finset (Fin (72 * k)) := Finset.univ \ (Bstart ∪ Bend)
  have hBstart_card : Bstart.card = 18 * k := by
    rw [Finset.card_image_of_injective _ hPinj, Finset.card_univ, Fintype.card_fin]
  have hBend_card : Bend.card = 18 * k := by
    rw [Finset.card_image_of_injective _ hNinj, Finset.card_univ, Fintype.card_fin]
  have hBse_disj : Disjoint Bstart Bend := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
    exact hPNdisj i j heq.symm
  have hBrem_card : Brem.card = 36 * k := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Bstart ∪ Bend))
    rw [Finset.card_union_of_disjoint hBse_disj, hBstart_card, hBend_card,
      Finset.card_univ, Fintype.card_fin] at h1
    dsimp [Brem]; omega
  let SPlus : Finset (Fin (2 * n)) := Bstart.biUnion bagP
  let EMinus : Finset (Fin (2 * n)) := Bend.biUnion bagM
  let RPlus : Finset (Fin (2 * n)) := Brem.biUnion bagP
  let RMinus : Finset (Fin (2 * n)) := Brem.biUnion bagM
  let D' : Digraph (2 * n) := {
    adj := fun u v => D.adj u v ∧ ¬ (v ∈ RPlus ∧ v ∉ SPlus) ∧ ¬ (u ∈ RMinus ∧ u ∉ EMinus)
    loopless := fun x h => D.loopless x h.1
  }
  -- Claim 6.2: Arc survival in D'
  have hsurv_bagP : ∀ i ∈ Bstart, ∀ u v, D.adj u v → u ∈ bagP i → v ∈ bagP i → D'.adj u v := by
    intro i hi u v huv hu hv
    refine ⟨huv, fun ⟨_, hvnot⟩ => hvnot (Finset.mem_biUnion.mpr ⟨i, hi, hv⟩), fun ⟨huR, _⟩ => ?_⟩
    rcases Finset.mem_biUnion.mp huR with ⟨b, _, hub⟩
    exact Finset.disjoint_left.mp (hPM_disj i b) hu hub
  have hsurv_bagM : ∀ i ∈ Bend, ∀ u v, D.adj u v → u ∈ bagM i → v ∈ bagM i → D'.adj u v := by
    intro i hi u v huv hu hv
    refine ⟨huv, fun ⟨hvR, _⟩ => ?_, fun ⟨_, hunot⟩ => hunot (Finset.mem_biUnion.mpr ⟨i, hi, hu⟩)⟩
    rcases Finset.mem_biUnion.mp hvR with ⟨b, _, hvb⟩
    exact Finset.disjoint_left.mp (hPM_disj b i) hvb hv
  have hsurv_P : ∀ i : Fin (18 * k), ∃ Pi' : DWalk D',
      Pi'.start = (P i).start ∧ Pi'.finish = (P i).finish ∧ Pi'.vset = (P i).vset := by
    intro i
    refine ⟨{
      verts := (P i).verts
      hne := (P i).hne
      hstep := fun idx hidx => by
        refine ⟨(P i).hstep idx hidx, ?_, ?_⟩
        · rintro ⟨hvR, _⟩
          rcases Finset.mem_biUnion.mp hvR with ⟨b, hb, hvb⟩
          have hbNot : b ∉ Bstart ∪ Bend := (Finset.mem_sdiff.mp hb).2
          have hlen := (P i).length_eq
          by_cases hlast : idx + 1 = (P i).len
          · have hfin : (P i).verts[idx + 1]'hidx = (P i).finish := by
              simp only [DWalk.finish]; congr 1
            rw [hfin] at hvb
            exact Finset.disjoint_left.mp (hPM_disj b (hN i)) hvb (hPprop i).2.2
          · exact (hPmin i (idx + 1) (by omega) (by omega) b hbNot).1 hvb
        · rintro ⟨huR, _⟩
          rcases Finset.mem_biUnion.mp huR with ⟨b, hb, hub⟩
          have hbNot : b ∉ Bstart ∪ Bend := (Finset.mem_sdiff.mp hb).2
          have hlen := (P i).length_eq
          by_cases hzero : idx = 0
          · have hst : (P i).verts[idx]'(by omega) = (P i).start := by
              subst hzero; rfl
            rw [hst] at hub
            exact Finset.disjoint_left.mp (hPM_disj (hP i) b) (hPprop i).2.1 hub
          · exact (hPmin i idx (by omega) (by omega) b hbNot).2 hub
    }, rfl, rfl, rfl⟩
  choose P' hP'st hP'fn hP'vset using hsurv_P
  -- Phase 2: Extract 6k disjoint paths in D' between bags of Brem!
  let eRem : Fin (36 * k) ≃ Brem := (Fintype.equivFinOfCardEq (by simp [hBrem_card])).symm
  have hphase2 : ∃ (Q : Fin (6 * k) → DWalk D') (gP gN : Fin (6 * k) → Fin (36 * k)),
      Function.Injective gP ∧ Function.Injective gN ∧
      (∀ i, (Q i).isSimple ∧ (Q i).start ∈ bagP (eRem (gP i)).val ∧ (Q i).finish ∈ bagM (eRem (gN i)).val) ∧
      (∀ i j, i ≠ j → Disjoint (Q i).vset (Q j).vset) := by
    rcases bag_menger D' (fun r => bagP (eRem r).val) (fun r => bagM (eRem r).val) (6 * k) with
      hQ | ⟨B1, B2, X', hcard, hblock⟩
    · exact hQ
    · exfalso
      -- 1. Find an untouched path P i0 avoiding X' along P i0, bagP (hP i0), and bagM (hN i0)
      let badP : Finset (Fin (18 * k)) := Finset.univ.filter fun i =>
        ¬ Disjoint (P i).vset X' ∨ ¬ Disjoint (bagP (hP i)) X' ∨ ¬ Disjoint (bagM (hN i)) X'
      have hbadP_le : badP.card ≤ 3 * X'.card := by
        let S1 := Finset.univ.filter fun i : Fin (18 * k) => ¬ Disjoint (P i).vset X'
        let S2 := Finset.univ.filter fun i : Fin (18 * k) => ¬ Disjoint (bagP (hP i)) X'
        let S3 := Finset.univ.filter fun i : Fin (18 * k) => ¬ Disjoint (bagM (hN i)) X'
        have hsub : badP ⊆ S1 ∪ S2 ∪ S3 := by
          intro i hi
          rcases (Finset.mem_filter.mp hi).2 with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
        have hS1_le : S1.card ≤ X'.card := by
          have hpick : ∀ i ∈ S1, ∃ x ∈ X', x ∈ (P i).vset := fun i hi => by
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨x, hx1, hx2⟩
            exact ⟨x, hx2, hx1⟩
          let f : Fin (18 * k) → Fin (2 * n) := fun i => if hi : i ∈ S1 then (hpick i hi).choose else (P i).start
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro i hi
            have hi1 : i ∈ S1 := Finset.mem_coe.mp hi
            simp only [f, hi1, ↓reduceDIte, Finset.mem_coe]; exact (hpick i hi1).choose_spec.1
          · intro i₁ hi₁ i₂ hi₂ heq
            have h1 : i₁ ∈ S1 := Finset.mem_coe.mp hi₁
            have h2 : i₂ ∈ S1 := Finset.mem_coe.mp hi₂
            simp only [f, h1, h2, ↓reduceDIte] at heq
            by_contra hne
            exact Finset.disjoint_left.mp (hPdisj i₁ i₂ hne)
              (hpick i₁ h1).choose_spec.2 (heq ▸ (hpick i₂ h2).choose_spec.2)
        have hS23_le : (S2 ∪ S3).card ≤ 2 * X'.card := by
          -- Every i ∈ S2 ∪ S3 has either hP i or hN i intersecting X'.image dcProj!
          -- Better: map S2 into Bstart hitting X'.image dcProj, and S3 into Bend hitting X'.image dcProj!
          let hitB := (X'.image dcProj).biUnion fun y =>
            Finset.univ.filter fun b : Fin (72 * k) => y ∈ (B.bag b).verts
          have hhitB_le : hitB.card ≤ 2 * X'.card := by
            calc hitB.card ≤ ∑ y ∈ X'.image dcProj, (Finset.univ.filter fun b : Fin (72 * k) => y ∈ (B.bag b).verts).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _y ∈ X'.image dcProj, 2 := Finset.sum_le_sum fun y _ => hBcong y
              _ = 2 * (X'.image dcProj).card := by simp [Nat.mul_comm]
              _ ≤ 2 * X'.card := Nat.mul_le_mul_left 2 Finset.card_image_le
          have hS2_map : S2.image hP ⊆ hitB ∩ Bstart := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨x, hxP, hxX⟩
            rcases Finset.mem_image.mp hxP with ⟨v, hv, rfl⟩
            refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
              Finset.mem_image_of_mem hP (Finset.mem_univ i)⟩
            have : dcProj (dcEnc v (c v)) = v := dcProj_dcEnc v (c v)
            exact this ▸ Finset.mem_image_of_mem dcProj hxX
          have hS3_map : S3.image hN ⊆ hitB ∩ Bend := by
            intro b hb
            rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨x, hxM, hxX⟩
            rcases Finset.mem_image.mp hxM with ⟨v, hv, rfl⟩
            refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
              Finset.mem_image_of_mem hN (Finset.mem_univ i)⟩
            have : dcProj (dcEnc v !(c v)) = v := dcProj_dcEnc v !(c v)
            exact this ▸ Finset.mem_image_of_mem dcProj hxX
          have hS2c : S2.card = (S2.image hP).card := (Finset.card_image_of_injective S2 hPinj).symm
          have hS3c : S3.card = (S3.image hN).card := (Finset.card_image_of_injective S3 hNinj).symm
          have hdisj23 : Disjoint (S2.image hP) (S3.image hN) :=
            Finset.disjoint_of_subset_left (Finset.Subset.trans hS2_map Finset.inter_subset_right)
              (Finset.disjoint_of_subset_right (Finset.Subset.trans hS3_map Finset.inter_subset_right) hBse_disj)
          have hu23 : (S2.image hP ∪ S3.image hN).card ≤ hitB.card :=
            Finset.card_le_card (Finset.union_subset (Finset.Subset.trans hS2_map Finset.inter_subset_left)
              (Finset.Subset.trans hS3_map Finset.inter_subset_left))
          rw [Finset.card_union_of_disjoint hdisj23] at hu23
          have hle_u := Finset.card_union_le S2 S3
          omega
        have h1 : badP.card ≤ S1.card + (S2 ∪ S3).card := by
          have hsub' : badP ⊆ S1 ∪ (S2 ∪ S3) := by
            intro i hi; have := hsub hi; simp only [Finset.mem_union] at this ⊢; tauto
          exact le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _)
        omega
      have hex_i0 : ∃ i0 : Fin (18 * k), i0 ∉ badP := by
        have hne : (Finset.univ \ badP).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
        rcases hne with ⟨i0, hi0⟩
        exact ⟨i0, (Finset.mem_sdiff.mp hi0).2⟩
      rcases hex_i0 with ⟨i0, hi0⟩
      have hi0_P : Disjoint (P i0).vset X' := by
        by_contra h; exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
      have hi0_bagP : Disjoint (bagP (hP i0)) X' := by
        by_contra h; exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩)
      have hi0_bagM : Disjoint (bagM (hN i0)) X' := by
        by_contra h; exact hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr h)⟩)
      -- 2. Find an untouched r* ∈ Fin (36k) outside B1 ∪ B2 whose bag avoids X'.image dcProj
      let hitRem : Finset (Fin (36 * k)) := Finset.univ.filter fun r =>
        ¬ Disjoint (B.bag (eRem r).val).verts (X'.image dcProj)
      have hhitRem_le : hitRem.card ≤ 2 * X'.card := by
        let hitB := (X'.image dcProj).biUnion fun y =>
          Finset.univ.filter fun b : Fin (72 * k) => y ∈ (B.bag b).verts
        have hhitB_le : hitB.card ≤ 2 * X'.card := by
          calc hitB.card ≤ ∑ y ∈ X'.image dcProj, (Finset.univ.filter fun b : Fin (72 * k) => y ∈ (B.bag b).verts).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _y ∈ X'.image dcProj, 2 := Finset.sum_le_sum fun y _ => hBcong y
            _ = 2 * (X'.image dcProj).card := by simp [Nat.mul_comm]
            _ ≤ 2 * X'.card := Nat.mul_le_mul_left 2 Finset.card_image_le
        refine le_trans ?_ hhitB_le
        refine Finset.card_le_card_of_injOn (fun r : Fin (36 * k) => (eRem r).val) ?_
          (fun r₁ _ r₂ _ h => eRem.injective (Subtype.ext h))
        intro r hr
        rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2 with ⟨y, hyb, hyX⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩⟩)
      let badR := B1 ∪ B2 ∪ hitRem
      have hbadR_lt : badR.card < 36 * k := by
        have h1 := Finset.card_union_le (B1 ∪ B2) hitRem
        have h2 := Finset.card_union_le B1 B2
        dsimp [badR]; omega
      have hneR : (Finset.univ \ badR).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
      rcases hneR with ⟨rStar, hrStar⟩
      have hrNot : rStar ∉ badR := (Finset.mem_sdiff.mp hrStar).2
      have hrNot1 : rStar ∉ B1 := fun h => hrNot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hrNot2 : rStar ∉ B2 := fun h => hrNot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      -- 3. Bridge x0 ∈ bagP r* ∩ bagP (hP i0) ~> P' i0 ~> y0 ∈ bagM (hN i0) ∩ bagM r* in D' - X'!
      rcases hP_inter (eRem rStar).val (hP i0) with ⟨x0, hx0⟩
      rw [Finset.mem_inter] at hx0
      rcases hM_inter (hN i0) (eRem rStar).val with ⟨y0, hy0⟩
      rw [Finset.mem_inter] at hy0
      rcases hlift_bagP (hP i0) hx0.2 (hPprop i0).2.1 with ⟨wL, hwLs, hwLf, hwLv⟩
      rcases hlift_bagM (hN i0) (hPprop i0).2.2 hy0.1 with ⟨wR, hwRs, hwRf, hwRv⟩
      let wL' : DWalk D' := {
        verts := wL.verts
        hne := wL.hne
        hstep := fun idx hidx => hsurv_bagP (hP i0) (Finset.mem_image_of_mem hP (Finset.mem_univ i0))
          _ _ (wL.hstep idx hidx) (hwLv (wL.getElem_mem_vset idx (by omega)))
          (hwLv (wL.getElem_mem_vset (idx + 1) hidx))
      }
      let wR' : DWalk D' := {
        verts := wR.verts
        hne := wR.hne
        hstep := fun idx hidx => hsurv_bagM (hN i0) (Finset.mem_image_of_mem hN (Finset.mem_univ i0))
          _ _ (wR.hstep idx hidx) (hwRv (wR.getElem_mem_vset idx (by omega)))
          (hwRv (wR.getElem_mem_vset (idx + 1) hidx))
      }
      have hwL'_st : wL'.start = x0 := hwLs
      have hwL'_fn : wL'.finish = (P' i0).start := hwLf.trans (hP'st i0).symm
      have hwR'_st : wR'.start = (P' i0).finish := hwRs.trans (hP'fn i0).symm
      have hwR'_fn : wR'.finish = y0 := hwRf
      have hwL'_v : wL'.vset ⊆ bagP (hP i0) := hwLv
      have hwR'_v : wR'.vset ⊆ bagM (hN i0) := hwRv
      let wAll1 := wL'.append (P' i0) hwL'_fn
      have hwAll1_fn : wAll1.finish = wR'.start := by
        dsimp [wAll1]; rw [DWalk.append_finish]; exact hwR'_st.symm
      let wAll := wAll1.append wR' hwAll1_fn
      have hwAll_st : wAll.start ∈ bagP (eRem rStar).val := by
        dsimp [wAll, wAll1]; rw [DWalk.append_start, DWalk.append_start, hwL'_st]; exact hx0.1
      have hwAll_fn : wAll.finish ∈ bagM (eRem rStar).val := by
        dsimp [wAll]; rw [DWalk.append_finish, hwR'_fn]; exact hy0.2
      rcases hblock rStar hrNot1 rStar hrNot2 wAll hwAll_st hwAll_fn with ⟨z, hz⟩
      dsimp [wAll, wAll1] at hz
      rw [Finset.mem_inter, DWalk.append_vset, DWalk.append_vset, hP'vset i0] at hz
      rcases Finset.mem_union.mp hz.1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.disjoint_left.mp hi0_bagP (hwL'_v h1) hz.2
        · exact Finset.disjoint_left.mp hi0_P h2 hz.2
      · exact Finset.disjoint_left.mp hi0_bagM (hwR'_v h3) hz.2
  rcases hphase2 with ⟨Q, gP, gN, gPinj, gNinj, hQprop, hQdisj⟩
  -- Conflict graph on Fin (6k): max degree ≤ 2 -> greedy independent set of size ≥ 2k ≥ k!
  let CG : UGraph (Fin (6 * k)) := {
    adj := fun i j => i ≠ j ∧ (gP i = gP j ∨ gP i = gN j ∨ gN i = gP j ∨ gN i = gN j)
    symm := fun i j h => ⟨h.1.symm, by
      rcases h.2 with h1 | h2 | h3 | h4
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inr (Or.inl h2.symm))
      · exact Or.inr (Or.inl h3.symm)
      · exact Or.inr (Or.inr (Or.inr h4.symm))⟩
    loopless := fun i h => h.1 rfl
  }
  have hCG_nd : ¬ CG.HasMinDeg 3 := by
    rintro ⟨S, _, ⟨i, hiS⟩, hSdeg⟩
    have hdeg3 := hSdeg i hiS
    let N1 := S.filter fun j => gN j = gP i
    let N2 := S.filter fun j => gP j = gN i
    have hsub : S.filter (fun j => CG.adj i j) ⊆ N1 ∪ N2 := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hne, hor⟩
      rcases hor with h1 | h2 | h3 | h4
      · exact (hne (gPinj h1)).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, h2.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjS, h3.symm⟩)
      · exact (hne (gNinj h4)).elim
    have hN1 : N1.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 =>
      gNinj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hN2 : N2.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 =>
      gPinj ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hdeg_eq : CG.degIn S i = (S.filter fun j => CG.adj i j).card := by
      unfold UGraph.degIn; congr 1; ext; simp
    have hcu := Finset.card_union_le N1 N2
    have hcle := Finset.card_le_card hsub
    omega
  rcases UGraph.greedy_indep_of_not_hasMinDegIn CG (by decide : 1 ≤ 3) hCG_nd with ⟨Ind, _, hInd, hIndCard⟩
  have hk_le : k ≤ Ind.card := by
    rw [Finset.card_univ, Fintype.card_fin] at hIndCard; omega
  obtain ⟨subI, hsubI, hsubI_card⟩ := Finset.exists_subset_card_eq hk_le
  let eI : Fin k ≃ subI := (Fintype.equivFinOfCardEq (by simp [hsubI_card])).symm
  let sel : Fin k → Fin (6 * k) := fun r => (eI r).val
  have hsel_inj : Function.Injective sel := fun r₁ r₂ h => eI.injective (Subtype.ext h)
  let Ar (r : Fin k) : Fin (72 * k) := (eRem (gP (sel r))).val
  let Cr (r : Fin k) : Fin (72 * k) := (eRem (gN (sel r))).val
  have hAC_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
      Ar r₁ ≠ Ar r₂ ∧ Ar r₁ ≠ Cr r₂ ∧ Cr r₁ ≠ Ar r₂ ∧ Cr r₁ ≠ Cr r₂ := by
    intro r₁ r₂ hne
    have hnot := hInd (sel r₁) (hsubI (eI r₁).property) (sel r₂) (hsubI (eI r₂).property)
    have hsne : sel r₁ ≠ sel r₂ := fun h => hne (hsel_inj h)
    refine ⟨fun h => hnot ⟨hsne, Or.inl (eRem.injective (Subtype.ext h))⟩,
            fun h => hnot ⟨hsne, Or.inr (Or.inl (eRem.injective (Subtype.ext h)))⟩,
            fun h => hnot ⟨hsne, Or.inr (Or.inr (Or.inl (eRem.injective (Subtype.ext h))))⟩,
            fun h => hnot ⟨hsne, Or.inr (Or.inr (Or.inr (eRem.injective (Subtype.ext h))))⟩⟩
  -- Close each Q (sel r) inside B.bag (Cr r) ∪ B.bag (Ar r) to get closed odd walks W_r!
  have hD'_sub : ∀ u v, D'.adj u v → (doubleCover G).adj u v := fun _ _ h => h.1
  have hclose : ∀ r : Fin k, ∃ O : DirectedOddCycle G,
      O.vertexSet ⊆ (dcWalk_proj hD'_sub (Q (sel r))).vset ∪ (B.bag (Cr r)).verts ∪ (B.bag (Ar r)).verts := by
    intro r
    rcases Finset.mem_image.mp (hQprop (sel r)).2.1 with ⟨ur, hur, hQst⟩
    rcases Finset.mem_image.mp (hQprop (sel r)).2.2 with ⟨vr, hvr, hQfn⟩
    let UCA := Subdigraph.union (B.bag (Cr r)) (B.bag (Ar r))
    have hUCA_sc : UCA.IsStronglyConnected :=
      union_isStronglyConnected (B.hSC (Cr r)) (B.hSC (Ar r)) (B.hInter (Cr r) (Ar r))
    rcases hUCA_sc.2 vr (Finset.mem_union_left _ hvr) ur (Finset.mem_union_right _ hur) with ⟨Zr, hZrs, hZrf⟩
    let Qproj := dcWalk_proj hD'_sub (Q (sel r))
    let ZrG : DWalk G := DWalk.mapMono (G₁ := UCA.toDigraph) (G₂ := G) (fun _ _ h => UCA.hadj_sub _ _ h) Zr
    have hQp_st : Qproj.start = ur := by rw [dcWalk_proj_start, ← hQst, dcProj_dcEnc]
    have hQp_fn : Qproj.finish = vr := by rw [dcWalk_proj_finish, ← hQfn, dcProj_dcEnc]
    let Wr := Qproj.append ZrG (hQp_fn.trans hZrs.symm)
    have hWr_cl : Wr.isClosed := by rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish, hQp_st]; exact hZrf.symm
    -- Parity: Q (sel r) flips c ur to !(c vr), Zr flips c vr to c ur, so total length is odd!
    have hQpar := dcWalk_parity hD'_sub (Q (sel r))
    rw [← hQst, ← hQfn, dcBit_dcEnc, dcBit_dcEnc] at hQpar
    have hUCA_col : ∀ x y, UCA.adj x y → c x ≠ c y := fun x y h => by
      rcases h with hC | hA
      · exact hc x y ⟨Cr r, Finset.mem_univ _, hC⟩
      · exact hc x y ⟨Ar r, Finset.mem_univ _, hA⟩
    have hZpar := Subdigraph.coloring_walk_parity hUCA_col Zr
    rw [hZrs, hZrf] at hZpar
    have hWr_odd : Odd Wr.len := by
      have hlen : Wr.len = (Q (sel r)).len + Zr.len := by
        rw [DWalk.append_len, dcWalk_proj_len, DWalk.mapMono_len]
      have hmod : Wr.len % 2 = 1 := by
        rw [hlen]
        exact odd_of_xor_flip (c ur) (c vr) (Q (sel r)).len Zr.len hQpar hZpar
      exact ⟨Wr.len / 2, by omega⟩
    rcases DWalk.closed_odd_to_odd_cycle Wr hWr_cl hWr_odd with ⟨O, hOsub⟩
    refine ⟨O, Finset.Subset.trans hOsub ?_⟩
    rw [DWalk.append_vset]
    intro x hx
    rcases Finset.mem_union.mp hx with hxQ | hxZ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxQ)
    · rw [DWalk.mem_vset_iff, DWalk.mapMono_verts] at hxZ
      rcases List.mem_iff_getElem.mp hxZ with ⟨idx, hidx, rfl⟩
      have hxUCA : Zr.verts[idx]'hidx ∈ UCA.verts := by
        by_cases h1 : Zr.verts.length = 1
        · have : idx = 0 := by omega
          subst this; have : Zr.verts[0]'hidx = vr := hZrs; rw [this]; exact Finset.mem_union_left _ hvr
        · by_cases hkl : idx + 1 < Zr.verts.length
          · exact (UCA.hadj_mem _ _ (Zr.hstep idx hkl)).1
          · have hst := (UCA.hadj_mem _ _ (Zr.hstep (idx - 1) (by omega))).2
            have heq : idx - 1 + 1 = idx := by omega
            simpa [heq] using hst
      rcases Finset.mem_union.mp hxUCA with hxC | hxA
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxC)
      · exact Finset.mem_union_right _ hxA
  choose O hOsub using hclose
  -- Congestion ≤ 2 proof!
  refine ⟨O, fun v => ?_⟩
  let vP := dcEnc v (c v)
  let vM := dcEnc v !(c v)
  let NS := Bstart.filter fun i => v ∈ (B.bag i).verts
  let NE := Bend.filter fun i => v ∈ (B.bag i).verts
  let NR := Brem.filter fun i => v ∈ (B.bag i).verts
  have hNSER_le : NS.card + NE.card + NR.card ≤ 2 := by
    have hd1 : Disjoint NS NE := Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hBse_disj)
    have hd2 : Disjoint (NS ∪ NE) NR := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2
      rcases Finset.mem_union.mp hi1 with h1 | h2
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mp h1).1)
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mp h2).1)
    have hsub : NS ∪ NE ∪ NR ⊆ Finset.univ.filter (fun i : Fin (72 * k) => v ∈ (B.bag i).verts) := by
      intro i hi
      rcases Finset.mem_union.mp hi with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h3).2⟩
    have hle := le_trans (Finset.card_le_card hsub) (hBcong v)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
    exact hle
  -- Partition hits into E1 (bag hits), E2 (Q enters vP), E3 (Q leaves vM)
  let E1 : Finset (Fin k) := Finset.univ.filter fun r => v ∈ (B.bag (Ar r)).verts ∨ v ∈ (B.bag (Cr r)).verts
  let E2 : Finset (Fin k) := Finset.univ.filter fun r => vP ∈ (Q (sel r)).vset ∧ vP ≠ (Q (sel r)).start
  let E3 : Finset (Fin k) := Finset.univ.filter fun r => vM ∈ (Q (sel r)).vset ∧ vM ≠ (Q (sel r)).finish
  have hcov : Finset.univ.filter (fun r : Fin k => v ∈ (O r).vertexSet) ⊆ E1 ∪ E2 ∪ E3 := by
    intro r hr
    have hmem := hOsub r (Finset.mem_filter.mp hr).2
    rcases Finset.mem_union.mp hmem with h12 | hA
    · rcases Finset.mem_union.mp h12 with hQ | hC
      · rw [dcWalk_proj_vset] at hQ
        rcases Finset.mem_image.mp hQ with ⟨x, hxQ, hxv⟩
        have hx_cases : x = vP ∨ x = vM := by
          have hx_eq := (dcEnc_dcProj_dcBit x).symm
          rw [hxv] at hx_eq
          by_cases hb : dcBit x = c v
          · left; rw [hx_eq, hb]
          · right; rw [hx_eq, bool_eq_not_of_ne hb]
        rcases hx_cases with rfl | rfl
        · by_cases hst : vP = (Q (sel r)).start
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
            have hmemP := hst ▸ (hQprop (sel r)).2.1
            rcases Finset.mem_image.mp hmemP with ⟨u, hu, huEq⟩
            exact (dcEnc_injective huEq).1 ▸ hu
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxQ, hst⟩))
        · by_cases hfn : vM = (Q (sel r)).finish
          · apply Finset.mem_union_left; apply Finset.mem_union_left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
            have hmemM := hfn ▸ (hQprop (sel r)).2.2
            rcases Finset.mem_image.mp hmemM with ⟨u, hu, huEq⟩
            exact (dcEnc_injective huEq).1 ▸ hu
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxQ, hfn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hC⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hA⟩))
  -- Bound E1 ≤ NR.card
  have hE1_le : E1.card ≤ NR.card := by
    let f : Fin k → Fin (72 * k) := fun r => if v ∈ (B.bag (Ar r)).verts then Ar r else Cr r
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro r hr
      have hrm := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      simp only [Finset.mem_coe, NR, Finset.mem_filter, f]
      split_ifs with hA
      · exact ⟨(eRem (gP (sel r))).property, hA⟩
      · exact ⟨(eRem (gN (sel r))).property, hrm.resolve_left hA⟩
    · intro r₁ _ r₂ _ heq
      by_contra hne
      have hd := hAC_disj r₁ r₂ hne
      dsimp [f] at heq
      split_ifs at heq <;> first | exact hd.1 heq | exact hd.2.1 heq | exact hd.2.2.1 heq | exact hd.2.2.2 heq
  -- Bound E2 ≤ 1, and E2 = 0 if NR.card ≥ 1 ∧ NS.card = 0 (Rule 1!)
  have hE2_le1 : E2.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
    by_contra hne
    exact Finset.disjoint_left.mp (hQdisj (sel r₁) (sel r₂) (fun h => hne (hsel_inj h)))
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hE2_rule1 : 1 ≤ NR.card → NS.card = 0 → E2.card = 0 := by
    intro hNRpos hNS0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hvQ, hv_ne_st⟩
    rcases List.mem_iff_getElem.mp (((Q (sel r)).mem_vset_iff vP).mp hvQ) with ⟨idx, hidx, hvIdx⟩
    have hidx_pos : 0 < idx := by
      by_contra h0; have hzero : idx = 0 := by omega
      subst hzero; exact hv_ne_st hvIdx.symm
    have hstep := (Q (sel r)).hstep (idx - 1) (by omega)
    have heq : idx - 1 + 1 = idx := by omega
    simp only [heq, hvIdx] at hstep
    apply hstep.2.1
    refine ⟨?_, ?_⟩
    · rcases Finset.card_pos.mp (by omega : 0 < NR.card) with ⟨b, hb⟩
      rcases Finset.mem_filter.mp hb with ⟨hbRem, hvb⟩
      exact Finset.mem_biUnion.mpr ⟨b, hbRem, Finset.mem_image_of_mem _ hvb⟩
    · intro hvS
      rcases Finset.mem_biUnion.mp hvS with ⟨b, hbS, hvb⟩
      rcases Finset.mem_image.mp hvb with ⟨u, hu, huEq⟩
      have hvu : v ∈ (B.bag b).verts := (dcEnc_injective huEq).1 ▸ hu
      have hbNS : b ∈ NS := Finset.mem_filter.mpr ⟨hbS, hvu⟩
      have := Finset.card_pos.mpr ⟨b, hbNS⟩; omega
  -- Bound E3 ≤ 1, and E3 = 0 if NR.card ≥ 1 ∧ NE.card = 0 (Rule 2!)
  have hE3_le1 : E3.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => by
    by_contra hne
    exact Finset.disjoint_left.mp (hQdisj (sel r₁) (sel r₂) (fun h => hne (hsel_inj h)))
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hE3_rule2 : 1 ≤ NR.card → NE.card = 0 → E3.card = 0 := by
    intro hNRpos hNE0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨hvQ, hv_ne_fn⟩
    rcases List.mem_iff_getElem.mp (((Q (sel r)).mem_vset_iff vM).mp hvQ) with ⟨idx, hidx, hvIdx⟩
    have hidx_lt : idx + 1 < (Q (sel r)).verts.length := by
      by_contra hge
      have hlast : idx = (Q (sel r)).verts.length - 1 := by omega
      apply hv_ne_fn
      have : (Q (sel r)).verts[idx]'hidx = (Q (sel r)).finish := by
        simp only [DWalk.finish]; congr 1
      exact (hvIdx.symm.trans this)
    have hstep := (Q (sel r)).hstep idx hidx_lt
    simp only [hvIdx] at hstep
    apply hstep.2.2
    refine ⟨?_, ?_⟩
    · rcases Finset.card_pos.mp (by omega : 0 < NR.card) with ⟨b, hb⟩
      rcases Finset.mem_filter.mp hb with ⟨hbRem, hvb⟩
      exact Finset.mem_biUnion.mpr ⟨b, hbRem, Finset.mem_image_of_mem _ hvb⟩
    · intro hvE
      rcases Finset.mem_biUnion.mp hvE with ⟨b, hbE, hvb⟩
      rcases Finset.mem_image.mp hvb with ⟨u, hu, huEq⟩
      have hvu : v ∈ (B.bag b).verts := (dcEnc_injective huEq).1 ▸ hu
      have hbNE : b ∈ NE := Finset.mem_filter.mpr ⟨hbE, hvu⟩
      have := Finset.card_pos.mpr ⟨b, hbNE⟩; omega
  -- Combine all 3 cases (NR = 0, 1, 2) in one shot!
  have htot : (Finset.univ.filter fun r : Fin k => v ∈ (O r).vertexSet).card ≤ E1.card + E2.card + E3.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (E1 ∪ E2) E3
    have h3 := Finset.card_union_le E1 E2
    omega
  by_cases hNR0 : NR.card = 0
  · omega
  · have hNR1 : 1 ≤ NR.card := by omega
    by_cases hNS0 : NS.card = 0
    · have := hE2_rule1 hNR1 hNS0
      by_cases hNE0 : NE.card = 0
      · have := hE3_rule2 hNR1 hNE0; omega
      · omega
    · by_cases hNE0 : NE.card = 0
      · have := hE3_rule2 hNR1 hNE0; omega
      · omega

end KawarabayashiKreutzer2007

end
