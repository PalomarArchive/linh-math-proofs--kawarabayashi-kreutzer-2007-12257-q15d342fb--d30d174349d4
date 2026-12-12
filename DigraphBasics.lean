module

public import Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Directed Walks -/

/-- A non-empty directed walk in `G`, stored as its sequence of vertices. -/
structure DWalk {n : ℕ} (G : Digraph n) where
  verts : List (Fin n)
  hne : verts ≠ []
  hstep : ∀ i (hi : i + 1 < verts.length), G.adj (verts[i]'(by omega)) (verts[i + 1]'hi)

namespace DWalk

variable {n : ℕ} {G : Digraph n}

def start (w : DWalk G) : Fin n := w.verts[0]'(List.length_pos_iff.mpr w.hne)

def finish (w : DWalk G) : Fin n :=
  w.verts[w.verts.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr w.hne) Nat.one_pos)

def len (w : DWalk G) : ℕ := w.verts.length - 1

def vset (w : DWalk G) : Finset (Fin n) := w.verts.toFinset

def isClosed (w : DWalk G) : Prop := w.start = w.finish

def isSimple (w : DWalk G) : Prop := w.verts.Nodup

theorem length_pos (w : DWalk G) : 0 < w.verts.length :=
  List.length_pos_iff.mpr w.hne

theorem length_eq (w : DWalk G) : w.verts.length = w.len + 1 := by
  have := w.length_pos; simp [len]; omega

theorem mem_vset_iff (w : DWalk G) (v : Fin n) : v ∈ w.vset ↔ v ∈ w.verts :=
  List.mem_toFinset

theorem start_mem (w : DWalk G) : w.start ∈ w.vset := by
  rw [mem_vset_iff]; exact List.getElem_mem _

theorem finish_mem (w : DWalk G) : w.finish ∈ w.vset := by
  rw [mem_vset_iff]; exact List.getElem_mem _

theorem getElem_mem_vset (w : DWalk G) (i : ℕ) (hi : i < w.verts.length) :
    w.verts[i]'hi ∈ w.vset := by
  rw [mem_vset_iff]; exact List.getElem_mem hi

/-- Single-vertex walk of length 0. -/
def single (G : Digraph n) (v : Fin n) : DWalk G where
  verts := [v]
  hne := by simp
  hstep i hi := by simp at hi

@[simp] theorem single_start (v : Fin n) : (single G v).start = v := rfl
@[simp] theorem single_finish (v : Fin n) : (single G v).finish = v := rfl
@[simp] theorem single_len (v : Fin n) : (single G v).len = 0 := rfl
@[simp] theorem single_vset (v : Fin n) : (single G v).vset = {v} := by simp [single, vset]
@[simp] theorem single_isSimple (v : Fin n) : (single G v).isSimple := by simp [single, isSimple]

/-- Single-arc walk of length 1. -/
def edge {u v : Fin n} (h : G.adj u v) : DWalk G where
  verts := [u, v]
  hne := by simp
  hstep i hi := by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using h

@[simp] theorem edge_start {u v : Fin n} (h : G.adj u v) : (edge h).start = u := rfl
@[simp] theorem edge_finish {u v : Fin n} (h : G.adj u v) : (edge h).finish = v := rfl
@[simp] theorem edge_len {u v : Fin n} (h : G.adj u v) : (edge h).len = 1 := rfl
theorem edge_vset {u v : Fin n} (h : G.adj u v) : (edge h).vset = {u, v} := by
  ext x; simp [edge, vset]

/-- Concatenation of two walks where `w₁.finish = w₂.start`. -/
def append (w₁ w₂ : DWalk G) (h : w₁.finish = w₂.start) : DWalk G where
  verts := w₁.verts ++ w₂.verts.tail
  hne := by simp [w₁.hne]
  hstep i hi := by
    have h1pos := w₁.length_pos
    have h2pos := w₂.length_pos
    rw [List.length_append, List.length_tail] at hi
    by_cases hlt : i + 1 < w₁.verts.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact w₁.hstep i hlt
    · by_cases heq : i + 1 = w₁.verts.length
      · have hi1 : i = w₁.verts.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx : i + 1 - w₁.verts.length = 0 := by omega
        simp only [hidx, List.getElem_tail]
        have hstart : w₁.verts[i]'(by omega) = w₂.verts[0]'h2pos := by
          have : w₁.verts[i]'(by omega) = w₁.finish := by congr 1
          rw [this, h]; rfl
        rw [hstart]
        exact w₂.hstep 0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_tail]
        have hstep2 := w₂.hstep (i - w₁.verts.length + 1) (by omega)
        have ha : i + 1 - w₁.verts.length + 1 = i - w₁.verts.length + 1 + 1 := by omega
        simpa [ha] using hstep2

theorem append_start (w₁ w₂ : DWalk G) (h : w₁.finish = w₂.start) :
    (w₁.append w₂ h).start = w₁.start := by
  simp only [append, start]
  exact List.getElem_append_left w₁.length_pos

theorem append_finish (w₁ w₂ : DWalk G) (h : w₁.finish = w₂.start) :
    (w₁.append w₂ h).finish = w₂.finish := by
  have h1pos := w₁.length_pos
  have h2pos := w₂.length_pos
  simp only [append, finish]
  by_cases htail : w₂.verts.tail = []
  · have hlen2 : w₂.verts.length = 1 := by
      have := congrArg List.length htail
      rw [List.length_tail, List.length_nil] at this; omega
    have h1 : (w₁.verts ++ w₂.verts.tail)[(w₁.verts ++ w₂.verts.tail).length - 1]'(by simp [h1pos]) =
        w₁.finish := by
      simp only [htail, List.append_nil]; rfl
    rw [h1, h]
    simp only [start]
    congr 1; omega
  · have htlen : 0 < w₂.verts.tail.length := List.length_pos_iff.mpr htail
    rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    simp only [List.getElem_tail]
    have hlen_tail : w₂.verts.tail.length = w₂.verts.length - 1 := List.length_tail
    congr 1
    rw [List.length_append]
    omega

theorem append_len (w₁ w₂ : DWalk G) (h : w₁.finish = w₂.start) :
    (w₁.append w₂ h).len = w₁.len + w₂.len := by
  have h1 := w₁.length_pos
  have h2 := w₂.length_pos
  simp only [append, len, List.length_append, List.length_tail]
  omega

theorem append_vset (w₁ w₂ : DWalk G) (h : w₁.finish = w₂.start) :
    (w₁.append w₂ h).vset = w₁.vset ∪ w₂.vset := by
  ext v
  simp only [append, vset, Finset.mem_union, List.mem_toFinset, List.mem_append]
  constructor
  · rintro (hv | hv)
    · exact Or.inl hv
    · exact Or.inr (List.mem_of_mem_tail hv)
  · rintro (hv | hv)
    · exact Or.inl hv
    · cases hlist : w₂.verts with
      | nil => exact (w₂.hne hlist).elim
      | cons a tl =>
        rw [hlist] at hv
        rcases List.mem_cons.mp hv with rfl | htl
        · left
          have hst : w₂.start = v := by simp [start, hlist]
          rw [← hst, ← h]
          exact List.getElem_mem _
        · exact Or.inr (by simp [htl])

/-- Subwalk from index `i` to index `j` (inclusive). -/
def subwalk (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) : DWalk G where
  verts := (w.verts.drop i).take (j - i + 1)
  hne := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  hstep k hk := by
    simp only [List.length_take, List.length_drop] at hk
    have hk' : k + 1 < j - i + 1 := by omega
    simp only [List.getElem_take, List.getElem_drop]
    have hst := w.hstep (i + k) (by omega)
    simpa [Nat.add_assoc] using hst

theorem subwalk_length (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) :
    (w.subwalk i j hij hj).verts.length = j - i + 1 := by
  simp only [subwalk, List.length_take, List.length_drop]
  omega

theorem subwalk_len (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) :
    (w.subwalk i j hij hj).len = j - i := by
  simp only [len, subwalk_length]; omega

theorem subwalk_start (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) :
    (w.subwalk i j hij hj).start = w.verts[i]'(by omega) := by
  simp [subwalk, start]

theorem subwalk_finish (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) :
    (w.subwalk i j hij hj).finish = w.verts[j]'hj := by
  simp only [finish, subwalk, List.getElem_take, List.getElem_drop]
  congr 1
  simp only [List.length_take, List.length_drop]
  omega

theorem subwalk_vset_subset (w : DWalk G) (i j : ℕ) (hij : i ≤ j) (hj : j < w.verts.length) :
    (w.subwalk i j hij hj).vset ⊆ w.vset := by
  intro v hv
  rw [mem_vset_iff] at hv ⊢
  exact List.mem_of_mem_drop (List.mem_of_mem_take hv)

theorem subwalk_isSimple (w : DWalk G) (hw : w.isSimple) (i j : ℕ) (hij : i ≤ j)
    (hj : j < w.verts.length) : (w.subwalk i j hij hj).isSimple :=
  (hw.sublist (List.drop_sublist i w.verts)).sublist (List.take_sublist _ _)

/-- Transport a walk to a supergraph. -/
def mapMono {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v) (w : DWalk G₁) :
    DWalk G₂ where
  verts := w.verts
  hne := w.hne
  hstep i hi := hsub _ _ (w.hstep i hi)

@[simp] theorem mapMono_verts {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).verts = w.verts := rfl
@[simp] theorem mapMono_start {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).start = w.start := rfl
@[simp] theorem mapMono_finish {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).finish = w.finish := rfl
@[simp] theorem mapMono_len {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).len = w.len := rfl
@[simp] theorem mapMono_vset {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).vset = w.vset := rfl
@[simp] theorem mapMono_isSimple {G₁ G₂ : Digraph n} (hsub : ∀ u v, G₁.adj u v → G₂.adj u v)
    (w : DWalk G₁) : (w.mapMono hsub).isSimple ↔ w.isSimple := Iff.rfl

/-- Every walk contains a simple path with the same endpoints and subset of vertices. -/
theorem toSimple (w : DWalk G) :
    ∃ p : DWalk G, p.isSimple ∧ p.start = w.start ∧ p.finish = w.finish ∧
      p.vset ⊆ w.vset ∧ p.len ≤ w.len := by
  suffices ∀ m (w : DWalk G), w.verts.length ≤ m →
      ∃ p : DWalk G, p.isSimple ∧ p.start = w.start ∧ p.finish = w.finish ∧
        p.vset ⊆ w.vset ∧ p.len ≤ w.len from this w.verts.length w le_rfl
  intro m
  induction m with
  | zero => intro w hw; have := w.length_pos; omega
  | succ m ih =>
    intro w hw
    by_cases hnd : w.verts.Nodup
    · exact ⟨w, hnd, rfl, rfl, Finset.Subset.rfl, le_rfl⟩
    · have hex : ∃ (i j : ℕ) (hij : i < j) (hj : j < w.verts.length),
          w.verts[i]'(by omega) = w.verts[j]'hj := by
        rw [List.nodup_iff_injective_getElem] at hnd
        unfold Function.Injective at hnd
        push Not at hnd
        rcases hnd with ⟨i, j, heq, hne⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨i.val, j.val, hlt, j.isLt, heq⟩
        · exact ⟨j.val, i.val, hgt, i.isLt, heq.symm⟩
      rcases hex with ⟨i, j, hij, hj, heq⟩
      let w₁ := w.subwalk 0 i (Nat.zero_le i) (by omega)
      let w₂ := w.subwalk j (w.verts.length - 1) (by omega) (by have := w.length_pos; omega)
      have hjoin : w₁.finish = w₂.start := by
        rw [subwalk_finish, subwalk_start]; exact heq
      let w' := w₁.append w₂ hjoin
      have h1 : w₁.len = i := by simpa [w₁] using subwalk_len w 0 i (Nat.zero_le i) (by omega)
      have h2 : w₂.len = w.verts.length - 1 - j := by
        simpa [w₂] using subwalk_len w j (w.verts.length - 1) (by omega) (by have := w.length_pos; omega)
      have ha : w'.len = w₁.len + w₂.len := append_len w₁ w₂ hjoin
      have hlen' : w'.verts.length ≤ m := by
        have hwl := w'.length_eq
        omega
      rcases ih w' hlen' with ⟨p, hps, hpst, hpfn, hpv, hpl⟩
      refine ⟨p, hps, ?_, ?_, ?_, ?_⟩
      · rw [hpst, append_start, subwalk_start]; rfl
      · rw [hpfn, append_finish, subwalk_finish]; rfl
      · refine Finset.Subset.trans hpv ?_
        rw [append_vset]
        exact Finset.union_subset (subwalk_vset_subset _ _ _ _ _) (subwalk_vset_subset _ _ _ _ _)
      · have hwl := w.length_eq
        omega

/-- Every closed walk of odd length contains a simple directed odd cycle. -/
theorem closed_odd_to_odd_cycle (w : DWalk G) (hcl : w.isClosed) (hodd : Odd w.len) :
    ∃ C : DirectedOddCycle G, C.vertexSet ⊆ w.vset := by
  suffices ∀ m (w : DWalk G), w.len ≤ m → w.isClosed → Odd w.len →
      ∃ C : DirectedOddCycle G, C.vertexSet ⊆ w.vset from this w.len w le_rfl hcl hodd
  intro m
  induction m with
  | zero =>
    intro w hlen _ hodd
    rcases hodd with ⟨t, ht⟩; omega
  | succ m ih =>
    intro w hlen hcl hodd
    have hpos : 0 < w.len := by rcases hodd with ⟨t, ht⟩; omega
    have hlen_eq : w.verts.length = w.len + 1 := w.length_eq
    by_cases hnd : (w.verts.take w.len).Nodup
    · let C : DirectedOddCycle G :=
        { len := w.len
          hOdd := hodd
          hPos := hpos
          verts := fun i => w.verts[i.val]'(by omega)
          hInj := fun i j hij => by
            have h1 : (w.verts.take w.len)[i.val]'(by simp; omega) =
                (w.verts.take w.len)[j.val]'(by simp; omega) := by
              simpa [List.getElem_take] using hij
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hfin : (⟨i.val, by simp; omega⟩ : Fin (w.verts.take w.len).length) =
                ⟨j.val, by simp; omega⟩ := hinj h1
            exact Fin.ext (by simpa using congrArg Fin.val hfin)
          hAdj := fun i => by
            by_cases hlast : i.val + 1 < w.len
            · have hmod : (i.val + 1) % w.len = i.val + 1 := Nat.mod_eq_of_lt hlast
              simpa [hmod] using w.hstep i.val (by omega)
            · have hi : i.val + 1 = w.len := by omega
              have hmod : (i.val + 1) % w.len = 0 := by rw [hi, Nat.mod_self]
              have hst := w.hstep i.val (by omega)
              have hfn : w.verts[i.val + 1]'(by omega) = w.verts[0]'(by omega) := by
                have h1 : w.verts[i.val + 1]'(by omega) = w.finish := by
                  simp only [finish]; congr 1
                rw [h1, ← hcl]; rfl
              simpa [hmod, hfn] using hst }
      refine ⟨C, ?_⟩
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hi_lt : i.val < w.len := i.isLt
      exact w.getElem_mem_vset i.val (by omega)
    · rw [List.nodup_iff_injective_getElem] at hnd
      unfold Function.Injective at hnd
      push Not at hnd
      rcases hnd with ⟨a, b, heq, hne⟩
      have ha_lt : a.val < w.len := by have := a.isLt; simp at this; omega
      have hb_lt : b.val < w.len := by have := b.isLt; simp at this; omega
      have hab_eq : w.verts[a.val]'(by omega) = w.verts[b.val]'(by omega) := by
        simpa [List.getElem_take] using heq
      obtain ⟨i, j, hij, hj_lt, heqij⟩ :
          ∃ (i j : ℕ) (hij : i < j) (hj : j < w.len),
            w.verts[i]'(by omega) = w.verts[j]'(by omega) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨a.val, b.val, hlt, hb_lt, hab_eq⟩
        · exact ⟨b.val, a.val, hgt, ha_lt, hab_eq.symm⟩
      -- Split into inner closed walk (i..j) and outer closed walk (0..i ++ j..len)
      let w_in := w.subwalk i j (by omega) (by omega)
      have h_in_cl : w_in.isClosed := by
        simp [isClosed, w_in, subwalk_start, subwalk_finish, heqij]
      have h_in_len : w_in.len = j - i := subwalk_len w i j (by omega) (by omega)
      let w_pre := w.subwalk 0 i (Nat.zero_le i) (by omega)
      let w_suf := w.subwalk j w.len (by omega) (by omega)
      have hjoin : w_pre.finish = w_suf.start := by
        rw [subwalk_finish, subwalk_start]; exact heqij
      let w_out := w_pre.append w_suf hjoin
      have h_out_cl : w_out.isClosed := by
        rw [isClosed, append_start, append_finish, subwalk_start, subwalk_finish]
        have hf : w.verts[w.len]'(by omega) = w.finish := by
          simp only [finish]; congr 1
        rw [hf]; exact hcl
      have h_out_len : w_out.len = i + (w.len - j) := by
        rw [append_len, subwalk_len, subwalk_len]; omega
      have hsum : w_in.len + w_out.len = w.len := by omega
      rcases Nat.even_or_odd w_in.len with hin_even | hin_odd
      · have hout_odd : Odd w_out.len := by
          rcases hin_even with ⟨r, hr⟩; rcases hodd with ⟨t, ht⟩
          exact ⟨t - r, by omega⟩
        have hout_lt : w_out.len ≤ m := by omega
        rcases ih w_out hout_lt h_out_cl hout_odd with ⟨C, hCv⟩
        refine ⟨C, Finset.Subset.trans hCv ?_⟩
        rw [append_vset]
        exact Finset.union_subset (subwalk_vset_subset _ _ _ _ _) (subwalk_vset_subset _ _ _ _ _)
      · have hin_lt : w_in.len ≤ m := by omega
        rcases ih w_in hin_lt h_in_cl hin_odd with ⟨C, hCv⟩
        exact ⟨C, Finset.Subset.trans hCv (subwalk_vset_subset _ _ _ _ _)⟩

/-- Convert a `DirectedOddCycle` to a closed odd walk with the same vertex set. -/
def ofOddCycle (C : DirectedOddCycle G) : DWalk G where
  verts := List.ofFn (fun i : Fin (C.len + 1) =>
    C.verts ⟨i.val % C.len, Nat.mod_lt _ C.hPos⟩)
  hne := by simp
  hstep i hi := by
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    have hlt : i < C.len := by omega
    have hmod1 : i % C.len = i := Nat.mod_eq_of_lt hlt
    have hadj := C.hAdj ⟨i, hlt⟩
    simpa [hmod1] using hadj

theorem ofOddCycle_isClosed (C : DirectedOddCycle G) : (ofOddCycle C).isClosed := by
  simp only [isClosed, ofOddCycle, start, finish, List.length_ofFn, List.getElem_ofFn]
  congr 1; ext; simp [Nat.zero_mod, Nat.mod_self]

theorem ofOddCycle_len (C : DirectedOddCycle G) : (ofOddCycle C).len = C.len := by
  simp [ofOddCycle, len]

theorem ofOddCycle_vset (C : DirectedOddCycle G) : (ofOddCycle C).vset = C.vertexSet := by
  ext v
  simp only [ofOddCycle, vset, DirectedOddCycle.vertexSet, List.mem_toFinset, List.mem_ofFn,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨⟨i % C.len, Nat.mod_lt _ C.hPos⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    congr 1; ext; exact Nat.mod_eq_of_lt hi

end DWalk

/-! ### Subdigraphs, Strong Connectivity, and Bipartiteness -/

structure Subdigraph {n : ℕ} (G : Digraph n) where
  verts : Finset (Fin n)
  adj : Fin n → Fin n → Prop
  hadj_sub : ∀ u v, adj u v → G.adj u v
  hadj_mem : ∀ u v, adj u v → u ∈ verts ∧ v ∈ verts

namespace Subdigraph

variable {n : ℕ} {G : Digraph n}

def toDigraph (H : Subdigraph G) : Digraph n where
  adj := H.adj
  loopless v h := G.loopless v (H.hadj_sub v v h)

def induced (G : Digraph n) (S : Finset (Fin n)) : Subdigraph G where
  verts := S
  adj u v := u ∈ S ∧ v ∈ S ∧ G.adj u v
  hadj_sub _ _ h := h.2.2
  hadj_mem _ _ h := ⟨h.1, h.2.1⟩

def delete (G : Digraph n) (X : Finset (Fin n)) : Subdigraph G :=
  induced G (Finset.univ \ X)

def union (H₁ H₂ : Subdigraph G) : Subdigraph G where
  verts := H₁.verts ∪ H₂.verts
  adj u v := H₁.adj u v ∨ H₂.adj u v
  hadj_sub u v h := h.elim (H₁.hadj_sub u v) (H₂.hadj_sub u v)
  hadj_mem u v h := h.elim
    (fun h1 => ⟨Finset.mem_union_left _ (H₁.hadj_mem u v h1).1,
                Finset.mem_union_left _ (H₁.hadj_mem u v h1).2⟩)
    (fun h2 => ⟨Finset.mem_union_right _ (H₂.hadj_mem u v h2).1,
                Finset.mem_union_right _ (H₂.hadj_mem u v h2).2⟩)

def biUnion {ι : Type*} (I : Finset ι) (f : ι → Subdigraph G) : Subdigraph G where
  verts := I.biUnion (fun i => (f i).verts)
  adj u v := ∃ i ∈ I, (f i).adj u v
  hadj_sub u v := fun ⟨i, _, h⟩ => (f i).hadj_sub u v h
  hadj_mem u v := fun ⟨i, hi, h⟩ =>
    ⟨Finset.mem_biUnion.mpr ⟨i, hi, (f i).hadj_mem u v h |>.1⟩,
     Finset.mem_biUnion.mpr ⟨i, hi, (f i).hadj_mem u v h |>.2⟩⟩

/-- The subdigraph spanned by a walk `w` (its vertices and arcs). -/
def ofWalk (w : DWalk G) : Subdigraph G where
  verts := w.vset
  adj u v := ∃ i : ℕ, ∃ hi : i + 1 < w.verts.length,
    w.verts[i]'(by omega) = u ∧ w.verts[i + 1]'hi = v
  hadj_sub u v h := by
    rcases h with ⟨i, hi, hu, hv⟩
    rw [← hu, ← hv]; exact w.hstep i hi
  hadj_mem u v h := by
    rcases h with ⟨i, hi, hu, hv⟩
    rw [← hu, ← hv]; exact ⟨w.getElem_mem_vset i (by omega), w.getElem_mem_vset (i + 1) hi⟩

@[simp] theorem ofWalk_verts (w : DWalk G) : (ofWalk w).verts = w.vset := rfl

def IsSubgraphOf (H₁ H₂ : Subdigraph G) : Prop :=
  H₁.verts ⊆ H₂.verts ∧ ∀ u v, H₁.adj u v → H₂.adj u v

def Reach (H : Subdigraph G) (u v : Fin n) : Prop :=
  ∃ w : DWalk H.toDigraph, w.start = u ∧ w.finish = v

def IsStronglyConnected (H : Subdigraph G) : Prop :=
  H.verts.Nonempty ∧ ∀ u ∈ H.verts, ∀ v ∈ H.verts, H.Reach u v

def HasOddCycle (H : Subdigraph G) : Prop :=
  Nonempty (DirectedOddCycle H.toDigraph)

def IsBipartite (H : Subdigraph G) : Prop :=
  ∃ c : Fin n → Bool, ∀ u v, H.adj u v → c u ≠ c v

theorem reach_refl (H : Subdigraph G) (u : Fin n) : H.Reach u u :=
  ⟨DWalk.single H.toDigraph u, rfl, rfl⟩

theorem reach_trans {H : Subdigraph G} {u v w : Fin n} (h1 : H.Reach u v) (h2 : H.Reach v w) :
    H.Reach u w := by
  rcases h1 with ⟨p, hps, hpf⟩
  rcases h2 with ⟨q, hqs, hqf⟩
  exact ⟨p.append q (hpf.trans hqs.symm), by rw [DWalk.append_start, hps],
    by rw [DWalk.append_finish, hqf]⟩

theorem reach_mono {H₁ H₂ : Subdigraph G} (hsub : H₁.IsSubgraphOf H₂) {u v : Fin n}
    (hr : H₁.Reach u v) : H₂.Reach u v := by
  rcases hr with ⟨w, hs, hf⟩
  exact ⟨w.mapMono hsub.2, hs, hf⟩

theorem ofWalk_stronglyConnected (w : DWalk G) (hcl : w.isClosed) :
    (ofWalk w).IsStronglyConnected := by
  refine ⟨⟨w.start, w.start_mem⟩, fun u hu v hv => ?_⟩
  rw [ofWalk, DWalk.mem_vset_iff] at hu hv
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  have hlift : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < w.verts.length),
      (ofWalk w).Reach (w.verts[a]'(by omega)) (w.verts[b]'hb) := by
    intro a b hab hb
    let sw := w.subwalk a b hab hb
    refine ⟨⟨sw.verts, sw.hne, fun k hk => ?_⟩, ?_, ?_⟩
    · simp only [sw, DWalk.subwalk, List.length_take, List.length_drop] at hk
      simp only [sw, DWalk.subwalk, List.getElem_take, List.getElem_drop]
      exact ⟨a + k, by omega, rfl, by congr 1⟩
    · exact DWalk.subwalk_start w a b hab hb
    · exact DWalk.subwalk_finish w a b hab hb
  by_cases hij : i ≤ j
  · exact hlift i j hij hj
  · have h1 := hlift i (w.verts.length - 1) (by omega) (by have := w.length_pos; omega)
    have h2 := hlift 0 j (Nat.zero_le j) hj
    have hfin : w.verts[w.verts.length - 1]'(by have := w.length_pos; omega) =
        w.verts[0]'(w.length_pos) := hcl.symm
    rw [hfin] at h1
    exact reach_trans h1 h2

theorem union_stronglyConnected {H₁ H₂ : Subdigraph G}
    (h1 : H₁.IsStronglyConnected) (h2 : H₂.IsStronglyConnected)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.union H₂).IsStronglyConnected := by
  rcases hinter with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  have hsub1 : H₁.IsSubgraphOf (H₁.union H₂) := ⟨Finset.subset_union_left, fun _ _ h => Or.inl h⟩
  have hsub2 : H₂.IsSubgraphOf (H₁.union H₂) := ⟨Finset.subset_union_right, fun _ _ h => Or.inr h⟩
  refine ⟨⟨z, Finset.mem_union_left _ hz.1⟩, fun u hu v hv => ?_⟩
  have hu_z : (H₁.union H₂).Reach u z := by
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · exact reach_mono hsub1 (h1.2 u hu1 z hz.1)
    · exact reach_mono hsub2 (h2.2 u hu2 z hz.2)
  have hz_v : (H₁.union H₂).Reach z v := by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact reach_mono hsub1 (h1.2 z hz.1 v hv1)
    · exact reach_mono hsub2 (h2.2 z hz.2 v hv2)
  exact reach_trans hu_z hz_v

/-- Parity propagation of a proper 2-coloring along a walk. -/
theorem coloring_walk_parity {H : Subdigraph G} {c : Fin n → Bool}
    (hc : ∀ u v, H.adj u v → c u ≠ c v) (w : DWalk H.toDigraph) :
    c w.finish = xor (c w.start) (w.len % 2 == 1) := by
  have hstep : ∀ k (hk : k < w.verts.length),
      c (w.verts[k]'hk) = xor (c w.start) (k % 2 == 1) := by
    intro k
    induction k with
    | zero => intro _; simp [DWalk.start]
    | succ k ih =>
      intro hk
      have hlt : k < w.verts.length := by omega
      have hne := hc _ _ (w.hstep k hk)
      have ihk := ih hlt
      cases h0 : c w.start <;>
        cases h1 : c (w.verts[k + 1]'hk) <;>
        cases h2 : c (w.verts[k]'hlt) <;>
        (have : k % 2 = 0 ∨ k % 2 = 1 := by omega) <;>
        rcases this with hk2 | hk2 <;>
        simp_all [Nat.add_mod]
  exact hstep (w.verts.length - 1) (Nat.sub_lt w.length_pos Nat.one_pos)

/-- Uniqueness of proper 2-coloring on a strongly connected subdigraph once fixed at one vertex. -/
theorem coloring_unique {H : Subdigraph G} (hsc : H.IsStronglyConnected)
    {c₁ c₂ : Fin n → Bool}
    (h1 : ∀ u v, H.adj u v → c₁ u ≠ c₁ v) (h2 : ∀ u v, H.adj u v → c₂ u ≠ c₂ v)
    {r : Fin n} (hr : r ∈ H.verts) (heq : c₁ r = c₂ r) :
    ∀ v ∈ H.verts, c₁ v = c₂ v := by
  intro v hv
  rcases hsc.2 r hr v hv with ⟨w, hs, hf⟩
  have p1 := coloring_walk_parity h1 w
  have p2 := coloring_walk_parity h2 w
  rw [hs, hf] at p1 p2
  rw [p1, p2, heq]

/-- Folklore proposition: a strongly connected subdigraph is bipartite iff it has no odd cycle. -/
theorem stronglyConnected_bipartite_iff_no_odd_cycle {H : Subdigraph G}
    (hsc : H.IsStronglyConnected) :
    H.IsBipartite ↔ ¬ H.HasOddCycle := by
  constructor
  · rintro ⟨c, hc⟩ ⟨C⟩
    let w := DWalk.ofOddCycle C
    have hp := coloring_walk_parity hc w
    rw [DWalk.ofOddCycle_isClosed C, DWalk.ofOddCycle_len C] at hp
    rcases C.hOdd with ⟨t, ht⟩
    have hmod : C.len % 2 = 1 := by omega
    rw [hmod] at hp
    cases hcw : c w.finish <;> rw [hcw] at hp <;> simp at hp
  · intro hno
    rcases hsc.1 with ⟨r, hr⟩
    -- Define c(v) = true iff there exists an odd-length walk from r to v in H
    let c : Fin n → Bool := fun v =>
      decide (∃ w : DWalk H.toDigraph, w.start = r ∧ w.finish = v ∧ Odd w.len)
    refine ⟨c, fun u v huv heq => ?_⟩
    have hu : u ∈ H.verts := (H.hadj_mem u v huv).1
    have hv : v ∈ H.verts := (H.hadj_mem u v huv).2
    rcases hsc.2 r hr u hu with ⟨wu, hwu_s, hwu_f⟩
    rcases hsc.2 r hr v hv with ⟨wv, hwv_s, hwv_f⟩
    rcases hsc.2 v hv r hr with ⟨wback, hwb_s, hwb_f⟩
    -- Any two walks from r to x have the same parity (else appending x ~> r gives a closed odd walk)
    have hpar_eq : ∀ x (hx : x ∈ H.verts) (w₁ w₂ : DWalk H.toDigraph),
        w₁.start = r → w₁.finish = x → w₂.start = r → w₂.finish = x →
        w₁.len % 2 = w₂.len % 2 := by
      intro x hx w₁ w₂ hs₁ hf₁ hs₂ hf₂
      rcases hsc.2 x hx r hr with ⟨wb, hws, hwf⟩
      by_contra hne
      have h1cl : (w₁.append wb (hf₁.trans hws.symm)).isClosed := by
        rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish, hs₁, hwf]
      have h2cl : (w₂.append wb (hf₂.trans hws.symm)).isClosed := by
        rw [DWalk.isClosed, DWalk.append_start, DWalk.append_finish, hs₂, hwf]
      have h1len := DWalk.append_len w₁ wb (hf₁.trans hws.symm)
      have h2len := DWalk.append_len w₂ wb (hf₂.trans hws.symm)
      have hor : Odd (w₁.append wb (hf₁.trans hws.symm)).len ∨
          Odd (w₂.append wb (hf₂.trans hws.symm)).len := by
        rw [h1len, h2len]
        by_cases hp1 : (w₁.len + wb.len) % 2 = 1
        · left; exact ⟨(w₁.len + wb.len) / 2, by omega⟩
        · right; exact ⟨(w₂.len + wb.len) / 2, by omega⟩
      rcases hor with ho1 | ho2
      · rcases DWalk.closed_odd_to_odd_cycle _ h1cl ho1 with ⟨C, _⟩
        exact hno ⟨C⟩
      · rcases DWalk.closed_odd_to_odd_cycle _ h2cl ho2 with ⟨C, _⟩
        exact hno ⟨C⟩
    have huv' : H.toDigraph.adj u v := huv
    let wu' := wu.append (DWalk.edge huv') (by rw [DWalk.edge_start]; exact hwu_f)
    have hwu'_s : wu'.start = r := by rw [DWalk.append_start, hwu_s]
    have hwu'_f : wu'.finish = v := by rw [DWalk.append_finish, DWalk.edge_finish]
    have hwu'_len : wu'.len = wu.len + 1 := by rw [DWalk.append_len, DWalk.edge_len]
    have hsame_v := hpar_eq v hv wu' wv hwu'_s hwu'_f hwv_s hwv_f
    -- Check c u vs c v
    have hcu : c u = true ↔ wu.len % 2 = 1 := by
      simp only [c, decide_eq_true_eq]
      constructor
      · rintro ⟨w', hs', hf', ⟨t, ht⟩⟩
        have := hpar_eq u hu w' wu hs' hf' hwu_s hwu_f
        omega
      · intro hmod
        exact ⟨wu, hwu_s, hwu_f, ⟨wu.len / 2, by omega⟩⟩
    have hcv : c v = true ↔ wv.len % 2 = 1 := by
      simp only [c, decide_eq_true_eq]
      constructor
      · rintro ⟨w', hs', hf', ⟨t, ht⟩⟩
        have := hpar_eq v hv w' wv hs' hf' hwv_s hwv_f
        omega
      · intro hmod
        exact ⟨wv, hwv_s, hwv_f, ⟨wv.len / 2, by omega⟩⟩
    cases hcu_val : c u with
    | true =>
      have h1 : wu.len % 2 = 1 := hcu.mp hcu_val
      have h2 : wv.len % 2 = 1 := hcv.mp (heq.symm.trans hcu_val)
      omega
    | false =>
      have h1 : wu.len % 2 ≠ 1 := fun h => by rw [hcu.mpr h] at hcu_val; simp at hcu_val
      have h2 : wv.len % 2 ≠ 1 := fun h => by
        have := hcv.mpr h; rw [← heq, hcu_val] at this; simp at this
      omega

end Subdigraph

/-! ### Strong Components of `G - X` -/

/-- Strong component of vertex `v` inside `G - X`. -/
noncomputable def strongComp {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  (Finset.univ \ X).filter (fun u =>
    (Subdigraph.delete G X).Reach v u ∧ (Subdigraph.delete G X).Reach u v)

theorem mem_strongComp_self {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) {v : Fin n}
    (hv : v ∉ X) : v ∈ strongComp G X v := by
  simp [strongComp, hv, Subdigraph.reach_refl]

theorem strongComp_subset_sdiff {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) (v : Fin n) :
    strongComp G X v ⊆ Finset.univ \ X :=
  Finset.filter_subset _ _

theorem strongComp_eq_of_mem {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) {u v : Fin n}
    (hu : u ∈ strongComp G X v) : strongComp G X u = strongComp G X v := by
  simp only [strongComp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
  ext w
  simp only [strongComp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hw, h1, h2⟩ => ⟨hw, Subdigraph.reach_trans hu.2.1 h1, Subdigraph.reach_trans h2 hu.2.2⟩,
         fun ⟨hw, h1, h2⟩ => ⟨hw, Subdigraph.reach_trans hu.2.2 h1, Subdigraph.reach_trans h2 hu.2.1⟩⟩

theorem strongComp_disjoint_of_ne {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) {u v : Fin n}
    (hne : strongComp G X u ≠ strongComp G X v) :
    Disjoint (strongComp G X u) (strongComp G X v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((strongComp_eq_of_mem G X hwu).symm.trans (strongComp_eq_of_mem G X hwv))

theorem strongComp_isStronglyConnected {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) {v : Fin n}
    (hv : v ∉ X) :
    (Subdigraph.induced G (strongComp G X v)).IsStronglyConnected := by
  refine ⟨⟨v, mem_strongComp_self G X hv⟩, fun a ha b hb => ?_⟩
  simp only [Subdigraph.induced, strongComp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
    true_and] at ha hb
  rcases Subdigraph.reach_trans ha.2.2 hb.2.1 with ⟨w, hs, hf⟩
  refine ⟨⟨w.verts, w.hne, fun i hi => ?_⟩, hs, hf⟩
  have hadj := w.hstep i hi
  have hmem_all : ∀ k (hk : k < w.verts.length), w.verts[k]'hk ∈ strongComp G X v := by
    intro k hk
    have hpre : (Subdigraph.delete G X).Reach a (w.verts[k]'hk) :=
      ⟨w.subwalk 0 k (Nat.zero_le k) hk, by rw [DWalk.subwalk_start]; exact hs,
        DWalk.subwalk_finish _ _ _ _ _⟩
    have hsuf : (Subdigraph.delete G X).Reach (w.verts[k]'hk) b :=
      ⟨w.subwalk k (w.verts.length - 1) (by omega) (Nat.sub_lt w.length_pos Nat.one_pos),
        DWalk.subwalk_start _ _ _ _ _, by rw [DWalk.subwalk_finish]; exact hf⟩
    have hnotX : w.verts[k]'hk ∉ X := by
      by_cases hlen1 : w.verts.length = 1
      · have hk0 : k = 0 := by omega
        subst hk0
        have : w.verts[0]'hk = a := hs
        rw [this]; exact ha.1
      · by_cases hkl : k + 1 < w.verts.length
        · have hst := w.hstep k hkl
          exact (Finset.mem_sdiff.mp hst.1).2
        · have hk_pos : 0 < k := by omega
          have hst := w.hstep (k - 1) (by omega)
          have heq : k - 1 + 1 = k := by omega
          simpa [heq] using (Finset.mem_sdiff.mp hst.2.1).2
    simp only [strongComp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨hnotX, Subdigraph.reach_trans ha.2.1 hpre, Subdigraph.reach_trans hsuf hb.2.2⟩
  exact ⟨hmem_all i (by omega), hmem_all (i + 1) hi, hadj.2.2⟩

/-- Set of all non-bipartite strong components (as vertex sets) of `G - X`. -/
noncomputable def nonBipComps {n : ℕ} (G : Digraph n) (X : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ \ X).image (strongComp G X)).filter
    (fun S => (Subdigraph.induced G S).HasOddCycle)

theorem oddCycle_in_strongComp {n : ℕ} (G : Digraph n) (X : Finset (Fin n))
    (C : DirectedOddCycle G) (hdisj : Disjoint C.vertexSet X) :
    ∃ S ∈ nonBipComps G X, C.vertexSet ⊆ S := by
  let v₀ := C.verts ⟨0, C.hPos⟩
  have hv₀_notX : v₀ ∉ X :=
    Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let S := strongComp G X v₀
  have hCw : (Subdigraph.ofWalk (DWalk.ofOddCycle C)).IsStronglyConnected :=
    Subdigraph.ofWalk_stronglyConnected _ (DWalk.ofOddCycle_isClosed C)
  have hCsub_del : (Subdigraph.ofWalk (DWalk.ofOddCycle C)).IsSubgraphOf
      (Subdigraph.delete G X) := by
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [Subdigraph.ofWalk_verts, DWalk.ofOddCycle_vset] at hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hu⟩
    · intro u v huv
      have hm := (Subdigraph.ofWalk (DWalk.ofOddCycle C)).hadj_mem u v huv
      rw [Subdigraph.ofWalk_verts, DWalk.ofOddCycle_vset] at hm
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hm.1⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hm.2⟩,
             (Subdigraph.ofWalk (DWalk.ofOddCycle C)).hadj_sub u v huv⟩
  have hsub : C.vertexSet ⊆ S := by
    intro u hu
    have hv₀_mem : v₀ ∈ (Subdigraph.ofWalk (DWalk.ofOddCycle C)).verts := by
      rw [Subdigraph.ofWalk_verts, DWalk.ofOddCycle_vset]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hu_mem : u ∈ (Subdigraph.ofWalk (DWalk.ofOddCycle C)).verts := by
      rw [Subdigraph.ofWalk_verts, DWalk.ofOddCycle_vset]; exact hu
    have hr1 := Subdigraph.reach_mono hCsub_del (hCw.2 v₀ hv₀_mem u hu_mem)
    have hr2 := Subdigraph.reach_mono hCsub_del (hCw.2 u hu_mem v₀ hv₀_mem)
    simp only [S, strongComp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨Finset.disjoint_left.mp hdisj hu, hr1, hr2⟩
  refine ⟨S, ?_, hsub⟩
  simp only [nonBipComps, Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  refine ⟨⟨v₀, hv₀_notX, rfl⟩, ⟨{
    len := C.len
    hOdd := C.hOdd
    hPos := C.hPos
    verts := C.verts
    hInj := C.hInj
    hAdj := fun i =>
      ⟨hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
       hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
       C.hAdj i⟩
  }⟩⟩

/-! ### Separations, Linkages, Well-Linked Sets, Strong Brambles, `tau` and `nu2` -/

/-- `S` separates `X` from `Y` in `G` if every walk from `X` to `Y` intersects `S`. -/
def IsSep {n : ℕ} (G : Digraph n) (X Y S : Finset (Fin n)) : Prop :=
  ∀ w : DWalk G, w.start ∈ X → w.finish ∈ Y → (w.vset ∩ S).Nonempty

/-- `G` has a linkage of order `q` from `X` to `Y`: `q` pairwise vertex-disjoint simple directed
paths starting in `X` and ending in `Y`. -/
def HasLinkage {n : ℕ} (G : Digraph n) (X Y : Finset (Fin n)) (q : ℕ) : Prop :=
  ∃ P : Fin q → DWalk G,
    (∀ i, (P i).isSimple ∧ (P i).start ∈ X ∧ (P i).finish ∈ Y) ∧
    (∀ i j, i ≠ j → Disjoint (P i).vset (P j).vset)

/-- `A` is well-linked in `G` if for all `X, Y ⊆ A` with `|X| = |Y|`, there is a linkage of
order `|X|` from `X` to `Y`. -/
def IsWellLinked {n : ℕ} (G : Digraph n) (A : Finset (Fin n)) : Prop :=
  ∀ X Y : Finset (Fin n), X ⊆ A → Y ⊆ A → X.card = Y.card → HasLinkage G X Y X.card

/-- Indexed strong bramble of size `m` in `G`. -/
structure StrongBramble {n : ℕ} (G : Digraph n) (m : ℕ) where
  bag : Fin m → Subdigraph G
  hSC : ∀ i, (bag i).IsStronglyConnected
  hInter : ∀ i j, ((bag i).verts ∩ (bag j).verts).Nonempty

/-- A strong bramble has congestion at most `c`. -/
def StrongBramble.congestionLe {n m : ℕ} {G : Digraph n} (B : StrongBramble G m) (c : ℕ) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter (fun i : Fin m => v ∈ (B.bag i).verts)).card ≤ c

/-- Minimum size of a directed odd cycle hitting set (DOCT) of `G`. -/
noncomputable def tau {n : ℕ} (G : Digraph n) : ℕ :=
  Nat.find (⟨n, Finset.univ, fun C => ⟨C.verts ⟨0, C.hPos⟩, Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp⟩ :
      ∃ t, ∃ S : Finset (Fin n), IsOddCycleHittingSet G S ∧ S.card ≤ t)

theorem tau_spec {n : ℕ} (G : Digraph n) :
    ∃ S : Finset (Fin n), IsOddCycleHittingSet G S ∧ S.card = tau G := by
  have h := Nat.find_spec (⟨n, Finset.univ, fun C => ⟨C.verts ⟨0, C.hPos⟩, Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, by simp⟩ :
      ∃ t, ∃ S : Finset (Fin n), IsOddCycleHittingSet G S ∧ S.card ≤ t)
  rcases h with ⟨S, hS, hle⟩
  refine ⟨S, hS, le_antisymm hle ?_⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min _ hlt ⟨S, hS, le_rfl⟩

theorem tau_le_card {n : ℕ} (G : Digraph n) {S : Finset (Fin n)}
    (hS : IsOddCycleHittingSet G S) : tau G ≤ S.card :=
  Nat.find_min' _ ⟨S, hS, le_rfl⟩

theorem tau_eq_zero_iff {n : ℕ} (G : Digraph n) :
    tau G = 0 ↔ IsEmpty (DirectedOddCycle G) := by
  constructor
  · intro h0
    rcases tau_spec G with ⟨S, hS, hcard⟩
    rw [h0] at hcard
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨fun C => ?_⟩
    rcases hS C with ⟨v, hv, _⟩
    simp [hSe] at hv
  · intro hemp
    have h0 : tau G ≤ (∅ : Finset (Fin n)).card := tau_le_card G (fun C => (hemp.false C).elim)
    simpa using h0

/-- Upper bound on the size of any half-integral packing in `G`: at most `n`. -/
theorem halfIntegralPacking_le_card {n : ℕ} (G : Digraph n) {k : ℕ}
    (h : HasHalfIntegralPacking G k) : k ≤ n := by
  rcases h with ⟨C, hC⟩
  have h3 : ∀ i : Fin k, 3 ≤ (C i).vertexSet.card := by
    intro i
    rw [DirectedOddCycle.vertexSet, Finset.card_image_of_injective _ (C i).hInj,
      Finset.card_univ, Fintype.card_fin]
    rcases (C i).hOdd with ⟨t, ht⟩
    by_contra hlt
    have h1 : (C i).len = 1 := by have := (C i).hPos; omega
    have h0 := (C i).hAdj ⟨0, (C i).hPos⟩
    have heq : (⟨(0 + 1) % (C i).len, Nat.mod_lt _ (C i).hPos⟩ : Fin (C i).len) =
        ⟨0, (C i).hPos⟩ := by ext; simp [h1]
    rw [heq] at h0
    exact G.loopless _ h0
  have hdouble : ∑ i : Fin k, (C i).vertexSet.card =
      ∑ v : Fin n, (Finset.univ.filter (fun i : Fin k => v ∈ (C i).vertexSet)).card := by
    simp_rw [Finset.card_filter, Finset.card_eq_sum_ones]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hge : 3 * k ≤ ∑ i : Fin k, (C i).vertexSet.card := by
    calc 3 * k = ∑ _i : Fin k, 3 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => h3 i
  have hle : ∑ v : Fin n, (Finset.univ.filter (fun i : Fin k => v ∈ (C i).vertexSet)).card ≤
      2 * n := by
    calc _ ≤ ∑ _v : Fin n, 2 := Finset.sum_le_sum fun v _ => hC v
      _ = 2 * n := by simp [Nat.mul_comm]
  omega

/-- Maximum size of a half-integral packing of directed odd cycles in `G`. -/
noncomputable def nu2 {n : ℕ} (G : Digraph n) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => HasHalfIntegralPacking G k)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
      ⟨fun i => Fin.elim0 i, fun _ => by simp⟩⟩⟩

theorem hasHalfIntegralPacking_nu2 {n : ℕ} (G : Digraph n) :
    HasHalfIntegralPacking G (nu2 G) := by
  have hmem := Finset.max'_mem
    ((Finset.range (n + 1)).filter (fun k => HasHalfIntegralPacking G k))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
      ⟨fun i => Fin.elim0 i, fun _ => by simp⟩⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem le_nu2_of_hasHalfIntegralPacking {n : ℕ} (G : Digraph n) {k : ℕ}
    (h : HasHalfIntegralPacking G k) : k ≤ nu2 G := by
  have hk : k ≤ n := halfIntegralPacking_le_card G h
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

theorem hasHalfIntegralPacking_mono {n : ℕ} (G : Digraph n) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hp : HasHalfIntegralPacking G k₂) : HasHalfIntegralPacking G k₁ := by
  rcases hp with ⟨C, hC⟩
  refine ⟨fun i => C ⟨i.val, by omega⟩, fun v => ?_⟩
  refine le_trans ?_ (hC v)
  refine Finset.card_le_card_of_injOn (fun i : Fin k₁ => (⟨i.val, by omega⟩ : Fin k₂)) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i _ j _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)

theorem hasHalfIntegralPacking_iff_le_nu2 {n : ℕ} (G : Digraph n) (k : ℕ) :
    HasHalfIntegralPacking G k ↔ k ≤ nu2 G :=
  ⟨le_nu2_of_hasHalfIntegralPacking G, fun h =>
    hasHalfIntegralPacking_mono G h (hasHalfIntegralPacking_nu2 G)⟩

end KawarabayashiKreutzer2007

end
