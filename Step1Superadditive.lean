module

public import Defs
public import DigraphBasics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Step 1: Superadditive Separation Reduction (Lemma 2.1) -/

/-- Property `(★_k)` of Lemma 2.1: `G` has a minimum DOCT `T` of size `> F` such that removing
any `X` with `|X| ≤ s` leaves a unique non-bipartite strong component `C_X`, with
`|T ∩ C_X| ≥ |T| - |X|` and `2 |T ∩ C_X| > |T|`. -/
def StarProp {n : ℕ} (G : Digraph n) (s F : ℕ) : Prop :=
  ∃ T : Finset (Fin n),
    IsOddCycleHittingSet G T ∧ T.card = tau G ∧ F < T.card ∧
    ∀ X : Finset (Fin n), X.card ≤ s →
      ∃ C : Finset (Fin n),
        nonBipComps G X = {C} ∧
        T.card ≤ (T ∩ C).card + X.card ∧
        T.card < 2 * (T ∩ C).card

/-! #### Elementary discrete convexity over `ℕ` -/

private theorem pow_succ_sub_mono {m a b : ℕ} (hm : 1 ≤ m) (hab : b ≤ a) :
    (b + 1) ^ m - b ^ m ≤ (a + 1) ^ m - a ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ihm := ih (Nat.succ_pos m)
      have hb : b ^ (m + 1) ≤ (b + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ b) _
      have ha : a ^ (m + 1) ≤ (a + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ a) _
      have h1 : (b + 1) ^ (m + 2) - b ^ (m + 2) =
          (b + 1) * ((b + 1) ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) := by
        have : (b + 1) ^ (m + 2) = (b + 1) * (b + 1) ^ (m + 1) := by rw [pow_succ']
        have : b ^ (m + 2) = b * b ^ (m + 1) := by rw [pow_succ']
        have hmul : (b + 1) * ((b + 1) ^ (m + 1) - b ^ (m + 1)) =
            (b + 1) * (b + 1) ^ (m + 1) - (b + 1) * b ^ (m + 1) := Nat.mul_sub _ _ _
        have hle1 : (b + 1) * b ^ (m + 1) ≤ (b + 1) * (b + 1) ^ (m + 1) :=
          Nat.mul_le_mul_left _ hb
        have hle2 : b * b ^ (m + 1) + b ^ (m + 1) = (b + 1) * b ^ (m + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have h2 : (a + 1) ^ (m + 2) - a ^ (m + 2) =
          (a + 1) * ((a + 1) ^ (m + 1) - a ^ (m + 1)) + a ^ (m + 1) := by
        have : (a + 1) ^ (m + 2) = (a + 1) * (a + 1) ^ (m + 1) := by rw [pow_succ']
        have : a ^ (m + 2) = a * a ^ (m + 1) := by rw [pow_succ']
        have hmul : (a + 1) * ((a + 1) ^ (m + 1) - a ^ (m + 1)) =
            (a + 1) * (a + 1) ^ (m + 1) - (a + 1) * a ^ (m + 1) := Nat.mul_sub _ _ _
        have hle1 : (a + 1) * a ^ (m + 1) ≤ (a + 1) * (a + 1) ^ (m + 1) :=
          Nat.mul_le_mul_left _ ha
        have hle2 : a * a ^ (m + 1) + a ^ (m + 1) = (a + 1) * a ^ (m + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [h1, h2]
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hab 1) ihm)
        (Nat.pow_le_pow_left hab _)

private theorem pow_add_convex {m a b v : ℕ} (hm : 1 ≤ m) (hab : b ≤ a) :
    (b + v) ^ m + a ^ m ≤ (a + v) ^ m + b ^ m := by
  induction v with
  | zero => simp [Nat.add_comm]
  | succ v ih =>
    have hstep := pow_succ_sub_mono (m := m) hm (Nat.add_le_add_right hab v)
    have hb : (b + v) ^ m ≤ (b + v + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ _) _
    have ha : (a + v) ^ m ≤ (a + v + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ _) _
    have hbv : b + (v + 1) = b + v + 1 := by omega
    have hav : a + (v + 1) = a + v + 1 := by omega
    rw [hbv, hav]
    omega

private theorem sum_pow_le_extreme {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (a : Fin r → ℕ)
    (ha : ∀ i, 1 ≤ a i) :
    ∑ i : Fin r, (a i + 1) ^ m ≤ (∑ i : Fin r, a i - r + 2) ^ m + (r - 1) * 2 ^ m := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      change ∑ i : Fin 1, (a i + 1) ^ m ≤ (∑ i : Fin 1, a i - 1 + 2) ^ m + (1 - 1) * 2 ^ m
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 := ha 0
      have heq : a 0 - 1 + 2 = a 0 + 1 := by omega
      simp [heq]
    | succ r =>
      let a' : Fin (r + 1) → ℕ := fun i => a i.castSucc
      have ha' : ∀ i, 1 ≤ a' i := fun i => ha i.castSucc
      have hsum_split : ∑ i : Fin (r + 2), (a i + 1) ^ m =
          (∑ i : Fin (r + 1), (a' i + 1) ^ m) + (a (Fin.last (r + 1)) + 1) ^ m :=
        Fin.sum_univ_castSucc _
      have hS_split : ∑ i : Fin (r + 2), a i =
          (∑ i : Fin (r + 1), a' i) + a (Fin.last (r + 1)) :=
        Fin.sum_univ_castSucc _
      have hS'_ge : r + 1 ≤ ∑ i : Fin (r + 1), a' i := by
        calc r + 1 = ∑ _i : Fin (r + 1), 1 := by simp
          _ ≤ ∑ i : Fin (r + 1), a' i := Finset.sum_le_sum fun i _ => ha' i
      have hlast_ge : 1 ≤ a (Fin.last (r + 1)) := ha (Fin.last (r + 1))
      have hih := ih (Nat.succ_pos r) a' ha'
      let A := ∑ i : Fin (r + 1), a' i - (r + 1) + 2
      have hA_ge : 2 ≤ A := by omega
      have hconv := pow_add_convex (m := m) (a := A) (b := 2)
        (v := a (Fin.last (r + 1)) - 1) hm hA_ge
      have hv1 : 2 + (a (Fin.last (r + 1)) - 1) = a (Fin.last (r + 1)) + 1 := by omega
      have hv2 : A + (a (Fin.last (r + 1)) - 1) = ∑ i : Fin (r + 2), a i - (r + 2) + 2 := by
        rw [hS_split]; omega
      rw [hv1, hv2] at hconv
      rw [hsum_split]
      have hmul : (r + 1 + 1 - 1) * 2 ^ m = (r + 1 - 1) * 2 ^ m + 2 ^ m := by
        have : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      change _ ≤ (∑ i : Fin (r + 2), a i - (r + 2) + 2) ^ m + (r + 1 + 1 - 1) * 2 ^ m
      rw [hmul]
      change _ ≤ _ at hih
      dsimp only [A] at hconv
      omega

private theorem g_bound_endpoints {c k r : ℕ} (hc : 1 ≤ c) (hk : 3 ≤ k)
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 1) :
    (k - r + 1) ^ (c + 1) + (r - 1) * 2 ^ (c + 1) ≤
      max ((k - 1) ^ (c + 1) + 2 ^ (c + 1)) ((k - 1) * 2 ^ (c + 1)) := by
  let g : ℕ → ℕ := fun t => (k - t + 1) ^ (c + 1) + (t - 1) * 2 ^ (c + 1)
  have hconv : ∀ t, 2 ≤ t → t + 1 ≤ k - 1 → 2 * g t ≤ g (t - 1) + g (t + 1) := by
    intro t ht1 ht2
    -- Suffices 2 * (k - t + 1)^(c+1) ≤ (k - t + 2)^(c+1) + (k - t)^(c+1)
    have hstep := pow_succ_sub_mono (m := c + 1) (by omega) (a := k - t + 1) (b := k - t) (by omega)
    have h1 : (k - t) ^ (c + 1) ≤ (k - t + 1) ^ (c + 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : (k - t + 1) ^ (c + 1) ≤ (k - t + 1 + 1) ^ (c + 1) := Nat.pow_le_pow_left (by omega) _
    have e1 : k - (t - 1) + 1 = k - t + 1 + 1 := by omega
    have e2 : k - (t + 1) + 1 = k - t := by omega
    have e3 : 2 * ((t - 1) * 2 ^ (c + 1)) = (t - 1 - 1) * 2 ^ (c + 1) + (t + 1 - 1) * 2 ^ (c + 1) := by
      have : 2 * (t - 1) = (t - 1 - 1) + (t + 1 - 1) := by omega
      rw [← Nat.mul_assoc, this, Nat.add_mul]
    simp only [g, e1, e2]
    omega
  -- Discrete convex function on [2, k-1] attains max at endpoints
  let M := max (g 2) (g (k - 1))
  have hge2 : g 2 = (k - 1) ^ (c + 1) + 2 ^ (c + 1) := by
    simp only [g]
    have h1 : k - 2 + 1 = k - 1 := by omega
    rw [h1]; simp
  have hgek : g (k - 1) = (k - 1) * 2 ^ (c + 1) := by
    simp only [g]
    have h1 : k - (k - 1) + 1 = 2 := by omega
    have h2 : 2 ^ (c + 1) + (k - 1 - 1) * 2 ^ (c + 1) = (k - 1) * 2 ^ (c + 1) := by
      have : 1 + (k - 1 - 1) = k - 1 := by omega
      calc 2 ^ (c + 1) + (k - 1 - 1) * 2 ^ (c + 1)
          = (1 + (k - 1 - 1)) * 2 ^ (c + 1) := by rw [Nat.add_mul, Nat.one_mul]
        _ = (k - 1) * 2 ^ (c + 1) := by rw [this]
    rw [h1, h2]
  change g r ≤ _
  rw [← hge2, ← hgek]
  by_contra hgt
  push Not at hgt
  -- Maximize g on [2, k-1] and pick the largest maximizer
  let S := (Finset.Icc 2 (k - 1))
  have hSne : S.Nonempty := ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrk⟩⟩
  let maxVal := S.sup' hSne g
  have hMlt : M < maxVal := lt_of_lt_of_le hgt (Finset.le_sup' g (Finset.mem_Icc.mpr ⟨hr2, hrk⟩))
  let maxSet := S.filter (fun t => g t = maxVal)
  have hmaxSet_ne : maxSet.Nonempty := by
    obtain ⟨t₀, ht₀S, ht₀⟩ := Finset.exists_mem_eq_sup' hSne g
    exact ⟨t₀, Finset.mem_filter.mpr ⟨ht₀S, ht₀.symm⟩⟩
  let t := maxSet.max' hmaxSet_ne
  have ht_mem := Finset.mem_filter.mp (Finset.max'_mem maxSet hmaxSet_ne)
  have ht_Icc := Finset.mem_Icc.mp ht_mem.1
  have ht_eq : g t = maxVal := ht_mem.2
  have ht_ne2 : t ≠ 2 := by
    intro h2; rw [h2] at ht_eq
    have : g 2 ≤ M := le_max_left _ _
    omega
  have ht_nek : t ≠ k - 1 := by
    intro hk1; rw [hk1] at ht_eq
    have : g (k - 1) ≤ M := le_max_right _ _
    omega
  have ht_gt2 : 2 < t := by omega
  have ht_ltk : t + 1 ≤ k - 1 := by omega
  have hle_prev : g (t - 1) ≤ maxVal :=
    Finset.le_sup' g (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hlt_next : g (t + 1) < maxVal := by
    have hle_next : g (t + 1) ≤ maxVal :=
      Finset.le_sup' g (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    by_contra hge
    have heq_next : g (t + 1) = maxVal := by omega
    have hmem_next : t + 1 ∈ maxSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq_next⟩
    have := Finset.le_max' maxSet (t + 1) hmem_next
    omega
  have hc_ineq := hconv t (by omega) ht_ltk
  omega

/-- Key superadditive inequality (1) of Lemma 2.1 in pure `ℕ`:
`k^c + 3 * ∑ (a_i + 1)^(c+1) ≤ 3 * k^(c+1)` for `c ≥ 1, k ≥ 3, 2 ≤ r ≤ k-1, a_i ≥ 1, ∑ a_i ≤ k-1`. -/
theorem superadditive_ineq {c k r : ℕ} (hc : 1 ≤ c) (hk : 3 ≤ k) (hr2 : 2 ≤ r)
    (a : Fin r → ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin r, a i ≤ k - 1) :
    k ^ c + 3 * ∑ i : Fin r, (a i + 1) ^ (c + 1) ≤ 3 * k ^ (c + 1) := by
  have hrk : r ≤ k - 1 := by
    have hge : r ≤ ∑ i : Fin r, a i := by
      calc r = ∑ _i : Fin r, 1 := by simp
        _ ≤ ∑ i : Fin r, a i := Finset.sum_le_sum fun i _ => ha i
    omega
  have h1 := sum_pow_le_extreme (m := c + 1) (by omega) (by omega) a ha
  have h2 : (∑ i : Fin r, a i - r + 2) ^ (c + 1) ≤ (k - r + 1) ^ (c + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have h3 := g_bound_endpoints (c := c) (k := k) (r := r) hc hk hr2 hrk
  have hle_max : ∑ i : Fin r, (a i + 1) ^ (c + 1) ≤
      max ((k - 1) ^ (c + 1) + 2 ^ (c + 1)) ((k - 1) * 2 ^ (c + 1)) :=
    le_trans (le_trans h1 (Nat.add_le_add_right h2 _)) h3
  -- Bound both endpoints by multiplying by k > 0
  have hpow_km1 : (k - 1) ^ c * k ≤ (k - 1) * k ^ c := by
    have hpow : (k - 1) ^ (c - 1) ≤ k ^ (c - 1) := Nat.pow_le_pow_left (by omega) _
    have hc1 : c = (c - 1) + 1 := by omega
    rw [hc1, pow_succ', pow_succ']
    calc (k - 1) * (k - 1) ^ (c - 1) * k
        = (k - 1) * k * (k - 1) ^ (c - 1) := by ring
      _ ≤ (k - 1) * k * k ^ (c - 1) := Nat.mul_le_mul_left _ hpow
      _ = (k - 1) * (k * k ^ (c - 1)) := by ring
  have hpow_2 : 2 ^ c * k ≤ 2 * k ^ c := by
    have hpow : 2 ^ (c - 1) ≤ k ^ (c - 1) := Nat.pow_le_pow_left (by omega) _
    have hc1 : c = (c - 1) + 1 := by omega
    rw [hc1, pow_succ', pow_succ']
    calc 2 * 2 ^ (c - 1) * k
        = 2 * k * 2 ^ (c - 1) := by ring
      _ ≤ 2 * k * k ^ (c - 1) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (k * k ^ (c - 1)) := by ring
  have hend1 : k ^ c + 3 * ((k - 1) ^ (c + 1) + 2 ^ (c + 1)) ≤ 3 * k ^ (c + 1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
    have hkm1_mul : 3 * (k - 1) ^ (c + 1) * k ≤ 3 * (k - 1) * (k - 1) * k ^ c := by
      rw [pow_succ']
      calc 3 * ((k - 1) * (k - 1) ^ c) * k
          = 3 * (k - 1) * ((k - 1) ^ c * k) := by ring
        _ ≤ 3 * (k - 1) * ((k - 1) * k ^ c) := Nat.mul_le_mul_left _ hpow_km1
        _ = 3 * (k - 1) * (k - 1) * k ^ c := by ring
    have h2_mul : 3 * 2 ^ (c + 1) * k ≤ 12 * k ^ c := by
      rw [pow_succ']
      calc 3 * (2 * 2 ^ c) * k
          = 6 * (2 ^ c * k) := by ring
        _ ≤ 6 * (2 * k ^ c) := Nat.mul_le_mul_left _ hpow_2
        _ = 12 * k ^ c := by ring
    have hquad : k + 3 * (k - 1) * (k - 1) + 12 ≤ 3 * k * k := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc (k ^ c + 3 * ((k - 1) ^ (c + 1) + 2 ^ (c + 1))) * k
        = k * k ^ c + 3 * (k - 1) ^ (c + 1) * k + 3 * 2 ^ (c + 1) * k := by ring
      _ ≤ k * k ^ c + 3 * (k - 1) * (k - 1) * k ^ c + 12 * k ^ c :=
          Nat.add_le_add (Nat.add_le_add_left hkm1_mul _) h2_mul
      _ = (k + 3 * (k - 1) * (k - 1) + 12) * k ^ c := by ring
      _ ≤ (3 * k * k) * k ^ c := Nat.mul_le_mul_right _ hquad
      _ = 3 * (k * k ^ c) * k := by ring
      _ = 3 * k ^ (c + 1) * k := by rw [pow_succ']
  have hend2 : k ^ c + 3 * ((k - 1) * 2 ^ (c + 1)) ≤ 3 * k ^ (c + 1) := by
    by_cases hk3 : k = 3
    · subst hk3
      have hsame : (3 - 1) * 2 ^ (c + 1) = (3 - 1) ^ (c + 1) + 2 ^ (c + 1) := by ring
      rw [hsame]; exact hend1
    · have hk4 : 4 ≤ k := by omega
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
      have h2_mul : 3 * ((k - 1) * 2 ^ (c + 1)) * k ≤ 12 * (k - 1) * k ^ c := by
        rw [pow_succ']
        calc 3 * ((k - 1) * (2 * 2 ^ c)) * k
            = 6 * (k - 1) * (2 ^ c * k) := by ring
          _ ≤ 6 * (k - 1) * (2 * k ^ c) := Nat.mul_le_mul_left _ hpow_2
          _ = 12 * (k - 1) * k ^ c := by ring
      have hquad : k + 12 * (k - 1) ≤ 3 * k * k := by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
      calc (k ^ c + 3 * ((k - 1) * 2 ^ (c + 1))) * k
          = k * k ^ c + 3 * ((k - 1) * 2 ^ (c + 1)) * k := by ring
        _ ≤ k * k ^ c + 12 * (k - 1) * k ^ c := Nat.add_le_add_left h2_mul _
        _ = (k + 12 * (k - 1)) * k ^ c := by ring
        _ ≤ (3 * k * k) * k ^ c := Nat.mul_le_mul_right _ hquad
        _ = 3 * (k * k ^ c) * k := by ring
        _ = 3 * k ^ (c + 1) * k := by rw [pow_succ']
  rcases max_cases ((k - 1) ^ (c + 1) + 2 ^ (c + 1)) ((k - 1) * 2 ^ (c + 1)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at hle_max; omega
  · rw [hmax] at hle_max; omega

/-- Helper: transporting half-integral packings from disjoint non-bipartite components into `G`. -/
private theorem disjoint_comps_packing_sum {n : ℕ} (G : Digraph n) (X : Finset (Fin n))
    (comps : Finset (Finset (Fin n))) (hsub : comps ⊆ nonBipComps G X) :
    HasHalfIntegralPacking G (∑ S ∈ comps, nu2 (Subdigraph.induced G S).toDigraph) := by
  have hdisj : ∀ S₁ ∈ comps, ∀ S₂ ∈ comps, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ h1 S₂ h2 hne
    have h1' := (Finset.mem_filter.mp (hsub h1)).1
    have h2' := (Finset.mem_filter.mp (hsub h2)).1
    rcases Finset.mem_image.mp h1' with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp h2' with ⟨v₂, _, rfl⟩
    exact strongComp_disjoint_of_ne G X hne
  let k_S : comps → ℕ := fun S => nu2 (Subdigraph.induced G S.val).toDigraph
  have hcard_sigma : Fintype.card (Σ S : comps, Fin (k_S S)) =
      ∑ S ∈ comps, nu2 (Subdigraph.induced G S).toDigraph := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, k_S]
    exact Finset.sum_coe_sort comps (fun S => nu2 (Subdigraph.induced G S).toDigraph)
  let e : Fin (∑ S ∈ comps, nu2 (Subdigraph.induced G S).toDigraph) ≃
      Σ S : comps, Fin (k_S S) :=
    (Fintype.equivFinOfCardEq hcard_sigma).symm
  have hpackS : ∀ S : comps, ∃ C : Fin (k_S S) → DirectedOddCycle G,
      (∀ i, (C i).vertexSet ⊆ S.val) ∧
      (∀ v : Fin n, (Finset.univ.filter (fun i : Fin (k_S S) => v ∈ (C i).vertexSet)).card ≤ 2) := by
    intro S
    rcases hasHalfIntegralPacking_nu2 (Subdigraph.induced G S.val).toDigraph with ⟨C, hC⟩
    refine ⟨fun i => {
      len := (C i).len
      hOdd := (C i).hOdd
      hPos := (C i).hPos
      verts := (C i).verts
      hInj := (C i).hInj
      hAdj := fun r => ((C i).hAdj r).2.2
    }, ?_, hC⟩
    intro i v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact ((C i).hAdj r).1
  choose CS hCS_sub hCS_cong using hpackS
  refine ⟨fun idx => CS (e idx).1 (e idx).2, fun v => ?_⟩
  by_cases hv : ∃ S : comps, v ∈ S.val
  · rcases hv with ⟨S_v, hvS⟩
    have huniq : ∀ S : comps, v ∈ S.val → S = S_v := by
      intro S hvS'
      by_contra hne
      exact Finset.disjoint_left.mp
        (hdisj S.val S.property S_v.val S_v.property (fun h => hne (Subtype.ext h))) hvS' hvS
    have hsub_img : Finset.univ.filter (fun idx => v ∈ (CS (e idx).1 (e idx).2).vertexSet) ⊆
        (Finset.univ.filter (fun i : Fin (k_S S_v) => v ∈ (CS S_v i).vertexSet)).image
          (fun i => e.symm ⟨S_v, i⟩) := by
      intro idx hidx
      have hvmem : v ∈ (CS (e idx).1 (e idx).2).vertexSet := (Finset.mem_filter.mp hidx).2
      have hSeq : (e idx).1 = S_v := huniq (e idx).1 (hCS_sub (e idx).1 (e idx).2 hvmem)
      rcases he : e idx with ⟨S₁, i₁⟩
      rw [he] at hSeq hvmem
      dsimp at hSeq hvmem
      subst hSeq
      refine Finset.mem_image.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvmem⟩, ?_⟩
      rw [← he, Equiv.symm_apply_apply]
    exact le_trans (Finset.card_le_card hsub_img)
      (le_trans Finset.card_image_le (hCS_cong S_v v))
  · push Not at hv
    have hemp : Finset.univ.filter (fun idx => v ∈ (CS (e idx).1 (e idx).2).vertexSet) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro idx _ hmem
      exact hv (e idx).1 (hCS_sub (e idx).1 (e idx).2 hmem)
    rw [hemp]; simp

/-- **Lemma 2.1 (Superadditive Separation Reduction):**
Let `c ≥ 1`, `C₀ ≥ 1`, `s(k) = C₀ k^c`, and `F(1) = 0`, `F(k) = 3 C₀ k^(c+1)` for `k ≥ 2`.
If every digraph satisfying `StarProp G (s k) (F k)` (`k ≥ 2`) has a half-integral packing of `k`
directed odd cycles, then every digraph either has a half-integral packing of `k` directed odd
cycles or `tau G ≤ F k` (for all `k ≥ 1`). -/
theorem superadditive_reduction (c C₀ : ℕ) (hc : 1 ≤ c) (hC₀ : 1 ≤ C₀)
    (hstep : ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : Digraph n),
      StarProp G (C₀ * k ^ c) (3 * C₀ * k ^ (c + 1)) → HasHalfIntegralPacking G k) :
    ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (G : Digraph n),
      HasHalfIntegralPacking G k ∨ tau G ≤ (if k ≤ 1 then 0 else 3 * C₀ * k ^ (c + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk n G
    by_cases hk1 : k ≤ 1
    · have hkeq : k = 1 := by omega
      subst hkeq
      by_cases hpack : HasHalfIntegralPacking G 1
      · exact Or.inl hpack
      · right
        simp only [le_refl, ↓reduceIte]
        rw [Nat.le_zero, tau_eq_zero_iff]
        refine ⟨fun C => hpack ?_⟩
        refine ⟨fun _ => C, fun v => le_trans (Finset.card_filter_le _ _) (by simp)⟩
    · have hk2 : 2 ≤ k := by omega
      simp only [hk1, ↓reduceIte]
      by_cases hpack : HasHalfIntegralPacking G k
      · exact Or.inl hpack
      · by_cases htau : tau G ≤ 3 * C₀ * k ^ (c + 1)
        · exact Or.inr htau
        · exfalso
          push Not at htau
          -- We show G satisfies StarProp G (C₀ * k^c) (3 * C₀ * k^(c+1)), contradicting hpack!
          rcases tau_spec G with ⟨T, hT_hit, hT_card⟩
          apply hpack
          apply hstep k hk2 n G
          refine ⟨T, hT_hit, hT_card, by omega, fun X hX => ?_⟩
          let comps := nonBipComps G X
          -- Bound tau G ≤ |X| + ∑_{S ∈ comps} tau(G[S])
          have htau_le_sum : tau G ≤ X.card + ∑ S ∈ comps, tau (Subdigraph.induced G S).toDigraph := by
            have hTcomp : ∀ S : Finset (Fin n), ∃ Ts : Finset (Fin n),
                IsOddCycleHittingSet (Subdigraph.induced G S).toDigraph Ts ∧
                Ts.card = tau (Subdigraph.induced G S).toDigraph :=
              fun S => tau_spec (Subdigraph.induced G S).toDigraph
            choose Tcomp hTcomp_hit hTcomp_card using hTcomp
            let Hset : Finset (Fin n) := X ∪ comps.biUnion Tcomp
            have hH_hit : IsOddCycleHittingSet G Hset := by
              intro C
              by_cases hdisj : Disjoint C.vertexSet X
              · rcases oddCycle_in_strongComp G X C hdisj with ⟨S, hS, hCsub⟩
                let C' : DirectedOddCycle (Subdigraph.induced G S).toDigraph :=
                  { len := C.len
                    hOdd := C.hOdd
                    hPos := C.hPos
                    verts := C.verts
                    hInj := C.hInj
                    hAdj := fun i =>
                      ⟨hCsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                       hCsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                       C.hAdj i⟩ }
                rcases hTcomp_hit S C' with ⟨v, hvT, hvC⟩
                exact ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hS, hvT⟩), hvC⟩
              · rw [Finset.not_disjoint_iff] at hdisj
                rcases hdisj with ⟨v, hvC, hvX⟩
                exact ⟨v, Finset.mem_union_left _ hvX, hvC⟩
            calc tau G ≤ Hset.card := tau_le_card G hH_hit
              _ ≤ X.card + (comps.biUnion Tcomp).card := Finset.card_union_le _ _
              _ ≤ X.card + ∑ S ∈ comps, (Tcomp S).card :=
                  Nat.add_le_add_left Finset.card_biUnion_le _
              _ = X.card + ∑ S ∈ comps, tau (Subdigraph.induced G S).toDigraph := by
                  simp_rw [hTcomp_card]
          -- Case split on comps.card: 0, 1, or ≥ 2
          by_cases hc0 : comps.card = 0
          · have hce : comps = ∅ := Finset.card_eq_zero.mp hc0
            rw [hce, Finset.sum_empty, add_zero] at htau_le_sum
            have hpow : C₀ * k ^ c ≤ 3 * C₀ * k ^ (c + 1) := by
              rw [pow_succ']
              nlinarith [Nat.one_le_pow c k (by omega)]
            omega
          · by_cases hc1 : comps.card = 1
            · rcases Finset.card_eq_one.mp hc1 with ⟨C, hCeq⟩
              refine ⟨C, hCeq, ?_, ?_⟩
              · -- X ∪ (T ∩ C) is a DOCT of G
                have hhit' : IsOddCycleHittingSet G (X ∪ (T ∩ C)) := by
                  intro cyc
                  by_cases hdisj : Disjoint cyc.vertexSet X
                  · rcases oddCycle_in_strongComp G X cyc hdisj with ⟨S, hS, hsubS⟩
                    have hSC : S = C := by
                      have : S ∈ ({C} : Finset (Finset (Fin n))) := hCeq ▸ hS
                      exact Finset.mem_singleton.mp this
                    subst hSC
                    rcases hT_hit cyc with ⟨v, hvT, hvCyc⟩
                    exact ⟨v, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvT, hsubS hvCyc⟩),
                      hvCyc⟩
                  · rw [Finset.not_disjoint_iff] at hdisj
                    rcases hdisj with ⟨v, hvCyc, hvX⟩
                    exact ⟨v, Finset.mem_union_left _ hvX, hvCyc⟩
                have hle := tau_le_card G hhit'
                have hu := Finset.card_union_le X (T ∩ C)
                omega
              · -- |T| > 3 * C₀ * k^(c+1) ≥ 6 * C₀ * k^c ≥ 6 * |X|
                have hhit' : IsOddCycleHittingSet G (X ∪ (T ∩ C)) := by
                  intro cyc
                  by_cases hdisj : Disjoint cyc.vertexSet X
                  · rcases oddCycle_in_strongComp G X cyc hdisj with ⟨S, hS, hsubS⟩
                    have hSC : S = C := Finset.mem_singleton.mp (hCeq ▸ hS)
                    subst hSC
                    rcases hT_hit cyc with ⟨v, hvT, hvCyc⟩
                    exact ⟨v, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvT, hsubS hvCyc⟩),
                      hvCyc⟩
                  · rw [Finset.not_disjoint_iff] at hdisj
                    rcases hdisj with ⟨v, hvCyc, hvX⟩
                    exact ⟨v, Finset.mem_union_left _ hvX, hvCyc⟩
                have hle := tau_le_card G hhit'
                have hu := Finset.card_union_le X (T ∩ C)
                have h6 : 2 * (C₀ * k ^ c) ≤ 3 * C₀ * k ^ (c + 1) := by
                  rw [pow_succ']
                  nlinarith [Nat.one_le_pow c k (by omega)]
                omega
            · -- Case comps.card ≥ 2: contradiction via superadditive_ineq!
              exfalso
              have hr2 : 2 ≤ comps.card := by omega
              let e : Fin comps.card ≃ comps := (Fintype.equivFinOfCardEq (by simp)).symm
              let a : Fin comps.card → ℕ := fun i => nu2 (Subdigraph.induced G (e i).val).toDigraph
              have ha1 : ∀ i, 1 ≤ a i := by
                intro i
                have hmem := (Finset.mem_filter.mp (e i).property).2
                rcases hmem with ⟨C⟩
                exact le_nu2_of_hasHalfIntegralPacking _ ⟨fun _ => C, fun v =>
                  le_trans (Finset.card_filter_le _ _) (by simp)⟩
              have hsum_le : ∑ i : Fin comps.card, a i ≤ k - 1 := by
                have hpack_sum := disjoint_comps_packing_sum G X comps Finset.Subset.rfl
                have hsum_eq : ∑ i : Fin comps.card, a i =
                    ∑ S ∈ comps, nu2 (Subdigraph.induced G S).toDigraph := by
                  rw [← Finset.sum_coe_sort comps]
                  exact Fintype.sum_equiv e a (fun S => nu2 (Subdigraph.induced G S.val).toDigraph)
                    (fun _ => rfl)
                have hle_nu2 := le_nu2_of_hasHalfIntegralPacking G hpack_sum
                have hnu2_lt : nu2 G < k := by
                  by_contra hge
                  exact hpack ((hasHalfIntegralPacking_iff_le_nu2 G k).mpr (by omega))
                omega
              have hk3 : 3 ≤ k := by
                have hge : comps.card ≤ ∑ i : Fin comps.card, a i := by
                  calc comps.card = ∑ _i : Fin comps.card, 1 := by simp
                    _ ≤ _ := Finset.sum_le_sum fun i _ => ha1 i
                omega
              have htau_each : ∀ i : Fin comps.card,
                  tau (Subdigraph.induced G (e i).val).toDigraph ≤ 3 * C₀ * (a i + 1) ^ (c + 1) := by
                intro i
                have hai_lt : a i + 1 < k := by
                  have hother : 1 ≤ ∑ j ∈ Finset.univ.erase i, a j := by
                    have hne : (Finset.univ.erase i : Finset (Fin comps.card)).Nonempty := by
                      have : 0 < (Finset.univ.erase i : Finset (Fin comps.card)).card := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                          Fintype.card_fin]
                        omega
                      exact Finset.card_pos.mp this
                    rcases hne with ⟨j, hj⟩
                    exact le_trans (ha1 j) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
                  have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
                  omega
                have hno_pack : ¬ HasHalfIntegralPacking (Subdigraph.induced G (e i).val).toDigraph (a i + 1) := by
                  rw [hasHalfIntegralPacking_iff_le_nu2]
                  dsimp [a]; omega
                have hih := ih (a i + 1) hai_lt (by omega) n (Subdigraph.induced G (e i).val).toDigraph
                rcases hih with hp | ht
                · exact (hno_pack hp).elim
                · have hge2 : ¬ (a i + 1 ≤ 1) := by have := ha1 i; omega
                  simpa [hge2] using ht
              have hsum_tau : ∑ S ∈ comps, tau (Subdigraph.induced G S).toDigraph ≤
                  3 * C₀ * ∑ i : Fin comps.card, (a i + 1) ^ (c + 1) := by
                rw [← Finset.sum_coe_sort comps, ← Fintype.sum_equiv e
                  (fun i => tau (Subdigraph.induced G (e i).val).toDigraph)
                  (fun S => tau (Subdigraph.induced G S.val).toDigraph) (fun _ => rfl)]
                rw [Finset.mul_sum]
                exact Finset.sum_le_sum fun i _ => htau_each i
              have hineq := superadditive_ineq hc hk3 hr2 a ha1 hsum_le
              have hmul_ineq : C₀ * k ^ c + 3 * C₀ * ∑ i : Fin comps.card, (a i + 1) ^ (c + 1) ≤
                  3 * C₀ * k ^ (c + 1) := by
                have := Nat.mul_le_mul_left C₀ hineq
                linarith
              omega

end KawarabayashiKreutzer2007

end

