module

public import Defs
public import DigraphBasics
public import Step1Superadditive
public import Step2Spine
public import KtMinor
public import BipartitePartition
public import WalkageBasics
public import Step3Walkages
public import Step4BipartiteBramble
public import Step5TwoPhaseMenger
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KawarabayashiKreutzer2007

open Classical

/-! ### Polynomial Upper Bound on `2 * pBramble (78 * k) * (pBramble (78 * k) + 1)` -/

private def PolyBound (f : ℕ → ℕ) : Prop :=
  ∃ c C : ℕ, 1 ≤ c ∧ 1 ≤ C ∧ ∀ x : ℕ, 1 ≤ x → f x ≤ C * x ^ c

private theorem polyBound_const (a : ℕ) : PolyBound (fun _ => a) :=
  ⟨1, max 1 a, le_rfl, le_max_left 1 a, fun x hx => by
    rw [pow_one]
    calc a ≤ max 1 a := le_max_right 1 a
      _ = max 1 a * 1 := (Nat.mul_one _).symm
      _ ≤ max 1 a * x := Nat.mul_le_mul_left _ hx⟩

private theorem polyBound_id : PolyBound (fun x => x) :=
  ⟨1, 1, le_rfl, le_rfl, fun x _ => by simp⟩

private theorem polyBound_mono {f g : ℕ → ℕ} (hfg : ∀ x, 1 ≤ x → f x ≤ g x)
    (hg : PolyBound g) : PolyBound f := by
  rcases hg with ⟨c, C, hc, hC, h⟩
  exact ⟨c, C, hc, hC, fun x hx => le_trans (hfg x hx) (h x hx)⟩

private theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => f x + g x) := by
  rcases hf with ⟨cf, Cf, hcf, hCf, hfb⟩
  rcases hg with ⟨cg, Cg, hcg, hCg, hgb⟩
  refine ⟨max cf cg, Cf + Cg, le_trans hcf (le_max_left _ _), by omega, fun x hx => ?_⟩
  have h1 : f x ≤ Cf * x ^ max cf cg :=
    le_trans (hfb x hx) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_left _ _)))
  have h2 : g x ≤ Cg * x ^ max cf cg :=
    le_trans (hgb x hx) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_right _ _)))
  dsimp only; rw [Nat.add_mul]; omega

private theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => f x * g x) := by
  rcases hf with ⟨cf, Cf, hcf, hCf, hfb⟩
  rcases hg with ⟨cg, Cg, hcg, hCg, hgb⟩
  refine ⟨cf + cg, Cf * Cg, by omega, by nlinarith, fun x hx => ?_⟩
  calc f x * g x ≤ (Cf * x ^ cf) * (Cg * x ^ cg) := Nat.mul_le_mul (hfb x hx) (hgb x hx)
    _ = Cf * Cg * (x ^ cf * x ^ cg) := by ring
    _ = Cf * Cg * x ^ (cf + cg) := by rw [pow_add]

private theorem polyBound_max {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => max (f x) (g x)) :=
  polyBound_mono (fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (polyBound_add hf hg)

private theorem polyBound_dCM {f : ℕ → ℕ} (hf : PolyBound f) :
    PolyBound (fun x => UGraph.dCM (f x)) := by
  unfold UGraph.dCM
  exact polyBound_max (polyBound_const 2) (polyBound_mul (polyBound_mul (polyBound_const 48) hf) hf)

private theorem polyBound_lISM {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => UGraph.lISM (f x) (g x)) := by
  unfold UGraph.lISM
  exact polyBound_add (polyBound_mul (polyBound_mul (polyBound_mul (polyBound_const 8) hf) hg) hg)
    (polyBound_const 2)

private theorem polyBound_dP {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => dP (f x) (g x)) := by
  unfold dP
  exact polyBound_mul (polyBound_mul (polyBound_mul (polyBound_const 32) hf) hf) hg

private theorem polyBound_wUW {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => wUW (f x) (g x)) := by
  unfold wUW
  exact polyBound_mul hf (polyBound_add hg (polyBound_const 1))

private theorem polyBound_wCW {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => wCW (f x) (g x)) := by
  unfold wCW
  exact polyBound_mul hg (polyBound_dCM hf)

private theorem polyBound_dCE {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => dCE (f x) (g x)) := by
  unfold dCE
  exact polyBound_dP (polyBound_wCW hf hg) (polyBound_const 3)

private theorem polyBound_wSW {f g h : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g)
    (hh : PolyBound h) : PolyBound (fun x => wSW (f x) (g x) (h x)) := by
  unfold wSW
  exact polyBound_add (polyBound_mul (polyBound_wCW hf hg) (polyBound_wUW (polyBound_wCW hf hg) hh))
    (polyBound_const 1)

private theorem polyBound_sCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => sCWS (f x) (g x)) := by
  unfold sCWS; exact polyBound_lISM (polyBound_dCM hf) hg

private theorem polyBound_uCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => uCWS (f x) (g x)) := by
  unfold uCWS; exact polyBound_lISM (polyBound_dCE hf (polyBound_sCWS hf hg)) hg

private theorem polyBound_D0CWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => D0CWS (f x) (g x)) := by
  unfold D0CWS; exact polyBound_dCE hf (polyBound_mul (polyBound_const 2) hg)

private theorem polyBound_sPrimeCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => sPrimeCWS (f x) (g x)) := by
  unfold sPrimeCWS
  exact polyBound_add (polyBound_sCWS hf hg)
    (polyBound_mul (polyBound_mul (polyBound_const 2) (polyBound_D0CWS hf hg))
      (polyBound_mul (polyBound_const 2) hg))

private theorem polyBound_uPrimeCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => uPrimeCWS (f x) (g x)) := by
  unfold uPrimeCWS
  exact polyBound_add (polyBound_uCWS hf hg)
    (polyBound_mul (polyBound_mul (polyBound_const 2) (polyBound_D0CWS hf hg))
      (polyBound_mul (polyBound_const 2) hg))

private theorem polyBound_lCWS {f g h : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g)
    (hh : PolyBound h) : PolyBound (fun x => lCWS (f x) (g x) (h x)) := by
  unfold lCWS
  exact polyBound_add hg (polyBound_mul (polyBound_const 2)
    (polyBound_wSW hf (polyBound_sPrimeCWS hf hh) (polyBound_uPrimeCWS hf hh)))

private theorem polyBound_wCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => wCWS (f x) (g x)) := by
  unfold wCWS
  exact polyBound_add
    (polyBound_mul (polyBound_add (polyBound_mul (polyBound_const 2) (polyBound_uPrimeCWS hf hg))
      (polyBound_const 1)) (polyBound_mul (polyBound_const 2) hg))
    (polyBound_const 1)

private theorem polyBound_lFCWS {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun x => lFCWS (f x) (g x)) := by
  unfold lFCWS
  exact polyBound_wSW hf hg
    (polyBound_mul (polyBound_lCWS hf (polyBound_const 2) hg) (polyBound_wCWS hf hg))

private theorem polyBound_lB {f : ℕ → ℕ} (hf : PolyBound f) :
    PolyBound (fun x => lB (f x)) := by
  unfold lB
  exact polyBound_max (polyBound_const 2) (polyBound_lISM (polyBound_dCM hf) (polyBound_mul hf hf))

private theorem polyBound_pBramble_78 :
    PolyBound (fun k => 2 * pBramble (78 * k) * (pBramble (78 * k) + 1)) := by
  have h78 : PolyBound (fun k => 78 * k) := polyBound_mul (polyBound_const 78) polyBound_id
  have hp : PolyBound (fun k => pBramble (78 * k)) := by
    unfold pBramble
    exact polyBound_mul (polyBound_wCWS h78 h78)
      (polyBound_lCWS h78 (polyBound_lFCWS h78 (polyBound_lB h78)) h78)
  exact polyBound_mul (polyBound_mul (polyBound_const 2) hp) (polyBound_add hp (polyBound_const 1))

private theorem pBramble_ge (w : ℕ) : w ≤ pBramble w := by
  have h1 : 2 * w ≤ wCWS w w := by
    dsimp [wCWS]
    have : 1 ≤ 2 * uPrimeCWS w w + 1 := by omega
    nlinarith
  have h2 : 1 ≤ lCWS w (lFCWS w (lB w)) w := by
    dsimp [lCWS, lFCWS, wSW]; omega
  dsimp [pBramble]
  nlinarith

/-! ### Main Theorem: Positive Resolution of Question 2 (`arXiv:2007.12257`) -/

/-- Open truth value of Question 2 of Kawarabayashi, Kreutzer, Kwon, and Xie (`arXiv:2007.12257`):
`true` — a polynomial half-integral Erdős–Pósa function exists for directed odd cycles. -/
def answer : Bool := true

/-- Main target: settle Question 2 of Kawarabayashi, Kreutzer, Kwon, and Xie
(`arXiv:2007.12257`, Section 6) affirmatively. -/
theorem main_target :
    if answer then PolyHalfIntegralOddCycleEP else ¬ PolyHalfIntegralOddCycleEP := by
  simp only [answer, ↓reduceIte]
  rcases polyBound_pBramble_78 with ⟨c, C₀, hc, hC₀, hbound⟩
  -- Assemble Steps 2–5 to verify the StarProp hypothesis of Lemma 2.1 (Step 1)
  have hstep : ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : Digraph n),
      StarProp G (C₀ * k ^ c) (3 * C₀ * k ^ (c + 1)) → HasHalfIntegralPacking G k := by
    intro k hk n G ⟨T, _, _, _, hT_star⟩
    let p := pBramble (78 * k)
    have hp_ge : 78 * k ≤ p := pBramble_ge (78 * k)
    have hp_pos : 1 ≤ p := by omega
    have hs_ge : 2 * p * (p + 1) ≤ C₀ * k ^ c := hbound k (by omega)
    have hs18 : 18 * k ≤ C₀ * k ^ c := by nlinarith
    -- Step 2 (Lemma 3.2): well-linked spine (P, A) of size p linked to T
    rcases well_linked_spine G hp_pos hs_ge hT_star with
      ⟨P, A, hPsimp, hAsub, hAcard, hAwl, hLink⟩
    -- Step 3 (Theorem 4.12): congestion-2 strong bramble B0 of size 78k meeting A
    rcases spine_to_cong2_bramble (by omega : 2 ≤ 78 * k) P hPsimp A hAsub (le_of_eq hAcard.symm) hAwl with
      ⟨B0, hB0cong, hB0meet⟩
    -- Step 4 (Lemma 5.1): either packing of size k, or bipartite sub-bramble of size 72k with (†_{18k})
    rcases bipartite_subbramble hk hs18 T hT_star A hAcard hLink B0 hB0cong hB0meet with
      hpack | ⟨B, col, hBcong, hcol, hdag⟩
    · exact hpack
    -- Step 5 (Theorem 6.1): two-phase Menger + B-minimality extracts packing of size k
    · exact bipartite_bramble_to_packing (by omega : 1 ≤ k) B hBcong col hcol hdag
  -- Step 1 (Lemma 2.1): superadditive separation reduction gives global bound tau(G) ≤ 3 C₀ k^(c+1)
  have hglobal := superadditive_reduction c C₀ hc hC₀ hstep
  -- Witness the real polynomial f(X) = (3 * C₀) * X^(c + 1)
  refine ⟨Polynomial.C ((3 * C₀ : ℕ) : ℝ) * Polynomial.X ^ (c + 1), fun n G k hk => ?_⟩
  rcases hglobal k hk n G with hpack | htau
  · exact Or.inl hpack
  · right
    rcases tau_spec G with ⟨S, hShit, hScard⟩
    refine ⟨S, hShit, ?_⟩
    have hle_nat : S.card ≤ 3 * C₀ * k ^ (c + 1) := by
      rw [hScard]
      split_ifs at htau
      · omega
      · exact htau
    have heval : (Polynomial.C ((3 * C₀ : ℕ) : ℝ) * Polynomial.X ^ (c + 1)).eval (k : ℝ) =
        ((3 * C₀ * k ^ (c + 1) : ℕ) : ℝ) := by
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [heval]
    exact_mod_cast hle_nat

end KawarabayashiKreutzer2007

end
