module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.NonlinearODEExp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# Nonlinear ODE `φ'' - φ' = φ^2`: Far-Field Expansions, Weierstrass Solution, and Anti-Stokes

Far-field analysis of `φ'' - φ' = φ^2`: log-inverse-power recurrence and five-term residual;
`ξ = e^{z/5}` reduction to `v'' - (6 / ξ^2) v = v^2`, IVP I asymptotic matching, and Fisher's ODE;
equianharmonic Weierstrass elliptic approximation (`O(ξ^{-4})` residual and pole lattice); and
anti-Stokes matching.

## Main declarations
* `odeLogCoeff`, `odeLogB`, `odeLogCoeff_recurrence_eq`, `odeLogCoeff_base_eq`, `odeLogSum`,
  `odeLogSum_five_residual`: log-inverse-power recurrence and `O(x^{-7} (log x)^5)` residual.
* `xiTransform`, `xiTransformODE_iff`, `isComplexSec4ODEOn_xiTransform_iff`,
  `xiTransform_asympt_iff`, `xiTransform_ivp1_asympt_iff`,
  `erratum_apxieq_factor25_counterexample`, `xiTransform_dropped_ode_iff`, `fisherODE_iff`:
  `ξ = e^{z/5}` reduction, IVP I `v ~ 25 ξ^3` matching to `odeExpSeries 1`, and Fisher's ODE.
* `exists_equianharmonicPeriodPair`, `equianharmonicPeriodPair_lattice_smul`,
  `equianharmonicPeriodPair_triangular`, `weierstrassFarField`, `weierstrassFarField_ode`,
  `weierstrassFarField_corrected_residual_isBigO`, `weierstrassFarField_pole_lattice`:
  equianharmonic Weierstrass approximation and triangular pole lattice.
* `antiStokesShift`, `antiStokes_change_ode_iff`, `isComplexSec4ODEOn_antiStokes_iff`,
  `antiStokes_exp_eval`, `antiStokes_matching_asympt`: anti-Stokes shift and Stokes matching.

## Source correspondence & errata
`main_Nonlinearity.tex` (`arXiv:2308.03452`), Appendix B (1938–2150).
* **`eq:apxieq` (App. B.3, line 2065)**: for IVP I (`a = 1` in `eq:except1`, `φ(x) ~ e^x`),
  `ξ = e^{x/5}`, `φ = (1/25) e^{2x/5} v` (`eq:apptrans1`) gives `v(ξ) ~ 25 ξ^3` as `|ξ| → 0`,
  whereas `eq:apxieq` omits `25` and prints `v ~ ξ^3` (`xiTransform_ivp1_asympt_iff`,
  `erratum_apxieq_factor25_counterexample`).
-/

@[expose] public section
noncomputable section
open Real Complex Set Filter Asymptotics
open scoped Topology PeriodPair
namespace Papers.arxiv_2308_03452

/-! ### 1. Log-Inverse-Power Asymptotic Expansion and Recurrence -/
/-- Coefficients `c_{k, j}` in `∑_{j ≥ 1} (∑_{k<j} c_{k,j} (log x)^{j-1-k}) (-x)^{-j}`. -/
def odeLogCoeff (x₀ : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0 | 0, 1 => -1 | _ + 1, 1 => 0 | 0, 2 => 2 | 1, 2 => x₀ | _ + 2, 2 => 0
  | k, m + 3 => if hk : k < m + 3 then let j := m + 4
    let b := ∑ r ∈ (Finset.Icc 2 (m + 2)).attach, ∑ p ∈ (Finset.Icc (k + r.1 + 1 - j)
      (min k (r.1 - 1))).attach, odeLogCoeff x₀ p.1 r.1 * odeLogCoeff x₀ (k - p.1) (j - r.1)
    let t1 := if 1 ≤ k then ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) *
      odeLogCoeff x₀ (k - 1) (m + 2) else 0
    let t2 := if 1 ≤ k then ((j - 1 - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 1) (m + 3) else 0
    let t3 := if 2 ≤ k then ((2 * j - 3 : ℕ) : ℝ) * ((j - 1 - k : ℕ) : ℝ) *
      odeLogCoeff x₀ (k - 2) (m + 2) else 0
    let t4 := if 3 ≤ k then ((j - 1 - k : ℕ) : ℝ) * ((j - k : ℕ) : ℝ) *
      odeLogCoeff x₀ (k - 3) (m + 2) else 0
    (1 / ((3 : ℝ) - (j : ℝ))) * (b - t1 - t2 + t3 - t4) else 0
termination_by k j => (j, k)
decreasing_by all_goals
  simp only [Prod.lex_iff]; first | (right; exact ⟨trivial, by omega⟩) | (left; omega) |
    (left; have hr := Finset.mem_Icc.mp r.2; omega)
/-- Auxiliary bilinear convolution sum `b_{k, j}` in the recurrence for `odeLogCoeff`. -/
def odeLogB (x₀ : ℝ) (k j : ℕ) : ℝ := ∑ r ∈ Finset.Icc 2 (j - 2), ∑ p ∈ Finset.Icc
  (k + r + 1 - j) (min k (r - 1)), odeLogCoeff x₀ p r * odeLogCoeff x₀ (k - p) (j - r)
/-- Unfolding lemma for `odeLogB`. -/
theorem odeLogB_def (x₀ : ℝ) (k j : ℕ) : odeLogB x₀ k j = ∑ r ∈ Finset.Icc 2 (j - 2),
    ∑ p ∈ Finset.Icc (k + r + 1 - j) (min k (r - 1)),
      odeLogCoeff x₀ p r * odeLogCoeff x₀ (k - p) (j - r) := rfl
/-- Vanishing of `odeLogCoeff x₀ k 0`. -/
@[simp] theorem odeLogCoeff_zero_right (x₀ : ℝ) (k : ℕ) : odeLogCoeff x₀ k 0 = 0 := by
  simp [odeLogCoeff]
/-- Vanishing of `odeLogCoeff x₀ k j` outside `k < j`. -/
theorem odeLogCoeff_of_le (x₀ : ℝ) {k j : ℕ} (hk : j ≤ k) : odeLogCoeff x₀ k j = 0 := by
  rcases j with _ | _ | _ | m; · simp
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm]; simp [odeLogCoeff]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm]; simp [odeLogCoeff]
  · rw [odeLogCoeff, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
/-- Explicit recurrence formula for `odeLogCoeff x₀ k (j - 1)` when `4 ≤ j` and `k ≤ j - 2`. -/
theorem odeLogCoeff_recurrence_eq (x₀ : ℝ) {j k : ℕ} (hj : 4 ≤ j) (hk : k ≤ j - 2) :
    odeLogCoeff x₀ k (j - 1) = (1 / ((3 : ℝ) - (j : ℝ))) * (odeLogB x₀ k j - (if 1 ≤ k then
      ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) * odeLogCoeff x₀ (k - 1) (j - 2) else 0) -
      (if 1 ≤ k then ((j - 1 - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 1) (j - 1) else 0) + (if 2 ≤ k
      then ((2 * j - 3 : ℕ) : ℝ) * ((j - 1 - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 2) (j - 2) else 0) -
      (if 3 ≤ k then ((j - 1 - k : ℕ) : ℝ) * ((j - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 3) (j - 2)
      else 0)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, odeLogCoeff,
    dite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have hb : (∑ r ∈ (Finset.Icc 2 (m + 2)).attach, ∑ p ∈ (Finset.Icc (k + r.1 + 1 - (m + 4))
      (min k (r.1 - 1))).attach, odeLogCoeff x₀ p.1 r.1 * odeLogCoeff x₀ (k - p.1)
      (m + 4 - r.1)) = odeLogB x₀ k (m + 4) := by
    rw [odeLogB_def, show m + 4 - 2 = m + 2 by omega]
    exact Eq.trans (Finset.sum_congr rfl fun r _ ↦ Finset.sum_attach _ fun p ↦ odeLogCoeff x₀ p r.1
      * odeLogCoeff x₀ (k - p) (m + 4 - r.1)) (Finset.sum_attach _ fun r ↦ ∑ p ∈ Finset.Icc
      (k + r + 1 - (m + 4)) (min k (r - 1)), odeLogCoeff x₀ p r * odeLogCoeff x₀ (k - p)
      (m + 4 - r))
  dsimp only; rw [hb]; rfl
/-- Exact base values of `odeLogCoeff` for `j = 1, 2, 3`. -/
theorem odeLogCoeff_base_eq (x₀ : ℝ) : odeLogCoeff x₀ 0 1 = -1 ∧ odeLogCoeff x₀ 0 2 = 2 ∧
    odeLogCoeff x₀ 1 2 = x₀ ∧ odeLogCoeff x₀ 0 3 = -4 ∧ odeLogCoeff x₀ 1 3 = 4 - 4 * x₀ ∧
    odeLogCoeff x₀ 2 3 = -x₀ ^ 2 + 2 * x₀ - 6 := by
  have h30 : odeLogCoeff x₀ 0 3 = -4 := by
    rw [odeLogCoeff_recurrence_eq x₀ (j := 4) (k := 0) (by decide) (by decide)]
    simp [odeLogB, Finset.Icc_self, odeLogCoeff]; norm_num
  have h31 : odeLogCoeff x₀ 1 3 = 4 - 4 * x₀ := by
    rw [odeLogCoeff_recurrence_eq x₀ (j := 4) (k := 1) (by decide) (by decide)]
    simp [odeLogB, Finset.Icc_self, Finset.sum_Icc_succ_top, odeLogCoeff, h30]; ring
  have h32 : odeLogCoeff x₀ 2 3 = -x₀ ^ 2 + 2 * x₀ - 6 := by
    rw [odeLogCoeff_recurrence_eq x₀ (j := 4) (k := 2) (by decide) (by decide)]
    simp [odeLogB, Finset.Icc_self, odeLogCoeff, h31]; ring
  exact ⟨by simp [odeLogCoeff], by simp [odeLogCoeff], by simp [odeLogCoeff], h30, h31, h32⟩
/-- Algebraic cancellation identity for `odeLogCoeff` at `(k, j)` (`4 ≤ j`, `k ≤ j - 2`). -/
theorem odeLog_recurrence_cancels_at (x₀ : ℝ) {j k : ℕ} (hj : 4 ≤ j) (hk : k ≤ j - 2) :
    (if 1 ≤ k then ((j - 1 : ℕ) : ℝ) * ((j - 2 : ℕ) : ℝ) * odeLogCoeff x₀ (k - 1) (j - 2) else 0)
    - (if 2 ≤ k then ((2 * j - 3 : ℕ) : ℝ) * ((j - 1 - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 2)
      (j - 2) else 0) + (if 3 ≤ k then ((j - k : ℕ) : ℝ) * ((j - 1 - k : ℕ) : ℝ) *
      odeLogCoeff x₀ (k - 3) (j - 2) else 0) - ((j - 1 : ℕ) : ℝ) * odeLogCoeff x₀ k (j - 1) +
    (if 1 ≤ k then ((j - 1 - k : ℕ) : ℝ) * odeLogCoeff x₀ (k - 1) (j - 1) else 0) -
    ∑ r ∈ Finset.Icc 1 (j - 1), ∑ p ∈ Finset.Icc (k + r + 1 - j) (min k (r - 1)),
      odeLogCoeff x₀ p r * odeLogCoeff x₀ (k - p) (j - r) = 0 := by
  have hsplit : (∑ r ∈ Finset.Icc 1 (j - 1), ∑ p ∈ Finset.Icc (k + r + 1 - j) (min k (r - 1)),
      odeLogCoeff x₀ p r * odeLogCoeff x₀ (k - p) (j - r)) = -2 * odeLogCoeff x₀ k (j - 1) +
      odeLogB x₀ k j := by
    rw [show j - 1 = (j - 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ j - 2 + 1),
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < j - 2 + 1),
      show j - 2 + 1 - 1 = j - 2 by omega, Finset.Ico_add_one_right_eq_Icc,
      show (1 : ℕ) + 1 = 2 by rfl, show j - 2 + 1 = j - 1 by omega,
      show k + 1 + 1 - j = 0 by omega, show min k (1 - 1) = 0 by omega, Finset.Icc_self,
      show k + (j - 1) + 1 - j = k by omega, show min k (j - 2) = k by omega, Finset.Icc_self,
      show j - (j - 1) = 1 by omega]
    simp only [Finset.sum_singleton, tsub_zero, tsub_self, odeLogCoeff]; dsimp [odeLogB]; ring
  rw [hsplit, odeLogCoeff_recurrence_eq x₀ hj hk, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  field_simp [sub_ne_zero.mpr (by exact_mod_cast (by omega : 3 ≠ j) : (3 : ℝ) ≠ j)]; ring
/-- `N`-term truncation of the logarithmic-inverse-power asymptotic expansion. -/
def odeLogSum (x₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 N,
  (∑ k ∈ Finset.range j, odeLogCoeff x₀ k j * (Real.log x) ^ (j - 1 - k)) * (-x) ^ (-(j : ℤ))
/-- Definitional unfolding of `odeLogSum`. -/
theorem odeLogSum_def (x₀ : ℝ) (N : ℕ) (x : ℝ) : odeLogSum x₀ N x = ∑ j ∈ Finset.Icc 1 N, (∑ k ∈
    Finset.range j, odeLogCoeff x₀ k j * (Real.log x) ^ (j - 1 - k)) * (-x) ^ (-(j : ℤ)) := rfl
private def logInvPow (j p : ℕ) (x : ℝ) : ℝ := (Real.log x) ^ p * (-x) ^ (-(j : ℤ))
private lemma hasDerivAt_logInvPow (j p : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (logInvPow j p)
    ((j : ℝ) * logInvPow (j + 1) p x - (p : ℝ) * logInvPow (j + 1) (p - 1) x) x := by
  have hd_neg : HasDerivAt (fun y : ℝ ↦ (-y) ^ (-(j : ℤ))) ((j : ℝ) * (-x) ^ (-((j + 1 : ℕ) : ℤ)))
      x := ((hasDerivAt_zpow (-(j : ℤ)) (-x) (Or.inl (neg_ne_zero.mpr hx.ne'))).comp x
    (hasDerivAt_neg x)).congr_deriv (by
      rw [show (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) - 1 by push_cast; ring, Int.cast_neg,
        Int.cast_natCast]; ring)
  have hd_pow : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ p) ((p : ℝ) * (Real.log x) ^ (p - 1) * x⁻¹)
      x := by rcases p with _ | q; · simp [hasDerivAt_const]
              · simpa [Nat.add_sub_cancel] using ((Real.hasDerivAt_log hx.ne').fun_pow (q + 1))
  refine (hd_pow.mul hd_neg).congr_deriv ?_; rcases p with _ | q; · simp [logInvPow]
  have hxinv : x⁻¹ * (-x) ^ (-(j : ℤ)) = -(-x) ^ (-((j + 1 : ℕ) : ℤ)) := by
    rw [show (-((j + 1 : ℕ) : ℤ)) = (-1 : ℤ) + (-(j : ℤ)) by push_cast; ring,
      zpow_add₀ (neg_ne_zero.mpr hx.ne'), zpow_neg_one]; field_simp [hx.ne']
  simp only [logInvPow, Nat.add_sub_cancel]; rw [mul_assoc, mul_assoc, hxinv]; ring
private lemma hasDerivAt_odeLogSum (x₀ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (odeLogSum x₀ N) (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range j, odeLogCoeff x₀ k j *
      ((j : ℝ) * logInvPow (j + 1) (j - 1 - k) x - ((j - 1 - k : ℕ) : ℝ) * logInvPow (j + 1)
      (j - 2 - k) x)) x := by
  rw [show odeLogSum x₀ N = fun y ↦ ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range j, odeLogCoeff x₀ k j
    * logInvPow j (j - 1 - k) y from funext fun y ↦ by
      simp [odeLogSum_def, logInvPow, Finset.sum_mul, mul_assoc]]
  refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
  convert (hasDerivAt_logInvPow j (j - 1 - k) hx).const_mul (odeLogCoeff x₀ k j) using 1
  rw [show j - 1 - k - 1 = j - 2 - k by omega]
private lemma hasDerivAt_deriv_odeLogSum (x₀ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (odeLogSum x₀ N)) (∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range j,
      odeLogCoeff x₀ k j * ((j : ℝ) * (((j + 1 : ℕ) : ℝ) * logInvPow (j + 2) (j - 1 - k) x -
        ((j - 1 - k : ℕ) : ℝ) * logInvPow (j + 2) (j - 2 - k) x) - ((j - 1 - k : ℕ) : ℝ) *
        (((j + 1 : ℕ) : ℝ) * logInvPow (j + 2) (j - 2 - k) x - ((j - 2 - k : ℕ) : ℝ) * logInvPow
          (j + 2) (j - 3 - k) x))) x := by
  have hev : deriv (odeLogSum x₀ N) =ᶠ[𝓝 x] fun y ↦ ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range j,
      odeLogCoeff x₀ k j * ((j : ℝ) * logInvPow (j + 1) (j - 1 - k) y - ((j - 1 - k : ℕ) : ℝ) *
        logInvPow (j + 1) (j - 2 - k) y) := Filter.Eventually.mono
    (isOpen_Ioi.mem_nhds hx) fun y hy ↦ (hasDerivAt_odeLogSum x₀ N hy).deriv
  refine (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_).congr_of_eventuallyEq hev
  convert (((hasDerivAt_logInvPow (j + 1) (j - 1 - k) hx).const_mul (j : ℝ)).sub
    ((hasDerivAt_logInvPow (j + 1) (j - 2 - k) hx).const_mul ((j - 1 - k : ℕ) : ℝ))).const_mul
    (odeLogCoeff x₀ k j) using 1
  rw [show j - 1 - k - 1 = j - 2 - k by omega, show j - 2 - k - 1 = j - 3 - k by omega]
private lemma log_pow_le_isBigO {k n : ℕ} (hk : k ≤ n) :
    (fun x : ℝ ↦ (Real.log x) ^ k) =O[atTop] (fun x : ℝ ↦ (Real.log x) ^ n) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ ?_⟩
  have hl1 : 1 ≤ Real.log x := (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hx
  simpa [abs_of_nonneg (zero_le_one.trans hl1)] using pow_le_pow_right₀ hl1 hk
private def odeLogPoly (x₀ : ℝ) (j : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range j, odeLogCoeff x₀ k j * L ^ (j - 1 - k)
private lemma odeLogPoly_isBigO (x₀ : ℝ) (j : ℕ) : (fun x : ℝ ↦ odeLogPoly x₀ j (Real.log x))
    =O[atTop] (fun x : ℝ ↦ (Real.log x) ^ (j - 1)) := Asymptotics.IsBigO.fun_sum fun k hk ↦
  (log_pow_le_isBigO (by have := Finset.mem_range.mp hk; omega)).const_mul_left _
private lemma log8_mul_neg_inv_isBigO {m : ℕ} (hm8 : 8 ≤ m) : (fun x : ℝ ↦ (Real.log x) ^ 8 *
    (-x) ^ (-(m : ℤ))) =O[atTop] (fun x : ℝ ↦ x ^ (-7 : ℤ) * (Real.log x) ^ 5) := by
  have hpow : (fun x : ℝ ↦ (Real.log x) ^ 8) =o[atTop] (fun x : ℝ ↦ x) := ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 8)).pow (n := 8) (by decide)).congr' EventuallyEq.rfl
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), hpow.bound one_pos] with x hx hbd
  have hx1 : 1 ≤ x := (one_le_exp zero_le_one).trans hx
  have hl1 : 1 ≤ Real.log x := (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) hx
  have hlog : |(Real.log x) ^ 8| ≤ x := by
    simpa [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hx1)] using hbd
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg,
    abs_of_pos (zero_lt_one.trans_le hx1), abs_of_nonneg (zpow_nonneg (zero_le_one.trans hx1) _)]
  calc |(Real.log x) ^ 8| * x ^ (-(m : ℤ)) ≤ x * x ^ (-(m : ℤ)) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = x ^ (1 - (m : ℤ)) := by rw [sub_eq_add_neg, zpow_add₀ (by positivity), zpow_one]
    _ ≤ x ^ (-7 : ℤ) := zpow_le_zpow_right₀ hx1 (by omega)
    _ ≤ x ^ (-7 : ℤ) * |(Real.log x) ^ 5| := by
        rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hl1) _)]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
private lemma sum_Icc_nat (a b : ℕ) (f : ℕ → ℝ) : ∑ x ∈ Finset.Icc a b, f x =
    ((List.range' a (b + 1 - a)).map f).sum := by rw [Nat.Icc_eq_range']; rfl
private lemma sum_Icc_1_5 (f : ℕ → ℝ) : ∑ j ∈ Finset.Icc 1 5, f j = f 1 + f 2 + f 3 + f 4 + f 5 :=
  by rw [sum_Icc_nat]; simp [List.range'_succ, add_assoc]
private lemma and12 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h1 : p1) (h2 : p2) (h3 : p3)
    (h4 : p4) (h5 : p5) (h6 : p6) (h7 : p7) (h8 : p8) (h9 : p9) (h10 : p10) (h11 : p11)
    (h12 : p12) : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
/-- Five-term residual `φ'' - φ' - φ^2` of `odeLogSum x₀ 5` is `O(x^{-7} (log x)^5)`. -/
theorem odeLogSum_five_residual (x₀ : ℝ) :
    ((fun x : ℝ ↦ deriv (deriv (odeLogSum x₀ 5)) x - deriv (odeLogSum x₀ 5) x -
      (odeLogSum x₀ 5 x) ^ 2) =O[atTop] (fun x : ℝ ↦ x ^ (-7 : ℤ) * (Real.log x) ^ 5)) ∧
    ((fun x : ℝ ↦ deriv (deriv (odeLogSum x₀ 5)) x - deriv (odeLogSum x₀ 5) x -
      (odeLogSum x₀ 5 x) ^ 2) =O[atTop] (fun x : ℝ ↦ x ^ (-6 : ℤ) * (Real.log x) ^ 5)) := by
  let c := odeLogCoeff x₀; have hb := odeLogCoeff_base_eq x₀
  have hc (j k : ℕ) (hj : 4 ≤ j := by decide) (hk : k ≤ j - 2 := by decide) :=
    odeLog_recurrence_cancels_at x₀ hj hk
  have hall := and12 (hc 4 0) (hc 4 1) (hc 4 2) (hc 5 0) (hc 5 1) (hc 5 2) (hc 5 3) (hc 6 0)
    (hc 6 1) (hc 6 2) (hc 6 3) (hc 6 4)
  simp only [sum_Icc_nat, min_def] at hall; norm_num at hall
  iterate 2 (simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at hall; norm_num at hall)
  simp only [hb.1, hb.2.1, hb.2.2.1] at hall
  obtain ⟨hc40, hc41, hc42, hc50, hc51, hc52, hc53, hc60, hc61, hc62, hc63, hc64⟩ := hall
  let P2 := odeLogPoly x₀ 2; let P3 := odeLogPoly x₀ 3; let P4 := odeLogPoly x₀ 4
  let P5 := odeLogPoly x₀ 5; let Lf := Real.log
  let D25 : ℝ → ℝ := fun L ↦ (30 * c 0 5) * L ^ 4 + (30 * c 1 5 - 44 * c 0 5) * L ^ 3 +
    (30 * c 2 5 - 33 * c 1 5 + 12 * c 0 5) * L ^ 2 + (30 * c 3 5 - 22 * c 2 5 + 6 * c 1 5) * L +
    (30 * c 4 5 - 11 * c 3 5 + 2 * c 2 5)
  let rem : ℝ → ℝ := fun x ↦ D25 (Lf x) * (-x) ^ (-7 : ℤ) - 2 * P2 (Lf x) * P5 (Lf x) *
      (-x) ^ (-7 : ℤ) - 2 * P3 (Lf x) * P4 (Lf x) * (-x) ^ (-7 : ℤ) - 2 * P3 (Lf x) * P5 (Lf x) *
      (-x) ^ (-8 : ℤ) - 1 * P4 (Lf x) * P4 (Lf x) * (-x) ^ (-8 : ℤ) - 2 * P4 (Lf x) * P5 (Lf x) *
      (-x) ^ (-9 : ℤ) - 1 * P5 (Lf x) * P5 (Lf x) * (-x) ^ (-10 : ℤ)
  have h57 : (fun x : ℝ ↦ deriv (deriv (odeLogSum x₀ 5)) x - deriv (odeLogSum x₀ 5) x -
      (odeLogSum x₀ 5 x) ^ 2) =O[atTop] (fun x : ℝ ↦ x ^ (-7 : ℤ) * (Lf x) ^ 5) := by
    have hev : (fun x : ℝ ↦ deriv (deriv (odeLogSum x₀ 5)) x - deriv (odeLogSum x₀ 5) x -
        (odeLogSum x₀ 5 x) ^ 2) =ᶠ[atTop] rem := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      dsimp only [rem, D25, P2, P3, P4, P5, odeLogPoly, Lf]; set y := (-x)⁻¹
      have hpow (j : ℕ) : (-x) ^ (-(j : ℤ)) = y ^ j := by rw [zpow_neg, zpow_natCast, inv_pow]
      rw [(hasDerivAt_deriv_odeLogSum x₀ 5 hx).deriv, (hasDerivAt_odeLogSum x₀ 5 hx).deriv,
        odeLogSum_def]
      simp only [sum_Icc_1_5, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, logInvPow,
        hpow, show (-x) ^ (-7 : ℤ) = y ^ 7 from hpow 7, show (-x) ^ (-8 : ℤ) = y ^ 8 from hpow 8,
        show (-x) ^ (-9 : ℤ) = y ^ 9 from hpow 9, show (-x) ^ (-10 : ℤ) = y ^ 10 from hpow 10]
      set L := Real.log x; norm_num; simp only [hb.1, hb.2.1, hb.2.2.1]
      linear_combination y ^ 4 * (L ^ 2 * hc40 + L * hc41 + hc42) + y ^ 5 * (L ^ 3 * hc50 +
        L ^ 2 * hc51 + L * hc52 + hc53) + y ^ 6 * (L ^ 4 * hc60 + L ^ 3 * hc61 + L ^ 2 * hc62 +
        L * hc63 + hc64)
    have hl5 (k : ℕ) (a : ℝ) (hk : k ≤ 5 := by decide) := (log_pow_le_isBigO hk).const_mul_left a
    have hD25 : (fun x ↦ D25 (Lf x)) =O[atTop] (fun x ↦ (Lf x) ^ 5) :=
      ((((hl5 4 _).add (hl5 3 _)).add (hl5 2 _)).add (hl5 1 _)).add (hl5 0 _) |>.congr_left
        fun _ ↦ by dsimp [D25]; rw [pow_one, pow_zero, mul_one]
    have hx7 : (fun x : ℝ ↦ (-x) ^ (-7 : ℤ)) =O[atTop] (fun x : ℝ ↦ x ^ (-7 : ℤ)) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (eventually_gt_atTop 0).mono fun x hx ↦ by
        simp [Real.norm_eq_abs, abs_of_pos hx]⟩
    have hmulO (a b n : ℕ) (k : ℝ) (h : a - 1 + (b - 1) ≤ n) :=
      ((((odeLogPoly_isBigO x₀ a).const_mul_left k).mul (odeLogPoly_isBigO x₀ b)).congr_right
        fun _ ↦ by rw [← pow_add]).trans (log_pow_le_isBigO h)
    have hm7 (a b : ℕ) (k : ℝ) (hab : a - 1 + (b - 1) ≤ 5 := by decide) :=
      ((hmulO a b 5 k hab).mul hx7).congr_right fun _ ↦ mul_comm _ _
    have hm8 (a b m : ℕ) (k : ℝ) (hm : 8 ≤ m := by decide) (hab : a - 1 + (b - 1) ≤ 8 := by decide)
        := ((hmulO a b 8 k hab).mul (Asymptotics.isBigO_refl _ atTop)).trans
      (log8_mul_neg_inv_isBigO hm)
    exact ((hD25.mul hx7).congr_right fun _ ↦ mul_comm _ _) |>.sub (hm7 2 5 2) |>.sub
      (hm7 3 4 2) |>.sub (hm8 3 5 8 2) |>.sub (hm8 4 4 8 1) |>.sub (hm8 4 5 9 2) |>.sub
      (hm8 5 5 10 1) |>.congr' hev.symm EventuallyEq.rfl
  have h76 : (fun x : ℝ ↦ x ^ (-7 : ℤ) * (Lf x) ^ 5) =O[atTop] (fun x : ℝ ↦ x ^ (-6 : ℤ) *
      (Lf x) ^ 5) := Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun x hx ↦ by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg
      (zero_le_one.trans hx) _), abs_of_nonneg (zpow_nonneg (zero_le_one.trans hx) _)]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hx (by norm_num)) (abs_nonneg _)⟩
  exact ⟨h57, h57.trans h76⟩

/-! ### 2. `ξ = e^{z/5}` Equianharmonic and Fisher ODE Reductions -/
/-- Exponential-power change `φ(z) = (1 / 25) e^{2 z / 5} v(e^{z / 5})`. -/
def xiTransform (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 25 : ℂ) * Complex.exp (2 * z / 5) * v (Complex.exp (z / 5))
/-- Definitional unfolding of `xiTransform`. -/
theorem xiTransform_def (v : ℂ → ℂ) (z : ℂ) : xiTransform v z =
    (1 / 25 : ℂ) * Complex.exp (2 * z / 5) * v (Complex.exp (z / 5)) := rfl
private lemma exp_2_div_5 (z : ℂ) : Complex.exp (2 * z / 5) = Complex.exp (z / 5) ^ 2 := by
  rw [show (2 * z / 5 : ℂ) = z / 5 + z / 5 by ring, Complex.exp_add, sq]
private lemma hasDerivAt_exp_5 (a z : ℂ) : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w / 5))
    ((a / 5) * Complex.exp (a * z / 5)) z := by
  convert ((hasDerivAt_id' z).const_mul (a / 5)).cexp using 1; · ext w; ring_nf
  · rw [show a * z / 5 = (a / 5) * z by ring]; ring
/-- Exact first complex derivative of `xiTransform v`. -/
theorem hasDerivAt_xiTransform {v : ℂ → ℂ} {z : ℂ}
    (hv : DifferentiableAt ℂ v (Complex.exp (z / 5))) : HasDerivAt (xiTransform v) ((1 / 125 : ℂ) *
    Complex.exp (2 * z / 5) * (2 * v (Complex.exp (z / 5)) + Complex.exp (z / 5) * deriv v
    (Complex.exp (z / 5)))) z := by
  refine (((hasDerivAt_exp_5 2 z).const_mul (1 / 25 : ℂ)).mul (hv.hasDerivAt.comp z
    (by simpa using hasDerivAt_exp_5 1 z))).congr_deriv (by simp only [Function.comp_def]; ring)
/-- Exact second complex derivative of `xiTransform v`. -/
theorem hasDerivAt_deriv_xiTransform {v : ℂ → ℂ} {z : ℂ}
    (hv1 : ∀ᶠ η in 𝓝 (Complex.exp (z / 5)), DifferentiableAt ℂ v η)
    (hv2 : DifferentiableAt ℂ (deriv v) (Complex.exp (z / 5))) :
    HasDerivAt (deriv (xiTransform v)) ((1 / 625 : ℂ) * Complex.exp (2 * z / 5) *
      (Complex.exp (z / 5) ^ 2 * deriv (deriv v) (Complex.exp (z / 5)) + 5 * Complex.exp (z / 5) *
      deriv v (Complex.exp (z / 5)) + 4 * v (Complex.exp (z / 5)))) z := by
  have hev : deriv (xiTransform v) =ᶠ[𝓝 z] fun w ↦ (1 / 125 : ℂ) * Complex.exp (2 * w / 5) * (2 *
      v (Complex.exp (w / 5)) + Complex.exp (w / 5) * deriv v (Complex.exp (w / 5))) :=
    ((by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.exp (w / 5)) z).eventually hv1).mono
      fun w hw ↦ (hasDerivAt_xiTransform hw).deriv
  have he1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (w / 5)) ((1 / 5 : ℂ) * Complex.exp (z / 5)) z :=
    by simpa using hasDerivAt_exp_5 1 z
  refine ((((hasDerivAt_exp_5 2 z).const_mul (1 / 125 : ℂ)).mul (((hv1.self_of_nhds.hasDerivAt.comp
    z he1).const_mul 2).add (he1.mul (hv2.hasDerivAt.comp z he1)))).congr_of_eventuallyEq
      hev).congr_deriv (by simp only [Pi.add_apply, Pi.mul_apply, Function.comp_def]; ring)
private lemma xiTransform_ode_lhs {v : ℂ → ℂ} {z : ℂ}
    (hv1 : ∀ᶠ η in 𝓝 (Complex.exp (z / 5)), DifferentiableAt ℂ v η)
    (hv2 : DifferentiableAt ℂ (deriv v) (Complex.exp (z / 5))) : let ξ := Complex.exp (z / 5)
    deriv (deriv (xiTransform v)) z - deriv (xiTransform v) z = ((1 / 625 : ℂ) * ξ ^ 4) *
      (deriv (deriv v) ξ - (6 / ξ ^ 2) * v ξ) := by
  dsimp only; set ξ := Complex.exp (z / 5); have hξ0 : ξ ≠ 0 := Complex.exp_ne_zero _
  rw [(hasDerivAt_xiTransform hv1.self_of_nhds).deriv, (hasDerivAt_deriv_xiTransform hv1 hv2).deriv,
    exp_2_div_5 z]; field_simp [hξ0]; ring
/-- Pointwise equivalence: `φ''(z) - φ'(z) = φ(z)^2` iff `v''(ξ) - (6 / ξ^2) v(ξ) = v(ξ)^2`. -/
theorem xiTransformODE_iff (v : ℂ → ℂ) (z : ℂ)
    (hv1 : ∀ᶠ η in 𝓝 (Complex.exp (z / 5)), DifferentiableAt ℂ v η)
    (hv2 : DifferentiableAt ℂ (deriv v) (Complex.exp (z / 5))) : let ξ := Complex.exp (z / 5)
    DifferentiableAt ℂ (xiTransform v) z ∧ DifferentiableAt ℂ (deriv (xiTransform v)) z ∧
      (deriv (deriv (xiTransform v)) z - deriv (xiTransform v) z = (xiTransform v z) ^ 2 ↔
        deriv (deriv v) ξ - (6 / ξ ^ 2) * v ξ = (v ξ) ^ 2) := by
  refine ⟨(hasDerivAt_xiTransform hv1.self_of_nhds).differentiableAt,
    (hasDerivAt_deriv_xiTransform hv1 hv2).differentiableAt, ?_⟩
  rw [xiTransform_ode_lhs hv1 hv2, xiTransform_def, exp_2_div_5 z, show ((1 / 25 : ℂ) *
      Complex.exp (z / 5) ^ 2 * v (Complex.exp (z / 5))) ^ 2 = ((1 / 625 : ℂ) * Complex.exp
      (z / 5) ^ 4) * (v (Complex.exp (z / 5))) ^ 2 by ring]
  exact mul_right_inj' (mul_ne_zero (by norm_num) (pow_ne_zero 4 (Complex.exp_ne_zero _)))
private lemma xiLocalInv_props (z : ℂ) : let ξ := Complex.exp (z / 5)
    let ψ : ℂ → ℂ := fun η ↦ 5 * Complex.log (η / ξ) + z; ψ ξ = z ∧ ContinuousAt ψ ξ ∧
      (∀ᶠ η in 𝓝 ξ, DifferentiableAt ℂ ψ η) ∧ (∀ᶠ η in 𝓝 ξ, Complex.exp (ψ η / 5) = η) := by
  set ξ := Complex.exp (z / 5); have hξ0 : ξ ≠ 0 := Complex.exp_ne_zero _
  have hdiv : ContinuousAt (fun η : ℂ ↦ η / ξ) ξ := continuousAt_id.div_const ξ
  have h1 : ξ / ξ ∈ Complex.slitPlane := by rw [div_self hξ0]; exact one_mem_slitPlane
  refine ⟨by simp [div_self hξ0], (continuousAt_const.mul ((Complex.differentiableAt_log
    h1).continuousAt.comp (f := fun η ↦ η / ξ) hdiv)).add continuousAt_const,
    Filter.Eventually.mono (hdiv.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1)) fun η hη
      ↦ ((Complex.differentiableAt_log hη).comp η (f := fun η ↦ η / ξ)
        (differentiableAt_id.div_const ξ)).const_mul 5 |>.add_const z,
    Filter.Eventually.mono (hdiv.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by
      rw [div_self hξ0]; exact one_ne_zero))) fun η (hη : η / ξ ≠ 0) ↦ by
    rw [show (5 * Complex.log (η / ξ) + z) / 5 = Complex.log (η / ξ) + z / 5 by ring,
      Complex.exp_add, Complex.exp_log hη, div_mul_cancel₀ η hξ0]⟩
/-- Equivalence of `IsComplexSec4ODEOn (xiTransform v) Ω` and `v'' - (6 / ξ^2) v = v^2`. -/
theorem isComplexSec4ODEOn_xiTransform_iff {v : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsComplexSec4ODEOn (xiTransform v) Ω ↔ ∀ ξ ∈ (fun z ↦ Complex.exp (z / 5)) '' Ω,
      DifferentiableAt ℂ v ξ ∧ DifferentiableAt ℂ (deriv v) ξ ∧ deriv (deriv v) ξ - (6 / ξ ^ 2) *
      v ξ = (v ξ) ^ 2 := by
  constructor
  · rintro hφ _ ⟨z, hz, rfl⟩
    set ξ := Complex.exp (z / 5); have hξ0 : ξ ≠ 0 := Complex.exp_ne_zero _
    let ψ : ℂ → ℂ := fun η ↦ 5 * Complex.log (η / ξ) + z
    obtain ⟨hψξ, hψ_cont, hψ_diff, hψ_exp⟩ := xiLocalInv_props z
    have hφ_nhd := hψ_cont.eventually (Filter.Eventually.mono (hΩ.mem_nhds (hψξ.symm ▸ hz))
      fun w hw ↦ (hφ w hw).1)
    have hv_eq : v =ᶠ[𝓝 ξ] fun η ↦ 25 * Complex.exp (-2 * ψ η / 5) * xiTransform v (ψ η) :=
      hψ_exp.mono fun η hη ↦ by
        dsimp only at hη ⊢; rw [xiTransform_def, hη, show (-2 * ψ η / 5 : ℂ) = -(2 * ψ η / 5) by
          ring, Complex.exp_neg]; field_simp [Complex.exp_ne_zero]
    have hv1 : ∀ᶠ η in 𝓝 ξ, DifferentiableAt ℂ v η := (hv_eq.eventuallyEq_nhds.and (hψ_diff.and
      hφ_nhd)).mono fun η ⟨h_ev, hψd, hφd⟩ ↦ ((((hψd.const_mul (-2)).div_const 5).cexp.const_mul
      25).fun_mul (by simpa [Function.comp_def] using hφd.comp η hψd)).congr_of_eventuallyEq h_ev
    have hder_eq : deriv v =ᶠ[𝓝 ξ] fun η ↦ (125 / η) * Complex.exp (-2 * ψ η / 5) * deriv
        (xiTransform v) (ψ η) - (50 / η) * Complex.exp (-2 * ψ η / 5) * xiTransform v (ψ η) := by
      filter_upwards [hv1, hψ_exp, isOpen_compl_singleton.mem_nhds hξ0] with
        η _ hηexp (hη0 : η ≠ 0)
      have hd := (hasDerivAt_xiTransform (by rwa [hηexp])).deriv; rw [hηexp] at hd
      rw [hd, show (2 * (5 * Complex.log (η / ξ) + z) / 5 : ℂ) = 2 * ψ η / 5 from rfl,
        xiTransform_def, hηexp, show (-2 * ψ η / 5 : ℂ) = -(2 * ψ η / 5) by ring, Complex.exp_neg]
      field_simp [hη0, Complex.exp_ne_zero]; ring
    have hv2 : DifferentiableAt ℂ (deriv v) ξ := by
      have hψξd := hψ_diff.self_of_nhds; have hφz := hφ z hz
      have hexpd := ((hψξd.const_mul (-2)).div_const 5).cexp
      have hdiv (c : ℂ) := (differentiableAt_const c).fun_div differentiableAt_id hξ0
      exact (((hdiv 125).fun_mul hexpd).fun_mul ((hψξ.symm ▸ hφz.2.1).fun_comp' ξ hψξd) |>.fun_sub
        (((hdiv 50).fun_mul hexpd).fun_mul
          ((hψξ.symm ▸ hφz.1).fun_comp' ξ hψξd))).congr_of_eventuallyEq hder_eq
    exact ⟨hv1.self_of_nhds, hv2, (xiTransformODE_iff v z hv1 hv2).2.2.mp (hφ z hz).2.2⟩
  · intro hv z hz; obtain ⟨hψξ, hψ_cont, _, hψ_exp⟩ := xiLocalInv_props z
    have hv1 : ∀ᶠ η in 𝓝 (Complex.exp (z / 5)), DifferentiableAt ℂ v η := (hψ_cont.eventually
      (hΩ.mem_nhds (hψξ.symm ▸ hz)) |>.and hψ_exp).mono fun η ⟨hηΩ, hηexp⟩ ↦ (hv η ⟨_, hηΩ,
      hηexp⟩).1
    have hpt := hv _ ⟨z, hz, rfl⟩; have hode := xiTransformODE_iff v z hv1 hpt.2.1
    exact ⟨hode.1, hode.2.1, hode.2.2.mpr hpt.2.2⟩
/-- Matching asymptotics `v(ξ) ~ 25 a ξ^3 ↔ φ(z) ~ a e^z` as `ξ → 0` (`Re z → -∞`) under
`ξ = e^{z / 5}`, `φ(z) = (1 / 25) e^{2 z / 5} v(ξ)`. -/
theorem xiTransform_asympt_iff (a : ℂ) (v : ℂ → ℂ) :
    ((fun ξ : ℂ ↦ v ξ - 25 * a * ξ ^ 3) =o[𝓝[≠] 0] (fun ξ : ℂ ↦ ξ ^ 3)) ↔
      ((fun z : ℂ ↦ xiTransform v z - a * Complex.exp z) =o[comap Complex.re atBot]
        Complex.exp) := by
  have hexp_cube (w : ℂ) : Complex.exp w = Complex.exp (2 * w / 5) * Complex.exp (w / 5) ^ 3 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcomp_id (z : ℂ) : xiTransform v z - a * Complex.exp z = (1 / 25 : ℂ) *
      Complex.exp (2 * z / 5) * (v (Complex.exp (z / 5)) - 25 * a * Complex.exp (z / 5) ^ 3) := by
    rw [xiTransform_def, hexp_cube z]; ring
  rw [Asymptotics.isLittleO_iff, Asymptotics.isLittleO_iff]; constructor
  · intro hv c hc
    have htend : Tendsto (fun z : ℂ ↦ Complex.exp (z / 5)) (comap Complex.re atBot) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        ((Real.tendsto_exp_atBot.comp ((@tendsto_comap ℂ ℝ Complex.re atBot).atBot_div_const
          (by norm_num : (0 : ℝ) < 5))).congr fun z ↦ by
            dsimp only [Function.comp_def]
            rw [Complex.norm_exp, ← Complex.ofReal_ofNat 5, Complex.div_ofReal_re]),
        Eventually.of_forall fun _ ↦ Complex.exp_ne_zero _⟩
    filter_upwards [htend (hv (by positivity : 0 < 25 * c))] with z hz
    rw [hcomp_id, hexp_cube z, norm_mul, norm_mul, norm_mul]
    have h125 : ‖(1 / 25 : ℂ)‖ = (1 / 25 : ℝ) := by norm_num
    rw [h125]
    nlinarith [norm_nonneg (Complex.exp (2 * z / 5)), norm_nonneg (Complex.exp (z / 5) ^ 3),
      mul_le_mul_of_nonneg_left hz (norm_nonneg (Complex.exp (2 * z / 5)))]
  · intro hφ c hc
    have hnorm : Tendsto (fun ξ : ℂ ↦ ‖ξ‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ h ↦ norm_pos_iff.mpr h⟩
    have htend : Tendsto (fun ξ : ℂ ↦ 5 * Complex.log ξ) (𝓝[≠] 0) (comap Complex.re atBot) := by
      rw [tendsto_comap_iff]; exact ((Real.tendsto_log_nhdsGT_zero.comp hnorm).const_mul_atBot
        (by norm_num : (0 : ℝ) < 5)).congr fun ξ ↦ by simp [Complex.log_re]
    filter_upwards [htend (hφ (by positivity : 0 < c / 25)), self_mem_nhdsWithin] with
      ξ hξ (hξ0 : ξ ≠ 0)
    change ‖xiTransform v (5 * Complex.log ξ) - a * Complex.exp (5 * Complex.log ξ)‖ ≤
      (c / 25) * ‖Complex.exp (5 * Complex.log ξ)‖ at hξ
    have hexp : Complex.exp ((5 * Complex.log ξ) / 5) = ξ := by
      rw [show (5 * Complex.log ξ) / 5 = Complex.log ξ by ring, Complex.exp_log hξ0]
    rw [hcomp_id, hexp_cube (5 * Complex.log ξ), hexp, norm_mul, norm_mul, norm_mul] at hξ
    have h125 : ‖(1 / 25 : ℂ)‖ = (1 / 25 : ℝ) := by norm_num
    rw [h125] at hξ
    have hE : 0 < ‖Complex.exp (2 * (5 * Complex.log ξ) / 5)‖ :=
      norm_pos_iff.mpr (Complex.exp_ne_zero _)
    exact le_of_mul_le_mul_left (by linarith :
      ‖Complex.exp (2 * (5 * Complex.log ξ) / 5)‖ * ‖v ξ - 25 * a * ξ ^ 3‖ ≤
      ‖Complex.exp (2 * (5 * Complex.log ξ) / 5)‖ * (c * ‖ξ ^ 3‖)) hE
/-- IVP I (`a = 1`) matching asymptotics `v(ξ) ~ 25 ξ^3 ↔ φ(z) ~ e^z` as `ξ → 0` (`Re z → -∞`). -/
theorem xiTransform_ivp1_asympt_iff (v : ℂ → ℂ) :
    ((fun ξ : ℂ ↦ v ξ - 25 * ξ ^ 3) =o[𝓝[≠] 0] (fun ξ : ℂ ↦ ξ ^ 3)) ↔
      ((fun z : ℂ ↦ xiTransform v z - Complex.exp z) =o[comap Complex.re atBot] Complex.exp) := by
  simpa using xiTransform_asympt_iff 1 v
/-- **Erratum (`eq:apxieq`, Appendix B.3, line 2065)**: for the IVP I solution `odeExpSeries 1`
(`φ(z) ~ e^z` as `Re z → -∞`), the inverse change of variables
`v(ξ) = 25 * ξ ^ (-2 : ℤ) * odeExpSeries 1 (5 * Complex.log ξ)` satisfies
`xiTransform v z = odeExpSeries 1 z` on `{z : ℂ | z.im ∈ Ioo (-5 * π) (5 * π)}`, solves
`v''(ξ) - (6 / ξ^2) v(ξ) = v(ξ)^2` on `{ξ ∈ Complex.slitPlane | ‖ξ‖ < 1}`, and obeys
`v(ξ) / ξ^3 → 25` along `𝓝[Complex.slitPlane] 0`, so `v(ξ) - 25 * ξ^3 = o(ξ^3)` holds while the
printed `v(ξ) - ξ^3 = o(ξ^3)` in `eq:apxieq` is false. -/
theorem erratum_apxieq_factor25_counterexample :
    let v_ivp1 : ℂ → ℂ := fun ξ ↦ 25 * ξ ^ (-2 : ℤ) * odeExpSeries 1 (5 * Complex.log ξ)
    ((fun z : ℂ ↦ odeExpSeries 1 z - Complex.exp z) =o[comap Complex.re atBot] Complex.exp) ∧
    (∀ z : ℂ, z.im ∈ Ioo (-5 * π) (5 * π) → xiTransform v_ivp1 z = odeExpSeries 1 z) ∧
    (∀ ξ ∈ Complex.slitPlane, ‖ξ‖ < 1 → DifferentiableAt ℂ v_ivp1 ξ ∧
      DifferentiableAt ℂ (deriv v_ivp1) ξ ∧
      deriv (deriv v_ivp1) ξ - (6 / ξ ^ 2) * v_ivp1 ξ = (v_ivp1 ξ) ^ 2) ∧
    Tendsto (fun ξ : ℂ ↦ v_ivp1 ξ / ξ ^ 3) (𝓝[Complex.slitPlane] 0) (𝓝 (25 : ℂ)) ∧
    ((fun ξ : ℂ ↦ v_ivp1 ξ - 25 * ξ ^ 3) =o[𝓝[Complex.slitPlane] 0] (fun ξ : ℂ ↦ ξ ^ 3)) ∧
    ¬ ((fun ξ : ℂ ↦ v_ivp1 ξ - ξ ^ 3) =o[𝓝[Complex.slitPlane] 0] (fun ξ : ℂ ↦ ξ ^ 3)) := by
  set v_ivp1 : ℂ → ℂ := fun ξ ↦ 25 * ξ ^ (-2 : ℤ) * odeExpSeries 1 (5 * Complex.log ξ)
  have ho_exp : (fun z : ℂ ↦ odeExpSeries 1 z - Complex.exp z) =o[comap Complex.re atBot]
      Complex.exp := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hev : ∀ᶠ z : ℂ in comap Complex.re atBot, Real.exp z.re ≤ min (1 / 2) (c / 2) :=
      tendsto_comap.eventually ((Real.tendsto_exp_atBot.eventually
        (gt_mem_nhds (by positivity : 0 < min (1 / 2) (c / 2)))).mono fun _ h ↦ h.le)
    filter_upwards [hev] with z hz
    have hbd := odeExpSeries_asympt (a := 1) (z := z) (by
      rw [norm_one, one_mul]; exact hz.trans (min_le_left _ _))
    rw [one_mul, norm_one, one_pow, mul_one, sq] at hbd
    rw [Complex.norm_exp]
    have hle : Real.exp z.re ≤ c / 2 := hz.trans (min_le_right _ _)
    nlinarith [Real.exp_pos z.re]
  have hxi_eq : ∀ z : ℂ, z.im ∈ Ioo (-5 * π) (5 * π) → xiTransform v_ivp1 z = odeExpSeries 1 z := by
    intro z hz
    have him : (z / 5).im ∈ Ioo (-π) π := by
      have h5 : (z / 5).im = z.im / 5 := by
        rw [← Complex.ofReal_ofNat 5, Complex.div_ofReal_im]
      rw [h5]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hlog : Complex.log (Complex.exp (z / 5)) = z / 5 := Complex.log_exp him.1 him.2.le
    dsimp only [v_ivp1]
    rw [xiTransform_def, exp_2_div_5 z, hlog, show 5 * (z / 5) = z by ring, zpow_neg,
      show (Complex.exp (z / 5)) ^ (2 : ℤ) = Complex.exp (z / 5) ^ 2 from zpow_ofNat _ 2]
    field_simp [pow_ne_zero 2 (Complex.exp_ne_zero (z / 5))]
  have hode_v : ∀ ξ ∈ Complex.slitPlane, ‖ξ‖ < 1 → DifferentiableAt ℂ v_ivp1 ξ ∧
      DifferentiableAt ℂ (deriv v_ivp1) ξ ∧
      deriv (deriv v_ivp1) ξ - (6 / ξ ^ 2) * v_ivp1 ξ = (v_ivp1 ξ) ^ 2 := by
    intro ξ hξ hnorm1
    let Ω : Set ℂ := {z : ℂ | z.re < 0 ∧ z.im ∈ Ioo (-5 * π) (5 * π)}
    have hΩ_open : IsOpen Ω := (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
    have hode_Ω : IsComplexSec4ODEOn (xiTransform v_ivp1) Ω := fun z hz ↦ by
      have hev : xiTransform v_ivp1 =ᶠ[𝓝 z] odeExpSeries 1 :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hz) fun w hw ↦ hxi_eq w hw.2
      have hsol := odeExpSeries_solves_ode 1 z (by
        change ‖(1 : ℂ)‖ * Real.exp z.re < 1
        rw [norm_one, one_mul]; exact Real.exp_lt_one_iff.mpr hz.1)
      have hev' : deriv (xiTransform v_ivp1) =ᶠ[𝓝 z] deriv (odeExpSeries 1) :=
        hev.eventuallyEq_nhds.mono fun w hw ↦ hw.deriv_eq
      exact ⟨hsol.1.congr_of_eventuallyEq hev, hsol.2.1.congr_of_eventuallyEq hev', by
        rw [hev'.deriv_eq, hev.deriv_eq, hev.eq_of_nhds]; exact hsol.2.2⟩
    refine (isComplexSec4ODEOn_xiTransform_iff (v := v_ivp1) hΩ_open).mp hode_Ω ξ ?_
    refine ⟨5 * Complex.log ξ, ⟨?_, ?_⟩, ?_⟩
    · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.log_re, zero_mul,
        sub_zero]
      have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hξ)
      nlinarith [Real.log_neg hpos hnorm1]
    · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.log_im, zero_mul,
        add_zero]
      have harg := Complex.arg_mem_Ioc ξ
      have hne : ξ.arg ≠ π := Complex.slitPlane_arg_ne_pi hξ
      have hlt : ξ.arg < π := lt_of_le_of_ne harg.2 hne
      exact ⟨by linarith [harg.1], by linarith [hlt]⟩
    · dsimp only
      rw [show 5 * Complex.log ξ / 5 = Complex.log ξ by ring,
        Complex.exp_log (Complex.slitPlane_ne_zero hξ)]
  have hnorm_slit : Tendsto (fun ξ : ℂ ↦ ‖ξ‖) (𝓝[Complex.slitPlane] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (continuous_norm.continuousWithinAt (x := (0 : ℂ))
        (s := Complex.slitPlane)).tendsto,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦
        norm_pos_iff.mpr (Complex.slitPlane_ne_zero h)⟩
  have hlog_bot : Tendsto (fun ξ : ℂ ↦ 5 * Complex.log ξ) (𝓝[Complex.slitPlane] 0)
      (comap Complex.re atBot) := by
    rw [tendsto_comap_iff]
    exact ((Real.tendsto_log_nhdsGT_zero.comp hnorm_slit).const_mul_atBot
      (by norm_num : (0 : ℝ) < 5)).congr fun ξ ↦ by simp [Complex.log_re]
  have ho_slit : (fun ξ : ℂ ↦ v_ivp1 ξ - 25 * ξ ^ 3) =o[𝓝[Complex.slitPlane] 0]
      (fun ξ : ℂ ↦ ξ ^ 3) := by
    refine (((Asymptotics.isBigO_refl (fun ξ : ℂ ↦ ξ ^ (-2 : ℤ))
      (𝓝[Complex.slitPlane] 0)).const_mul_left 25).mul_isLittleO
      (ho_exp.comp_tendsto hlog_bot)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξ
      have hexp5 : Complex.exp (5 * Complex.log ξ) = ξ ^ 5 := by
        rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log hξ0]
      dsimp only [v_ivp1, Function.comp_def]
      rw [hexp5, zpow_neg, show ξ ^ (2 : ℤ) = ξ ^ 2 from zpow_ofNat ξ 2]
      field_simp [hξ0]
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξ
      have hexp5 : Complex.exp (5 * Complex.log ξ) = ξ ^ 5 := by
        rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log hξ0]
      dsimp only [Function.comp_def]
      rw [hexp5, zpow_neg, show ξ ^ (2 : ℤ) = ξ ^ 2 from zpow_ofNat ξ 2]
      field_simp [hξ0]
  have htend_div : Tendsto (fun ξ : ℂ ↦ v_ivp1 ξ / ξ ^ 3) (𝓝[Complex.slitPlane] 0)
      (𝓝 (25 : ℂ)) := by
    have h0 := ho_slit.tendsto_div_nhds_zero
    exact (by simpa using h0.add (tendsto_const_nhds (x := (25 : ℂ))) :
      Tendsto (fun ξ : ℂ ↦ (v_ivp1 ξ - 25 * ξ ^ 3) / ξ ^ 3 + 25) (𝓝[Complex.slitPlane] 0)
        (𝓝 (25 : ℂ))).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ by
      have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξ
      dsimp only; field_simp [hξ0]; ring)
  refine ⟨ho_exp, hxi_eq, hode_v, htend_div, ho_slit, fun ho_bad ↦ ?_⟩
  have _instNeBot : (𝓝[Complex.slitPlane] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    exact fun ε hε ↦ ⟨((ε / 2 : ℝ) : ℂ), Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith)),
      by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]; linarith⟩
  have htend_one : Tendsto (fun ξ : ℂ ↦ v_ivp1 ξ / ξ ^ 3) (𝓝[Complex.slitPlane] 0)
      (𝓝 (1 : ℂ)) := by
    have h0 := ho_bad.tendsto_div_nhds_zero
    exact (by simpa using h0.add (tendsto_const_nhds (x := (1 : ℂ))) :
      Tendsto (fun ξ : ℂ ↦ (v_ivp1 ξ - ξ ^ 3) / ξ ^ 3 + 1) (𝓝[Complex.slitPlane] 0)
        (𝓝 (1 : ℂ))).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ by
      have hξ0 : ξ ≠ 0 := Complex.slitPlane_ne_zero hξ
      dsimp only; field_simp [hξ0]; ring)
  have h25_eq_1 : (25 : ℂ) = 1 := tendsto_nhds_unique htend_div htend_one
  norm_num at h25_eq_1
/-- Dropping `-6 / ξ^2 * v` matches `v'' = v^2` and `φ'' - φ' + (6 / 25) φ = φ^2`. -/
theorem xiTransform_dropped_ode_iff (v : ℂ → ℂ) (z : ℂ)
    (hv1 : ∀ᶠ η in 𝓝 (Complex.exp (z / 5)), DifferentiableAt ℂ v η)
    (hv2 : DifferentiableAt ℂ (deriv v) (Complex.exp (z / 5))) : let ξ := Complex.exp (z / 5)
    deriv (deriv (xiTransform v)) z - deriv (xiTransform v) z + (6 / 25 : ℂ) * xiTransform v z =
        (xiTransform v z) ^ 2 ↔ deriv (deriv v) ξ = (v ξ) ^ 2 := by
  dsimp only; set ξ := Complex.exp (z / 5); have hξ0 : ξ ≠ 0 := Complex.exp_ne_zero _
  rw [xiTransform_ode_lhs hv1 hv2, xiTransform_def, exp_2_div_5 z, show ((1 / 625 : ℂ) * ξ ^ 4) *
      (deriv (deriv v) ξ - (6 / ξ ^ 2) * v ξ) + (6 / 25 : ℂ) * ((1 / 25 : ℂ) * ξ ^ 2 * v ξ) =
      ((1 / 625 : ℂ) * ξ ^ 4) * deriv (deriv v) ξ by field_simp [hξ0]; ring, show ((1 / 25 : ℂ) *
      ξ ^ 2 * v ξ) ^ 2 = ((1 / 625 : ℂ) * ξ ^ 4) * (v ξ) ^ 2 by ring]
  exact mul_right_inj' (mul_ne_zero (by norm_num) (pow_ne_zero 4 hξ0))
/-- Equivalence between `φ'' - φ' + (6 / 25) φ = φ^2` and Fisher's traveling-wave ODE. -/
theorem fisherODE_iff (u : ℝ → ℝ) (z : ℝ) (hu1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w)
    (hu2 : DifferentiableAt ℝ (deriv u) z) : let x : ℝ := -5 * z / Real.sqrt 6
    let φ : ℝ → ℝ := fun w ↦ (6 / 25 : ℝ) * u (-Real.sqrt 6 / 5 * w)
    DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x ∧ (deriv (deriv φ) x - deriv φ x +
      (6 / 25 : ℝ) * φ x = (φ x) ^ 2 ↔ deriv (deriv u) z + (5 / Real.sqrt 6) * deriv u z + u z *
      (1 - u z) = 0) := by
  set x : ℝ := -5 * z / Real.sqrt 6; let k : ℝ := -Real.sqrt 6 / 5
  let φ : ℝ → ℝ := fun w ↦ (6 / 25 : ℝ) * u (k * w)
  have hsq6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hkx : k * x = z := by dsimp [k, x]; field_simp [hsq6]
  have hksq : k ^ 2 = 6 / 25 := by
    dsimp [k]; rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hd_lin : ∀ w : ℝ, HasDerivAt (fun y : ℝ ↦ k * y) k w := fun w ↦ by
    simpa [mul_one] using (hasDerivAt_id' w).const_mul k
  have hd1 : HasDerivAt φ ((6 / 25 : ℝ) * k * deriv u z) x :=
    ((hu1.self_of_nhds.hasDerivAt.comp_of_eq x (hd_lin x) hkx.symm).const_mul
      (6 / 25 : ℝ)).congr_deriv (by ring)
  have hev : deriv φ =ᶠ[𝓝 x] fun w ↦ (6 / 25 : ℝ) * k * deriv u (k * w) := by
    have ht : Tendsto (fun y : ℝ ↦ k * y) (𝓝 x) (𝓝 z) :=
      hkx ▸ (continuousAt_const.mul continuousAt_id).tendsto
    filter_upwards [ht hu1] with w hw
    exact ((hw.hasDerivAt.comp w (hd_lin w)).const_mul (6 / 25 : ℝ)).deriv.trans (by ring)
  have hd2 : HasDerivAt (deriv φ) ((6 / 25 : ℝ) * k ^ 2 * deriv (deriv u) z) x :=
    (((hu2.hasDerivAt.comp_of_eq x (hd_lin x) hkx.symm).const_mul
      ((6 / 25 : ℝ) * k)).congr_of_eventuallyEq hev).congr_deriv (by ring)
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩; dsimp only [φ]
  rw [hd1.deriv, hd2.deriv, show -Real.sqrt 6 / 5 * x = z from hkx, hksq]
  have heq : (6 / 25 : ℝ) * (6 / 25 : ℝ) * deriv (deriv u) z - (6 / 25 : ℝ) * k * deriv u z +
      (6 / 25 : ℝ) * ((6 / 25 : ℝ) * u z) - ((6 / 25 : ℝ) * u z) ^ 2 = (36 / 625 : ℝ) *
      (deriv (deriv u) z + (5 / Real.sqrt 6) * deriv u z + u z * (1 - u z)) := by
    dsimp [k]; field_simp [hsq6]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith [heq] : (36 / 625 : ℝ) * _ = 0)).resolve_left
    (by norm_num), fun h ↦ by linarith [heq]⟩

/-! ### 3. Equianharmonic Weierstrass Elliptic Solution and Pole Lattice -/
/-- Existence of the equianharmonic period lattice with invariants `g₂ = 0` and `g₃ = 1`. -/
theorem exists_equianharmonicPeriodPair : ∃ L : PeriodPair, L.g₂ = 0 ∧ L.g₃ = 1 :=
  PeriodPair.exists_g₂_g₃_eq (a := 0) (b := 1) (by norm_num)
/-- Six-fold rotational invariance of any equianharmonic lattice (`g₂ = 0`) under `e^{i π / 3}`. -/
theorem equianharmonicPeriodPair_lattice_smul {L : PeriodPair} (hg₂ : L.g₂ = 0) (z : ℂ) :
    z ∈ L.lattice ↔ Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * z ∈ L.lattice := by
  let u : ℂˣ := Units.mk0 (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
  have hζ6 : (u : ℂ) ^ 6 = 1 := by
    rw [show (u : ℂ) = (UpperHalfPlane.ρ : ℂ) + 1 from UpperHalfPlane.ρ_add_one_eq_exp.symm]
    exact UpperHalfPlane.isPrimitiveRoot_ρ_add_one.pow_eq_one
  have h := (L.mul_mem_lattice_smul_iff u (x := z)).symm
  rwa [PeriodPair.lattice_smul_eq_self_of_g₂_eq_zero hg₂ (c := u) hζ6] at h
/-- Every equianharmonic lattice (`g₂ = 0`) has `ℤ`-basis `{ω, e^{i π / 3} ω}` (`ω ≠ 0`). -/
theorem equianharmonicPeriodPair_triangular {L : PeriodPair} (hg₂ : L.g₂ = 0) : ∃ ω : ℂ, ω ≠ 0 ∧
    L.lattice = Submodule.span ℤ {ω, Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) * ω} := by
  have hj : L.weierstrassCurve.j = UpperHalfPlane.ρ.periodPair.weierstrassCurve.j := by
    rw [PeriodPair.weierstrassCurve_j_eq_zero_iff.mpr hg₂,
      UpperHalfPlane.weierstrassCurve_j_periodPair, TauCeti.ModularForm.j_ρ]
  obtain ⟨d, hd⟩ := PeriodPair.weierstrassCurve_j_eq_iff.mp hj.symm; refine ⟨(d : ℂ), d.ne_zero, ?_⟩
  rw [show L.lattice = Submodule.span ℤ {(d : ℂ) * UpperHalfPlane.ρ, (d : ℂ)} by rw [hd,
      PeriodPair.lattice, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, mul_one], ← UpperHalfPlane.ρ_add_one_eq_exp]
  refine Submodule.span_eq_span ?_ ?_ <;> simp only [Set.insert_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_span_pair, zsmul_eq_mul]
  · exact ⟨⟨-1, 1, by push_cast; ring⟩, ⟨1, 0, by push_cast; ring⟩⟩
  · exact ⟨⟨0, 1, by push_cast; ring⟩, ⟨1, 1, by push_cast; ring⟩⟩
/-- Scaled equianharmonic Weierstrass far-field `(c / α^2) ℘((ξ + ξ₀) / (c * α); L)`. -/
def weierstrassFarField (L : PeriodPair) (c α ξ₀ ξ : ℂ) : ℂ :=
  (c / α ^ 2) * ℘[L] ((ξ + ξ₀) / (c * α))
/-- Definitional unfolding of `weierstrassFarField`. -/
theorem weierstrassFarField_def (L : PeriodPair) (c α ξ₀ ξ : ℂ) :
    weierstrassFarField L c α ξ₀ ξ = (c / α ^ 2) * ℘[L] ((ξ + ξ₀) / (c * α)) := rfl
/-- First complex derivative of `weierstrassFarField L c α ξ₀` off the pole lattice. -/
theorem hasDerivAt_weierstrassFarField (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hc : c ≠ 0) (hα : α ≠ 0)
    (hlat : (ξ + ξ₀) / (c * α) ∉ L.lattice) : HasDerivAt (weierstrassFarField L c α ξ₀)
    ((1 / α ^ 3) * ℘'[L] ((ξ + ξ₀) / (c * α))) ξ :=
  (((L.hasDerivAt_weierstrassP hlat).comp ξ (((hasDerivAt_id' ξ).add_const ξ₀).div_const
    (c * α))).const_mul (c / α ^ 2)).congr_deriv (by field_simp [hc, hα])
/-- Second complex derivative of `weierstrassFarField L c α ξ₀` off the pole lattice. -/
theorem hasDerivAt_deriv_weierstrassFarField (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hc : c ≠ 0)
    (hα : α ≠ 0) (hlat : (ξ + ξ₀) / (c * α) ∉ L.lattice) : HasDerivAt (deriv (weierstrassFarField
    L c α ξ₀)) ((1 / (c * α ^ 4)) * (6 * ℘[L] ((ξ + ξ₀) / (c * α)) ^ 2 - L.g₂ / 2)) ξ := by
  have hev : deriv (weierstrassFarField L c α ξ₀) =ᶠ[𝓝 ξ] fun η ↦ (1 / α ^ 3) * ℘'[L] ((η + ξ₀) /
      (c * α)) := Filter.Eventually.mono (((continuousAt_id.add continuousAt_const).div_const
    (c * α)).preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hlat)) fun η hη ↦
      (hasDerivAt_weierstrassFarField L hc hα hη).deriv
  exact (((L.hasDerivAt_derivWeierstrassP hlat).comp ξ (((hasDerivAt_id' ξ).add_const ξ₀).div_const
    (c * α))).const_mul (1 / α ^ 3)).congr_of_eventuallyEq hev |>.congr_deriv
      (by field_simp [hc, hα])
/-- Second derivative value of `weierstrassFarField L c α ξ₀` off the pole lattice. -/
theorem weierstrassFarField_second_deriv (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hc : c ≠ 0) (hα : α ≠ 0)
    (hlat : (ξ + ξ₀) / (c * α) ∉ L.lattice) : deriv (deriv (weierstrassFarField L c α ξ₀)) ξ =
      (1 / (c * α ^ 4)) * (6 * ℘[L] ((ξ + ξ₀) / (c * α)) ^ 2 - L.g₂ / 2) :=
  (hasDerivAt_deriv_weierstrassFarField L hc hα hlat).deriv
/-- If `L.g₂ = 0` and `c ^ 3 = 6`, `weierstrassFarField L c α ξ₀` solves `v'' = v^2`. -/
theorem weierstrassFarField_ode (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hg₂ : L.g₂ = 0) (hc : c ^ 3 = 6)
    (hα : α ≠ 0) (hlat : (ξ + ξ₀) / (c * α) ∉ L.lattice) : deriv (deriv (weierstrassFarField L c
    α ξ₀)) ξ = (weierstrassFarField L c α ξ₀ ξ) ^ 2 := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc; norm_num at hc
  rw [weierstrassFarField_second_deriv L hc0 hα hlat, hg₂, weierstrassFarField_def]
  simp only [zero_div, sub_zero]; field_simp [hc0, hα]
  linear_combination (℘[L] ((ξ + ξ₀) / (c * α)) ^ 2) * hc.symm
/-- Exact residual of `v₀(ξ) = weierstrassFarField L c α ξ₀ ξ - 3 / ξ^2` equals `-9 / ξ^4`. -/
theorem weierstrassFarField_corrected_residual (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hg₂ : L.g₂ = 0)
    (hc : c ^ 3 = 6) (hα : α ≠ 0) (hξ : ξ ≠ 0) (hlat : (ξ + ξ₀) / (c * α) ∉ L.lattice) :
    let v₀ : ℂ → ℂ := fun η ↦ weierstrassFarField L c α ξ₀ η - 3 / η ^ 2
    DifferentiableAt ℂ v₀ ξ ∧ DifferentiableAt ℂ (deriv v₀) ξ ∧ deriv (deriv v₀) ξ - (6 / ξ ^ 2) *
      v₀ ξ - (v₀ ξ) ^ 2 = -9 / ξ ^ 4 := by
  dsimp only; have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc; norm_num at hc
  set v := weierstrassFarField L c α ξ₀; set g : ℂ → ℂ := fun η ↦ 3 / η ^ 2
  set v₀ : ℂ → ℂ := fun η ↦ v η - g η
  have hg1 : ∀ {η : ℂ}, η ≠ 0 → HasDerivAt g (-6 / η ^ 3) η := fun {η} hη ↦
    (((hasDerivAt_pow 2 η).inv (pow_ne_zero 2 hη)).const_mul (3 : ℂ)).congr_deriv
      (by field_simp [hη]; ring)
  have hg2 : HasDerivAt (deriv g) (18 / ξ ^ 4) ξ := (((hasDerivAt_pow 3 ξ).inv
    (pow_ne_zero 3 hξ)).const_mul (-6 : ℂ)).congr_of_eventuallyEq (Filter.Eventually.mono
      (isOpen_compl_singleton.mem_nhds hξ) fun η hη ↦ (hg1 hη).deriv) |>.congr_deriv
        (by field_simp [hξ]; ring)
  have hcont : ContinuousAt (fun η : ℂ ↦ (η + ξ₀) / (c * α)) ξ :=
    (continuousAt_id.add continuousAt_const).div_const (c * α)
  have hev : deriv v₀ =ᶠ[𝓝 ξ] fun η ↦ deriv v η - deriv g η := by
    filter_upwards [hcont.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hlat),
      isOpen_compl_singleton.mem_nhds hξ] with η hηl hη0
    have hvd := hasDerivAt_weierstrassFarField L hc0 hα hηl
    exact ((hvd.sub (hg1 hη0)).deriv).trans (by rw [hvd.deriv, (hg1 hη0).deriv])
  have hv2 := hasDerivAt_deriv_weierstrassFarField L hc0 hα hlat
  have hv₀2 := (hv2.sub hg2).congr_of_eventuallyEq hev
  refine ⟨((hasDerivAt_weierstrassFarField L hc0 hα hlat).sub (hg1 hξ)).differentiableAt,
    hv₀2.differentiableAt, ?_⟩
  rw [hv₀2.deriv, ← hv2.deriv, weierstrassFarField_ode L hg₂ hc hα hlat]; field_simp [hξ]; ring
/-- Asymptotic `O(ξ^{-4})` bound for `weierstrassFarField_corrected_residual` as `‖ξ‖ → ∞`. -/
theorem weierstrassFarField_corrected_residual_isBigO (L : PeriodPair) {c α ξ₀ : ℂ} (hg₂ : L.g₂ = 0)
    (hc : c ^ 3 = 6) (hα : α ≠ 0) : let v₀ : ℂ → ℂ := fun η ↦ weierstrassFarField L c α ξ₀ η -
    3 / η ^ 2; (fun ξ : ℂ ↦ deriv (deriv v₀) ξ - (6 / ξ ^ 2) * v₀ ξ - (v₀ ξ) ^ 2) =O[comap norm
      atTop ⊓ 𝓟 {ξ : ℂ | (ξ + ξ₀) / (c * α) ∉ L.lattice}] (fun ξ : ℂ ↦ ξ ^ (-4 : ℤ)) := by
  dsimp only; refine Asymptotics.isBigO_iff.mpr ⟨9, ?_⟩
  filter_upwards [Filter.mem_inf_of_left (tendsto_comap (Filter.eventually_ge_atTop 1)),
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with ξ hξ1 hξl
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hξ1)
  rw [(weierstrassFarField_corrected_residual L hg₂ hc hα hξ0 hξl).2.2, show (-9 : ℂ) / ξ ^ 4 =
    (-9 : ℂ) * ξ ^ (-4 : ℤ) by simp [zpow_neg, div_eq_mul_inv], norm_mul, norm_neg,
    Complex.norm_ofNat]
/-- Pole lattice characterization of `weierstrassFarField L c α ξ₀` via `L.basis 0, 1`. -/
theorem weierstrassFarField_pole_lattice (L : PeriodPair) {c α ξ₀ ξ : ℂ} (hc : c ≠ 0)
    (hα : α ≠ 0) : (ξ + ξ₀) / (c * α) ∈ L.lattice ↔ ∃ N M : ℤ, ξ = -ξ₀ + c * α * ((N : ℂ) *
      L.basis 0 + (M : ℂ) * L.basis 1) := by
  rw [PeriodPair.mem_lattice, L.basis_zero, L.basis_one]
  refine ⟨fun ⟨N, M, hNM⟩ ↦ ⟨N, M, ?_⟩, fun ⟨N, M, hNM⟩ ↦ ⟨N, M, ?_⟩⟩
  · have hdiv := (div_eq_iff (mul_ne_zero hc hα)).mp hNM.symm; rw [mul_comm] at hdiv
    linear_combination hdiv
  · rw [eq_div_iff (mul_ne_zero hc hα)]; linear_combination -hNM

/-! ### 4. Anti-Stokes Coordinate Rescaling and Stokes Matching -/
/-- Complex translation shift `i r - log(-a r^3) - i ω + log r` mapping `X` to `x`. -/
def antiStokesShift (a : ℂ) (r ω : ℝ) : ℂ :=
  I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω : ℂ) + Complex.log (r : ℂ)
/-- Definitional unfolding of `antiStokesShift`. -/
theorem antiStokesShift_def (a : ℂ) (r ω : ℝ) : antiStokesShift a r ω =
    I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω : ℂ) + Complex.log (r : ℂ) := rfl
private lemma differentiableAt_shift_const_add_iff (φ : ℂ → ℂ) (x₀ W : ℂ) :
    DifferentiableAt ℂ (fun Z ↦ φ (x₀ + Z)) W ↔ DifferentiableAt ℂ φ (x₀ + W) :=
  ⟨fun hd ↦ ((hd.hasDerivAt.comp_of_eq (x₀ + W) ((hasDerivAt_id' (x₀ + W)).sub_const x₀)
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).differentiableAt,
   fun hd ↦ (hd.hasDerivAt.comp W ((hasDerivAt_id' W).const_add x₀)).differentiableAt⟩
private lemma deriv_shift_const_add (φ : ℂ → ℂ) (x₀ W : ℂ) :
    deriv (fun Z ↦ φ (x₀ + Z)) W = deriv φ (x₀ + W) := by
  by_cases h : DifferentiableAt ℂ φ (x₀ + W)
  · simpa [Function.comp_def] using (h.hasDerivAt.comp W ((hasDerivAt_id' W).const_add x₀)).deriv
  · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt
      (mt (differentiableAt_shift_const_add_iff φ x₀ W).mp h)]
/-- Translation invariance of `φ'' - φ' = φ^2` under `x = antiStokesShift a r ω + X`. -/
theorem antiStokes_change_ode_iff (φ : ℂ → ℂ) (a : ℂ) (r ω : ℝ) (X : ℂ) :
    let ψ : ℂ → ℂ := fun W ↦ φ (antiStokesShift a r ω + W); let x : ℂ := antiStokesShift a r ω + X
    (DifferentiableAt ℂ ψ X ∧ DifferentiableAt ℂ (deriv ψ) X ∧ deriv (deriv ψ) X - deriv ψ X =
      (ψ X) ^ 2) ↔ (DifferentiableAt ℂ φ x ∧ DifferentiableAt ℂ (deriv φ) x ∧ deriv (deriv φ) x -
      deriv φ x = (φ x) ^ 2) := by
  dsimp only; set x₀ := antiStokesShift a r ω
  rw [differentiableAt_shift_const_add_iff, show deriv (fun W ↦ φ (x₀ + W)) = fun W ↦ deriv φ
    (x₀ + W) from funext (deriv_shift_const_add φ x₀), differentiableAt_shift_const_add_iff,
    deriv_shift_const_add]
/-- Domain-level equivalence of `IsComplexSec4ODEOn` under the anti-Stokes translation. -/
theorem isComplexSec4ODEOn_antiStokes_iff (φ : ℂ → ℂ) (a : ℂ) (r ω : ℝ) (Ω : Set ℂ) :
    IsComplexSec4ODEOn (fun W ↦ φ (antiStokesShift a r ω + W)) Ω ↔
      IsComplexSec4ODEOn φ ((fun W ↦ antiStokesShift a r ω + W) '' Ω) :=
  ⟨by rintro hψ _ ⟨X, hX, rfl⟩; exact (antiStokes_change_ode_iff φ a r ω X).mp (hψ X hX),
   fun hφ X hX ↦ (antiStokes_change_ode_iff φ a r ω X).mpr (hφ _ ⟨X, hX, rfl⟩)⟩
/-- Stokes exponential and `1 / r` scaling identities for `r - ω ∈ 2 π ℤ`. -/
theorem antiStokes_exp_eval {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) {ω : ℝ} {k : ℤ}
    (hω : r - ω = 2 * π * (k : ℝ)) (X : ℂ) : let Xhat : ℂ := Complex.log (r : ℂ) + X
    (1 / (r : ℂ)) * (-I + Complex.exp Xhat) = -I / (r : ℂ) + Complex.exp X ∧ a * (I * (r : ℂ)) ^ 2 *
      Complex.exp (I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω : ℂ) + Xhat) = (1 /
      (r : ℂ)) * Complex.exp Xhat ∧ a * (I * (r : ℂ)) ^ 2 * Complex.exp (antiStokesShift a r ω + X)
      = Complex.exp X := by
  dsimp only; have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have har0 : -a * (r : ℂ) ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 3 hr0)
  have hexp_per : Complex.exp (I * (r : ℂ) - I * (ω : ℂ)) = 1 := by
    have hC : (r : ℂ) - (ω : ℂ) = 2 * (π : ℂ) * (k : ℂ) := by exact_mod_cast hω
    rw [show I * (r : ℂ) - I * (ω : ℂ) = (k : ℤ) * (2 * π * I) by linear_combination I * hC,
      Complex.exp_int_mul_two_pi_mul_I]
  have h2 : a * (I * (r : ℂ)) ^ 2 * Complex.exp (I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) -
      I * (ω : ℂ) + (Complex.log (r : ℂ) + X)) = (1 / (r : ℂ)) * Complex.exp (Complex.log (r : ℂ) +
      X) := by
    rw [show I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω : ℂ) + (Complex.log (r : ℂ) + X)
        = (I * (r : ℂ) - I * (ω : ℂ)) + (-Complex.log (-a * (r : ℂ) ^ 3)) + (Complex.log (r : ℂ) +
        X) by ring, Complex.exp_add, Complex.exp_add, hexp_per, one_mul, Complex.exp_neg,
      Complex.exp_log har0, mul_pow, Complex.I_sq]; field_simp [hr0, ha]
  refine ⟨by rw [Complex.exp_add, Complex.exp_log hr0]; field_simp [hr0], h2, by
    rw [antiStokesShift_def, add_assoc, h2, Complex.exp_add, Complex.exp_log hr0]; field_simp [hr0]⟩
private lemma norm_complexLog_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
  have h1 := norm_add_le ((Complex.log w).re : ℂ) (((Complex.log w).im : ℂ) * I)
  rw [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Complex.log_re, Complex.log_im] at h1
  exact h1.trans (by gcongr; exact Complex.abs_arg_le_pi w)
private lemma tendsto_mul_log_div_sq_zero {z : ℝ → ℂ}
    (hz : Tendsto (fun r : ℝ ↦ z r / (I * (r : ℂ))) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * (2 * Complex.log (z r) / (z r) ^ 2)) atTop (𝓝 0) := by
  have hnorm_ev := (by simpa using hz.norm : Tendsto (fun r : ℝ ↦ ‖z r / (I * (r : ℂ))‖) atTop
    (𝓝 1)).eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  have hlog2 : Tendsto (fun r : ℝ ↦ (Real.log 2 + π + Real.log r) / r) atTop (𝓝 0) := by
    simpa [add_div] using ((tendsto_const_nhds (x := Real.log 2 + π)).div_atTop
      tendsto_id).add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have htop : Tendsto (fun r : ℝ ↦ 8 * (Real.log (2 * r) + π) / r) atTop (𝓝 0) :=
    (by simpa only [mul_zero] using hlog2.const_mul 8 : Tendsto (fun r : ℝ ↦ 8 * ((Real.log 2 + π +
      Real.log r) / r)) atTop (𝓝 0)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        dsimp only; rw [Real.log_mul (by norm_num) hr.ne']; ring)
  refine squeeze_zero_norm' ?_ htop
  filter_upwards [eventually_ge_atTop (2 : ℝ), hnorm_ev] with r hr hball
  rw [Real.dist_eq, abs_lt] at hball; have hrpos : 0 < r := by linarith
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hrpos.le] at hball
  have hlo : r / 2 < ‖z r‖ := by
    linarith [(lt_div_iff₀ hrpos).mp (by linarith [hball.1] : 1 / 2 < ‖z r‖ / r)]
  have hhi : ‖z r‖ < 2 * r := (div_lt_iff₀ hrpos).mp (by linarith [hball.2] : ‖z r‖ / r < 2)
  have hzlog : |Real.log ‖z r‖| ≤ Real.log (2 * r) := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]; exact Real.log_le_log (by linarith) hhi.le
  rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
    Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg zero_le_two (add_nonneg
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * r)) Real.pi_pos.le)) (mul_le_mul_of_nonneg_left
    (by linarith [norm_complexLog_le (z r), hzlog]) zero_le_two)
    (show 0 < (r / 2) ^ 2 by positivity) (show (r / 2) ^ 2 ≤ ‖z r‖ ^ 2 by gcongr))
    hrpos.le).trans_eq (by field_simp [hrpos.ne']; ring)
/-- Asymptotic matching along `arg(x) = π / 2` (`ω(r) = 2 π * fract(r / (2 π))`) of the
Stokes sum `1/x + 2 log x / x^2 + a x^2 e^x` to `(1/r) (-I + exp X̂)` and `exp X`. -/
theorem antiStokes_matching_asympt {a : ℂ} (ha : a ≠ 0) (Xhat X : ℂ) :
    let ω : ℝ → ℝ := fun r ↦ 2 * π * Int.fract (r / (2 * π))
    let xhat : ℝ → ℂ := fun r ↦ I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω r : ℂ) + Xhat
    let x : ℝ → ℂ := fun r ↦ antiStokesShift a r (ω r) + X
    Tendsto (fun r : ℝ ↦ (1 / (r : ℂ)) * (-I + Complex.exp (Complex.log (r : ℂ) + X))) atTop
      (𝓝 (Complex.exp X)) ∧ Tendsto (fun r : ℝ ↦ (r : ℂ) * (1 / xhat r + 2 * Complex.log (xhat r)
      / (xhat r) ^ 2 + a * (xhat r) ^ 2 * Complex.exp (xhat r))) atTop (𝓝 (-I + Complex.exp Xhat)) ∧
    Tendsto (fun r : ℝ ↦ 1 / x r + 2 * Complex.log (x r) / (x r) ^ 2 + a * (x r) ^ 2 * Complex.exp
      (x r)) atTop (𝓝 (Complex.exp X)) := by
  dsimp only; let ω : ℝ → ℝ := fun r ↦ 2 * π * Int.fract (r / (2 * π))
  have hω_eq : ∀ r : ℝ, r - ω r = 2 * π * (⌊r / (2 * π)⌋ : ℤ) := fun r ↦ by
    dsimp [ω]; rw [Int.fract]; field_simp [Real.pi_ne_zero]; ring
  have haux : ∀ C : ℂ, ∀ b : ℕ, Tendsto (fun r : ℝ ↦ (I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3)
      - I * (ω r : ℂ) + (b : ℂ) * Complex.log (r : ℂ) + C) / (I * (r : ℂ))) atTop (𝓝 1) := by
    intro C b; let num : ℝ → ℂ := fun r ↦ -Complex.log (-a * (r : ℂ) ^ 3) - I * (ω r : ℂ) +
      (b : ℂ) * Complex.log (r : ℂ) + C
    have hrem : Tendsto (fun r : ℝ ↦ num r / (I * (r : ℂ))) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun r : ℝ ↦ |Real.log r| / r) atTop (𝓝 0) := by
        simpa only [abs_zero] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.abs.congr'
          ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by dsimp; rw [abs_div, abs_of_pos hr])
      have hbd : Tendsto (fun r : ℝ ↦ ((|Real.log ‖a‖| + 3 * π + ‖C‖) + (3 + (b : ℝ)) *
          |Real.log r|) / r) atTop (𝓝 0) := by
        simpa [add_div, mul_div_assoc] using ((tendsto_const_nhds (x := |Real.log ‖a‖| + 3 * π +
          ‖C‖)).div_atTop tendsto_id).add (hlog_div.const_mul (3 + (b : ℝ)))
      refine squeeze_zero_norm' ?_ hbd; filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      refine div_le_div_of_nonneg_right ?_ hr.le
      let t1 := -Complex.log (-a * (r : ℂ) ^ 3); let t2 := I * (ω r : ℂ)
      let t3 := (b : ℂ) * Complex.log (r : ℂ)
      have hn1 : ‖t1‖ ≤ |Real.log ‖a‖| + 3 * |Real.log r| + π := by
        dsimp only [t1]; rw [norm_neg]; have h0 := norm_complexLog_le (-a * (r : ℂ) ^ 3)
        rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.log_mul
          (norm_ne_zero_iff.mpr ha) (pow_pos hr 3).ne', Real.log_pow] at h0
        have h1 := abs_add_le (Real.log ‖a‖) (3 * Real.log r); rw [abs_mul] at h1
        norm_num at h0 h1 ⊢; linarith
      have hn2 : ‖t2‖ ≤ 2 * π := by
        dsimp only [t2]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
        nlinarith [(Int.fract_lt_one (r / (2 * π))).le, Real.pi_pos]
      have hn3 : ‖t3‖ ≤ (b : ℝ) * |Real.log r| := by
        dsimp only [t3]; rw [← Complex.ofReal_log hr.le]; simp
      dsimp only [num]; linarith [norm_add_le (t1 - t2 + t3) C, norm_add_le (t1 - t2) t3,
        norm_sub_le t1 t2]
    exact (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add hrem :
      Tendsto (fun r : ℝ ↦ 1 + num r / (I * (r : ℂ))) atTop (𝓝 (1 : ℂ))).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          dsimp only [num]; field_simp [hr0, Complex.I_ne_zero]; ring)
  have hinv_r : Tendsto (fun r : ℝ ↦ (-I : ℂ) / (r : ℂ)) atTop (𝓝 0) := squeeze_zero_norm'
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by rw [norm_div, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hr.le]) ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_id : Tendsto (fun r : ℝ ↦ 1 / r) atTop (𝓝 0))
  have hg1 : Tendsto (fun r : ℝ ↦ (1 / (r : ℂ)) * (-I + Complex.exp (Complex.log (r : ℂ) + X)))
      atTop (𝓝 (Complex.exp X)) := (by simpa only [zero_add] using hinv_r.add (tendsto_const_nhds
    (x := Complex.exp X)) : Tendsto (fun r : ℝ ↦ (-I : ℂ) / (r : ℂ) + Complex.exp X) atTop (𝓝
      (Complex.exp X))).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        dsimp only; rw [Complex.exp_add, Complex.exp_log hr0]; field_simp [hr0])
  let xhat : ℝ → ℂ := fun r ↦ I * (r : ℂ) - Complex.log (-a * (r : ℂ) ^ 3) - I * (ω r : ℂ) + Xhat
  let x : ℝ → ℂ := fun r ↦ antiStokesShift a r (ω r) + X
  have hu : Tendsto (fun r : ℝ ↦ xhat r / (I * (r : ℂ))) atTop (𝓝 1) := by
    simpa [xhat] using haux Xhat 0
  have hv : Tendsto (fun r : ℝ ↦ x r / (I * (r : ℂ))) atTop (𝓝 1) :=
    (haux X 1).congr fun r ↦ by dsimp [x, antiStokesShift]; congr 2; ring
  have hg2 : Tendsto (fun r : ℝ ↦ (r : ℂ) * (1 / xhat r + 2 * Complex.log (xhat r) / (xhat r) ^ 2 +
      a * (xhat r) ^ 2 * Complex.exp (xhat r))) atTop (𝓝 (-I + Complex.exp Xhat)) := by
    have hsum := (((tendsto_const_nhds (x := (-I : ℂ))).mul (hu.inv₀ one_ne_zero)).add
      (tendsto_mul_log_div_sq_zero hu)).add ((hu.pow 2).mul (tendsto_const_nhds
        (x := Complex.exp Xhat)))
    rw [inv_one, mul_one, add_zero, one_pow, one_mul] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h_ev := (antiStokes_exp_eval ha hr (hω_eq r) (-Complex.log (r : ℂ) + Xhat)).2.1
    rw [add_neg_cancel_left] at h_ev
    have h_exp : (r : ℂ) * (a * (I * (r : ℂ)) ^ 2 * Complex.exp (xhat r)) = Complex.exp Xhat := by
      dsimp only [xhat]; rw [h_ev]; field_simp [hr0]
    rw [← h_exp, div_pow]; field_simp [hr0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hg3 : Tendsto (fun r : ℝ ↦ 1 / x r + 2 * Complex.log (x r) / (x r) ^ 2 + a * (x r) ^ 2 *
      Complex.exp (x r)) atTop (𝓝 (Complex.exp X)) := by
    have ht2 : Tendsto (fun r : ℝ ↦ 2 * Complex.log (x r) / (x r) ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero] using (((tendsto_const_nhds (x := I)).mul hinv_r).mul
        (tendsto_mul_log_div_sq_zero hv)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ by
          have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
          have hcanc : I * (-I / (r : ℂ)) * (r : ℂ) = 1 := by field_simp [hr0]; simp
          rw [← mul_assoc, hcanc, one_mul])
    have hsum := ((hinv_r.mul (hv.inv₀ one_ne_zero)).add ht2).add
      ((hv.pow 2).mul (tendsto_const_nhds (x := Complex.exp X)))
    rw [zero_mul, add_zero, one_pow, one_mul, zero_add] at hsum
    refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [← (antiStokes_exp_eval ha hr (hω_eq r) X).2.2, div_pow]
    field_simp [hr0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  exact ⟨hg1, hg2, hg3⟩

end Papers.arxiv_2308_03452
