module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v2), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03003.AppendixGamma
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 2: Entropy and Distribution Function of Fermions

Formalizes the single-level and asymptotic results of Section 2 of `arXiv:2311.03003v2`:
combinatorial weight and entropy (`\label{01}`–`\label{02}`), coarse and refined Stirling
formulas (`\label{03}`–`\label{04}`), Stirling-refined Fermi entropy and three-branch
equilibrium equation (`\label{05}`, Fig. 1), standard Fermi–Dirac and first-order
perturbative distributions (`\label{10}`–`\label{11}`), exact Gamma weight, entropy, digamma
equilibrium equation, series form, and cutoff (`\label{12}`–`\label{17}`), global optimality,
and `z → ∞` asymptotics.

## Main declarations

* `fermiStatWeight`, `fermiCombinatorialEntropy`, `sum_fermiCombinatorialEntropy`: Fermi
  combinatorial statistical weight and additive single-level / total entropy (`\label{01}`–
  `\label{02}`).
* `stirlingCoarseLogFac`, `tendsto_log_factorial_div_stirlingCoarseLogFac`,
  `stirlingRefinedLogFac`, `log_factorial_sub_stirlingRefinedLogFac_bounds`: coarse and refined
  Stirling approximations for `ln N!` and `ln Γ(x + 1)` (`\label{03}`–`\label{04}`).
* `fermiStirlingEntropy`, `fermiStirlingTheta`, `exists_three_roots_fermiStirlingTheta`:
  Stirling-refined Fermi entropy, equilibrium equation, and three-branch multi-valuedness for
  `1 < z` (`\label{05}`, Fig. 1).
* `fermiDiracDist`, `fermiApproxDist`, `fermiStirlingTheta_fermiApproxDist_sub_isBigO`,
  `exists_fermiStirlingTheta_root_tendsto`: standard Fermi–Dirac distribution, first-order `1 / z`
  correction, `O(z⁻²)` residual, and `z → ∞` physical root branch (`\label{10}`–`\label{11}`).
* `fermiGammaWeight`, `fermiGammaEntropy`, `fermiGammaTheta`, `hasSum_fermiGammaTheta`,
  `fermiGammaTheta_eq_tsum`, `fermiThetaMax`, `fermiThetaMax_nat`: exact Gamma-function weight
  and entropy, digamma equilibrium relation, partial-fraction series, and sharp boundary
  `θ_max(z)` (`\label{13}`–`\label{17}`).
* `fermiExactDist`, `fermiExactDist_isMaxOn`, `fermiExactDist_eq_of_isMaxOn`,
  `fermiExactDist_sub_fermiApproxDist_isBigO`, `tendsto_fermiExactDist_atTop`,
  `tendsto_mul_sub_fermiDiracDist_fermiExactDist`: exact distribution on `ℝ`, global Lagrangian
  maximization, and `z → ∞` convergence to Fermi–Dirac with `O(1/z)` first-order scaling.

## Source correspondence

* Section 2 (`\label{01}`–`\label{05}`, `\label{09}`–`\label{17}`, Fig. 1,
  `Q-distribution-functions_2.tex:74-314`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology
open scoped Asymptotics

/-! ### Combinatorial weight, entropy, and Stirling approximations -/

private theorem gamma_nat_add_one (k : ℕ) : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := by
  simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k

/-- Statistical weight `choose z N` of `N` fermions distributed across `z` states. -/
def fermiStatWeight (z N : ℕ) : ℕ := Nat.choose z N
/-- Definitional equality for `fermiStatWeight`. -/
theorem fermiStatWeight_def : fermiStatWeight = fun z N ↦ Nat.choose z N := by rfl
/-- Applied formula for `fermiStatWeight`. -/
@[simp] theorem fermiStatWeight_apply (z N : ℕ) : fermiStatWeight z N = Nat.choose z N := by rfl
/-- Positivity of `fermiStatWeight z N` when `N ≤ z`. -/
theorem fermiStatWeight_pos {z N : ℕ} (hN : N ≤ z) : 0 < fermiStatWeight z N := Nat.choose_pos hN
/-- Particle–hole symmetry of `fermiStatWeight z N` for `N ≤ z`. -/
theorem fermiStatWeight_symm {z N : ℕ} (hN : N ≤ z) :
    fermiStatWeight z (z - N) = fermiStatWeight z N := Nat.choose_symm hN
/-- Factorial quotient formula for `fermiStatWeight z N` when `N ≤ z`. -/
theorem fermiStatWeight_eq_factorial_div {z N : ℕ} (hN : N ≤ z) :
    fermiStatWeight z N = z.factorial / (N.factorial * (z - N).factorial) :=
  Nat.choose_eq_factorial_div_factorial hN

/-- Combinatorial single-level entropy `ln (fermiStatWeight z N)`. -/
noncomputable def fermiCombinatorialEntropy (z N : ℕ) : ℝ := Real.log (fermiStatWeight z N : ℝ)
/-- Definitional equality for `fermiCombinatorialEntropy`. -/
theorem fermiCombinatorialEntropy_def :
    fermiCombinatorialEntropy = fun z N ↦ Real.log (fermiStatWeight z N : ℝ) := by rfl
/-- Applied formula for `fermiCombinatorialEntropy`. -/
@[simp] theorem fermiCombinatorialEntropy_apply (z N : ℕ) :
    fermiCombinatorialEntropy z N = Real.log (fermiStatWeight z N : ℝ) := by rfl
/-- Log-factorial difference formula for `fermiCombinatorialEntropy z N` when `N ≤ z`. -/
theorem fermiCombinatorialEntropy_eq_log_factorial {z N : ℕ} (hN : N ≤ z) :
    fermiCombinatorialEntropy z N = Real.log (z.factorial : ℝ) -
      Real.log (N.factorial : ℝ) - Real.log ((z - N).factorial : ℝ) := by
  have hw : (fermiStatWeight z N : ℝ) ≠ 0 := by exact_mod_cast (fermiStatWeight_pos hN).ne'
  rw [fermiCombinatorialEntropy_apply, show (z.factorial : ℝ) = ((fermiStatWeight z N : ℝ) *
    N.factorial) * (z - N).factorial by rw [fermiStatWeight_apply]; exact_mod_cast
    (Nat.choose_mul_factorial_mul_factorial hN).symm, Real.log_mul (mul_ne_zero hw
    (by positivity)) (by positivity), Real.log_mul hw (by positivity)]; ring
/-- Total combinatorial entropy `ln ∏ j ∈ s, fermiStatWeight (z j) (N j)` as a sum over `s`. -/
theorem sum_fermiCombinatorialEntropy {ι : Type*} (s : Finset ι) (z N : ι → ℕ)
    (hN : ∀ j ∈ s, N j ≤ z j) : Real.log (∏ j ∈ s, (fermiStatWeight (z j) (N j) : ℝ)) =
        ∑ j ∈ s, fermiCombinatorialEntropy (z j) (N j) ∧
      ∑ j ∈ s, fermiCombinatorialEntropy (z j) (N j) = ∑ j ∈ s, (Real.log ((z j).factorial : ℝ) -
        Real.log ((N j).factorial : ℝ) - Real.log ((z j - N j).factorial : ℝ)) :=
  ⟨Real.log_prod fun j hj ↦ by exact_mod_cast (fermiStatWeight_pos (hN j hj)).ne',
    Finset.sum_congr rfl fun j hj ↦ fermiCombinatorialEntropy_eq_log_factorial (hN j hj)⟩

/-- Coarse Stirling approximation `x * ln (x / e)` for `ln x!`. -/
noncomputable def stirlingCoarseLogFac (x : ℝ) : ℝ := x * Real.log (x / Real.exp 1)
/-- Definitional equality for `stirlingCoarseLogFac`. -/
theorem stirlingCoarseLogFac_def :
    stirlingCoarseLogFac = fun x ↦ x * Real.log (x / Real.exp 1) := by rfl
/-- Applied formula for `stirlingCoarseLogFac`. -/
@[simp] theorem stirlingCoarseLogFac_apply (x : ℝ) :
    stirlingCoarseLogFac x = x * Real.log (x / Real.exp 1) := by rfl
/-- Expanded form `x * ln x - x` of `stirlingCoarseLogFac x` for `0 < x`. -/
theorem stirlingCoarseLogFac_eq_sub {x : ℝ} (hx : 0 < x) :
    stirlingCoarseLogFac x = x * Real.log x - x := by
  rw [stirlingCoarseLogFac_apply, Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]; ring
/-- Negativity of the coarse Stirling approximation at `x = 1`. -/
theorem stirlingCoarseLogFac_one_lt_zero : stirlingCoarseLogFac 1 < 0 := by
  rw [stirlingCoarseLogFac_eq_sub zero_lt_one, Real.log_one]; norm_num
/-- Negativity of the coarse Stirling approximation at `x = 2`. -/
theorem stirlingCoarseLogFac_two_lt_zero : stirlingCoarseLogFac 2 < 0 := by
  rw [stirlingCoarseLogFac_eq_sub zero_lt_two]
  linarith [Real.log_exp 1 ▸ Real.log_lt_log zero_lt_two
    (by linarith [Real.add_one_lt_exp one_ne_zero])]
/-- Asymptotic equivalence `ln N! / stirlingCoarseLogFac N → 1` as `N → ∞`. -/
theorem tendsto_log_factorial_div_stirlingCoarseLogFac :
    Tendsto (fun N : ℕ ↦ Real.log (N.factorial : ℝ) / stirlingCoarseLogFac N) atTop (𝓝 1) := by
  have h2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  have hev : ∀ᶠ N : ℕ in atTop, 0 ≤ Real.log (N.factorial : ℝ) / stirlingCoarseLogFac N - 1 ∧
      Real.log (N.factorial : ℝ) / stirlingCoarseLogFac N - 1 ≤
        (2 + Real.log (2 * Real.pi) / 2) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with N hN hl
    dsimp only [Function.comp_def] at hl; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hb := log_gamma_add_one_sub_stirling_bounds hNpos; rw [gamma_nat_add_one] at hb
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hden : 0 < (N : ℝ) * Real.log N - N := by nlinarith
    have h12 : 1 / (12 * (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [stirlingCoarseLogFac_eq_sub hNpos]
    refine ⟨sub_nonneg.mpr ((one_le_div hden).mpr (by linarith [hb.1, hl, h2pi])), ?_⟩
    rw [div_sub_one hden.ne', div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hNpos]
    exact (mul_le_mul_of_nonneg_right (by nlinarith [hb.2, h12, h2pi, hl] : Real.log
      (N.factorial : ℝ) - ((N : ℝ) * Real.log N - N) ≤ (2 + Real.log (2 * Real.pi) / 2) *
        (Real.log N - 1)) hNpos.le).trans_eq (by ring)
  simpa only [sub_add_cancel, zero_add] using (squeeze_zero' (hev.mono fun _ h ↦ h.1)
    (hev.mono fun _ h ↦ h.2) ((tendsto_const_nhds
      (x := 2 + Real.log (2 * Real.pi) / 2)).div_atTop tendsto_natCast_atTop_atTop)).add
    (tendsto_const_nhds (x := (1 : ℝ)))

/-- Refined Stirling approximation `x * ln (x / e) + ln (sqrt (2 * π * x))` for `ln x!`. -/
noncomputable def stirlingRefinedLogFac (x : ℝ) : ℝ :=
  x * Real.log (x / Real.exp 1) + Real.log (Real.sqrt (2 * Real.pi * x))
/-- Definitional equality for `stirlingRefinedLogFac`. -/
theorem stirlingRefinedLogFac_def : stirlingRefinedLogFac =
    fun x ↦ x * Real.log (x / Real.exp 1) + Real.log (Real.sqrt (2 * Real.pi * x)) := by rfl
/-- Applied formula for `stirlingRefinedLogFac`. -/
@[simp] theorem stirlingRefinedLogFac_apply (x : ℝ) : stirlingRefinedLogFac x =
    x * Real.log (x / Real.exp 1) + Real.log (Real.sqrt (2 * Real.pi * x)) := by rfl
/-- Expanded form of `stirlingRefinedLogFac x` for `0 < x`. -/
theorem stirlingRefinedLogFac_eq {x : ℝ} (hx : 0 < x) :
    stirlingRefinedLogFac x = (x + 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [stirlingRefinedLogFac_apply, Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt (mul_pos h2pi hx).le, Real.log_mul h2pi.ne' hx.ne']; ring
/-- Two-sided bounds `0 < ln Γ(x + 1) - stirlingRefinedLogFac x < 1 / (12 * x)` for `0 < x`. -/
theorem log_gamma_add_one_sub_stirlingRefinedLogFac_bounds {x : ℝ} (hx : 0 < x) :
    0 < Real.log (Real.Gamma (x + 1)) - stirlingRefinedLogFac x ∧
      Real.log (Real.Gamma (x + 1)) - stirlingRefinedLogFac x < 1 / (12 * x) := by
  rw [stirlingRefinedLogFac_eq hx]; exact log_gamma_add_one_sub_stirling_bounds hx
/-- Two-sided bounds `0 < ln N! - stirlingRefinedLogFac N < 1 / (12 * N)` for `1 ≤ N`. -/
theorem log_factorial_sub_stirlingRefinedLogFac_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 < Real.log (N.factorial : ℝ) - stirlingRefinedLogFac N ∧
      Real.log (N.factorial : ℝ) - stirlingRefinedLogFac N < 1 / (12 * (N : ℝ)) := by
  rw [← gamma_nat_add_one N]
  exact log_gamma_add_one_sub_stirlingRefinedLogFac_bounds (Nat.cast_pos.mpr hN)
/-- Strict underestimate `stirlingRefinedLogFac 2 < ln 2`. -/
theorem stirlingRefinedLogFac_two_lt_log_two : stirlingRefinedLogFac 2 < Real.log 2 := by
  have h := (log_factorial_sub_stirlingRefinedLogFac_bounds (N := 2) (by omega)).1
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h; push_cast at h; linarith

/-! ### Stirling-refined Fermi entropy and three-branch equilibrium equation -/

/-- Stirling-refined single-level Fermi entropy. -/
noncomputable def fermiStirlingEntropy (z n : ℝ) : ℝ :=
  -z * (n * Real.log n + (1 - n) * Real.log (1 - n)) -
    (1 / 2) * Real.log (2 * Real.pi * z * n * (1 - n))
/-- Definitional equality for `fermiStirlingEntropy`. -/
theorem fermiStirlingEntropy_def : fermiStirlingEntropy = fun z n ↦ -z * (n * Real.log n +
    (1 - n) * Real.log (1 - n)) - (1 / 2) * Real.log (2 * Real.pi * z * n * (1 - n)) := by rfl
/-- Applied formula for `fermiStirlingEntropy`. -/
@[simp] theorem fermiStirlingEntropy_apply (z n : ℝ) : fermiStirlingEntropy z n =
    -z * (n * Real.log n + (1 - n) * Real.log (1 - n)) -
      (1 / 2) * Real.log (2 * Real.pi * z * n * (1 - n)) := by rfl
/-- Particle–hole symmetry `fermiStirlingEntropy z (1 - n) = fermiStirlingEntropy z n`. -/
theorem fermiStirlingEntropy_symm (z n : ℝ) :
    fermiStirlingEntropy z (1 - n) = fermiStirlingEntropy z n := by
  simp only [fermiStirlingEntropy_apply, show 1 - (1 - n) = n by ring,
    show 2 * Real.pi * z * (1 - n) * n = 2 * Real.pi * z * n * (1 - n) by ring]; ring
/-- Expansion of `fermiStirlingEntropy z n` via `stirlingRefinedLogFac` on `(0, ∞) × (0, 1)`. -/
theorem fermiStirlingEntropy_eq_stirlingRefinedLogFac {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n)
    (hn1 : n < 1) : stirlingRefinedLogFac z - stirlingRefinedLogFac (z * n) -
      stirlingRefinedLogFac (z * (1 - n)) = fermiStirlingEntropy z n := by
  have h1n := sub_pos.mpr hn1
  rw [stirlingRefinedLogFac_eq hz, stirlingRefinedLogFac_eq (mul_pos hz hn0),
    stirlingRefinedLogFac_eq (mul_pos hz h1n), Real.log_mul hz.ne' hn0.ne',
    Real.log_mul hz.ne' h1n.ne', fermiStirlingEntropy_apply, Real.log_mul (by positivity) h1n.ne',
    Real.log_mul (by positivity) hn0.ne', Real.log_mul (by positivity) hz.ne']; ring

/-- Stirling-refined Fermi equilibrium function. -/
noncomputable def fermiStirlingTheta (z n : ℝ) : ℝ :=
  Real.log ((1 - n) / n) + (1 / (2 * z)) * (1 / (1 - n) - 1 / n)
/-- Definitional equality for `fermiStirlingTheta`. -/
theorem fermiStirlingTheta_def : fermiStirlingTheta =
    fun z n ↦ Real.log ((1 - n) / n) + (1 / (2 * z)) * (1 / (1 - n) - 1 / n) := by rfl
/-- Applied formula for `fermiStirlingTheta`. -/
@[simp] theorem fermiStirlingTheta_apply (z n : ℝ) : fermiStirlingTheta z n =
    Real.log ((1 - n) / n) + (1 / (2 * z)) * (1 / (1 - n) - 1 / n) := by rfl
/-- Vanishing of `fermiStirlingTheta z` at half-filling `n = 1 / 2`. -/
theorem fermiStirlingTheta_half (z : ℝ) : fermiStirlingTheta z (1 / 2) = 0 := by
  rw [fermiStirlingTheta_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self (by norm_num),
    Real.log_one, sub_self, mul_zero, add_zero]
/-- Odd reflection symmetry of `fermiStirlingTheta z` about `1 / 2` on `(0, 1)`. -/
theorem fermiStirlingTheta_symm {z n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    fermiStirlingTheta z (1 - n) = -fermiStirlingTheta z n := by
  have h1n := sub_pos.mpr hn1; simp only [fermiStirlingTheta_apply, show 1 - (1 - n) = n by ring]
  rw [Real.log_div hn0.ne' h1n.ne', Real.log_div h1n.ne' hn0.ne']; ring
/-- Derivative of `fermiStirlingEntropy z` on `(0, 1)` equals `z * fermiStirlingTheta z n`. -/
theorem hasDerivAt_fermiStirlingEntropy {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt (fermiStirlingEntropy z) (z * fermiStirlingTheta z n) n := by
  have h1n := sub_pos.mpr hn1; have hs := (hasDerivAt_id' n).const_sub 1
  have hp := (((hasDerivAt_id' n).const_mul (2 * Real.pi * z)).fun_mul hs).log (by positivity)
  convert (((((hasDerivAt_id' n).fun_mul ((hasDerivAt_id' n).log hn0.ne')).fun_add
    (hs.fun_mul (hs.log h1n.ne'))).const_mul (-z)).fun_sub (hp.const_mul (1 / 2))) using 1
  · ext x; simp [fermiStirlingEntropy_apply]
  · rw [fermiStirlingTheta_apply, Real.log_div h1n.ne' hn0.ne']
    field_simp [hz.ne', hn0.ne', h1n.ne']; ring
/-- Derivative of the single-level Stirling Lagrangian along `n ∈ (0, 1)` for `0 < z`. -/
theorem hasDerivAt_fermiStirlingLagrangian {z n α β ε : ℝ} (hz : 0 < z) (hn0 : 0 < n)
    (hn1 : n < 1) : HasDerivAt (fun x : ℝ ↦ fermiStirlingEntropy z x - α * (z * x) -
      β * (ε * (z * x))) (z * (fermiStirlingTheta z n - (α + β * ε))) n := by
  convert ((hasDerivAt_fermiStirlingEntropy hz hn0 hn1).fun_sub (((hasDerivAt_id' n).const_mul
    z).const_mul α)).fun_sub ((((hasDerivAt_id' n).const_mul z).const_mul ε).const_mul β)
    using 1; ring
/-- Stationarity of the single-level Stirling Lagrangian holds iff
`fermiStirlingTheta z n = α + β * ε`. -/
theorem fermiStirlingLagrangian_deriv_eq_zero_iff {z n α β ε : ℝ} (hz : 0 < z) (hn0 : 0 < n)
    (hn1 : n < 1) : deriv (fun x : ℝ ↦ fermiStirlingEntropy z x - α * (z * x) -
      β * (ε * (z * x))) n = 0 ↔ fermiStirlingTheta z n = α + β * ε := by
  rw [(hasDerivAt_fermiStirlingLagrangian hz hn0 hn1).deriv, mul_eq_zero]
  simp [hz.ne', sub_eq_zero]
/-- Derivative of `fermiStirlingTheta z` on `(0, 1)` for `z ≠ 0`. -/
theorem hasDerivAt_fermiStirlingTheta {z n : ℝ} (hz : z ≠ 0) (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt (fermiStirlingTheta z)
      ((1 - 2 * (z + 1) * n * (1 - n)) / (2 * z * n ^ 2 * (1 - n) ^ 2)) n := by
  have h1n := sub_pos.mpr hn1; have hs := (hasDerivAt_id' n).const_sub 1
  convert ((hs.fun_div (hasDerivAt_id' n) hn0.ne').log (div_pos h1n hn0).ne').fun_add
    ((((hasDerivAt_const n (1 : ℝ)).fun_div hs h1n.ne').fun_sub ((hasDerivAt_const n
      (1 : ℝ)).fun_div (hasDerivAt_id' n) hn0.ne')).const_mul (1 / (2 * z))) using 1
  · ext x; simp [fermiStirlingTheta_apply]
  · field_simp [hz, hn0.ne', h1n.ne']; ring
/-- Continuity of `fermiStirlingTheta z` on `(0, 1)` for `z ≠ 0`. -/
theorem continuousOn_fermiStirlingTheta {z : ℝ} (hz : z ≠ 0) :
    ContinuousOn (fermiStirlingTheta z) (Ioo 0 1) := fun _ hn ↦
  (hasDerivAt_fermiStirlingTheta hz hn.1 hn.2).continuousAt.continuousWithinAt
/-- Right-hand limit `fermiStirlingTheta z n → -∞` as `n → 0⁺` for `0 < z`. -/
theorem tendsto_fermiStirlingTheta_nhdsWithin_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fermiStirlingTheta z) (𝓝[>] 0) atBot := by
  have hright : Tendsto (fun n : ℝ ↦ Real.log (1 - n) + 1 / (2 * z * (1 - n)))
      (𝓝[>] 0) (𝓝 (1 / (2 * z))) := by
    have hlog1 : ContinuousAt (fun n : ℝ ↦ Real.log (1 - n)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    have hinv1 : ContinuousAt (fun n : ℝ ↦ 1 / (2 * z * (1 - n))) 0 :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        (by norm_num [hz.ne'])
    have hsum : ContinuousAt (fun n : ℝ ↦ Real.log (1 - n) + 1 / (2 * z * (1 - n))) 0 :=
      hlog1.add hinv1
    simpa [Real.log_one] using hsum.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun n : ℝ ↦ -Real.log n - 1 / (2 * z * n)) (𝓝[>] 0) atBot := by
    have hlim : Tendsto (fun n : ℝ ↦ Real.log (4 * z) - 1 - 1 / (4 * z * n)) (𝓝[>] 0) atBot := by
      have hneg := tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : (0 : ℝ) < (4 * z)⁻¹))
      refine ((tendsto_const_nhds (x := Real.log (4 * z) - 1)).add_atBot hneg).congr fun n ↦ ?_
      dsimp only [Function.comp_def]; ring
    refine tendsto_atBot_mono' (𝓝[>] 0) (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
      fun n (hn : 0 < n) ↦ ?_) hlim
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (4 * z * n))
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by positivity) hn.ne'] at hlog
    linarith [show 1 / (2 * z * n) = 2 * (1 / (4 * z * n)) by ring]
  refine (hleft.atBot_add hright).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun n hn ↦ ?_)
  have h1n := sub_pos.mpr hn.2; rw [fermiStirlingTheta_apply, Real.log_div h1n.ne' hn.1.ne']
  field_simp [hz.ne', hn.1.ne', h1n.ne']; ring
/-- Left-hand limit `fermiStirlingTheta z n → +∞` as `n → 1⁻` for `0 < z`. -/
theorem tendsto_fermiStirlingTheta_nhdsWithin_one {z : ℝ} (hz : 0 < z) :
    Tendsto (fermiStirlingTheta z) (𝓝[<] 1) atTop := by
  have hmap : Tendsto (fun n : ℝ ↦ 1 - n) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun _ hn ↦ sub_pos.mpr hn)⟩
    have hc : ContinuousAt (fun n : ℝ ↦ 1 - n) 1 := continuousAt_const.sub continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_neg_atBot_atTop.comp ((tendsto_fermiStirlingTheta_nhdsWithin_zero hz).comp
    hmap)).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun n hn ↦ ?_)
  simp only [Function.comp_def]; rw [fermiStirlingTheta_symm hn.1 hn.2, neg_neg]

private theorem two_mul_lt_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u < Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hd : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ht ↦ by
    convert (((((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])).fun_sub
      (((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2, hu1]))).fun_sub
      ((hasDerivAt_id' t).const_mul 2)) using 1
    field_simp [(by linarith [ht.1] : 1 + t ≠ 0), (by linarith [ht.2, hu1] : 1 - t ≠ 0),
      (by nlinarith [ht.1, ht.2, hu1] : 1 - t ^ 2 ≠ 0)]; ring
  have hlt := (strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) u)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos ht.1))
        (by nlinarith [ht.1, ht.2.trans hu1]))
    (left_mem_Icc.mpr hu0.le) (right_mem_Icc.mpr hu0.le) hu0
  rw [show f 0 = 0 by simp [f], show f u = Real.log ((1 + u) / (1 - u)) - 2 * u by
    dsimp [f]; rw [Real.log_div (by linarith) (by linarith)]] at hlt; linarith

/-- Three-branch multi-valuedness for `1 < z`: for every `θ` in a neighborhood of `0`,
`fermiStirlingTheta z n = θ` admits three distinct roots `0 < n₁ < n₂ < n₃ < 1`. -/
theorem exists_three_roots_fermiStirlingTheta {z : ℝ} (hz : 1 < z) :
    ∃ δ > 0, ∀ θ ∈ Ioo (-δ) δ, ∃ n₁ ∈ Ioo (0 : ℝ) 1, ∃ n₂ ∈ Ioo (0 : ℝ) 1, ∃ n₃ ∈ Ioo (0 : ℝ) 1,
      n₁ < n₂ ∧ n₂ < n₃ ∧ fermiStirlingTheta z n₁ = θ ∧
        fermiStirlingTheta z n₂ = θ ∧ fermiStirlingTheta z n₃ = θ := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  let u := (z - 1) / (2 * z); let a := (1 - u) / 2
  have hu0 : 0 < u := div_pos (sub_pos.mpr hz) (by positivity)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha_half : a < 1 / 2 := by dsimp [a]; linarith
  have hδ : 0 < fermiStirlingTheta z a := by
    have hz_gt : 1 < z * (1 - u ^ 2) := by
      rw [← sub_pos, show z * (1 - u ^ 2) - 1 = (3 * z + 1) * (z - 1) / (4 * z) by
        dsimp [u]; field_simp [hz0.ne']; ring]
      exact div_pos (mul_pos (by linarith) (sub_pos.mpr hz)) (by positivity)
    have hlt2 : 2 * u / (z * (1 - u ^ 2)) < 2 * u := div_lt_self (by positivity) hz_gt
    have hlog := two_mul_lt_log_one_add_div_one_sub hu0 hu1
    have h1a : 1 - a = (1 + u) / 2 := by dsimp [a]; ring
    have ha_eq : a = (1 - u) / 2 := rfl
    have hratio : (1 - a) / a = (1 + u) / (1 - u) := by
      rw [h1a, ha_eq]; field_simp [(by linarith : 1 - u ≠ 0)]
    have hcorr : 1 / (2 * z) * (1 / (1 - a) - 1 / a) = -(2 * u / (z * (1 - u ^ 2))) := by
      rw [h1a, ha_eq]
      have h1u : 1 - u ≠ 0 := by linarith
      have hpu : 1 + u ≠ 0 := by linarith
      have hsq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [hsq]
      field_simp [hz0.ne', h1u, hpu]
      ring
    rw [fermiStirlingTheta_apply, hratio, hcorr]
    linarith
  refine ⟨fermiStirlingTheta z a, hδ, fun θ hθ ↦ ?_⟩
  have hsymm := fermiStirlingTheta_symm (z := z) ha0 (by linarith)
  have hcont := continuousOn_fermiStirlingTheta hz0.ne'
  obtain ⟨x₀, ⟨hx₀0, hx₀a⟩, hfx₀⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsGT ha0)
    ((tendsto_fermiStirlingTheta_nhdsWithin_zero hz0).eventually (eventually_lt_atBot θ)))
  obtain ⟨x₁, ⟨hx₁a, hx₁1⟩, hfx₁⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsLT (by linarith : 1 - a < 1))
    ((tendsto_fermiStirlingTheta_nhdsWithin_one hz0).eventually (eventually_gt_atTop θ)))
  obtain ⟨n₁, hn₁, h₁⟩ := intermediate_value_Ioo hx₀a.le
    (hcont.mono (Icc_subset_Ioo hx₀0 (by linarith))) ⟨hfx₀, hθ.2⟩
  obtain ⟨n₂, hn₂, h₂⟩ := intermediate_value_Ioo' (by linarith : a ≤ 1 - a)
    (hcont.mono (Icc_subset_Ioo ha0 (by linarith))) ⟨by rw [hsymm]; exact hθ.1, hθ.2⟩
  obtain ⟨n₃, hn₃, h₃⟩ := intermediate_value_Ioo hx₁a.le
    (hcont.mono (Icc_subset_Ioo (by linarith) hx₁1)) ⟨by rw [hsymm]; exact hθ.1, hfx₁⟩
  exact ⟨n₁, Ioo_subset_Ioo hx₀0.le (by linarith) hn₁, n₂, Ioo_subset_Ioo ha0.le (by linarith)
    hn₂, n₃, Ioo_subset_Ioo (by linarith) hx₁1.le hn₃, hn₁.2.trans hn₂.1, hn₂.2.trans hn₃.1,
    h₁, h₂, h₃⟩

/-! ### Standard Fermi-Dirac distribution and first-order perturbative correction -/

/-- Standard Fermi-Dirac occupation function `(exp θ + 1)⁻¹`. -/
noncomputable def fermiDiracDist (θ : ℝ) : ℝ := (Real.exp θ + 1)⁻¹
/-- Definitional equality for `fermiDiracDist`. -/
theorem fermiDiracDist_def : fermiDiracDist = fun θ ↦ (Real.exp θ + 1)⁻¹ := by rfl
/-- Applied formula for `fermiDiracDist`. -/
@[simp] theorem fermiDiracDist_apply (θ : ℝ) : fermiDiracDist θ = (Real.exp θ + 1)⁻¹ := by rfl
/-- Strict positivity of `fermiDiracDist θ`. -/
theorem fermiDiracDist_pos (θ : ℝ) : 0 < fermiDiracDist θ :=
  inv_pos.mpr (by positivity)
/-- Strict upper bound `fermiDiracDist θ < 1`. -/
theorem fermiDiracDist_lt_one (θ : ℝ) : fermiDiracDist θ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos θ])
/-- Range inclusion `fermiDiracDist θ ∈ (0, 1)`. -/
theorem fermiDiracDist_mem_Ioo (θ : ℝ) : fermiDiracDist θ ∈ Ioo 0 1 :=
  ⟨fermiDiracDist_pos θ, fermiDiracDist_lt_one θ⟩
/-- Half-filling value `fermiDiracDist 0 = 1 / 2`. -/
theorem fermiDiracDist_zero : fermiDiracDist 0 = 1 / 2 := by
  rw [fermiDiracDist_apply, Real.exp_zero]; norm_num
/-- Particle–hole symmetry `fermiDiracDist (-θ) = 1 - fermiDiracDist θ`. -/
theorem fermiDiracDist_symm (θ : ℝ) : fermiDiracDist (-θ) = 1 - fermiDiracDist θ := by
  rw [fermiDiracDist_apply, fermiDiracDist_apply, Real.exp_neg]
  field_simp [(Real.exp_pos θ).ne', (by positivity : Real.exp θ + 1 ≠ 0),
    (by positivity : (Real.exp θ)⁻¹ + 1 ≠ 0)]; ring
/-- Strict antitone monotonicity of `fermiDiracDist`. -/
theorem strictAnti_fermiDiracDist : StrictAnti fermiDiracDist := fun a _ hab ↦
  inv_strictAnti₀ (by linarith [Real.exp_pos a]) (by linarith [Real.exp_lt_exp.mpr hab])
/-- Continuity of `fermiDiracDist` on `ℝ`. -/
theorem continuous_fermiDiracDist : Continuous fermiDiracDist :=
  (Real.continuous_exp.add continuous_const).inv₀ fun x ↦ (add_pos (Real.exp_pos x) one_pos).ne'
/-- Log-odds inversion identity `ln ((1 - fermiDiracDist θ) / fermiDiracDist θ) = θ`. -/
theorem log_one_sub_div_fermiDiracDist (θ : ℝ) :
    Real.log ((1 - fermiDiracDist θ) / fermiDiracDist θ) = θ := by
  rw [fermiDiracDist_apply, show (1 - (Real.exp θ + 1)⁻¹) / (Real.exp θ + 1)⁻¹ = Real.exp θ by
    field_simp [(by positivity : Real.exp θ + 1 ≠ 0)]; ring, Real.log_exp]
/-- Characterization `ln ((1 - n) / n) = θ ↔ n = fermiDiracDist θ` for `n ∈ (0, 1)`. -/
theorem fermiDiracDist_eq_iff {n θ : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    Real.log ((1 - n) / n) = θ ↔ n = fermiDiracDist θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ log_one_sub_div_fermiDiracDist θ⟩
  have h1 : (1 - n) / n = Real.exp θ := h ▸ (Real.exp_log (div_pos (sub_pos.mpr hn1) hn0)).symm
  have h2 : n⁻¹ = Real.exp θ + 1 := by field_simp [hn0.ne'] at h1 ⊢; linarith
  rw [fermiDiracDist_apply, ← h2, inv_inv]
/-- Limit `fermiDiracDist θ → 0` as `θ → +∞`. -/
theorem tendsto_fermiDiracDist_atTop : Tendsto fermiDiracDist atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
/-- Limit `fermiDiracDist θ → 1` as `θ → -∞`. -/
theorem tendsto_fermiDiracDist_atBot : Tendsto fermiDiracDist atBot (𝓝 1) := by
  simpa [fermiDiracDist_def] using (Real.tendsto_exp_atBot.add
    (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
/-- Exponential tail equivalence `fermiDiracDist θ ~ exp (-θ)` as `θ → +∞`. -/
theorem fermiDiracDist_isEquivalent_exp_neg :
    fermiDiracDist ~[atTop] fun θ : ℝ ↦ Real.exp (-θ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).ne')]
  have hlim : Tendsto (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).inv₀
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
  refine hlim.congr fun θ ↦ ?_
  simp only [Pi.div_apply, fermiDiracDist_apply, Real.exp_neg]
  field_simp [(Real.exp_pos θ).ne', (by positivity : Real.exp θ + 1 ≠ 0)]
/-- Exponential tail equivalence `1 - fermiDiracDist θ ~ exp θ` as `θ → -∞`. -/
theorem one_sub_fermiDiracDist_isEquivalent_exp :
    (fun θ : ℝ ↦ 1 - fermiDiracDist θ) ~[atBot] Real.exp := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).ne')]
  refine tendsto_fermiDiracDist_atBot.congr fun θ ↦ ?_
  simp only [Pi.div_apply, fermiDiracDist_apply]
  field_simp [(Real.exp_pos θ).ne', (by positivity : Real.exp θ + 1 ≠ 0)]; ring

/-- First-order perturbative approximation `n₀(θ) - (1 - 2 * n₀(θ)) / (2 * z)`. -/
noncomputable def fermiApproxDist (z θ : ℝ) : ℝ :=
  fermiDiracDist θ - (1 - 2 * fermiDiracDist θ) / (2 * z)
/-- Definitional equality for `fermiApproxDist`. -/
theorem fermiApproxDist_def : fermiApproxDist =
    fun z θ ↦ fermiDiracDist θ - (1 - 2 * fermiDiracDist θ) / (2 * z) := by rfl
/-- Applied formula for `fermiApproxDist`. -/
@[simp] theorem fermiApproxDist_apply (z θ : ℝ) : fermiApproxDist z θ =
    fermiDiracDist θ - (1 - 2 * fermiDiracDist θ) / (2 * z) := by rfl
/-- Particle–hole symmetry `fermiApproxDist z (-θ) = 1 - fermiApproxDist z θ`. -/
theorem fermiApproxDist_symm (z θ : ℝ) : fermiApproxDist z (-θ) = 1 - fermiApproxDist z θ := by
  simp only [fermiApproxDist_apply, fermiDiracDist_symm]; ring
/-- Pointwise convergence `fermiApproxDist z θ → fermiDiracDist θ` as `z → ∞`. -/
theorem tendsto_fermiApproxDist (θ : ℝ) :
    Tendsto (fun z : ℝ ↦ fermiApproxDist z θ) atTop (𝓝 (fermiDiracDist θ)) := by
  simpa [fermiApproxDist_apply] using tendsto_const_nhds.sub
    (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))

private theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h1x : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + x))
  rw [Real.log_inv] at hinv
  have hsq : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x]
  have hid : x + (1 + x)⁻¹ - 1 = x ^ 2 / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
  exact abs_le.mpr
    ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]⟩

/-- Second-order residual `fermiStirlingTheta z (fermiApproxDist z θ) - θ = O(z⁻²)` as `z → ∞`. -/
theorem fermiStirlingTheta_fermiApproxDist_sub_isBigO (θ : ℝ) :
    (fun z : ℝ ↦ fermiStirlingTheta z (fermiApproxDist z θ) - θ) =O[atTop]
      fun z : ℝ ↦ 1 / z ^ 2 := by
  let n₀ := fermiDiracDist θ; let m := min n₀ (1 - n₀)
  have hn₀_pos := fermiDiracDist_pos θ; have h1n₀ := sub_pos.mpr (fermiDiracDist_lt_one θ)
  have hm_pos := lt_min hn₀_pos h1n₀
  refine Asymptotics.IsBigO.of_bound (2 / m ^ 2) ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 / m))] with z hz
  have hz_pos : 0 < z := zero_lt_one.trans_le ((le_max_left 1 _).trans hz)
  have hzm : 2 / m ≤ z := (le_max_right _ _).trans hz; let δ := -(1 - 2 * n₀) / (2 * z)
  have hδ_abs : |δ| ≤ 1 / (2 * z) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * z)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have hδ_m : |δ| ≤ m / 2 := hδ_abs.trans
    (by rw [div_le_iff₀ (by positivity)]; nlinarith [(div_le_iff₀ hm_pos).mp hzm])
  let F : ℝ → ℝ → ℝ := fun u x ↦
    Real.log (1 + x / u) - x / u + (1 / (2 * z)) * (1 / (u + x) - 1 / u)
  have hpiece : ∀ {u x : ℝ}, m ≤ u → |x| = |δ| → 0 < u + x ∧ 0 < 1 + x / u ∧
      |F u x| ≤ (1 / m ^ 2) / z ^ 2 := by
    intro u x hmu hxu; have hu := hm_pos.trans_le hmu
    have hux : m / 2 ≤ u + x := by linarith [(abs_le.mp (hxu.le.trans hδ_m)).1]
    have hux_pos : 0 < u + x := by linarith
    have hle : |x / u| ≤ 1 / (2 * z * m) := by
      rw [abs_div, abs_of_pos hu, hxu]
      exact (div_le_div₀ (by positivity) hδ_abs hm_pos hmu).trans_eq (by ring)
    have hle_half : |x / u| ≤ 1 / 2 := hle.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(div_le_iff₀ hm_pos).mp hzm])
    have hsq : 2 * (x / u) ^ 2 ≤ (1 / (2 * m ^ 2)) / z ^ 2 := by
      rw [← sq_abs (x / u)]
      have hp := pow_le_pow_left₀ (abs_nonneg (x / u)) hle 2
      have hid : 2 * (1 / (2 * z * m)) ^ 2 = (1 / (2 * m ^ 2)) / z ^ 2 := by ring
      linarith
    have h1 : |Real.log (1 + x / u) - x / u| ≤ (1 / (2 * m ^ 2)) / z ^ 2 :=
      (abs_log_one_add_le hle_half).trans hsq
    have hden_pos : 0 < 2 * z * (u + x) * u :=
      mul_pos (mul_pos (mul_pos zero_lt_two hz_pos) hux_pos) hu
    have hden_lb : m ^ 2 * z ≤ 2 * z * (u + x) * u := by
      have hm_uxu : m ^ 2 / 2 ≤ (u + x) * u := by
        have h1' : m / 2 * m ≤ (u + x) * u :=
          mul_le_mul hux hmu hm_pos.le hux_pos.le
        linarith
      nlinarith
    have h2 : |(1 / (2 * z)) * (1 / (u + x) - 1 / u)| ≤ (1 / (2 * m ^ 2)) / z ^ 2 := by
      rw [show (1 / (2 * z)) * (1 / (u + x) - 1 / u) = -x / (2 * z * (u + x) * u) by
        field_simp [hz_pos.ne', hux_pos.ne', hu.ne']; ring, abs_div,
        abs_of_pos hden_pos, abs_neg, hxu]
      have hd := div_le_div₀ (by positivity : (0 : ℝ) ≤ 1 / (2 * z)) hδ_abs
        (mul_pos (sq_pos_of_pos hm_pos) hz_pos) hden_lb
      refine hd.trans_eq ?_
      dsimp only [m, n₀]
      field_simp [hz_pos.ne', hm_pos.ne']
    have hsum_eq : (1 / (2 * m ^ 2)) / z ^ 2 + (1 / (2 * m ^ 2)) / z ^ 2 =
        (1 / m ^ 2) / z ^ 2 := by ring
    refine ⟨hux_pos, by rw [show 1 + x / u = (u + x) / u by field_simp [hu.ne']]; positivity, ?_⟩
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨h1n_pos, hp1, hb1⟩ := hpiece (min_le_right n₀ (1 - n₀)) (abs_neg δ)
  obtain ⟨hn_pos, hp2, hb2⟩ := hpiece (min_le_left n₀ (1 - n₀)) rfl
  have hsplit : fermiStirlingTheta z (fermiApproxDist z θ) - θ = F (1 - n₀) (-δ) - F n₀ δ := by
    have h1 : 1 - (n₀ + δ) = 1 - n₀ + -δ := by ring
    have h2 : 1 - n₀ + -δ = (1 - n₀) * (1 + -δ / (1 - n₀)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ h1n₀.ne']
    have h3 : n₀ + δ = n₀ * (1 + δ / n₀) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hn₀_pos.ne']
    have hlog_eq : Real.log ((1 - (n₀ + δ)) / (n₀ + δ)) =
        Real.log (1 + -δ / (1 - n₀)) - Real.log (1 + δ / n₀) + Real.log ((1 - n₀) / n₀) := by
      rw [h1, h2, h3, Real.log_div (mul_pos h1n₀ hp1).ne' (mul_pos hn₀_pos hp2).ne',
        Real.log_mul h1n₀.ne' hp1.ne', Real.log_mul hn₀_pos.ne' hp2.ne',
        Real.log_div h1n₀.ne' hn₀_pos.ne']
      ring
    rw [show fermiApproxDist z θ = n₀ + δ by simp [fermiApproxDist_apply, n₀, δ]; ring,
      fermiStirlingTheta_apply, ← log_one_sub_div_fermiDiracDist θ, hlog_eq]
    dsimp only [F]
    rw [h1, show fermiDiracDist θ = n₀ from rfl]
    have hlin : (1 - 2 * n₀) / (2 * z) = -δ := by dsimp [δ]; ring
    have hn0_ne : n₀ ≠ 0 := hn₀_pos.ne'
    have h1n0_ne : 1 - n₀ ≠ 0 := h1n₀.ne'
    have hrem : 1 / (2 * z) * (1 / (1 - n₀ + -δ) - 1 / (n₀ + δ)) -
        (1 / (2 * z) * (1 / (1 - n₀ + -δ) - 1 / (1 - n₀)) -
          1 / (2 * z) * (1 / (n₀ + δ) - 1 / n₀)) =
        δ / (1 - n₀) + δ / n₀ := by
      have hcancel : 1 / (2 * z) * (1 / (1 - n₀ + -δ) - 1 / (n₀ + δ)) -
          (1 / (2 * z) * (1 / (1 - n₀ + -δ) - 1 / (1 - n₀)) -
            1 / (2 * z) * (1 / (n₀ + δ) - 1 / n₀)) =
          1 / (2 * z) * (1 / (1 - n₀) - 1 / n₀) := by ring
      rw [hcancel]
      have hmid : (1 / (2 * z)) * (1 / (1 - n₀) - 1 / n₀) =
          -((1 - 2 * n₀) / (2 * z)) / ((1 - n₀) * n₀) := by
        field_simp [hz_pos.ne', h1n0_ne, hn0_ne]; ring
      rw [hmid, hlin, neg_neg]
      field_simp [h1n0_ne, hn0_ne]; ring
    linear_combination hrem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hz_pos)),
    hsplit]
  exact ((abs_sub _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)

/-- First-order `1 / z` coefficient for any branch of `fermiStirlingTheta z (n z) = θ`
converging to `fermiDiracDist θ`. -/
theorem tendsto_mul_sub_fermiDiracDist_of_fermiStirlingTheta {θ : ℝ} {n : ℝ → ℝ}
    (hsol : ∀ᶠ z in atTop, n z ∈ Ioo 0 1 ∧ fermiStirlingTheta z (n z) = θ)
    (htend : Tendsto n atTop (𝓝 (fermiDiracDist θ))) :
    Tendsto (fun z ↦ z * (n z - fermiDiracDist θ)) atTop
      (𝓝 (-(1 - 2 * fermiDiracDist θ) / 2)) := by
  classical
  let n₀ := fermiDiracDist θ; let g : ℝ → ℝ := fun t ↦ Real.log ((1 - t) / t)
  have hn₀_pos := fermiDiracDist_pos θ; have h1n₀ := sub_pos.mpr (fermiDiracDist_lt_one θ)
  have hn0_ne : n₀ ≠ 0 := hn₀_pos.ne'; have h1n0_ne : 1 - n₀ ≠ 0 := h1n₀.ne'
  have hd : HasDerivAt g (-1 / (n₀ * (1 - n₀))) n₀ := by
    convert (((hasDerivAt_id' n₀).const_sub 1).fun_div (hasDerivAt_id' n₀) hn₀_pos.ne').log
      (div_pos h1n₀ hn₀_pos).ne' using 1; field_simp [hn₀_pos.ne', h1n₀.ne']; ring
  let invSlope : ℝ → ℝ := fun t ↦ if t = n₀ then -(n₀ * (1 - n₀)) else (t - n₀) / (g t - g n₀)
  have hinv_eq : (-1 / (n₀ * (1 - n₀)))⁻¹ = invSlope n₀ := by
    dsimp only [invSlope]; simp [neg_div, one_div]
  have hslope_inv : Tendsto (fun t ↦ (slope g n₀ t)⁻¹) (𝓝[≠] n₀) (𝓝 (invSlope n₀)) := by
    rw [← hinv_eq]
    exact (hasDerivAt_iff_tendsto_slope.mp hd).inv₀
      (div_ne_zero (by norm_num) (mul_pos hn₀_pos h1n₀).ne')
  have hcont : ContinuousAt invSlope n₀ := continuousWithinAt_compl_self.mp <|
    hslope_inv.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t (ht : t ≠ n₀) ↦ by
      dsimp only [invSlope]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht), slope_def_field, inv_div]))
  have hlim : Tendsto (fun z ↦ invSlope (n z) * (-(1 / 2) * (1 / (1 - n z) - 1 / n z)))
      atTop (𝓝 (-(1 - 2 * n₀) / 2)) := by
    have hid_lim : -(n₀ * (1 - n₀)) * (-(1 / 2) * (1 / (1 - n₀) - 1 / n₀)) =
        -(1 - 2 * n₀) / 2 := by
      field_simp [hn0_ne, h1n0_ne]; ring
    rw [← hid_lim]
    exact ((show invSlope n₀ = -(n₀ * (1 - n₀)) by dsimp only [invSlope]; simp) ▸
      hcont.tendsto.comp htend).mul (tendsto_const_nhds.mul ((tendsto_const_nhds.div
        (tendsto_const_nhds.sub htend) h1n₀.ne').sub (tendsto_const_nhds.div htend
          hn₀_pos.ne')))
  refine hlim.congr' (hsol.mp ((eventually_gt_atTop (0 : ℝ)).mono fun z hzpos ⟨hzI, hzt⟩ ↦ ?_))
  have hgd : g (n z) - g n₀ = -(1 / (2 * z)) * (1 / (1 - n z) - 1 / n z) := by
    dsimp [g]; rw [log_one_sub_div_fermiDiracDist θ, ← hzt, fermiStirlingTheta_apply]; ring
  by_cases hnz : n z = n₀
  · have hdiff0 : 1 / (1 - n z) - 1 / n z = 0 := (mul_eq_zero.mp
      (by rw [← hgd, hnz, sub_self])).resolve_left (neg_ne_zero.mpr (by positivity))
    dsimp only; rw [hdiff0, hnz, mul_zero, mul_zero, sub_self, mul_zero]
  · have hdiff_ne : 1 / (1 - n z) - 1 / n z ≠ 0 := by
      intro h0
      have hgz : g (n z) = θ := by
        have h0' : 1 / (1 - n z) - 1 / n z = 0 := h0
        rw [h0', mul_zero, sub_eq_zero] at hgd
        dsimp only [g, n₀] at hgd ⊢
        rw [log_one_sub_div_fermiDiracDist θ] at hgd
        exact hgd
      exact hnz ((fermiDiracDist_eq_iff hzI.1 hzI.2).mp hgz)
    dsimp only [invSlope]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnz), hgd]
    field_simp [hzpos.ne', hdiff_ne]; ring

/-- Existence of a physical root branch of `fermiStirlingTheta z n = θ` matching
`fermiDiracDist θ` to first order in `1 / z` as `z → ∞`. -/
theorem exists_fermiStirlingTheta_root_tendsto (θ : ℝ) :
    ∃ n : ℝ → ℝ, (∀ᶠ z in atTop, n z ∈ Ioo 0 1 ∧ fermiStirlingTheta z (n z) = θ) ∧
      Tendsto n atTop (𝓝 (fermiDiracDist θ)) ∧
      Tendsto (fun z ↦ z * (n z - fermiDiracDist θ)) atTop
        (𝓝 (-(1 - 2 * fermiDiracDist θ) / 2)) := by
  classical
  let n₀ := fermiDiracDist θ; let m := min n₀ (1 - n₀)
  have hm_pos := lt_min (fermiDiracDist_pos θ) (sub_pos.mpr (fermiDiracDist_lt_one θ))
  obtain ⟨C, hC⟩ := (fermiStirlingTheta_fermiApproxDist_sub_isBigO θ).bound
  have hev_ap := (tendsto_fermiApproxDist θ) (Icc_mem_nhds (a := m / 2) (b := 1 - m / 2)
    (by linarith [min_le_left n₀ (1 - n₀)]) (by linarith [min_le_right n₀ (1 - n₀)]))
  let P (z y : ℝ) : Prop := |y - fermiApproxDist z θ| ≤ (|C| + 1) / z ^ 2 ∧
    y ∈ Ioo (0 : ℝ) 1 ∧ fermiStirlingTheta z y = θ
  have hev_ex : ∀ᶠ z in atTop, ∃ y, P z y := by
    filter_upwards [hC, hev_ap, eventually_ge_atTop
      (max (32 / (3 * m ^ 2)) (max 1 (4 * (|C| + 1) / m)))] with z hzC hzap hzM
    have hz1 : 1 ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hzM)
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    let ε := (|C| + 1) / z ^ 2; let a := fermiApproxDist z θ - ε; let b := fermiApproxDist z θ + ε
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ m / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hz_pos)]
      nlinarith only [(div_le_iff₀ hm_pos).mp ((le_max_right _ _).trans
        ((le_max_right _ _).trans hzM)), show z ≤ z ^ 2 by nlinarith only [hz1], hm_pos]
    have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith only [hx.1, hzap.1, hε_le, hm_pos],
       by linarith only [hx.2, hzap.2, hε_le, hm_pos]⟩
    have hanti : AntitoneOn (fun x ↦ fermiStirlingTheta z x + x) (Icc a b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (((continuousOn_fermiStirlingTheta hz_pos.ne').mono hsub).add continuousOn_id)
        (fun x hx ↦ ((hasDerivAt_fermiStirlingTheta hz_pos.ne' (hsub (interior_subset hx)).1
          (hsub (interior_subset hx)).2).add (hasDerivAt_id' x)).hasDerivWithinAt) fun c hc ↦ by
        have hcI := interior_subset hc; have hc0 := hsub hcI
        let u : ℝ := c * (1 - c)
        have hu1 : m ^ 2 / 16 ≤ u := by nlinarith only [show m / 4 ≤ c by linarith only
          [hcI.1, hzap.1, hε_le], show m / 4 ≤ 1 - c by linarith only
          [hcI.2, hzap.2, hε_le], hm_pos]
        have hu_le : u ≤ 1 / 4 := by dsimp [u]; nlinarith only [sq_nonneg (c - 1 / 2)]
        have h34 : 3 / 4 ≤ 1 - u := by linarith only [hu_le]
        have hz_m : 32 ≤ 3 * m ^ 2 * z := by
          have := (div_le_iff₀ (by positivity : 0 < 3 * m ^ 2)).mp ((le_max_left _ _).trans hzM)
          linarith
        have hprod : (m ^ 2 / 16) * (3 / 4) ≤ u * (1 - u) :=
          mul_le_mul hu1 h34 (by positivity) (mul_nonneg hc0.1.le (sub_nonneg.mpr hc0.2.le))
        have hzu : 1 ≤ 2 * z * u * (1 - u) := by nlinarith only [hprod, hz_m, hz_pos]
        have hnum : 1 + 2 * z * u ^ 2 ≤ 2 * (z + 1) * u := by
          linarith only [hzu, show 2 * (z + 1) * u - (1 + 2 * z * u ^ 2) =
            2 * z * u * (1 - u) + 2 * u - 1 by ring, show (0 : ℝ) < u from mul_pos hc0.1
              (sub_pos.mpr hc0.2)]
        have hle : (1 - 2 * (z + 1) * c * (1 - c)) / (2 * z * c ^ 2 * (1 - c) ^ 2) ≤ -1 := by
          rw [div_le_iff₀ (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hc0.1))
            (sq_pos_of_pos (sub_pos.mpr hc0.2)))]
          have hsq_eq : 2 * z * c ^ 2 * (1 - c) ^ 2 = 2 * z * u ^ 2 := by dsimp [u]; ring
          have hlin_eq : 2 * (z + 1) * c * (1 - c) = 2 * (z + 1) * u := by dsimp [u]; ring
          linarith only [hnum, hsq_eq, hlin_eq]
        linarith only [hle]
    have hCbd : |fermiStirlingTheta z (fermiApproxDist z θ) - θ| < ε := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hz_pos))]
        at hzC
      exact (hzC.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans_eq
        (by ring))).trans_lt (div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hz_pos))
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, by linarith only [hε_pos]⟩
    have hm_mem : fermiApproxDist z θ ∈ Icc a b :=
      ⟨by linarith only [hε_pos], by linarith only [hε_pos]⟩
    have hb_mem : b ∈ Icc a b := ⟨by linarith only [hε_pos], le_rfl⟩
    have ha_def : a = fermiApproxDist z θ - ε := rfl
    have hb_def : b = fermiApproxDist z θ + ε := rfl
    have ha_ge : θ ≤ fermiStirlingTheta z a := by
      have h1 := hanti ha_mem hm_mem (by linarith only [hε_pos])
      linarith only [h1, ha_def, (abs_le.mp hCbd.le).1]
    have hb_le : fermiStirlingTheta z b ≤ θ := by
      have h2 := hanti hm_mem hb_mem (by linarith only [hε_pos])
      linarith only [h2, hb_def, (abs_le.mp hCbd.le).2]
    obtain ⟨y, hyI, hy⟩ := intermediate_value_Icc' (by linarith only [hε_pos] : a ≤ b)
      ((continuousOn_fermiStirlingTheta hz_pos.ne').mono hsub) ⟨hb_le, ha_ge⟩
    exact ⟨y, abs_le.mpr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩, hsub hyI, hy⟩
  let n : ℝ → ℝ := fun z ↦ if h : ∃ y, P z y then Classical.choose h else n₀
  have hprop : ∀ᶠ z in atTop, P z (n z) := hev_ex.mono fun z hz ↦ by
    dsimp only [n]; simp only [hz, ↓reduceDIte]; exact Classical.choose_spec hz
  have hsol : ∀ᶠ z in atTop, n z ∈ Ioo 0 1 ∧ fermiStirlingTheta z (n z) = θ :=
    hprop.mono fun _ h ↦ h.2
  have htend : Tendsto n atTop (𝓝 n₀) := by simpa only [sub_add_cancel, zero_add] using
    (squeeze_zero_norm' (hprop.mono fun _ h ↦ h.1) ((tendsto_const_nhds (x := |C| + 1)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).add (tendsto_fermiApproxDist θ)
  exact ⟨n, hsol, htend, tendsto_mul_sub_fermiDiracDist_of_fermiStirlingTheta hsol htend⟩

/-! ### Exact Gamma-function entropy, equilibrium equation, and threshold -/

/-- Exact Gamma-function statistical weight `Γ(z + 1) / (Γ(N + 1) * Γ(z - N + 1))`. -/
noncomputable def fermiGammaWeight (z N : ℝ) : ℝ :=
  Real.Gamma (z + 1) / (Real.Gamma (N + 1) * Real.Gamma (z - N + 1))
/-- Definitional equality for `fermiGammaWeight`. -/
theorem fermiGammaWeight_def : fermiGammaWeight =
    fun z N ↦ Real.Gamma (z + 1) / (Real.Gamma (N + 1) * Real.Gamma (z - N + 1)) := by rfl
/-- Applied formula for `fermiGammaWeight`. -/
@[simp] theorem fermiGammaWeight_apply (z N : ℝ) : fermiGammaWeight z N =
    Real.Gamma (z + 1) / (Real.Gamma (N + 1) * Real.Gamma (z - N + 1)) := by rfl
/-- Positivity of `fermiGammaWeight z N` when `-1 < z`, `-1 < N`, and `-1 < z - N`. -/
theorem fermiGammaWeight_pos {z N : ℝ} (hz : -1 < z) (hN : -1 < N) (hzN : -1 < z - N) :
    0 < fermiGammaWeight z N := div_pos (Real.Gamma_pos_of_pos (by linarith))
  (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
/-- Agreement of `fermiGammaWeight` with `fermiStatWeight` at integers `N ≤ z`. -/
theorem fermiGammaWeight_nat {z N : ℕ} (hN : N ≤ z) :
    fermiGammaWeight z N = fermiStatWeight z N := by
  rw [fermiGammaWeight_apply, ← Nat.cast_sub hN, gamma_nat_add_one, gamma_nat_add_one,
    gamma_nat_add_one, show (z.factorial : ℝ) = ((fermiStatWeight z N : ℝ) * N.factorial) *
      (z - N).factorial by rw [fermiStatWeight_apply]; exact_mod_cast
        (Nat.choose_mul_factorial_mul_factorial hN).symm, mul_assoc]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- Exact Gamma-function single-level Fermi entropy. -/
noncomputable def fermiGammaEntropy (z n : ℝ) : ℝ := -Real.log (Real.Gamma (z * n + 1)) -
  Real.log (Real.Gamma (z * (1 - n) + 1)) + Real.log (Real.Gamma (z + 1))
/-- Definitional equality for `fermiGammaEntropy`. -/
theorem fermiGammaEntropy_def : fermiGammaEntropy = fun z n ↦ -Real.log (Real.Gamma (z * n + 1)) -
    Real.log (Real.Gamma (z * (1 - n) + 1)) + Real.log (Real.Gamma (z + 1)) := by rfl
/-- Applied formula for `fermiGammaEntropy`. -/
@[simp] theorem fermiGammaEntropy_apply (z n : ℝ) : fermiGammaEntropy z n =
    -Real.log (Real.Gamma (z * n + 1)) - Real.log (Real.Gamma (z * (1 - n) + 1)) +
      Real.log (Real.Gamma (z + 1)) := by rfl
/-- Particle–hole symmetry `fermiGammaEntropy z (1 - n) = fermiGammaEntropy z n`. -/
theorem fermiGammaEntropy_symm (z n : ℝ) :
    fermiGammaEntropy z (1 - n) = fermiGammaEntropy z n := by
  simp only [fermiGammaEntropy_apply, show 1 - (1 - n) = n by ring]; ring
/-- Vanishing of `fermiGammaEntropy z` at empty occupation `n = 0`. -/
theorem fermiGammaEntropy_zero (z : ℝ) : fermiGammaEntropy z 0 = 0 := by simp
/-- Vanishing of `fermiGammaEntropy z` at full occupation `n = 1`. -/
theorem fermiGammaEntropy_one (z : ℝ) : fermiGammaEntropy z 1 = 0 := by simp
/-- Logarithmic identity `fermiGammaEntropy z n = ln (fermiGammaWeight z (z * n))` for
`-1 < z` and `n ∈ [0, 1]`. -/
theorem fermiGammaEntropy_eq_log_fermiGammaWeight {z n : ℝ} (hz : -1 < z) (hn0 : 0 ≤ n)
    (hn1 : n ≤ 1) : fermiGammaEntropy z n = Real.log (fermiGammaWeight z (z * n)) := by
  have hz_or : 0 < z * n + 1 ∧ 0 < z * (1 - n) + 1 :=
    (le_total 0 z).elim (fun _ ↦ ⟨by nlinarith, by nlinarith⟩) fun _ ↦ ⟨by nlinarith, by nlinarith⟩
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < z + 1)
  have hG2 := Real.Gamma_pos_of_pos hz_or.1; have hG3 := Real.Gamma_pos_of_pos hz_or.2
  rw [fermiGammaWeight_apply, show z - z * n + 1 = z * (1 - n) + 1 by ring, Real.log_div hG1.ne'
    (mul_pos hG2 hG3).ne', Real.log_mul hG2.ne' hG3.ne', fermiGammaEntropy_apply]; ring

private theorem hasDerivAt_mul_add_one (z n : ℝ) : HasDerivAt (fun x : ℝ ↦ z * x + 1) z n := by
  convert ((hasDerivAt_id' n).const_mul z).add_const 1 using 1; ring
private theorem hasDerivAt_mul_one_sub_add_one (z n : ℝ) :
    HasDerivAt (fun x : ℝ ↦ z * (1 - x) + 1) (-z) n := by
  simpa using (((hasDerivAt_id' n).const_sub 1).const_mul z).add_const 1

/-- Exact digamma equilibrium function `ψ(z (1 - n) + 1) - ψ(z n + 1)`. -/
noncomputable def fermiGammaTheta (z n : ℝ) : ℝ :=
  Real.digamma (z * (1 - n) + 1) - Real.digamma (z * n + 1)
/-- Definitional equality for `fermiGammaTheta`. -/
theorem fermiGammaTheta_def : fermiGammaTheta =
    fun z n ↦ Real.digamma (z * (1 - n) + 1) - Real.digamma (z * n + 1) := by rfl
/-- Applied formula for `fermiGammaTheta`. -/
@[simp] theorem fermiGammaTheta_apply (z n : ℝ) :
    fermiGammaTheta z n = Real.digamma (z * (1 - n) + 1) - Real.digamma (z * n + 1) := by rfl
/-- Odd reflection symmetry `fermiGammaTheta z (1 - n) = -fermiGammaTheta z n`. -/
theorem fermiGammaTheta_symm (z n : ℝ) : fermiGammaTheta z (1 - n) = -fermiGammaTheta z n := by
  simp only [fermiGammaTheta_apply, show 1 - (1 - n) = n by ring]; ring
/-- Vanishing of `fermiGammaTheta z` at half-filling `n = 1 / 2`. -/
theorem fermiGammaTheta_half (z : ℝ) : fermiGammaTheta z (1 / 2) = 0 := by
  rw [fermiGammaTheta_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
/-- Derivative of `fermiGammaEntropy z` on `[0, 1]` equals `z * fermiGammaTheta z n`. -/
theorem hasDerivAt_fermiGammaEntropy {z n : ℝ} (hz : 0 < z) (hn : n ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fermiGammaEntropy z) (z * fermiGammaTheta z n) n := by
  convert (((hasDerivAt_log_gamma_of_pos (by nlinarith [hn.1] : 0 < z * n + 1)).comp n
    (hasDerivAt_mul_add_one z n)).fun_neg.fun_sub ((hasDerivAt_log_gamma_of_pos
    (by nlinarith [hn.2] : 0 < z * (1 - n) + 1)).comp n (hasDerivAt_mul_one_sub_add_one z
    n))).fun_add (hasDerivAt_const n (Real.log (Real.Gamma (z + 1)))) using 1
  · ext x; simp [fermiGammaEntropy_apply]
  · rw [fermiGammaTheta_apply]; ring
/-- Derivative of the single-level exact Gamma Lagrangian on `[0, 1]` for `0 < z`. -/
theorem hasDerivAt_fermiGammaLagrangian {z n α β ε : ℝ} (hz : 0 < z) (hn : n ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ fermiGammaEntropy z x - α * (z * x) - β * (ε * (z * x)))
      (z * (fermiGammaTheta z n - (α + β * ε))) n := by
  convert ((hasDerivAt_fermiGammaEntropy hz hn).fun_sub (((hasDerivAt_id' n).const_mul
    z).const_mul α)).fun_sub ((((hasDerivAt_id' n).const_mul z).const_mul ε).const_mul β)
    using 1; ring
/-- Strict antitone monotonicity of `fermiGammaTheta z` on `[0, 1]` for `0 < z`. -/
theorem strictAntiOn_fermiGammaTheta {z : ℝ} (hz : 0 < z) :
    StrictAntiOn (fermiGammaTheta z) (Icc 0 1) := fun a ha b hb hab ↦ by
  have h1 := strictMonoOn_digamma (by nlinarith [ha.1] : 0 < z * a + 1)
    (by nlinarith [hb.1] : 0 < z * b + 1) (by nlinarith)
  have h2 := strictMonoOn_digamma (by nlinarith [hb.2] : 0 < z * (1 - b) + 1)
    (by nlinarith [ha.2] : 0 < z * (1 - a) + 1) (by nlinarith)
  rw [fermiGammaTheta_apply, fermiGammaTheta_apply]; linarith
/-- Trigamma derivative formula for `fermiGammaTheta z` on `[0, 1]` for `0 < z`. -/
theorem hasDerivAt_fermiGammaTheta {z n : ℝ} (hz : 0 < z) (hn : n ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fermiGammaTheta z)
      (-z * (Real.polygamma 1 (z * (1 - n) + 1) + Real.polygamma 1 (z * n + 1))) n := by
  convert ((hasDerivAt_digamma_of_pos (by nlinarith [hn.2] : 0 < z * (1 - n) + 1)).comp n
    (hasDerivAt_mul_one_sub_add_one z n)).fun_sub ((hasDerivAt_digamma_of_pos (by nlinarith
      [hn.1] : 0 < z * n + 1)).comp n (hasDerivAt_mul_add_one z n)) using 1
  · ext x; simp [fermiGammaTheta_apply]
  · ring
/-- Continuity of `fermiGammaTheta z` on `[0, 1]` for `0 < z`. -/
theorem continuousOn_fermiGammaTheta {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fermiGammaTheta z) (Icc 0 1) := fun _ hn ↦
  (hasDerivAt_fermiGammaTheta hz hn).continuousAt.continuousWithinAt
/-- Strict concavity of `fermiGammaEntropy z` on `[0, 1]` for `0 < z`. -/
theorem strictConcaveOn_fermiGammaEntropy {z : ℝ} (hz : 0 < z) :
    StrictConcaveOn ℝ (Icc 0 1) (fermiGammaEntropy z) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
    (fun n hn ↦ (hasDerivAt_fermiGammaEntropy hz hn).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]; intro a ha b hb hab
  rw [(hasDerivAt_fermiGammaEntropy hz (Ioo_subset_Icc_self ha)).deriv,
    (hasDerivAt_fermiGammaEntropy hz (Ioo_subset_Icc_self hb)).deriv]
  exact mul_lt_mul_of_pos_left (strictAntiOn_fermiGammaTheta hz
    (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab) hz
/-- Strict positivity of `fermiGammaEntropy z n` on `(0, 1)` for `0 < z`. -/
theorem fermiGammaEntropy_pos {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n) (hn1 : n < 1) :
    0 < fermiGammaEntropy z n := by
  have hconv := (strictConcaveOn_fermiGammaEntropy hz).2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_ne_one (sub_pos.mpr hn1) hn0 (by ring)
  rw [fermiGammaEntropy_zero, fermiGammaEntropy_one] at hconv; simpa using hconv
/-- Partial-fraction series summation for `fermiGammaTheta z n` when `-1 < z * (1 - n)` and
`-1 < z * n`. -/
theorem hasSum_fermiGammaTheta {z n : ℝ} (h1 : -1 < z * (1 - n)) (h2 : -1 < z * n) :
    HasSum (fun k : ℕ+ ↦ z * (1 - 2 * n) / (((k : ℝ) + z * (1 - n)) * ((k : ℝ) + z * n)))
      (fermiGammaTheta z n) := by
  have hsub := (hasSum_digamma_one_add h1).sub (hasSum_digamma_one_add h2)
  rw [show (Real.digamma (1 + z * (1 - n)) + Real.eulerMascheroniConstant) -
      (Real.digamma (1 + z * n) + Real.eulerMascheroniConstant) = fermiGammaTheta z n by
    rw [fermiGammaTheta_apply, add_comm 1 (z * (1 - n)), add_comm 1 (z * n)]; ring] at hsub
  refine hsub.congr_fun fun k ↦ ?_; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  field_simp [(by linarith : (k : ℝ) ≠ 0), (by linarith : (k : ℝ) + z * (1 - n) ≠ 0),
    (by linarith : (k : ℝ) + z * n ≠ 0)]; ring
/-- Infinite series identity for `fermiGammaTheta z n` when `-1 < z * (1 - n)` and
`-1 < z * n`. -/
theorem fermiGammaTheta_eq_tsum {z n : ℝ} (h1 : -1 < z * (1 - n)) (h2 : -1 < z * n) :
    fermiGammaTheta z n = z * (1 - 2 * n) *
      ∑' k : ℕ+, 1 / (((k : ℝ) + z * (1 - n)) * ((k : ℝ) + z * n)) := by
  rw [(hasSum_fermiGammaTheta h1 h2).tsum_eq.symm, ← tsum_mul_left]; congr 1; ext k; ring

/-- Boundary parameter `θ_max(z) = ψ(z + 1) - ψ(1)`. -/
noncomputable def fermiThetaMax (z : ℝ) : ℝ := Real.digamma (z + 1) - Real.digamma 1
/-- Definitional equality for `fermiThetaMax`. -/
theorem fermiThetaMax_def :
    fermiThetaMax = fun z ↦ Real.digamma (z + 1) - Real.digamma 1 := by rfl
/-- Applied formula for `fermiThetaMax`. -/
@[simp] theorem fermiThetaMax_apply (z : ℝ) :
    fermiThetaMax z = Real.digamma (z + 1) - Real.digamma 1 := by rfl
/-- Boundary value `fermiGammaTheta z 0 = fermiThetaMax z`. -/
theorem fermiGammaTheta_zero (z : ℝ) : fermiGammaTheta z 0 = fermiThetaMax z := by simp
/-- Boundary value `fermiGammaTheta z 1 = -fermiThetaMax z`. -/
theorem fermiGammaTheta_one (z : ℝ) : fermiGammaTheta z 1 = -fermiThetaMax z := by simp
/-- Strict positivity `0 < fermiThetaMax z` for `0 < z`. -/
theorem fermiThetaMax_pos {z : ℝ} (hz : 0 < z) : 0 < fermiThetaMax z := by
  rw [fermiThetaMax_apply]
  linarith [strictMonoOn_digamma zero_lt_one (by linarith : 0 < z + 1) (by linarith)]
/-- Harmonic sum formula `fermiThetaMax z = ∑ k ∈ [1, z], k⁻¹` at natural numbers `z`. -/
theorem fermiThetaMax_nat (z : ℕ) : fermiThetaMax z = ∑ k ∈ Finset.Icc 1 z, (k : ℝ)⁻¹ := by
  have h := digamma_nat (n := z + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
  rw [fermiThetaMax_apply, h, digamma_one_eq]; ring
/-- Divergence `fermiThetaMax z → +∞` as `z → ∞`. -/
theorem tendsto_fermiThetaMax_atTop : Tendsto fermiThetaMax atTop atTop := by
  have h := tendsto_digamma_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine (h.atTop_add (tendsto_const_nhds (x := -Real.digamma 1))).congr fun z ↦ ?_
  rw [fermiThetaMax_apply]; simp [sub_eq_add_neg]

private theorem exp_inv_succ_lt (k : ℕ) :
    Real.exp (((k + 1 : ℕ) : ℝ)⁻¹) < (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
  let u : ℝ := 1 / (2 * (k : ℝ) + 2)
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt := two_mul_lt_log_one_add_div_one_sub (by positivity : 0 < u) hu1
  have h2u : 2 * u = ((k + 1 : ℕ) : ℝ)⁻¹ := by
    dsimp [u]; push_cast
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hfrac : (1 + u) / (1 - u) = (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    rw [div_eq_div_iff (sub_pos.mpr hu1).ne' (by positivity)]
    dsimp [u]; push_cast
    field_simp [show (2 * (k : ℝ) + 2) ≠ 0 by positivity]
    ring
  rw [h2u, hfrac] at hlt
  exact (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log (by positivity))
private theorem exp_fermiThetaMax_nat_lt {z : ℕ} (hz : 1 ≤ z) :
    Real.exp (fermiThetaMax z) < 2 * (z : ℝ) + 1 := by
  induction z, hz using Nat.le_induction with
  | base => rw [fermiThetaMax_nat]; simp; linarith [Real.exp_one_lt_d9]
  | succ k hk ih =>
    have hstep : fermiThetaMax ((k + 1 : ℕ) : ℝ) =
        fermiThetaMax (k : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [fermiThetaMax_nat, fermiThetaMax_nat, Finset.sum_Icc_succ_top (by omega)]
    have hkpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [hstep, Real.exp_add]
    exact ((mul_lt_mul_of_pos_right ih (Real.exp_pos _)).trans
      (mul_lt_mul_of_pos_left (exp_inv_succ_lt k) hkpos)).trans_eq (mul_div_cancel₀ _ hkpos.ne')
/-- At `θ = fermiThetaMax z` for `z : ℕ` with `1 ≤ z`, the perturbative approximation stays
strictly inside `(0, 1)`. -/
theorem fermiApproxDist_thetaMax_mem_Ioo {z : ℕ} (hz : 1 ≤ z) :
    fermiApproxDist (z : ℝ) (fermiThetaMax z) ∈ Ioo 0 1 := by
  have hzpos : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hn0_lt : fermiDiracDist (fermiThetaMax z) < 1 / 2 :=
    fermiDiracDist_zero ▸ strictAnti_fermiDiracDist (fermiThetaMax_pos hzpos)
  refine ⟨?_, by rw [fermiApproxDist_apply]; linarith [div_pos (by linarith :
    0 < 1 - 2 * fermiDiracDist (fermiThetaMax z)) (by positivity : (0 : ℝ) < 2 * z)]⟩
  rw [fermiApproxDist_apply, fermiDiracDist_apply,
    show (Real.exp (fermiThetaMax z) + 1)⁻¹ - (1 - 2 * (Real.exp (fermiThetaMax z) + 1)⁻¹) /
        (2 * (z : ℝ)) = (2 * (z : ℝ) + 1 - Real.exp (fermiThetaMax z)) /
        (2 * (z : ℝ) * (Real.exp (fermiThetaMax z) + 1)) by
      field_simp [hzpos.ne', (by positivity : Real.exp (fermiThetaMax z) + 1 ≠ 0)]; ring]
  exact div_pos (sub_pos.mpr (exp_fermiThetaMax_nat_lt hz)) (by positivity)
/-- At `θ = -fermiThetaMax z` for `z : ℕ` with `1 ≤ z`, the perturbative approximation stays
strictly inside `(0, 1)`. -/
theorem fermiApproxDist_neg_thetaMax_mem_Ioo {z : ℕ} (hz : 1 ≤ z) :
    fermiApproxDist (z : ℝ) (-fermiThetaMax z) ∈ Ioo 0 1 := by
  have h := fermiApproxDist_thetaMax_mem_Ioo hz; rw [fermiApproxDist_symm]
  exact ⟨sub_pos.mpr h.2, by linarith [h.1]⟩

/-! ### Exact Fermi distribution function and large-`z` asymptotics -/

/-- Unique solvability of `fermiGammaTheta z n = θ` in `(0, 1)` for `0 < z` and
`θ ∈ (-fermiThetaMax z, fermiThetaMax z)`. -/
theorem existsUnique_fermiGammaTheta_eq {z θ : ℝ} (hz : 0 < z)
    (hθ : θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z)) :
    ∃! n : ℝ, n ∈ Ioo (0 : ℝ) 1 ∧ fermiGammaTheta z n = θ := by
  have himg := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 1) zero_le_one
    (continuousOn_fermiGammaTheta hz)
  rw [fermiGammaTheta_zero, fermiGammaTheta_one] at himg; obtain ⟨n, hn, hfn⟩ := himg hθ
  exact ⟨n, ⟨hn, hfn⟩, fun m ⟨hm, hfm⟩ ↦ (strictAntiOn_fermiGammaTheta hz).injOn
    (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hn) (hfm.trans hfn.symm)⟩

/-- Exact Fermi occupation function `n(z, θ)` with sharp cutoffs at `±fermiThetaMax z`. -/
noncomputable def fermiExactDist (z θ : ℝ) : ℝ :=
  if h : 0 < z ∧ θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) then
    Classical.choose (existsUnique_fermiGammaTheta_eq h.1 h.2).exists
  else if 0 < z ∧ θ ≤ -fermiThetaMax z then 1 else 0
/-- Definitional equality for `fermiExactDist`. -/
theorem fermiExactDist_def : fermiExactDist = fun z θ ↦
    if h : 0 < z ∧ θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) then
      Classical.choose (existsUnique_fermiGammaTheta_eq h.1 h.2).exists
    else if 0 < z ∧ θ ≤ -fermiThetaMax z then 1 else 0 := by rfl
/-- Applied formula for `fermiExactDist`. -/
theorem fermiExactDist_apply (z θ : ℝ) : fermiExactDist z θ =
    if h : 0 < z ∧ θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) then
      Classical.choose (existsUnique_fermiGammaTheta_eq h.1 h.2).exists
    else if 0 < z ∧ θ ≤ -fermiThetaMax z then 1 else 0 := by rfl
private theorem fermiExactDist_spec {z θ : ℝ} (hz : 0 < z)
    (hθ : θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z)) :
    fermiExactDist z θ ∈ Ioo 0 1 ∧ fermiGammaTheta z (fermiExactDist z θ) = θ := by
  rw [fermiExactDist_apply]; split_ifs with h1
  · exact Classical.choose_spec (existsUnique_fermiGammaTheta_eq h1.1 h1.2).exists
  all_goals exact False.elim (h1 ⟨hz, hθ⟩)
/-- Range inclusion `fermiExactDist z θ ∈ [0, 1]`. -/
theorem fermiExactDist_mem_Icc (z θ : ℝ) : fermiExactDist z θ ∈ Icc 0 1 := by
  rw [fermiExactDist_apply]; split_ifs with h1
  · exact Ioo_subset_Icc_self
      (Classical.choose_spec (existsUnique_fermiGammaTheta_eq h1.1 h1.2).exists).1
  · exact right_mem_Icc.mpr zero_le_one
  · exact left_mem_Icc.mpr zero_le_one
/-- Right-inverse property `fermiGammaTheta z (fermiExactDist z θ) = θ` on the interior
`(-fermiThetaMax z, fermiThetaMax z)` for `0 < z`. -/
theorem fermiGammaTheta_fermiExactDist {z θ : ℝ} (hz : 0 < z)
    (hθ : θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z)) :
    fermiGammaTheta z (fermiExactDist z θ) = θ := (fermiExactDist_spec hz hθ).2
/-- Characterization of strict partial occupation `0 < fermiExactDist z θ < 1` for `0 < z`. -/
theorem fermiExactDist_mem_Ioo_iff {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    fermiExactDist z θ ∈ Ioo 0 1 ↔ θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) := by
  rw [fermiExactDist_apply]; split_ifs with h1
  · exact iff_of_true (Classical.choose_spec (existsUnique_fermiGammaTheta_eq h1.1 h1.2).exists).1
      h1.2
  all_goals exact ⟨fun hm ↦ by norm_num at hm, fun hm ↦ False.elim (h1 ⟨hz, hm⟩)⟩
/-- Exact vanishing criterion `fermiExactDist z θ = 0 ↔ fermiThetaMax z ≤ θ` for `0 < z`. -/
theorem fermiExactDist_eq_zero_iff {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    fermiExactDist z θ = 0 ↔ fermiThetaMax z ≤ θ := by
  rw [fermiExactDist_apply]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ by linarith [(Classical.choose_spec
      (existsUnique_fermiGammaTheta_eq h1.1 h1.2).exists).1.1], fun _ ↦ by linarith [h1.2.2]⟩
  · exact ⟨fun h0 ↦ by norm_num at h0, fun _ ↦ by linarith [h2.2, fermiThetaMax_pos hz]⟩
  · exact ⟨fun _ ↦ not_lt.mp fun hlt ↦ h1 ⟨hz, not_le.mp fun hle ↦ h2 ⟨hz, hle⟩, hlt⟩,
      fun _ ↦ rfl⟩
/-- Exact saturation criterion `fermiExactDist z θ = 1 ↔ θ ≤ -fermiThetaMax z` for `0 < z`. -/
theorem fermiExactDist_eq_one_iff {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    fermiExactDist z θ = 1 ↔ θ ≤ -fermiThetaMax z := by
  rw [fermiExactDist_apply]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ by linarith [(Classical.choose_spec
      (existsUnique_fermiGammaTheta_eq h1.1 h1.2).exists).1.2], fun _ ↦ by linarith [h1.2.1]⟩
  · exact iff_of_true rfl h2.2
  · exact ⟨fun h1' ↦ by norm_num at h1', fun hle ↦ False.elim (h2 ⟨hz, hle⟩)⟩
/-- Left-inverse property `fermiExactDist z (fermiGammaTheta z n) = n` on `[0, 1]` for `0 < z`. -/
theorem fermiExactDist_fermiGammaTheta {z n : ℝ} (hz : 0 < z) (hn : n ∈ Icc 0 1) :
    fermiExactDist z (fermiGammaTheta z n) = n := by
  rcases eq_or_lt_of_le hn.1 with rfl | hn0
  · rw [fermiGammaTheta_zero]; exact (fermiExactDist_eq_zero_iff hz _).mpr le_rfl
  rcases eq_or_lt_of_le hn.2 with rfl | hn1
  · rw [fermiGammaTheta_one]; exact (fermiExactDist_eq_one_iff hz _).mpr le_rfl
  have hθ : fermiGammaTheta z n ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) := by
    rw [← fermiGammaTheta_one z, ← fermiGammaTheta_zero z]
    exact ⟨strictAntiOn_fermiGammaTheta hz hn (right_mem_Icc.mpr zero_le_one) hn1,
      strictAntiOn_fermiGammaTheta hz (left_mem_Icc.mpr zero_le_one) hn hn0⟩
  exact (existsUnique_fermiGammaTheta_eq hz hθ).unique
    ⟨(fermiExactDist_mem_Ioo_iff hz _).mpr hθ, fermiGammaTheta_fermiExactDist hz hθ⟩
    ⟨⟨hn0, hn1⟩, rfl⟩
/-- Particle–hole symmetry `fermiExactDist z (-θ) = 1 - fermiExactDist z θ` for `0 < z`. -/
theorem fermiExactDist_symm {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    fermiExactDist z (-θ) = 1 - fermiExactDist z θ := by
  by_cases hθ : θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z)
  · have hneg : -θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) :=
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hn := (fermiExactDist_mem_Ioo_iff hz θ).mpr hθ
    exact (existsUnique_fermiGammaTheta_eq hz hneg).unique
      ⟨(fermiExactDist_mem_Ioo_iff hz (-θ)).mpr hneg, fermiGammaTheta_fermiExactDist hz hneg⟩
      ⟨⟨by linarith [hn.2], by linarith [hn.1]⟩,
        by rw [fermiGammaTheta_symm, fermiGammaTheta_fermiExactDist hz hθ]⟩
  · rcases le_or_gt (fermiThetaMax z) θ with hge | hlt
    · rw [(fermiExactDist_eq_zero_iff hz θ).mpr hge,
        (fermiExactDist_eq_one_iff hz (-θ)).mpr (by linarith), sub_zero]
    · have hle : θ ≤ -fermiThetaMax z := not_lt.mp fun hgt ↦ hθ ⟨hgt, hlt⟩
      rw [(fermiExactDist_eq_one_iff hz θ).mpr hle,
        (fermiExactDist_eq_zero_iff hz (-θ)).mpr (by linarith), sub_self]
/-- Half-filling value `fermiExactDist z 0 = 1 / 2` for `0 < z`. -/
theorem fermiExactDist_zero {z : ℝ} (hz : 0 < z) : fermiExactDist z 0 = 1 / 2 := by
  have h := fermiExactDist_symm hz 0; rw [neg_zero] at h; linarith
/-- Strict antitone monotonicity of `fermiExactDist z` on
`[-fermiThetaMax z, fermiThetaMax z]` for `0 < z`. -/
theorem strictAntiOn_fermiExactDist {z : ℝ} (hz : 0 < z) :
    StrictAntiOn (fermiExactDist z) (Icc (-fermiThetaMax z) (fermiThetaMax z)) := by
  have hinv : ∀ θ ∈ Icc (-fermiThetaMax z) (fermiThetaMax z),
      fermiGammaTheta z (fermiExactDist z θ) = θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · rw [(fermiExactDist_eq_one_iff hz _).mpr le_rfl, fermiGammaTheta_one]
    rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · rw [(fermiExactDist_eq_zero_iff hz _).mpr le_rfl, fermiGammaTheta_zero]
    exact fermiGammaTheta_fermiExactDist hz ⟨h1, h2⟩
  intro a ha b hb hab; by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
  · exact hab.ne (by rw [← hinv a ha, ← hinv b hb, heq])
  · linarith [strictAntiOn_fermiGammaTheta hz (fermiExactDist_mem_Icc z a)
      (fermiExactDist_mem_Icc z b) hlt, hinv a ha, hinv b hb]
/-- Global antitone monotonicity of `fermiExactDist z` on `ℝ` for `0 < z`. -/
theorem antitone_fermiExactDist {z : ℝ} (hz : 0 < z) : Antitone (fermiExactDist z) := by
  intro a b hab; rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  by_cases ha : a ≤ -fermiThetaMax z
  · rw [(fermiExactDist_eq_one_iff hz a).mpr ha]; exact (fermiExactDist_mem_Icc z b).2
  by_cases hb : fermiThetaMax z ≤ b
  · rw [(fermiExactDist_eq_zero_iff hz b).mpr hb]; exact (fermiExactDist_mem_Icc z a).1
  push Not at ha hb; exact (strictAntiOn_fermiExactDist hz
    ⟨ha.le, hab.trans hb.le⟩ ⟨(ha.trans hlt).le, hb.le⟩ hlt).le
private theorem fermiExactDist_lt_of_gt {z b θ : ℝ} (hz : 0 < z) (hb : b ∈ Ioc (0 : ℝ) 1)
    (h : fermiGammaTheta z b < θ) : fermiExactDist z θ < b := by
  by_cases hθ : fermiThetaMax z ≤ θ; · rw [(fermiExactDist_eq_zero_iff hz θ).mpr hθ]; exact hb.1
  have h1 := (strictAntiOn_fermiGammaTheta hz).antitoneOn (Ioc_subset_Icc_self hb)
    (right_mem_Icc.mpr zero_le_one) hb.2; rw [fermiGammaTheta_one] at h1
  have hθeq := fermiGammaTheta_fermiExactDist hz ⟨by linarith, not_le.mp hθ⟩
  by_contra hle; linarith [(strictAntiOn_fermiGammaTheta hz).antitoneOn
    (Ioc_subset_Icc_self hb) (fermiExactDist_mem_Icc z θ) (not_lt.mp hle)]
/-- Continuity of `fermiExactDist z` on `ℝ` for `0 < z`. -/
theorem continuous_fermiExactDist {z : ℝ} (hz : 0 < z) : Continuous (fermiExactDist z) := by
  have hup : ∀ θ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ θ', |θ' - θ| < δ →
      fermiExactDist z θ' < fermiExactDist z θ + ε := fun θ ε hε ↦ by
    let n := fermiExactDist z θ; have hn := fermiExactDist_mem_Icc z θ
    by_cases hn1 : n = 1
    · exact ⟨1, zero_lt_one, fun θ' _ ↦ by linarith [(fermiExactDist_mem_Icc z θ').2]⟩
    · let b := min 1 (n + ε / 2)
      have hb_mem : b ∈ Ioc (0 : ℝ) 1 :=
        ⟨hn.1.trans_lt (lt_min (lt_of_le_of_ne hn.2 hn1) (by linarith)), min_le_left _ _⟩
      have hnb : n < b := lt_min (lt_of_le_of_ne hn.2 hn1) (by linarith)
      have hθ_gt : fermiGammaTheta z b < θ := by
        by_contra hle; have hba : b ≤ fermiExactDist z θ := (fermiExactDist_fermiGammaTheta hz
          (Ioc_subset_Icc_self hb_mem)).symm.trans_le (antitone_fermiExactDist hz (not_lt.mp hle))
        linarith [hnb]
      exact ⟨θ - fermiGammaTheta z b, sub_pos.mpr hθ_gt, fun θ' hθ' ↦
        (fermiExactDist_lt_of_gt hz hb_mem (by linarith [(abs_lt.mp hθ').1])).trans_le
          ((min_le_right (1 : ℝ) (n + ε / 2)).trans (by linarith))⟩
  rw [continuous_iff_continuousAt]; intro θ; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hup θ ε hε; obtain ⟨δ₂, hδ₂, h2⟩ := hup (-θ) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ' hθ' ↦ ?_⟩; rw [Real.dist_eq] at hθ' ⊢; rw [abs_lt]
  have h1' := h1 θ' (lt_of_lt_of_le hθ' (min_le_left _ _))
  have h2' := h2 (-θ') (by rw [show -θ' - -θ = -(θ' - θ) by ring, abs_neg]
                           exact lt_of_lt_of_le hθ' (min_le_right _ _))
  rw [fermiExactDist_symm hz, fermiExactDist_symm hz] at h2'; exact ⟨by linarith, by linarith⟩
private theorem fermiExactDist_strict_max_ne {z : ℝ} (hz : 0 < z) {θ n : ℝ}
    (hn : n ∈ Icc (0 : ℝ) 1) (hne : n ≠ fermiExactDist z θ) :
    fermiGammaEntropy z n - θ * z * n <
      fermiGammaEntropy z (fermiExactDist z θ) - θ * z * fermiExactDist z θ := by
  have hlt_case : ∀ θ' n', n' ∈ Icc (0 : ℝ) 1 → n' < fermiExactDist z θ' →
      fermiGammaEntropy z n' - θ' * z * n' <
        fermiGammaEntropy z (fermiExactDist z θ') - θ' * z * fermiExactDist z θ' := by
    intro θ' n' hn' hlt
    let nstar := fermiExactDist z θ'; have hnstar := fermiExactDist_mem_Icc z θ'
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ fermiGammaEntropy z t - θ' * z * t)
        (z * (fermiGammaTheta z x - θ')) x := fun x hx ↦ by
      convert (hasDerivAt_fermiGammaEntropy hz hx).fun_sub
        ((hasDerivAt_id' x).const_mul (θ' * z)) using 1; ring
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t ↦ fermiGammaEntropy z t - θ' * z * t)
      (fun t ↦ z * (fermiGammaTheta z t - θ')) hlt
      (fun x hx ↦ (hd x (Icc_subset_Icc hn'.1 hnstar.2 hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ hd x ⟨hn'.1.trans hx.1.le, hx.2.le.trans hnstar.2⟩
    have hθle : θ' ≤ fermiGammaTheta z nstar := by
      rcases eq_or_lt_of_le hnstar.2 with hn1 | hn_lt1
      · dsimp only [nstar] at hn1 ⊢
        rw [hn1, fermiGammaTheta_one]; exact (fermiExactDist_eq_one_iff hz θ').mp hn1
      · rw [fermiGammaTheta_fermiExactDist hz
          ((fermiExactDist_mem_Ioo_iff hz θ').mp ⟨hn'.1.trans_lt hlt, hn_lt1⟩)]
    have hpos : 0 < z * (fermiGammaTheta z c - θ') := mul_pos hz (sub_pos.mpr
      (hθle.trans_lt (strictAntiOn_fermiGammaTheta hz
        ⟨hn'.1.trans hc.1.le, hc.2.le.trans hnstar.2⟩ hnstar hc.2)))
    rw [hmv, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt; · exact hlt_case θ n hn hlt
  have hs := hlt_case (-θ) (1 - n) ⟨by linarith [hn.2], by linarith [hn.1]⟩
    (by rw [fermiExactDist_symm hz]; linarith)
  rw [fermiExactDist_symm hz, fermiGammaEntropy_symm, fermiGammaEntropy_symm] at hs; linarith
/-- Global optimality: for `z > 0`, `fermiExactDist z θ` maximizes `fermiGammaEntropy z n - θ z n`
over `n ∈ [0, 1]`. -/
theorem fermiExactDist_isMaxOn {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    IsMaxOn (fun n ↦ fermiGammaEntropy z n - θ * z * n) (Icc 0 1) (fermiExactDist z θ) :=
  fun _ hn ↦ (eq_or_ne _ (fermiExactDist z θ)).elim (fun h ↦ h ▸ le_rfl)
    fun hne ↦ (fermiExactDist_strict_max_ne hz hn hne).le
/-- Uniqueness of the global maximizer of `fermiGammaEntropy z n - θ * z * n` on `[0, 1]` for
`0 < z`. -/
theorem fermiExactDist_eq_of_isMaxOn {z : ℝ} (hz : 0 < z) {θ n : ℝ} (hn : n ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun m ↦ fermiGammaEntropy z m - θ * z * m) (Icc 0 1) n) :
    n = fermiExactDist z θ := by
  by_contra hne; exact absurd (hmax (fermiExactDist_mem_Icc z θ))
    (not_le.mpr (fermiExactDist_strict_max_ne hz hn hne))
/-- Quantitative error bound between `fermiGammaEntropy z n` and `fermiStirlingEntropy z n` for
`0 < z` and `n ∈ (0, 1)`. -/
theorem abs_fermiGammaEntropy_sub_stirling_le {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n) (hn1 : n < 1) :
    |fermiGammaEntropy z n - fermiStirlingEntropy z n| < 1 / (12 * z * n * (1 - n)) := by
  have h1n := sub_pos.mpr hn1; have hb0 := log_gamma_add_one_sub_stirlingRefinedLogFac_bounds hz
  have hb1 := log_gamma_add_one_sub_stirlingRefinedLogFac_bounds (mul_pos hz hn0)
  have hb2 := log_gamma_add_one_sub_stirlingRefinedLogFac_bounds (mul_pos hz h1n)
  have hsum : 1 / (12 * (z * n)) + 1 / (12 * (z * (1 - n))) = 1 / (12 * z * n * (1 - n)) := by
    field_simp [hz.ne', hn0.ne', h1n.ne']; ring
  have hge1 : 1 / (12 * z) < 1 / (12 * z * n * (1 - n)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg (n - 1 / 2)])
  rw [show fermiGammaEntropy z n - fermiStirlingEntropy z n =
      (Real.log (Real.Gamma (z + 1)) - stirlingRefinedLogFac z) -
      (Real.log (Real.Gamma (z * n + 1)) - stirlingRefinedLogFac (z * n)) -
      (Real.log (Real.Gamma (z * (1 - n) + 1)) - stirlingRefinedLogFac (z * (1 - n))) by
      rw [fermiGammaEntropy_apply, ← fermiStirlingEntropy_eq_stirlingRefinedLogFac hz hn0 hn1]
      ring, abs_lt]
  exact ⟨by linarith [hb0.1, hb1.2, hb2.2, hsum], by linarith [hb0.2, hb1.1, hb2.1, hge1]⟩
/-- Asymptotic bound `fermiGammaEntropy z n - fermiStirlingEntropy z n = O(1 / z)` as `z → ∞`
for fixed `n ∈ (0, 1)`. -/
theorem fermiGammaEntropy_sub_stirling_isBigO {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    (fun z : ℝ ↦ fermiGammaEntropy z n - fermiStirlingEntropy z n) =O[atTop]
      fun z : ℝ ↦ 1 / z := by
  refine Asymptotics.IsBigO.of_bound (1 / (12 * n * (1 - n)))
    ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz)]
  exact (abs_fermiGammaEntropy_sub_stirling_le hz hn0 hn1).le.trans_eq
    (by field_simp [hz.ne', hn0.ne', (sub_pos.mpr hn1).ne'])
/-- Quantitative `O(z⁻²)` difference bound between `fermiGammaTheta` and `fermiStirlingTheta`
for `0 < z` and `n ∈ (0, 1)`. -/
theorem abs_fermiGammaTheta_sub_stirling_le {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n) (hn1 : n < 1) :
    |fermiGammaTheta z n - fermiStirlingTheta z n| ≤ (2 / (1 - n) ^ 2 + 2 / n ^ 2) / z ^ 2 := by
  have h1n := sub_pos.mpr hn1
  have hb1 := abs_digamma_add_one_sub_log_sub_inv_two_mul_le (mul_pos hz h1n)
  have hb2 := abs_digamma_add_one_sub_log_sub_inv_two_mul_le (mul_pos hz hn0)
  rw [show fermiGammaTheta z n - fermiStirlingTheta z n =
      (Real.digamma (z * (1 - n) + 1) - (Real.log (z * (1 - n)) + 1 / (2 * (z * (1 - n))))) -
      (Real.digamma (z * n + 1) - (Real.log (z * n) + 1 / (2 * (z * n)))) by
      rw [fermiGammaTheta_apply, fermiStirlingTheta_apply, Real.log_mul hz.ne' h1n.ne',
        Real.log_mul hz.ne' hn0.ne', Real.log_div h1n.ne' hn0.ne']
      field_simp [hz.ne', hn0.ne', h1n.ne']; ring]
  exact (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq
    (by rw [mul_pow, mul_pow]; field_simp [hz.ne', hn0.ne', h1n.ne']))
/-- Asymptotic bound `fermiGammaTheta z n - fermiStirlingTheta z n = O(z⁻²)` as `z → ∞` for
fixed `n ∈ (0, 1)`. -/
theorem fermiGammaTheta_sub_stirling_isBigO {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    (fun z : ℝ ↦ fermiGammaTheta z n - fermiStirlingTheta z n) =O[atTop]
      fun z : ℝ ↦ 1 / z ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (2 / (1 - n) ^ 2 + 2 / n ^ 2)
    ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hz))]
  exact (abs_fermiGammaTheta_sub_stirling_le hz hn0 hn1).trans_eq (by ring)
/-- Second-order residual `fermiGammaTheta z (fermiApproxDist z θ) - θ = O(z⁻²)` as `z → ∞`. -/
theorem fermiGammaTheta_fermiApproxDist_sub_isBigO (θ : ℝ) :
    (fun z : ℝ ↦ fermiGammaTheta z (fermiApproxDist z θ) - θ) =O[atTop]
      fun z : ℝ ↦ 1 / z ^ 2 := by
  let a := fermiDiracDist θ / 2; let b := (1 + fermiDiracDist θ) / 2
  have ha0 := half_pos (fermiDiracDist_pos θ)
  have hb1 : 0 < 1 - b := by dsimp [b]; linarith [fermiDiracDist_lt_one θ]
  have hdiff : (fun z : ℝ ↦ fermiGammaTheta z (fermiApproxDist z θ) -
      fermiStirlingTheta z (fermiApproxDist z θ)) =O[atTop] fun z : ℝ ↦ 1 / z ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 / (1 - b) ^ 2 + 2 / a ^ 2) ?_
    filter_upwards [(tendsto_fermiApproxDist θ) (Icc_mem_nhds (a := a) (b := b)
      (half_lt_self (fermiDiracDist_pos θ)) (by dsimp [b]; linarith [fermiDiracDist_lt_one θ])),
      eventually_gt_atTop (0 : ℝ)] with z hzab hz
    have hcomb := (abs_fermiGammaTheta_sub_stirling_le hz (ha0.trans_le hzab.1)
      (by linarith [hzab.2, hb1])).trans (div_le_div_of_nonneg_right (add_le_add
        (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hb1)
          (pow_le_pow_left₀ hb1.le (by linarith [hzab.2]) 2))
        (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos ha0)
          (pow_le_pow_left₀ ha0.le hzab.1 2))) (sq_nonneg z))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hz))]
    exact hcomb.trans_eq (by ring)
  simpa [sub_add_sub_cancel] using hdiff.add (fermiStirlingTheta_fermiApproxDist_sub_isBigO θ)
private theorem inv_le_polygamma_one {y : ℝ} (hy : 0 < y) : 1 / y ≤ Real.polygamma 1 y := by
  have hs' : HasSum (fun k : ℕ ↦ 1 / (y + k) ^ 2) (Real.polygamma 1 y) :=
    (Real.hasSum_polygamma_of_pos (m := 1) le_rfl hy).congr_fun fun k ↦ by simp
  have hlim : Tendsto (fun N : ℕ ↦ 1 / y - 1 / (y + (N : ℝ))) atTop (𝓝 (1 / y)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / y)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_const_nhds (x := y)).add_atTop tendsto_natCast_atTop_atTop))
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have htele := (Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (y + k)) N).symm
  simp only [Nat.cast_zero, add_zero] at htele
  have hterm : ∀ k ∈ Finset.range N,
      1 / (y + k) - 1 / (y + ((k + 1 : ℕ) : ℝ)) ≤ 1 / (y + k) ^ 2 := fun k _ ↦ by
    have hyk : 0 < y + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [show 1 / (y + k) - 1 / (y + ((k + 1 : ℕ) : ℝ)) =
        1 / ((y + k) * (y + ((k + 1 : ℕ) : ℝ))) by
      push_cast; field_simp [hyk.ne', (by positivity : y + ((k : ℝ) + 1) ≠ 0)]; ring]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hyk) (by push_cast; nlinarith)
  linarith [htele, Finset.sum_le_sum hterm,
    hs'.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity), hs'.tsum_eq]
private theorem abs_sub_le_abs_fermiGammaTheta_sub {z a b : ℝ}
    (hz : 1 ≤ z) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a - b| ≤ |fermiGammaTheta z a - fermiGammaTheta z b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (fermiGammaTheta z a) _]
    exact this hb ha (not_le.mp hab).le
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hz0 : 0 < z := by linarith
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fermiGammaTheta z)
    (fun x ↦ -z * (Real.polygamma 1 (z * (1 - x) + 1) + Real.polygamma 1 (z * x + 1)))
    hlt ((continuousOn_fermiGammaTheta hz0).mono (Icc_subset_Icc ha.1 hb.2))
    fun x hx ↦ hasDerivAt_fermiGammaTheta hz0 ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
  have hpg : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 / (2 * z) ≤ Real.polygamma 1 (z * x + 1) :=
    fun hx ↦ (one_div_le_one_div_of_le (by nlinarith [hx.1]) (by nlinarith [hx.2])).trans
      (inv_le_polygamma_one (by nlinarith [hx.1]))
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
  have hslope : 1 ≤ z * (Real.polygamma 1 (z * (1 - c) + 1) + Real.polygamma 1 (z * c + 1)) := by
    nlinarith [hpg hcI, hpg ⟨sub_nonneg.mpr hcI.2, sub_le_self 1 hcI.1⟩,
      show z * (1 / (2 * z) + 1 / (2 * z)) = 1 by field_simp [hz0.ne']; norm_num]
  have h1 := congrArg (· * (b - a)) hmv; rw [div_mul_cancel₀ _ (by linarith)] at h1
  rw [abs_of_nonpos (by linarith), neg_sub, show fermiGammaTheta z a - fermiGammaTheta z b =
    z * (Real.polygamma 1 (z * (1 - c) + 1) + Real.polygamma 1 (z * c + 1)) * (b - a) by linarith,
    abs_of_nonneg (by nlinarith)]; nlinarith
/-- Second-order accuracy `fermiExactDist z θ - fermiApproxDist z θ = O(z⁻²)` as `z → ∞`. -/
theorem fermiExactDist_sub_fermiApproxDist_isBigO (θ : ℝ) :
    (fun z : ℝ ↦ fermiExactDist z θ - fermiApproxDist z θ) =O[atTop] fun z : ℝ ↦ 1 / z ^ 2 := by
  have hlips : ∀ᶠ z in atTop, |fermiExactDist z θ - fermiApproxDist z θ| ≤
      |fermiGammaTheta z (fermiApproxDist z θ) - θ| := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      tendsto_fermiThetaMax_atTop.eventually_gt_atTop |θ|,
      (tendsto_fermiApproxDist θ) (Icc_mem_nhds (fermiDiracDist_pos θ) (fermiDiracDist_lt_one θ))]
      with z hz1 hθ hna
    have h := abs_sub_le_abs_fermiGammaTheta_sub hz1 (fermiExactDist_mem_Icc z θ) hna
    rwa [fermiGammaTheta_fermiExactDist (by linarith : 0 < z) (abs_lt.mp hθ),
      abs_sub_comm θ (fermiGammaTheta z (fermiApproxDist z θ))] at h
  exact (Asymptotics.IsBigO.of_bound 1 (hlips.mono fun z hz ↦ by
    simpa [Real.norm_eq_abs] using hz)).trans (fermiGammaTheta_fermiApproxDist_sub_isBigO θ)
/-- Convergence of `fermiExactDist z θ` to `fermiDiracDist θ` as `z → ∞`. -/
theorem tendsto_fermiExactDist_atTop (θ : ℝ) :
    Tendsto (fun z : ℝ ↦ fermiExactDist z θ) atTop (𝓝 (fermiDiracDist θ)) := by
  simpa only [sub_add_cancel, zero_add] using ((fermiExactDist_sub_fermiApproxDist_isBigO
    θ).trans_tendsto (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).add (tendsto_fermiApproxDist θ)
/-- First-order `1 / z` asymptotic limit of `z * (fermiExactDist z θ - fermiDiracDist θ)`
as `z → ∞`. -/
theorem tendsto_mul_sub_fermiDiracDist_fermiExactDist (θ : ℝ) :
    Tendsto (fun z : ℝ ↦ z * (fermiExactDist z θ - fermiDiracDist θ)) atTop
      (𝓝 (-(1 - 2 * fermiDiracDist θ) / 2)) := by
  have h1 : (fun z : ℝ ↦ z * (fermiExactDist z θ - fermiApproxDist z θ)) =O[atTop]
      fun z : ℝ ↦ 1 / z := ((Asymptotics.isBigO_refl (fun z : ℝ ↦ z) atTop).mul
    (fermiExactDist_sub_fermiApproxDist_isBigO θ)).trans (Asymptotics.IsBigO.of_bound 1
      ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (by positivity),
          abs_of_pos (one_div_pos.mpr hz)]; field_simp [hz.ne']; rfl))
  have h2 : ∀ᶠ z in atTop, z * (fermiApproxDist z θ - fermiDiracDist θ) =
      -(1 - 2 * fermiDiracDist θ) / 2 := (eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
    rw [fermiApproxDist_apply]; field_simp [hz.ne']; ring
  rw [← zero_add (-(1 - 2 * fermiDiracDist θ) / 2)]
  exact (((h1.trans_tendsto (tendsto_const_nhds.div_atTop tendsto_id))).add
    (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))).congr fun z ↦ by ring

end Papers.arxiv_2311_03003
