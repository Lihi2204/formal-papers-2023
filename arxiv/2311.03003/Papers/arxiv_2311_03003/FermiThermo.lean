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

public import Papers.arxiv_2311_03003.Fermi
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 2 Thermodynamics: Multi-Level Fermi Systems and Low-Temperature Behavior

Formalizes the multi-level and thermodynamic parts of Section 2 (`arXiv:2311.03003v2`) under
standard Lean axioms:
* Numerical Stirling accuracy estimates at `N = 16` (`\label{03}`–`\label{04}`) and `N = 2`
  (`Q-distribution-functions_2.tex:107-118`).
* Factorial–Gamma identity `N! = Γ(N + 1)` (`gamma_nat_add_one_eq_factorial`,
  `Q-distribution-functions_2.tex:192-198`).
* Fig. 1 comparison between exact Gamma and Fermi–Dirac distributions (`265-273`, `304-314`).
* Multi-level particle number `\label{06}`, energy `\label{07}`, entropy `\label{14}`,
  Lagrange stationarity `\label{08}`–`\label{09}`/`\label{15}`, and global maximization.
* Finite partial-occupation levels `\label{18}` and monotonicity in temperature (`291-302`).
* Grand thermodynamic potential `\label{19}` and `dΩ = -S dT - N dμ` via Danskin's envelope
  theorem (`322-331`).
* Fixed-`N` low-temperature chemical potential, residual entropy, and Nernst vs Planck forms of
  the Third Law (`331-346`), together with a three-level non-vacuity witness.

## Main declarations

* `gamma_nat_add_one_eq_factorial`, `stirlingRefinedLogFac_two_bounds`,
  `stirlingCoarseLogFac_sixteen_relError`, `stirlingRefinedLogFac_sixteen_relError`: factorial–
  Gamma identity and numerical Stirling error bounds at `N = 2` and `N = 16`.
* `fermiGammaTheta_lt_log_one_sub_div`, `log_one_sub_div_lt_fermiGammaTheta`,
  `fermiExactDist_lt_fermiDiracDist`, `fermiDiracDist_lt_fermiExactDist`: strict comparison
  between exact Gamma and conventional Fermi–Dirac distributions.
* `fermiTotalParticles`, `fermiTotalEnergy`, `fermiTotalEntropy`, `fermiTotalStirlingEntropy`,
  `fermiEqDist`, `fermiEqParticles`, `fermiEqEnergy`, `fermiEqEntropy`: multi-level observables
  and equilibrium distributions on a finite level set `s`.
* `hasDerivAt_fermiGammaLagrangian_update`, `fermiGammaLagrangian_deriv_eq_zero_iff_update`,
  `hasDerivAt_fermiStirlingLagrangian_update`, `fermiStirlingLagrangian_deriv_eq_zero_iff_update`,
  `fermiLagrangian_isMaxOn`, `fermiEqDist_isMaxOn`, `fermiLagrangian_eq_on_of_isMaxOn`:
  coordinate Lagrange stationarity and unique global Lagrangian maximization.
* `fermiPartialLevels`, `mem_fermiPartialLevels_iff_lt`, `fermiPartialLevels_mono_T`,
  `fermiPartialLevels_finite`, `fermiPartialLevels_finite_of_tendsto_cofinite`: partially
  occupied level set, spectral window, temperature monotonicity, and finiteness criteria.
* `fermiGrandPotential`, `hasFDerivAt_fermiGrandPotential`, `hasDerivAt_fermiGrandPotential_T`,
  `hasDerivAt_fermiGrandPotential_mu`: grand potential `Ω(T, μ)` and `dΩ = -S dT - N dμ`.
* `continuous_fermiEqParticles`, `monotone_fermiEqParticles`,
  `fermiEqParticles_lt_of_exists_mem_Ioo`, `fermiEqParticles_ne_of_exists_mem_Ioo`,
  `fermiTotalEntropy_nonneg`, `fermiTotalEntropy_pos_of_exists_mem_Ioo`,
  `fermiTotalEntropy_eq_zero_iff`: monotonicity, injectivity, and positivity properties.
* `lowTemp_partial_filling`, `lowTemp_closed_shell_of_gap`, `lowTemp_closed_shell_eq_zero`,
  `nernst_isothermal_residual_entropy_invariant`, `planck_zero_entropy_iff`,
  `fermi_fin3_nonvacuity_witness`: fixed-`N` low-temperature asymptotics, Nernst vs Planck Third
  Law, and three-level non-vacuity witness.

## Source correspondence

* Section 2 (`\label{03}`–`\label{04}`, `\label{06}`–`\label{08}`, Fig. 1,
  `Q-distribution-functions_2.tex:107-153, 192-198, 265-346`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology
open scoped Asymptotics

/-! ### Factorial–Gamma identity and numerical Stirling bounds -/

/-- Exact relation between the factorial and Gamma function at nonnegative integers. -/
theorem gamma_nat_add_one_eq_factorial (N : ℕ) :
    Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := by
  simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial N

private theorem log_pi_bounds :
    (1.1436 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < 1.1459 := by
  have hpi3 : (0 : ℝ) < Real.pi / 3 := by positivity
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hlog_ub : Real.log (Real.pi / 3) ≤ Real.pi / 3 - 1 :=
    Real.log_le_sub_one_of_pos hpi3
  have hlog_lb : 1 - (Real.pi / 3)⁻¹ ≤ Real.log (Real.pi / 3) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpi3)
    rw [Real.log_inv] at h
    linarith
  have hinv_le : (Real.pi / 3)⁻¹ < 3 / 3.1415 := by
    rw [inv_div]
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
  have hlog_pi : Real.log Real.pi = Real.log 3 + Real.log (Real.pi / 3) := by
    rw [← Real.log_mul (by norm_num) hpi3.ne', mul_div_cancel₀ _ (by norm_num)]
  have h3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have h3_hi : Real.log 3 < 1.0986122888 := Real.log_three_lt_d9
  constructor <;> linarith

/-- At `N = 2`, `ln 2! ∈ (0.693, 0.694)` while the refined Stirling approximation lies in
`(0.651, 0.653)`. -/
theorem stirlingRefinedLogFac_two_bounds :
    stirlingRefinedLogFac 2 ∈ Ioo (0.651 : ℝ) 0.653 ∧
      Real.log ((2 : ℕ).factorial : ℝ) ∈ Ioo (0.693 : ℝ) 0.694 := by
  have h2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  obtain ⟨hpi_lo, hpi_hi⟩ := log_pi_bounds
  have href : stirlingRefinedLogFac 2 = 3 * Real.log 2 - 2 + Real.log Real.pi / 2 := by
    rw [stirlingRefinedLogFac_eq (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']
    ring
  have hfac2 : Real.log ((2 : ℕ).factorial : ℝ) = Real.log 2 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private theorem log_factorial_sixteen_bounds :
    (30.666 : ℝ) < Real.log ((16 : ℕ).factorial : ℝ) ∧
      Real.log ((16 : ℕ).factorial : ℝ) < 30.674 := by
  have h2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  obtain ⟨hpi_lo, hpi_hi⟩ := log_pi_bounds
  obtain ⟨hb_lo, hb_hi⟩ := log_factorial_sub_stirlingRefinedLogFac_bounds (N := 16) (by omega)
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  rw [h16] at hb_lo hb_hi
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have href : stirlingRefinedLogFac 16 = 66.5 * Real.log 2 - 16 + Real.log Real.pi / 2 := by
    rw [stirlingRefinedLogFac_eq (by positivity), hlog16,
      Real.log_mul (by norm_num) Real.pi_pos.ne']
    ring
  rw [href] at hb_lo hb_hi
  constructor <;> linarith

/-- At `N = 16`, the coarse Stirling relative error lies in `(0.074, 0.077)` (about `7.5%`). -/
theorem stirlingCoarseLogFac_sixteen_relError :
    |(stirlingCoarseLogFac 16 - Real.log ((16 : ℕ).factorial : ℝ)) /
        Real.log ((16 : ℕ).factorial : ℝ)| ∈ Ioo (0.074 : ℝ) 0.077 := by
  have h2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  obtain ⟨hfac_lo, hfac_hi⟩ := log_factorial_sixteen_bounds
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hcoarse : stirlingCoarseLogFac 16 = 64 * Real.log 2 - 16 := by
    rw [stirlingCoarseLogFac_eq_sub (by positivity), hlog16]; ring
  generalize Real.log ((16 : ℕ).factorial : ℝ) = L at hfac_lo hfac_hi ⊢
  have hnum_neg : stirlingCoarseLogFac 16 - L < 0 := by linarith
  have hden_pos : 0 < L := by linarith
  rw [abs_div, abs_of_neg hnum_neg, abs_of_pos hden_pos]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-- At `N = 16`, the refined Stirling relative error is strictly below `0.0002` (`0.02%`). -/
theorem stirlingRefinedLogFac_sixteen_relError :
    |(stirlingRefinedLogFac 16 - Real.log ((16 : ℕ).factorial : ℝ)) /
        Real.log ((16 : ℕ).factorial : ℝ)| < 0.0002 := by
  obtain ⟨hb_lo, hb_hi⟩ := log_factorial_sub_stirlingRefinedLogFac_bounds (N := 16) (by omega)
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  rw [h16] at hb_lo hb_hi
  obtain ⟨hfac_lo, _⟩ := log_factorial_sixteen_bounds
  generalize Real.log ((16 : ℕ).factorial : ℝ) = L at hb_lo hb_hi hfac_lo ⊢
  have hden_pos : 0 < L := by linarith
  rw [abs_div, abs_sub_comm, abs_of_pos hb_lo, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  linarith

/-! ### Exact vs Fermi–Dirac distribution comparison (Fig. 1) -/

private theorem polygamma_one_add_one_lt_inv {t : ℝ} (ht : 0 < t) :
    Real.polygamma 1 (t + 1) < 1 / t := by
  have hs_poly : HasSum (fun k : ℕ ↦ 1 / (t + 1 + (k : ℝ)) ^ 2)
      (Real.polygamma 1 (t + 1)) := by
    refine (Real.hasSum_polygamma_of_pos (m := 1) le_rfl (by linarith)).congr_fun fun k ↦ ?_
    simp [add_assoc]
  let tele : ℕ → ℝ := fun k ↦ 1 / (t + (k : ℝ)) - 1 / (t + 1 + (k : ℝ))
  have htele_nonneg : ∀ k : ℕ, 0 ≤ tele k := fun k ↦ by
    dsimp only [tele]
    have h1 : 0 < t + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by linarith))
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, tele k) atTop (𝓝 (1 / t)) := by
    have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, tele k = 1 / t - 1 / (t + (N : ℝ)) := fun N ↦ by
      have hs := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (t + (k : ℝ))) N
      simp only [Nat.cast_zero, add_zero] at hs
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hs
      dsimp only [tele]; push_cast; ring
    have htend : Tendsto (fun N : ℕ ↦ 1 / t - 1 / (t + (N : ℝ))) atTop (𝓝 (1 / t)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / t)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_const_nhds (x := t)).add_atTop tendsto_natCast_atTop_atTop))
    exact htend.congr fun N ↦ (hsum_eq N).symm
  have hs_tele : HasSum tele (1 / t) := (hasSum_iff_tendsto_nat_of_nonneg htele_nonneg _).mpr hlim
  have hle : ∀ k : ℕ, 1 / (t + 1 + (k : ℝ)) ^ 2 ≤ tele k := fun k ↦ by
    dsimp only [tele]
    have hk1 : 0 < t + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : 0 < t + 1 + (k : ℝ) := by linarith
    rw [show 1 / (t + (k : ℝ)) - 1 / (t + 1 + (k : ℝ)) =
        1 / ((t + (k : ℝ)) * (t + 1 + (k : ℝ))) by
      field_simp [hk1.ne', hk2.ne']; ring]
    exact one_div_le_one_div_of_le (mul_pos hk1 hk2) (by nlinarith)
  have hlt0 : 1 / (t + 1 + ((0 : ℕ) : ℝ)) ^ 2 < tele 0 := by
    dsimp only [tele]
    simp only [Nat.cast_zero, add_zero]
    rw [show 1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) by
      field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]; ring]
    exact one_div_lt_one_div_of_lt (mul_pos ht (by linarith)) (by nlinarith)
  rw [← hs_poly.tsum_eq, ← hs_tele.tsum_eq]
  exact hs_poly.summable.tsum_lt_tsum hle hlt0 hs_tele.summable

private theorem strictAntiOn_digamma_add_one_sub_log :
    StrictAntiOn (fun t : ℝ ↦ Real.digamma (t + 1) - Real.log t) (Ioi 0) := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ Real.digamma (x + 1) - Real.log x)
      (Real.polygamma 1 (t + 1) - 1 / t) t := fun t (ht : 0 < t) ↦ by
    have h1 := (hasDerivAt_digamma_of_pos (by linarith : 0 < t + 1)).comp t
      ((hasDerivAt_id' t).add_const 1)
    have h2 := Real.hasDerivAt_log ht.ne'
    simpa [Function.comp_def, one_div] using h1.fun_sub h2
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hd t ht).deriv]
  exact sub_neg.mpr (polygamma_one_add_one_lt_inv ht)

/-- For `z > 0` and `0 < n < 1 / 2`, the exact `fermiGammaTheta z n` lies strictly below the
Fermi–Dirac inverse `ln ((1 - n) / n)`. -/
theorem fermiGammaTheta_lt_log_one_sub_div {z n : ℝ} (hz : 0 < z) (hn0 : 0 < n)
    (hn : n < 1 / 2) : fermiGammaTheta z n < Real.log ((1 - n) / n) := by
  have h1n : 0 < 1 - n := by linarith
  have hlt := strictAntiOn_digamma_add_one_sub_log (mul_pos hz hn0) (mul_pos hz h1n)
    (by nlinarith)
  have hlog : Real.log ((1 - n) / n) = Real.log (z * (1 - n)) - Real.log (z * n) := by
    rw [Real.log_div h1n.ne' hn0.ne', Real.log_mul hz.ne' h1n.ne', Real.log_mul hz.ne' hn0.ne']
    ring
  rw [fermiGammaTheta_apply, hlog]
  linarith

/-- For `z > 0` and `1 / 2 < n < 1`, the exact `fermiGammaTheta z n` lies strictly above the
Fermi–Dirac inverse `ln ((1 - n) / n)`. -/
theorem log_one_sub_div_lt_fermiGammaTheta {z n : ℝ} (hz : 0 < z) (hn : 1 / 2 < n)
    (hn1 : n < 1) : Real.log ((1 - n) / n) < fermiGammaTheta z n := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn1
  have hlt := fermiGammaTheta_lt_log_one_sub_div hz h1n (by linarith)
  rw [fermiGammaTheta_symm, show 1 - (1 - n) = n by ring,
    Real.log_div (by linarith : (0 : ℝ) < n).ne' h1n.ne'] at hlt
  rw [Real.log_div h1n.ne' (by linarith : (0 : ℝ) < n).ne']
  linarith

/-- For `z > 0` and `θ > 0`, the exact distribution lies strictly below Fermi–Dirac. -/
theorem fermiExactDist_lt_fermiDiracDist {z θ : ℝ} (hz : 0 < z) (hθ : 0 < θ) :
    fermiExactDist z θ < fermiDiracDist θ := by
  by_cases hmax : fermiThetaMax z ≤ θ
  · rw [(fermiExactDist_eq_zero_iff hz θ).mpr hmax]
    exact fermiDiracDist_pos θ
  · push Not at hmax
    have hmem : θ ∈ Ioo (-fermiThetaMax z) (fermiThetaMax z) :=
      ⟨by linarith [fermiThetaMax_pos hz], hmax⟩
    have hnI : fermiExactDist z θ ∈ Ioo 0 1 := (fermiExactDist_mem_Ioo_iff hz θ).mpr hmem
    have hgt : fermiExactDist z θ < 1 / 2 := by
      have h0 := fermiExactDist_zero hz
      rw [← h0]
      exact strictAntiOn_fermiExactDist hz
        ⟨by linarith [fermiThetaMax_pos hz], (fermiThetaMax_pos hz).le⟩
        ⟨hmem.1.le, hmem.2.le⟩ hθ
    have hlt := fermiGammaTheta_lt_log_one_sub_div hz hnI.1 hgt
    rw [fermiGammaTheta_fermiExactDist hz hmem] at hlt
    have hexp : Real.exp θ < (1 - fermiExactDist z θ) / fermiExactDist z θ := by
      simpa [Real.exp_log (div_pos (sub_pos.mpr hnI.2) hnI.1)] using Real.exp_lt_exp.mpr hlt
    rw [lt_div_iff₀ hnI.1] at hexp
    rw [fermiDiracDist_apply, inv_eq_one_div, lt_div_iff₀ (by positivity)]
    linarith

/-- For `z > 0` and `θ < 0`, the exact distribution lies strictly above Fermi–Dirac. -/
theorem fermiDiracDist_lt_fermiExactDist {z θ : ℝ} (hz : 0 < z) (hθ : θ < 0) :
    fermiDiracDist θ < fermiExactDist z θ := by
  have h := fermiExactDist_lt_fermiDiracDist hz (neg_pos.mpr hθ)
  rw [fermiExactDist_symm hz, fermiDiracDist_symm] at h
  linarith

/-! ### Multi-level observables, Lagrange stationarity, and global maximization -/

/-- Total particle number `∑ j ∈ s, z j * n j`. -/
noncomputable def fermiTotalParticles {ι : Type*} (s : Finset ι) (z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, z j * n j

/-- Definitional equality for `fermiTotalParticles`. -/
theorem fermiTotalParticles_def {ι : Type*} :
    fermiTotalParticles (ι := ι) = fun s z n ↦ ∑ j ∈ s, z j * n j := by rfl

/-- Applied formula for `fermiTotalParticles`. -/
@[simp] theorem fermiTotalParticles_apply {ι : Type*} (s : Finset ι) (z n : ι → ℝ) :
    fermiTotalParticles s z n = ∑ j ∈ s, z j * n j := by rfl

/-- Total energy `∑ j ∈ s, ε j * (z j * n j)`. -/
noncomputable def fermiTotalEnergy {ι : Type*} (s : Finset ι) (ε z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, ε j * (z j * n j)

/-- Definitional equality for `fermiTotalEnergy`. -/
theorem fermiTotalEnergy_def {ι : Type*} :
    fermiTotalEnergy (ι := ι) = fun s ε z n ↦ ∑ j ∈ s, ε j * (z j * n j) := by rfl

/-- Applied formula for `fermiTotalEnergy`. -/
@[simp] theorem fermiTotalEnergy_apply {ι : Type*} (s : Finset ι) (ε z n : ι → ℝ) :
    fermiTotalEnergy s ε z n = ∑ j ∈ s, ε j * (z j * n j) := by rfl

/-- Total exact Gamma entropy `∑ j ∈ s, fermiGammaEntropy (z j) (n j)`. -/
noncomputable def fermiTotalEntropy {ι : Type*} (s : Finset ι) (z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, fermiGammaEntropy (z j) (n j)

/-- Definitional equality for `fermiTotalEntropy`. -/
theorem fermiTotalEntropy_def {ι : Type*} :
    fermiTotalEntropy (ι := ι) = fun s z n ↦ ∑ j ∈ s, fermiGammaEntropy (z j) (n j) := by rfl

/-- Applied formula for `fermiTotalEntropy`. -/
@[simp] theorem fermiTotalEntropy_apply {ι : Type*} (s : Finset ι) (z n : ι → ℝ) :
    fermiTotalEntropy s z n = ∑ j ∈ s, fermiGammaEntropy (z j) (n j) := by rfl

/-- Total Stirling-approximated entropy `∑ j ∈ s, fermiStirlingEntropy (z j) (n j)`. -/
noncomputable def fermiTotalStirlingEntropy {ι : Type*} (s : Finset ι) (z n : ι → ℝ) : ℝ :=
  ∑ j ∈ s, fermiStirlingEntropy (z j) (n j)

/-- Definitional equality for `fermiTotalStirlingEntropy`. -/
theorem fermiTotalStirlingEntropy_def {ι : Type*} :
    fermiTotalStirlingEntropy (ι := ι) =
      fun s z n ↦ ∑ j ∈ s, fermiStirlingEntropy (z j) (n j) := by rfl

/-- Applied formula for `fermiTotalStirlingEntropy`. -/
@[simp] theorem fermiTotalStirlingEntropy_apply {ι : Type*} (s : Finset ι) (z n : ι → ℝ) :
    fermiTotalStirlingEntropy s z n = ∑ j ∈ s, fermiStirlingEntropy (z j) (n j) := by rfl

/-- Equilibrium Fermi occupation at temperature `T` and chemical potential `μ`. -/
noncomputable def fermiEqDist {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) (j : ι) : ℝ :=
  fermiExactDist (z j) ((ε j - μ) / T)

/-- Definitional equality for `fermiEqDist`. -/
theorem fermiEqDist_def {ι : Type*} :
    fermiEqDist (ι := ι) = fun ε z T μ j ↦ fermiExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Applied formula for `fermiEqDist`. -/
@[simp] theorem fermiEqDist_apply {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) (j : ι) :
    fermiEqDist ε z T μ j = fermiExactDist (z j) ((ε j - μ) / T) := by rfl

/-- Equilibrium total particle number `N(T, μ)`. -/
noncomputable def fermiEqParticles {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  fermiTotalParticles s z (fermiEqDist ε z T μ)

/-- Definitional equality for `fermiEqParticles`. -/
theorem fermiEqParticles_def {ι : Type*} :
    fermiEqParticles (ι := ι) =
      fun s ε z T μ ↦ fermiTotalParticles s z (fermiEqDist ε z T μ) := by rfl

/-- Applied formula for `fermiEqParticles`. -/
@[simp] theorem fermiEqParticles_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (T μ : ℝ) :
    fermiEqParticles s ε z T μ = fermiTotalParticles s z (fermiEqDist ε z T μ) := by rfl

/-- Equilibrium total energy `E(T, μ)`. -/
noncomputable def fermiEqEnergy {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  fermiTotalEnergy s ε z (fermiEqDist ε z T μ)

/-- Definitional equality for `fermiEqEnergy`. -/
theorem fermiEqEnergy_def {ι : Type*} :
    fermiEqEnergy (ι := ι) =
      fun s ε z T μ ↦ fermiTotalEnergy s ε z (fermiEqDist ε z T μ) := by rfl

/-- Applied formula for `fermiEqEnergy`. -/
@[simp] theorem fermiEqEnergy_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    fermiEqEnergy s ε z T μ = fermiTotalEnergy s ε z (fermiEqDist ε z T μ) := by rfl

/-- Equilibrium total entropy `S(T, μ)`. -/
noncomputable def fermiEqEntropy {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) : ℝ :=
  fermiTotalEntropy s z (fermiEqDist ε z T μ)

/-- Definitional equality for `fermiEqEntropy`. -/
theorem fermiEqEntropy_def {ι : Type*} :
    fermiEqEntropy (ι := ι) =
      fun s ε z T μ ↦ fermiTotalEntropy s z (fermiEqDist ε z T μ) := by rfl

/-- Applied formula for `fermiEqEntropy`. -/
@[simp] theorem fermiEqEntropy_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ) (T μ : ℝ) :
    fermiEqEntropy s ε z T μ = fermiTotalEntropy s z (fermiEqDist ε z T μ) := by rfl

private theorem lagrangian_update_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (n : ι → ℝ) {j : ι} (hj : j ∈ s) (x : ℝ) :
    (∑ k ∈ s, f k (Function.update n j x k)) =
      f j x + ∑ k ∈ s.erase j, f k (n k) := by
  rw [← Finset.add_sum_erase s (fun k ↦ f k (Function.update n j x k)) hj, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Coordinate derivative of the exact multi-level Lagrangian `S - α N - β E` along level `j`. -/
theorem hasDerivAt_fermiGammaLagrangian_update {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z n : ι → ℝ) (α β : ℝ) {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn : n j ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ fermiTotalEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x))
      (z j * (fermiGammaTheta (z j) (n j) - (α + β * ε j))) (n j) := by
  let f : ι → ℝ → ℝ := fun k x ↦ fermiGammaEntropy (z k) x - α * (z k * x) - β * (ε k * (z k * x))
  have hL : ∀ x : ℝ, fermiTotalEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x) =
      f j x + ∑ k ∈ s.erase j, f k (n k) := fun x ↦ by
    rw [← lagrangian_update_eq s f n hj x]
    simp only [fermiTotalEntropy_apply, fermiTotalParticles_apply, fermiTotalEnergy_apply, f,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  convert (hasDerivAt_fermiGammaLagrangian hz hn).add_const (∑ k ∈ s.erase j, f k (n k)) using 1
  ext x; exact hL x

/-- Stationarity of the exact multi-level Lagrangian at `j ∈ s` holds iff
`fermiGammaTheta (z j) (n j) = α + β * ε j`. -/
theorem fermiGammaLagrangian_deriv_eq_zero_iff_update {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z n : ι → ℝ) (α β : ℝ) {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn : n j ∈ Icc (0 : ℝ) 1) :
    deriv (fun x : ℝ ↦ fermiTotalEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x)) (n j) = 0 ↔
      fermiGammaTheta (z j) (n j) = α + β * ε j := by
  rw [(hasDerivAt_fermiGammaLagrangian_update s ε z n α β hj hz hn).deriv, mul_eq_zero]
  simp [hz.ne', sub_eq_zero]

/-- Coordinate derivative of the Stirling multi-level Lagrangian along an interior level `j`. -/
theorem hasDerivAt_fermiStirlingLagrangian_update {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ε z n : ι → ℝ) (α β : ℝ) {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn0 : 0 < n j) (hn1 : n j < 1) :
    HasDerivAt (fun x : ℝ ↦ fermiTotalStirlingEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x))
      (z j * (fermiStirlingTheta (z j) (n j) - (α + β * ε j))) (n j) := by
  let f : ι → ℝ → ℝ := fun k x ↦
    fermiStirlingEntropy (z k) x - α * (z k * x) - β * (ε k * (z k * x))
  have hL : ∀ x : ℝ, fermiTotalStirlingEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x) =
      f j x + ∑ k ∈ s.erase j, f k (n k) := fun x ↦ by
    rw [← lagrangian_update_eq s f n hj x]
    simp only [fermiTotalStirlingEntropy_apply, fermiTotalParticles_apply, fermiTotalEnergy_apply,
      f, Finset.mul_sum, ← Finset.sum_sub_distrib]
  convert (hasDerivAt_fermiStirlingLagrangian hz hn0 hn1).add_const
    (∑ k ∈ s.erase j, f k (n k)) using 1
  ext x; exact hL x

/-- Stationarity of the Stirling multi-level Lagrangian at `j ∈ s` holds iff
`fermiStirlingTheta (z j) (n j) = α + β * ε j`. -/
theorem fermiStirlingLagrangian_deriv_eq_zero_iff_update {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (ε z n : ι → ℝ) (α β : ℝ) {j : ι} (hj : j ∈ s) (hz : 0 < z j)
    (hn0 : 0 < n j) (hn1 : n j < 1) :
    deriv (fun x : ℝ ↦ fermiTotalStirlingEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x)) (n j) = 0 ↔
      fermiStirlingTheta (z j) (n j) = α + β * ε j := by
  rw [(hasDerivAt_fermiStirlingLagrangian_update s ε z n α β hj hz hn0 hn1).deriv, mul_eq_zero]
  simp [hz.ne', sub_eq_zero]

/-- Global maximization: `j ↦ fermiExactDist (z j) (α + β * ε j)` maximizes the exact multi-level
Lagrangian `S - α N - β E` over `{n | ∀ j ∈ s, n j ∈ Icc 0 1}`. -/
theorem fermiLagrangian_isMaxOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (α β : ℝ) :
    IsMaxOn (fun n : ι → ℝ ↦ fermiTotalEntropy s z n - α * fermiTotalParticles s z n -
        β * fermiTotalEnergy s ε z n)
      {n : ι → ℝ | ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1}
      (fun j ↦ fermiExactDist (z j) (α + β * ε j)) := by
  intro n hn
  change fermiTotalEntropy s z n - α * fermiTotalParticles s z n - β * fermiTotalEnergy s ε z n ≤
    fermiTotalEntropy s z (fun j ↦ fermiExactDist (z j) (α + β * ε j)) -
      α * fermiTotalParticles s z (fun j ↦ fermiExactDist (z j) (α + β * ε j)) -
      β * fermiTotalEnergy s ε z (fun j ↦ fermiExactDist (z j) (α + β * ε j))
  have hdecomp : ∀ m : ι → ℝ, fermiTotalEntropy s z m - α * fermiTotalParticles s z m -
      β * fermiTotalEnergy s ε z m =
      ∑ j ∈ s, (fermiGammaEntropy (z j) (m j) - (α + β * ε j) * z j * m j) := fun m ↦ by
    simp only [fermiTotalEntropy_apply, fermiTotalParticles_apply, fermiTotalEnergy_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp, hdecomp]
  exact Finset.sum_le_sum fun j hj ↦ fermiExactDist_isMaxOn (hz j hj) (α + β * ε j) (hn j hj)

/-- At `α = -μ / T` and `β = 1 / T`, `fermiEqDist ε z T μ` globally maximizes the multi-level
Lagrangian over `{n | ∀ j ∈ s, n j ∈ Icc 0 1}`. -/
theorem fermiEqDist_isMaxOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : T ≠ 0) (μ : ℝ) :
    IsMaxOn (fun n : ι → ℝ ↦ fermiTotalEntropy s z n - (-μ / T) * fermiTotalParticles s z n -
        (1 / T) * fermiTotalEnergy s ε z n)
      {n : ι → ℝ | ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1} (fermiEqDist ε z T μ) := by
  have h := fermiLagrangian_isMaxOn s ε z hz (-μ / T) (1 / T)
  have heq : (fun j : ι ↦ fermiExactDist (z j) (-μ / T + 1 / T * ε j)) = fermiEqDist ε z T μ := by
    ext j
    rw [fermiEqDist_apply, show -μ / T + 1 / T * ε j = (ε j - μ) / T by field_simp [hT]; ring]
  simpa only [heq] using h

/-- Uniqueness of the global Lagrangian maximizer on `s`. -/
theorem fermiLagrangian_eq_on_of_isMaxOn {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (α β : ℝ) {n : ι → ℝ}
    (hn : ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn (fun m : ι → ℝ ↦ fermiTotalEntropy s z m - α * fermiTotalParticles s z m -
        β * fermiTotalEnergy s ε z m)
      {m : ι → ℝ | ∀ j ∈ s, m j ∈ Icc (0 : ℝ) 1} n) :
    ∀ j ∈ s, n j = fermiExactDist (z j) (α + β * ε j) := by
  classical
  intro j hj
  refine fermiExactDist_eq_of_isMaxOn (hz j hj) (hn j hj) fun x hx ↦ ?_
  have hmem : Function.update n j x ∈ {m : ι → ℝ | ∀ k ∈ s, m k ∈ Icc (0 : ℝ) 1} := fun k hk ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using hx
    · simpa [Function.update_of_ne hkj] using hn k hk
  have hineq : fermiTotalEntropy s z (Function.update n j x) -
        α * fermiTotalParticles s z (Function.update n j x) -
        β * fermiTotalEnergy s ε z (Function.update n j x) ≤
      fermiTotalEntropy s z n - α * fermiTotalParticles s z n -
        β * fermiTotalEnergy s ε z n := hmax hmem
  let f : ι → ℝ → ℝ := fun k t ↦ fermiGammaEntropy (z k) t - (α + β * ε k) * z k * t
  have heq_m : ∀ m : ι → ℝ, fermiTotalEntropy s z m - α * fermiTotalParticles s z m -
      β * fermiTotalEnergy s ε z m = ∑ k ∈ s, f k (m k) := fun m ↦ by
    simp only [fermiTotalEntropy_apply, fermiTotalParticles_apply, fermiTotalEnergy_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
  rw [heq_m, heq_m, lagrangian_update_eq s f n hj x,
    ← Finset.add_sum_erase s (fun k ↦ f k (n k)) hj] at hineq
  change f j x ≤ f j (n j)
  linarith

/-! ### Finite partial-occupation levels and temperature monotonicity -/

/-- Set of partially occupied levels `0 < n_j(T, μ) < 1`. -/
def fermiPartialLevels {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) : Set ι :=
  {j : ι | fermiEqDist ε z T μ j ∈ Ioo 0 1}

/-- Definitional equality for `fermiPartialLevels`. -/
theorem fermiPartialLevels_def {ι : Type*} :
    fermiPartialLevels (ι := ι) =
      fun ε z T μ ↦ {j : ι | fermiEqDist ε z T μ j ∈ Ioo 0 1} := by rfl

/-- Membership characterization of `fermiPartialLevels`. -/
@[simp] theorem mem_fermiPartialLevels_iff {ι : Type*} (ε z : ι → ℝ) (T μ : ℝ) (j : ι) :
    j ∈ fermiPartialLevels ε z T μ ↔ fermiEqDist ε z T μ j ∈ Ioo 0 1 := by
  rw [fermiPartialLevels_def]; rfl

/-- Any partially occupied level necessarily has positive degeneracy `z j > 0`. -/
theorem pos_of_mem_fermiPartialLevels {ι : Type*} {ε z : ι → ℝ} {T μ : ℝ} {j : ι}
    (hj : j ∈ fermiPartialLevels ε z T μ) : 0 < z j := by
  by_contra hle
  have h0 : fermiEqDist ε z T μ j = 0 := by
    rw [fermiEqDist_apply, fermiExactDist_apply]
    split_ifs with h1 h2
    · exact False.elim (hle h1.1)
    · exact False.elim (hle h2.1)
    · rfl
  rw [mem_fermiPartialLevels_iff, h0] at hj
  linarith [hj.1]

/-- Spectral window characterization of partially occupied levels. -/
theorem mem_fermiPartialLevels_iff_lt {ι : Type*} {ε z : ι → ℝ} (hz : ∀ j, 0 < z j)
    (T μ : ℝ) (j : ι) :
    j ∈ fermiPartialLevels ε z T μ ↔
      -fermiThetaMax (z j) < (ε j - μ) / T ∧ (ε j - μ) / T < fermiThetaMax (z j) := by
  rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff (hz j)]
  rfl

/-- The set of partially occupied levels is monotone non-decreasing with temperature `T > 0`. -/
theorem fermiPartialLevels_mono_T {ι : Type*} (ε z : ι → ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (hT : T₁ ≤ T₂) (μ : ℝ) :
    fermiPartialLevels ε z T₁ μ ⊆ fermiPartialLevels ε z T₂ μ := fun j hj ↦ by
  have hzj := pos_of_mem_fermiPartialLevels hj
  have hT₂ : 0 < T₂ := hT₁.trans_le hT
  rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff hzj] at hj ⊢
  have habs : |ε j - μ| < T₁ * fermiThetaMax (z j) := by
    rw [abs_lt]
    exact ⟨by linarith [(lt_div_iff₀ hT₁).mp hj.1],
      by linarith [(div_lt_iff₀ hT₁).mp hj.2]⟩
  have hle : T₁ * fermiThetaMax (z j) ≤ T₂ * fermiThetaMax (z j) :=
    mul_le_mul_of_nonneg_right hT (fermiThetaMax_pos hzj).le
  have habs2 : |ε j - μ| < T₂ * fermiThetaMax (z j) := habs.trans_le hle
  rw [abs_lt] at habs2
  exact ⟨(lt_div_iff₀ hT₂).mpr (by linarith), (div_lt_iff₀ hT₂).mpr (by linarith)⟩

/-- Only finitely many levels are partially occupied whenever `|ε j - μ| - T θ_max(z j) → ∞`. -/
theorem fermiPartialLevels_finite {ι : Type*} {ε z : ι → ℝ} {T μ : ℝ} (hT : 0 < T)
    (htend : Tendsto (fun j ↦ |ε j - μ| - T * fermiThetaMax (z j)) cofinite atTop) :
    (fermiPartialLevels ε z T μ).Finite := by
  have hev : ∀ᶠ j in cofinite, 0 ≤ |ε j - μ| - T * fermiThetaMax (z j) :=
    htend.eventually (eventually_ge_atTop 0)
  refine (Filter.eventually_cofinite.mp hev).subset fun j hj ↦ ?_
  have hzj := pos_of_mem_fermiPartialLevels hj
  rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff hzj] at hj
  have h1 : |ε j - μ| < T * fermiThetaMax (z j) := by
    rw [abs_lt]
    exact ⟨by linarith [(lt_div_iff₀ hT).mp hj.1],
      by linarith [(div_lt_iff₀ hT).mp hj.2]⟩
  simp only [Set.mem_ofPred_eq, not_le]
  linarith

/-- Finiteness of partially occupied levels when energies diverge (`ε → ∞`) and degeneracies are
uniformly bounded above. -/
theorem fermiPartialLevels_finite_of_tendsto_cofinite {ι : Type*} {ε z : ι → ℝ} {T μ : ℝ}
    (hT : 0 < T) (hε : Tendsto ε cofinite atTop) (hZ : ∃ Z : ℝ, ∀ j, z j ≤ Z) :
    (fermiPartialLevels ε z T μ).Finite := by
  obtain ⟨Z, hZ⟩ := hZ
  let Z' := max Z 1
  have hZ' : 0 < Z' := lt_of_lt_of_le zero_lt_one (le_max_right Z 1)
  let B := |μ| + T * fermiThetaMax Z'
  have hev : ∀ᶠ j in cofinite, B ≤ ε j := hε.eventually (eventually_ge_atTop B)
  refine (Filter.eventually_cofinite.mp hev).subset fun j hj ↦ ?_
  have hzj := pos_of_mem_fermiPartialLevels hj
  rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff hzj] at hj
  have hθle : fermiThetaMax (z j) ≤ fermiThetaMax Z' := by
    rw [fermiThetaMax_apply, fermiThetaMax_apply]
    have hle := (strictMonoOn_digamma.monotoneOn) (by linarith : 0 < z j + 1)
      (by linarith : 0 < Z' + 1) (by linarith [hZ j, le_max_left Z 1])
    linarith
  have hlt : ε j - μ < fermiThetaMax (z j) * T := (div_lt_iff₀ hT).mp hj.2
  have hlt' : ε j < B := by
    have hmu : μ ≤ |μ| := le_abs_self μ
    nlinarith [mul_le_mul_of_nonneg_left hθle hT.le]
  simp only [Set.mem_ofPred_eq, not_le]
  exact hlt'

/-! ### Grand thermodynamic potential and `dΩ = -S dT - N dμ` -/

/-- Grand thermodynamic potential `Ω(T, μ) = E - T S - μ N`. -/
noncomputable def fermiGrandPotential {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (T μ : ℝ) : ℝ :=
  fermiEqEnergy s ε z T μ - T * fermiEqEntropy s ε z T μ - μ * fermiEqParticles s ε z T μ

/-- Definitional equality for `fermiGrandPotential`. -/
theorem fermiGrandPotential_def {ι : Type*} :
    fermiGrandPotential (ι := ι) = fun s ε z T μ ↦
      fermiEqEnergy s ε z T μ - T * fermiEqEntropy s ε z T μ -
        μ * fermiEqParticles s ε z T μ := by rfl

/-- Applied formula for `fermiGrandPotential`. -/
@[simp] theorem fermiGrandPotential_apply {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (T μ : ℝ) :
    fermiGrandPotential s ε z T μ =
      fermiEqEnergy s ε z T μ - T * fermiEqEntropy s ε z T μ -
        μ * fermiEqParticles s ε z T μ := by rfl

private theorem hasDerivAt_fermiEnvelope {z : ℝ} (hz : 0 < z) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fermiGammaEntropy z (fermiExactDist z t) - t * z * fermiExactDist z t)
      (-z * fermiExactDist z θ) θ := by
  let Φ : ℝ → ℝ := fun t ↦ fermiGammaEntropy z (fermiExactDist z t) - t * z * fermiExactDist z t
  rw [hasDerivAt_iff_isLittleO]
  have htend : Tendsto (fun t : ℝ ↦ z * |fermiExactDist z t - fermiExactDist z θ|)
      (𝓝 θ) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ z * |fermiExactDist z t - fermiExactDist z θ|) θ :=
      (continuous_const.mul
        ((continuous_fermiExactDist hz).sub continuous_const).abs).continuousAt
    simpa using hc.tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [htend (Iio_mem_nhds hc)] with t (ht : z * |fermiExactDist z t -
      fermiExactDist z θ| < c)
  have hmax1 : fermiGammaEntropy z (fermiExactDist z t) - θ * z * fermiExactDist z t ≤
      fermiGammaEntropy z (fermiExactDist z θ) - θ * z * fermiExactDist z θ :=
    fermiExactDist_isMaxOn hz θ (fermiExactDist_mem_Icc z t)
  have hmax2 : fermiGammaEntropy z (fermiExactDist z θ) - t * z * fermiExactDist z θ ≤
      fermiGammaEntropy z (fermiExactDist z t) - t * z * fermiExactDist z t :=
    fermiExactDist_isMaxOn hz t (fermiExactDist_mem_Icc z θ)
  have hlo : 0 ≤ Φ t - Φ θ - (t - θ) * (-z * fermiExactDist z θ) := by
    dsimp only [Φ]; linarith
  have hhi : Φ t - Φ θ - (t - θ) * (-z * fermiExactDist z θ) ≤
      (t - θ) * (-z * (fermiExactDist z t - fermiExactDist z θ)) := by
    dsimp only [Φ]; linarith
  have habs_le : |Φ t - Φ θ - (t - θ) * (-z * fermiExactDist z θ)| ≤
      z * |fermiExactDist z t - fermiExactDist z θ| * |t - θ| := by
    rw [abs_of_nonneg hlo]
    refine hhi.trans ?_
    calc (t - θ) * (-z * (fermiExactDist z t - fermiExactDist z θ))
        ≤ |(t - θ) * (-z * (fermiExactDist z t - fermiExactDist z θ))| := le_abs_self _
      _ = |t - θ| * (z * |fermiExactDist z t - fermiExactDist z θ|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hz]
      _ = z * |fermiExactDist z t - fermiExactDist z θ| * |t - θ| := by ring
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    habs_le.trans (mul_le_mul_of_nonneg_right ht.le (abs_nonneg (t - θ)))

/-- Differential identity `dΩ = -S dT - N dμ` on all `(T, μ)` with `T > 0`. -/
theorem hasFDerivAt_fermiGrandPotential {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ fermiGrandPotential s ε z p.1 p.2)
      ((-(fermiEqEntropy s ε z T μ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(fermiEqParticles s ε z T μ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
  let Φ : ι → ℝ → ℝ := fun j t ↦
    fermiGammaEntropy (z j) (fermiExactDist (z j) t) - t * z j * fermiExactDist (z j) t
  let term : ι → ℝ × ℝ → ℝ := fun j p ↦ -p.1 * Φ j ((ε j - p.2) * p.1⁻¹)
  have hterm : ∀ j ∈ s, HasFDerivAt (term j)
      ((-(fermiGammaEntropy (z j) (fermiEqDist ε z T μ j))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(z j * fermiEqDist ε z T μ j)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
    intro j hj
    have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹)
        ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) (T, μ) :=
      (hasDerivAt_inv hT.ne').comp_hasFDerivAt (T, μ) hasFDerivAt_fst
    have hsub : HasFDerivAt (fun p : ℝ × ℝ ↦ ε j - p.2)
        (-ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
      simpa using (hasFDerivAt_const (ε j) (T, μ)).fun_sub hasFDerivAt_snd
    have hθ : HasFDerivAt (fun p : ℝ × ℝ ↦ (ε j - p.2) * p.1⁻¹)
        ((ε j - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (T, μ) := by
      convert hsub.fun_mul hinv using 1
    have hΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ j ((ε j - p.2) * p.1⁻¹))
        ((-z j * fermiEqDist ε z T μ j) •
          ((ε j - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (T, μ) := by
      have hd : HasDerivAt (Φ j) (-z j * fermiEqDist ε z T μ j) ((ε j - μ) * T⁻¹) := by
        simpa only [fermiEqDist_apply, div_eq_mul_inv] using
          hasDerivAt_fermiEnvelope (hz j hj) ((ε j - μ) / T)
      exact hd.comp_hasFDerivAt (T, μ) hθ
    have hnegT : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.1)
        (-ContinuousLinearMap.fst ℝ ℝ ℝ) (T, μ) := hasFDerivAt_fst.neg
    have hmul := hnegT.fun_mul hΦ
    have hmap_eq : (-T) • ((-z j * fermiEqDist ε z T μ j) •
          ((ε j - μ) • ((-(T ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            T⁻¹ • (-ContinuousLinearMap.snd ℝ ℝ ℝ))) +
        Φ j ((ε j - μ) * T⁻¹) • (-ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (-(fermiGammaEntropy (z j) (fermiEqDist ε z T μ j))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(z j * fermiEqDist ε z T μ j)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext
      · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply,
          neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          fermiEqDist_apply, div_eq_mul_inv]
        dsimp only [Φ]
        field_simp [hT.ne']
        ring
      · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply, smul_apply,
          neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          fermiEqDist_apply, div_eq_mul_inv]
        dsimp only [Φ]
        field_simp [hT.ne']
        ring
    rw [hmap_eq] at hmul
    exact hmul
  have hsum := HasFDerivAt.sum hterm
  have hlin : (∑ j ∈ s,
      ((-(fermiGammaEntropy (z j) (fermiEqDist ε z T μ j))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(z j * fermiEqDist ε z T μ j)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      (-(fermiEqEntropy s ε z T μ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(fermiEqParticles s ε z T μ)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_neg_distrib,
      fermiEqEntropy_apply, fermiTotalEntropy_apply, fermiEqParticles_apply,
      fermiTotalParticles_apply]
  rw [hlin] at hsum
  have hopen : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 (T, μ) :=
    (continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hT
  refine hsum.congr_of_eventuallyEq (Filter.eventually_of_mem hopen fun p (hp : 0 < p.1) ↦ ?_)
  simp only [fermiGrandPotential_apply, fermiEqEnergy_apply, fermiTotalEnergy_apply,
    fermiEqEntropy_apply, fermiTotalEntropy_apply, fermiEqParticles_apply,
    fermiTotalParticles_apply, fermiEqDist_apply, Finset.sum_apply, term, Φ, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]
  field_simp [hp.ne']
  ring

/-- Partial derivative `(∂Ω / ∂T)_μ = -S`. -/
theorem hasDerivAt_fermiGrandPotential_T {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fermiGrandPotential s ε z t μ) (-fermiEqEntropy s ε z T μ) T := by
  have hp : HasDerivAt (fun t : ℝ ↦ (t, μ)) (1, 0) T :=
    (hasDerivAt_id' T).prodMk (hasDerivAt_const T μ)
  have hd := (hasFDerivAt_fermiGrandPotential s ε z hz hT μ).comp_hasDerivAt T hp
  exact hd.congr_deriv (by simp)

/-- Partial derivative `(∂Ω / ∂μ)_T = -N`. -/
theorem hasDerivAt_fermiGrandPotential_mu {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ fermiGrandPotential s ε z T m) (-fermiEqParticles s ε z T μ) μ := by
  have hp : HasDerivAt (fun m : ℝ ↦ (T, m)) (0, 1) μ :=
    (hasDerivAt_const μ T).prodMk (hasDerivAt_id' μ)
  have hd := (hasFDerivAt_fermiGrandPotential s ε z hz hT μ).comp_hasDerivAt μ hp
  exact hd.congr_deriv (by simp)

/-! ### Fixed-`N` low-temperature limit and Third Law (Nernst vs Planck) -/

/-- Continuity of `μ ↦ fermiEqParticles s ε z T μ`. -/
theorem continuous_fermiEqParticles {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (T : ℝ) :
    Continuous (fun μ : ℝ ↦ fermiEqParticles s ε z T μ) := by
  classical
  simp only [fermiEqParticles_apply, fermiTotalParticles_apply, fermiEqDist_apply]
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine Continuous.add (continuous_const.mul ((continuous_fermiExactDist (hz a
      (Finset.mem_insert_self a s))).comp ((continuous_const.sub continuous_id).div_const T)))
      (ih fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))

/-- Monotonicity of `μ ↦ fermiEqParticles s ε z T μ` for `T > 0`. -/
theorem monotone_fermiEqParticles {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T : ℝ} (hT : 0 < T) :
    Monotone (fun μ : ℝ ↦ fermiEqParticles s ε z T μ) := fun _ _ hμ ↦ by
  simp only [fermiEqParticles_apply, fermiTotalParticles_apply, fermiEqDist_apply]
  refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hz j hj).le
  exact antitone_fermiExactDist (hz j hj) (div_le_div_of_nonneg_right (by linarith) hT.le)

/-- Strict monotonicity of `μ ↦ fermiEqParticles s ε z T μ` whenever some level in `s` is
partially occupied at `μ₁` or `μ₂`. -/
theorem fermiEqParticles_lt_of_exists_mem_Ioo {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T μ₁ μ₂ : ℝ} (hT : 0 < T) (hμ : μ₁ < μ₂)
    (hpart : ∃ j ∈ s, j ∈ fermiPartialLevels ε z T μ₁ ∨ j ∈ fermiPartialLevels ε z T μ₂) :
    fermiEqParticles s ε z T μ₁ < fermiEqParticles s ε z T μ₂ := by
  obtain ⟨j₀, hj₀, hmem⟩ := hpart
  simp only [fermiEqParticles_apply, fermiTotalParticles_apply]
  refine Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hz j hj).le)
    ⟨j₀, hj₀, mul_lt_mul_of_pos_left ?_ (hz j₀ hj₀)⟩
  · rw [fermiEqDist_apply, fermiEqDist_apply]
    exact antitone_fermiExactDist (hz j hj) (div_le_div_of_nonneg_right (by linarith) hT.le)
  · have hz₀ := hz j₀ hj₀
    have hθlt : (ε j₀ - μ₂) / T < (ε j₀ - μ₁) / T :=
      div_lt_div_of_pos_right (by linarith) hT
    rw [fermiEqDist_apply, fermiEqDist_apply]
    rcases hmem with h1 | h2
    · rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff hz₀] at h1
      by_cases hle : (ε j₀ - μ₂) / T ≤ -fermiThetaMax (z j₀)
      · rw [(fermiExactDist_eq_one_iff hz₀ _).mpr hle]
        exact ((fermiExactDist_mem_Ioo_iff hz₀ _).mpr h1).2
      · push Not at hle
        exact strictAntiOn_fermiExactDist hz₀ ⟨hle.le, (hθlt.trans h1.2).le⟩
          ⟨h1.1.le, h1.2.le⟩ hθlt
    · rw [mem_fermiPartialLevels_iff, fermiEqDist_apply, fermiExactDist_mem_Ioo_iff hz₀] at h2
      by_cases hge : fermiThetaMax (z j₀) ≤ (ε j₀ - μ₁) / T
      · rw [(fermiExactDist_eq_zero_iff hz₀ _).mpr hge]
        exact ((fermiExactDist_mem_Ioo_iff hz₀ _).mpr h2).1
      · push Not at hge
        exact strictAntiOn_fermiExactDist hz₀ ⟨h2.1.le, h2.2.le⟩
          ⟨(h2.1.trans hθlt).le, hge.le⟩ hθlt

/-- If at `(T, μ)` some level in `s` is partially occupied, then `μ` is the unique chemical
potential giving `fermiEqParticles s ε z T μ`. -/
theorem fermiEqParticles_ne_of_exists_mem_Ioo {ι : Type*} (s : Finset ι) (ε z : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) {T μ μ' : ℝ} (hT : 0 < T)
    (hpart : ∃ j ∈ s, j ∈ fermiPartialLevels ε z T μ) (hne : μ' ≠ μ) :
    fermiEqParticles s ε z T μ' ≠ fermiEqParticles s ε z T μ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (fermiEqParticles_lt_of_exists_mem_Ioo s ε z hz hT hlt
      ⟨hpart.choose, hpart.choose_spec.1, Or.inr hpart.choose_spec.2⟩).ne
  · exact (fermiEqParticles_lt_of_exists_mem_Ioo s ε z hz hT hgt
      ⟨hpart.choose, hpart.choose_spec.1, Or.inl hpart.choose_spec.2⟩).ne'

/-- Nonnegativity of exact multi-level entropy for populations in `[0, 1]`. -/
theorem fermiTotalEntropy_nonneg {ι : Type*} (s : Finset ι) (z n : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (hn : ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1) :
    0 ≤ fermiTotalEntropy s z n := by
  rw [fermiTotalEntropy_apply]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rcases eq_or_lt_of_le (hn j hj).1 with h0 | h0
  · rw [← h0, fermiGammaEntropy_zero]
  rcases eq_or_lt_of_le (hn j hj).2 with h1 | h1
  · rw [h1, fermiGammaEntropy_one]
  exact (fermiGammaEntropy_pos (hz j hj) h0 h1).le

/-- Strict positivity of exact multi-level entropy when some level has `0 < n j < 1`. -/
theorem fermiTotalEntropy_pos_of_exists_mem_Ioo {ι : Type*} (s : Finset ι) (z n : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (hn : ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1)
    (hex : ∃ j ∈ s, n j ∈ Ioo (0 : ℝ) 1) :
    0 < fermiTotalEntropy s z n := by
  obtain ⟨j₀, hj₀, hj₀I⟩ := hex
  rw [fermiTotalEntropy_apply]
  refine Finset.sum_pos' (fun j hj ↦ ?_)
    ⟨j₀, hj₀, fermiGammaEntropy_pos (hz j₀ hj₀) hj₀I.1 hj₀I.2⟩
  rcases eq_or_lt_of_le (hn j hj).1 with h0 | h0
  · rw [← h0, fermiGammaEntropy_zero]
  rcases eq_or_lt_of_le (hn j hj).2 with h1 | h1
  · rw [h1, fermiGammaEntropy_one]
  exact (fermiGammaEntropy_pos (hz j hj) h0 h1).le

/-- Exact multi-level entropy vanishes iff every level is completely empty or completely full. -/
theorem fermiTotalEntropy_eq_zero_iff {ι : Type*} (s : Finset ι) (z n : ι → ℝ)
    (hz : ∀ j ∈ s, 0 < z j) (hn : ∀ j ∈ s, n j ∈ Icc (0 : ℝ) 1) :
    fermiTotalEntropy s z n = 0 ↔ ∀ j ∈ s, n j = 0 ∨ n j = 1 := by
  constructor
  · intro h0 j hj
    by_contra hne
    push Not at hne
    have hmem : n j ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hn j hj).1 (Ne.symm hne.1), lt_of_le_of_ne (hn j hj).2 hne.2⟩
    exact (fermiTotalEntropy_pos_of_exists_mem_Ioo s z n hz hn ⟨j, hj, hmem⟩).ne' h0
  · intro hall
    rw [fermiTotalEntropy_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases hall j hj with h0 | h1
    · simp [h0]
    · simp [h1]

private theorem sum_partition_three {ι : Type*} (s lower upper : Finset ι) (j₀ : ι)
    (ε : ι → ℝ) (hj₀ : j₀ ∈ s) (hlow : ∀ k ∈ lower, k ∈ s ∧ ε k < ε j₀)
    (hup : ∀ k ∈ upper, k ∈ s ∧ ε j₀ < ε k)
    (hpart : ∀ k ∈ s, k ∈ lower ∨ k = j₀ ∨ k ∈ upper) (f : ι → ℝ) :
    (∑ k ∈ s, f k) = (∑ k ∈ lower, f k) + f j₀ + (∑ k ∈ upper, f k) := by
  classical
  have hj₀_low : j₀ ∉ lower := fun h ↦ (hlow j₀ h).2.ne rfl
  have hj₀_up : j₀ ∉ upper := fun h ↦ (hup j₀ h).2.ne rfl
  have hdisj : Disjoint lower upper := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    ((hlow k hk1).2.trans (hup k hk2).2).ne rfl
  have hs_eq : s = insert j₀ (lower ∪ upper) := by
    ext k; constructor
    · intro hk
      rcases hpart k hk with h | rfl | h
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    · intro hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hj₀
      · rcases Finset.mem_union.mp hk' with h | h
        · exact (hlow k h).1
        · exact (hup k h).1
  rw [hs_eq, Finset.sum_insert (fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hj₀_low h1
    · exact hj₀_up h2), Finset.sum_union hdisj]
  ring

/-- Low-temperature fixed-`N` partial-filling theorem: for small `T > 0`, the chemical potential
`μ(T) = ε j₀ - T * fermiGammaTheta (z j₀) (N_rem / z j₀)` is the unique solution to
`fermiEqParticles = N`, converges to `ε j₀` as `T → 0⁺`, and yields constant positive residual
entropy `S₀ = fermiGammaEntropy (z j₀) (N_rem / z j₀)`. -/
theorem lowTemp_partial_filling {ι : Type*} (s lower upper : Finset ι) (j₀ : ι)
    (ε z : ι → ℝ) (N_rem : ℝ) (hj₀ : j₀ ∈ s)
    (hlow : ∀ k ∈ lower, k ∈ s ∧ ε k < ε j₀)
    (hup : ∀ k ∈ upper, k ∈ s ∧ ε j₀ < ε k)
    (hpart : ∀ k ∈ s, k ∈ lower ∨ k = j₀ ∨ k ∈ upper)
    (hz : ∀ j ∈ s, 0 < z j) (hrem0 : 0 < N_rem) (hrem1 : N_rem < z j₀) :
    let θ₀ := fermiGammaTheta (z j₀) (N_rem / z j₀)
    let μ := fun T : ℝ ↦ ε j₀ - T * θ₀
    let N := (∑ k ∈ lower, z k) + N_rem
    Tendsto μ (𝓝[>] 0) (𝓝 (ε j₀)) ∧
      ∃ T₀ > 0, ∀ {T : ℝ}, 0 < T → T < T₀ →
        (∀ k ∈ lower, fermiEqDist ε z T (μ T) k = 1) ∧
        fermiEqDist ε z T (μ T) j₀ = N_rem / z j₀ ∧
        (∀ k ∈ upper, fermiEqDist ε z T (μ T) k = 0) ∧
        fermiEqParticles s ε z T (μ T) = N ∧
        (∀ μ' : ℝ, fermiEqParticles s ε z T μ' = N → μ' = μ T) ∧
        fermiEqEntropy s ε z T (μ T) = fermiGammaEntropy (z j₀) (N_rem / z j₀) ∧
        0 < fermiGammaEntropy (z j₀) (N_rem / z j₀) := by
  classical
  intro θ₀ μ N
  have htend : Tendsto μ (𝓝[>] 0) (𝓝 (ε j₀)) := by
    have hc : ContinuousAt μ 0 :=
      continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
    simpa [μ] using hc.tendsto.mono_left nhdsWithin_le_nhds
  let gap : ι → ℝ := fun k ↦
    if k ∈ lower then (ε j₀ - ε k) / (|θ₀| + fermiThetaMax (z k) + 1)
    else (ε k - ε j₀) / (|θ₀| + fermiThetaMax (z k) + 1)
  have hgap_pos : ∀ k ∈ lower ∪ upper, 0 < gap k := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with hl | hu
    · have hzk := hz k (hlow k hl).1
      have hden : 0 < |θ₀| + fermiThetaMax (z k) + 1 := by
        linarith [abs_nonneg θ₀, fermiThetaMax_pos hzk]
      dsimp only [gap]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      exact div_pos (sub_pos.mpr (hlow k hl).2) hden
    · have hnl : k ∉ lower := fun hl ↦ ((hlow k hl).2.trans (hup k hu).2).ne rfl
      have hzk := hz k (hup k hu).1
      have hden : 0 < |θ₀| + fermiThetaMax (z k) + 1 := by
        linarith [abs_nonneg θ₀, fermiThetaMax_pos hzk]
      dsimp only [gap]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl]
      exact div_pos (sub_pos.mpr (hup k hu).2) hden
  let T₀ : ℝ := if h : (lower ∪ upper).Nonempty then (lower ∪ upper).inf' h gap else 1
  have hT₀ : 0 < T₀ := by
    dsimp only [T₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun k hk ↦ hgap_pos k hk
    · exact zero_lt_one
  refine ⟨htend, T₀, hT₀, fun {T} hT hTT₀ ↦ ?_⟩
  have hle_gap : ∀ k ∈ lower ∪ upper, T < gap k := fun k hk ↦ by
    dsimp only [T₀] at hTT₀
    have hne : (lower ∪ upper).Nonempty := ⟨k, hk⟩
    rw [dite_eq_left hne] at hTT₀
    exact hTT₀.trans_le (Finset.inf'_le gap hk)
  have hn_low : ∀ k ∈ lower, fermiEqDist ε z T (μ T) k = 1 := fun k hk ↦ by
    have hzk := hz k (hlow k hk).1
    have htk : T < gap k := hle_gap k (Finset.mem_union_left _ hk)
    dsimp only [gap] at htk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at htk
    have hden : 0 < |θ₀| + fermiThetaMax (z k) + 1 := by
      linarith [abs_nonneg θ₀, fermiThetaMax_pos hzk]
    have hmul : T * |θ₀| + T * fermiThetaMax (z k) + T < ε j₀ - ε k := by
      have h := (lt_div_iff₀ hden).mp htk
      linarith [show T * (|θ₀| + fermiThetaMax (z k) + 1) =
        T * |θ₀| + T * fermiThetaMax (z k) + T by ring]
    have hθ2 : T * θ₀ ≤ T * |θ₀| := mul_le_mul_of_nonneg_left (le_abs_self θ₀) hT.le
    rw [fermiEqDist_apply, fermiExactDist_eq_one_iff hzk, div_le_iff₀ hT]
    dsimp only [μ]
    linarith [show -fermiThetaMax (z k) * T = -(T * fermiThetaMax (z k)) by ring]
  have hn_up : ∀ k ∈ upper, fermiEqDist ε z T (μ T) k = 0 := fun k hk ↦ by
    have hzk := hz k (hup k hk).1
    have hnl : k ∉ lower := fun hl ↦ ((hlow k hl).2.trans (hup k hk).2).ne rfl
    have htk : T < gap k := hle_gap k (Finset.mem_union_right _ hk)
    dsimp only [gap] at htk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl] at htk
    have hden : 0 < |θ₀| + fermiThetaMax (z k) + 1 := by
      linarith [abs_nonneg θ₀, fermiThetaMax_pos hzk]
    have hmul : T * |θ₀| + T * fermiThetaMax (z k) + T < ε k - ε j₀ := by
      have h := (lt_div_iff₀ hden).mp htk
      linarith [show T * (|θ₀| + fermiThetaMax (z k) + 1) =
        T * |θ₀| + T * fermiThetaMax (z k) + T by ring]
    have hθ1 : -(T * |θ₀|) ≤ T * θ₀ := by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le θ₀) hT.le
    rw [fermiEqDist_apply, fermiExactDist_eq_zero_iff hzk, le_div_iff₀ hT]
    dsimp only [μ]
    linarith [show fermiThetaMax (z k) * T = T * fermiThetaMax (z k) by ring]
  have hrem_Ioo : N_rem / z j₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hrem0 (hz j₀ hj₀), (div_lt_one (hz j₀ hj₀)).mpr hrem1⟩
  have hn_j₀ : fermiEqDist ε z T (μ T) j₀ = N_rem / z j₀ := by
    rw [fermiEqDist_apply, show (ε j₀ - μ T) / T = θ₀ by
      dsimp only [μ]; field_simp [hT.ne']; ring]
    exact fermiExactDist_fermiGammaTheta (hz j₀ hj₀) (Ioo_subset_Icc_self hrem_Ioo)
  have hN : fermiEqParticles s ε z T (μ T) = N := by
    rw [fermiEqParticles_apply, fermiTotalParticles_apply,
      sum_partition_three s lower upper j₀ ε hj₀ hlow hup hpart]
    have h1 : ∑ k ∈ lower, z k * fermiEqDist ε z T (μ T) k = ∑ k ∈ lower, z k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hn_low k hk, mul_one]
    have h2 : ∑ k ∈ upper, z k * fermiEqDist ε z T (μ T) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hn_up k hk, mul_zero]
    rw [h1, h2, hn_j₀, mul_div_cancel₀ _ (hz j₀ hj₀).ne']
    dsimp only [N]; ring
  have huniq : ∀ μ' : ℝ, fermiEqParticles s ε z T μ' = N → μ' = μ T := fun μ' hμ' ↦ by
    by_contra hne
    have hpart_j₀ : j₀ ∈ fermiPartialLevels ε z T (μ T) := by
      rw [mem_fermiPartialLevels_iff, hn_j₀]; exact hrem_Ioo
    exact fermiEqParticles_ne_of_exists_mem_Ioo s ε z hz hT ⟨j₀, hj₀, hpart_j₀⟩ hne
      (hμ'.trans hN.symm)
  have hS : fermiEqEntropy s ε z T (μ T) = fermiGammaEntropy (z j₀) (N_rem / z j₀) := by
    rw [fermiEqEntropy_apply, fermiTotalEntropy_apply,
      sum_partition_three s lower upper j₀ ε hj₀ hlow hup hpart]
    have h1 : ∑ k ∈ lower, fermiGammaEntropy (z k) (fermiEqDist ε z T (μ T) k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hn_low k hk, fermiGammaEntropy_one]
    have h2 : ∑ k ∈ upper, fermiGammaEntropy (z k) (fermiEqDist ε z T (μ T) k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hn_up k hk, fermiGammaEntropy_zero]
    rw [h1, h2, hn_j₀]; ring
  exact ⟨hn_low, hn_j₀, hn_up, hN, huniq, hS,
    fermiGammaEntropy_pos (hz j₀ hj₀) hrem_Ioo.1 hrem_Ioo.2⟩

private theorem sum_partition_two {ι : Type*} (s lower upper : Finset ι)
    (hlow : ∀ k ∈ lower, k ∈ s) (hup : ∀ k ∈ upper, k ∈ s) (hdisj : Disjoint lower upper)
    (hpart : ∀ k ∈ s, k ∈ lower ∨ k ∈ upper) (f : ι → ℝ) :
    (∑ k ∈ s, f k) = (∑ k ∈ lower, f k) + (∑ k ∈ upper, f k) := by
  classical
  have hs_eq : s = lower ∪ upper := by
    ext k; constructor
    · intro hk; rcases hpart k hk with h | h <;>
        [exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h]
    · intro hk; rcases Finset.mem_union.mp hk with h | h <;>
        [exact hlow k h; exact hup k h]
  rw [hs_eq, Finset.sum_union hdisj]

/-- Closed-shell low-temperature behavior for a chemical potential `μ₀` inside the spectral gap:
for sufficiently small `T > 0`, lower levels have `n_k = 1`, upper levels have `n_k = 0`, and
the entropy vanishes identically. -/
theorem lowTemp_closed_shell_of_gap {ι : Type*} (s lower upper : Finset ι) (ε z : ι → ℝ)
    (μ₀ : ℝ) (hlow : ∀ k ∈ lower, k ∈ s ∧ ε k < μ₀)
    (hup : ∀ k ∈ upper, k ∈ s ∧ μ₀ < ε k) (hpart : ∀ k ∈ s, k ∈ lower ∨ k ∈ upper)
    (hz : ∀ j ∈ s, 0 < z j) :
    ∃ T₀ > 0, ∀ {T : ℝ}, 0 < T → T < T₀ →
      (∀ k ∈ lower, fermiEqDist ε z T μ₀ k = 1) ∧
      (∀ k ∈ upper, fermiEqDist ε z T μ₀ k = 0) ∧
      fermiEqParticles s ε z T μ₀ = ∑ k ∈ lower, z k ∧
      fermiEqEntropy s ε z T μ₀ = 0 := by
  classical
  have hdisj : Disjoint lower upper := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    ((hlow k hk1).2.trans (hup k hk2).2).ne rfl
  let gap : ι → ℝ := fun k ↦
    if k ∈ lower then (μ₀ - ε k) / fermiThetaMax (z k) else (ε k - μ₀) / fermiThetaMax (z k)
  have hgap_pos : ∀ k ∈ s, 0 < gap k := fun k hk ↦ by
    rcases hpart k hk with hl | hu
    · dsimp only [gap]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
      exact div_pos (sub_pos.mpr (hlow k hl).2) (fermiThetaMax_pos (hz k hk))
    · have hnl : k ∉ lower := Finset.disjoint_right.mp hdisj hu
      dsimp only [gap]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl]
      exact div_pos (sub_pos.mpr (hup k hu).2) (fermiThetaMax_pos (hz k hk))
  let T₀ : ℝ := if h : s.Nonempty then s.inf' h gap else 1
  have hT₀ : 0 < T₀ := by
    dsimp only [T₀]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr hgap_pos
    · exact zero_lt_one
  refine ⟨T₀, hT₀, fun {T} hT hTT₀ ↦ ?_⟩
  have hle_gap : ∀ k ∈ s, T < gap k := fun k hk ↦ by
    dsimp only [T₀] at hTT₀
    rw [dite_eq_left ⟨k, hk⟩] at hTT₀
    exact hTT₀.trans_le (Finset.inf'_le gap hk)
  have hn_low : ∀ k ∈ lower, fermiEqDist ε z T μ₀ k = 1 := fun k hk ↦ by
    have hks := (hlow k hk).1
    have htk := hle_gap k hks
    dsimp only [gap] at htk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at htk
    have hθ := fermiThetaMax_pos (hz k hks)
    rw [fermiEqDist_apply, fermiExactDist_eq_one_iff (hz k hks), div_le_iff₀ hT]
    linarith [(lt_div_iff₀ hθ).mp htk]
  have hn_up : ∀ k ∈ upper, fermiEqDist ε z T μ₀ k = 0 := fun k hk ↦ by
    have hks := (hup k hk).1
    have hnl : k ∉ lower := Finset.disjoint_right.mp hdisj hk
    have htk := hle_gap k hks
    dsimp only [gap] at htk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl] at htk
    have hθ := fermiThetaMax_pos (hz k hks)
    rw [fermiEqDist_apply, fermiExactDist_eq_zero_iff (hz k hks), le_div_iff₀ hT]
    linarith [(lt_div_iff₀ hθ).mp htk]
  have hN : fermiEqParticles s ε z T μ₀ = ∑ k ∈ lower, z k := by
    rw [fermiEqParticles_apply, fermiTotalParticles_apply,
      sum_partition_two s lower upper (fun k hk ↦ (hlow k hk).1) (fun k hk ↦ (hup k hk).1)
        hdisj hpart]
    have h1 : ∑ k ∈ lower, z k * fermiEqDist ε z T μ₀ k = ∑ k ∈ lower, z k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hn_low k hk, mul_one]
    have h2 : ∑ k ∈ upper, z k * fermiEqDist ε z T μ₀ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hn_up k hk, mul_zero]
    rw [h1, h2, add_zero]
  have hS : fermiEqEntropy s ε z T μ₀ = 0 := by
    rw [fermiEqEntropy_apply, fermiTotalEntropy_eq_zero_iff s z (fermiEqDist ε z T μ₀) hz
      (fun j _ ↦ fermiExactDist_mem_Icc _ _)]
    intro j hj
    rcases hpart j hj with hl | hu
    · exact Or.inr (hn_low j hl)
    · exact Or.inl (hn_up j hu)
  exact ⟨hn_low, hn_up, hN, hS⟩

/-- Closed-shell fixed-`N` vanishing entropy: whenever `lower` and `upper` are separated by a
spectral gap and `N = ∑ k ∈ lower, z k`, for sufficiently small `T > 0` every solution `μ` to
`fermiEqParticles s ε z T μ = N` has zero entropy `fermiEqEntropy s ε z T μ = 0`. -/
theorem lowTemp_closed_shell_eq_zero {ι : Type*} (s lower upper : Finset ι) (ε z : ι → ℝ)
    (hlow : ∀ k ∈ lower, k ∈ s) (hup : ∀ k ∈ upper, k ∈ s)
    (hpart : ∀ k ∈ s, k ∈ lower ∨ k ∈ upper)
    (hsep : ∀ k₁ ∈ lower, ∀ k₂ ∈ upper, ε k₁ < ε k₂) (hz : ∀ j ∈ s, 0 < z j) :
    ∃ T₀ > 0, ∀ {T μ : ℝ}, 0 < T → T < T₀ →
      fermiEqParticles s ε z T μ = ∑ k ∈ lower, z k → fermiEqEntropy s ε z T μ = 0 := by
  classical
  have hdisj : Disjoint lower upper := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    (hsep k hk1 k hk2).ne rfl
  by_cases hne1 : lower.Nonempty
  · by_cases hne2 : upper.Nonempty
    · let E₁ := lower.sup' hne1 ε
      let E₂ := upper.inf' hne2 ε
      have hsne : s.Nonempty := ⟨hne1.choose, hlow _ hne1.choose_spec⟩
      let M := s.sup' hsne (fun k ↦ fermiThetaMax (z k))
      have hM : 0 < M :=
        (fermiThetaMax_pos (hz _ hsne.choose_spec)).trans_le
          (Finset.le_sup' (fun k ↦ fermiThetaMax (z k)) hsne.choose_spec)
      have hE : E₁ < E₂ := (Finset.lt_inf'_iff hne2).mpr fun k₂ hk₂ ↦
        (Finset.sup'_lt_iff hne1).mpr fun k₁ hk₁ ↦ hsep k₁ hk₁ k₂ hk₂
      refine ⟨(E₂ - E₁) / (2 * M), div_pos (sub_pos.mpr hE) (by positivity),
        fun {T μ} hT hTT₀ hN ↦ ?_⟩
      have hT_bd : 2 * T * M < E₂ - E₁ := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hTT₀
        linarith
      have hsum_split : ∑ k ∈ lower, z k * fermiEqDist ε z T μ k +
          ∑ k ∈ upper, z k * fermiEqDist ε z T μ k = ∑ k ∈ lower, z k := by
        rw [← sum_partition_two s lower upper hlow hup hdisj hpart]
        simpa [fermiEqParticles_apply, fermiTotalParticles_apply] using hN
      have hlow_full : ∀ k ∈ lower, fermiEqDist ε z T μ k = 1 := by
        by_contra hex
        push Not at hex
        obtain ⟨k₁, hk₁, hk₁_ne⟩ := hex
        have hk₁_lt : fermiEqDist ε z T μ k₁ < 1 :=
          lt_of_le_of_ne (fermiExactDist_mem_Icc _ _).2 hk₁_ne
        have hμ_lt : μ < ε k₁ + T * fermiThetaMax (z k₁) := by
          by_contra hge
          push Not at hge
          have h1 := (fermiExactDist_eq_one_iff (hz k₁ (hlow k₁ hk₁)) ((ε k₁ - μ) / T)).mpr
            ((div_le_iff₀ hT).mpr (by linarith))
          rw [fermiEqDist_apply] at hk₁_lt
          linarith
        have hup_zero : ∀ k₂ ∈ upper, fermiEqDist ε z T μ k₂ = 0 := fun k₂ hk₂ ↦ by
          have hk₁_le : ε k₁ ≤ E₁ := Finset.le_sup' ε hk₁
          have hk₂_ge : E₂ ≤ ε k₂ := Finset.inf'_le ε hk₂
          have hθ₁ : fermiThetaMax (z k₁) ≤ M :=
            Finset.le_sup' (fun k ↦ fermiThetaMax (z k)) (hlow k₁ hk₁)
          have hθ₂ : fermiThetaMax (z k₂) ≤ M :=
            Finset.le_sup' (fun k ↦ fermiThetaMax (z k)) (hup k₂ hk₂)
          have hTθ₁ : T * fermiThetaMax (z k₁) ≤ T * M := mul_le_mul_of_nonneg_left hθ₁ hT.le
          have hTθ₂ : T * fermiThetaMax (z k₂) ≤ T * M := mul_le_mul_of_nonneg_left hθ₂ hT.le
          rw [fermiEqDist_apply, fermiExactDist_eq_zero_iff (hz k₂ (hup k₂ hk₂)), le_div_iff₀ hT]
          linarith
        have hsum_up0 : ∑ k ∈ upper, z k * fermiEqDist ε z T μ k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hup_zero k hk, mul_zero]
        rw [hsum_up0, add_zero] at hsum_split
        have hnonneg : ∀ k ∈ lower, 0 ≤ z k - z k * fermiEqDist ε z T μ k := fun k hk ↦ by
          have hle := (fermiExactDist_mem_Icc (z k) ((ε k - μ) / T)).2
          rw [fermiEqDist_apply]
          nlinarith [hz k (hlow k hk)]
        have hdiff0 : ∑ k ∈ lower, (z k - z k * fermiEqDist ε z T μ k) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_split, sub_self]
        have hk₁_eq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff0 k₁ hk₁
        have hzk₁ : z k₁ ≠ 0 := (hz k₁ (hlow k₁ hk₁)).ne'
        have hk₁_one : fermiEqDist ε z T μ k₁ = 1 := by
          rw [fermiEqDist_apply] at hk₁_eq ⊢
          nlinarith [mul_left_cancel₀ hzk₁ (show z k₁ * fermiExactDist (z k₁) ((ε k₁ - μ) / T) =
            z k₁ * 1 by linarith)]
        exact hk₁_lt.ne hk₁_one
      have hup_empty : ∀ k ∈ upper, fermiEqDist ε z T μ k = 0 := fun k hk ↦ by
        have hsum_low : ∑ k ∈ lower, z k * fermiEqDist ε z T μ k = ∑ k ∈ lower, z k :=
          Finset.sum_congr rfl fun k hk' ↦ by rw [hlow_full k hk', mul_one]
        rw [hsum_low] at hsum_split
        have hsum_up0 : ∑ k ∈ upper, z k * fermiEqDist ε z T μ k = 0 := by linarith
        have hnn : ∀ k' ∈ upper, 0 ≤ z k' * fermiEqDist ε z T μ k' := fun k' hk' ↦
          mul_nonneg (hz k' (hup k' hk')).le (fermiExactDist_mem_Icc _ _).1
        have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_up0 k hk
        exact (mul_eq_zero.mp hmul0).resolve_left (hz k (hup k hk)).ne'
      rw [fermiEqEntropy_apply, fermiTotalEntropy_eq_zero_iff s z (fermiEqDist ε z T μ) hz
        (fun j _ ↦ fermiExactDist_mem_Icc _ _)]
      intro j hj
      rcases hpart j hj with hl | hu
      · exact Or.inr (hlow_full j hl)
      · exact Or.inl (hup_empty j hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne2
      refine ⟨1, zero_lt_one, fun {T μ} _ _ hN ↦ ?_⟩
      have hs_eq : s = lower := by
        ext k; constructor
        · intro hk
          rcases hpart k hk with h | h
          · exact h
          · simp [hne2] at h
        · exact hlow k
      rw [← hs_eq] at hN
      have hdiff0 : ∑ k ∈ s, (z k - z k * fermiEqDist ε z T μ k) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        rw [fermiEqParticles_apply, fermiTotalParticles_apply] at hN
        exact hN.symm
      have hnn : ∀ k ∈ s, 0 ≤ z k - z k * fermiEqDist ε z T μ k := fun k hk ↦ by
        have hle := (fermiExactDist_mem_Icc (z k) ((ε k - μ) / T)).2
        rw [fermiEqDist_apply]
        nlinarith [hz k hk]
      rw [fermiEqEntropy_apply, fermiTotalEntropy_eq_zero_iff s z (fermiEqDist ε z T μ) hz
        (fun j _ ↦ fermiExactDist_mem_Icc _ _)]
      intro j hj
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j hj
      exact Or.inr (mul_left_cancel₀ (hz j hj).ne' (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne1
    refine ⟨1, zero_lt_one, fun {T μ} _ _ hN ↦ ?_⟩
    rw [hne1, Finset.sum_empty] at hN
    have hnn : ∀ k ∈ s, 0 ≤ z k * fermiEqDist ε z T μ k := fun k hk ↦
      mul_nonneg (hz k hk).le (fermiExactDist_mem_Icc _ _).1
    rw [fermiEqEntropy_apply, fermiTotalEntropy_eq_zero_iff s z (fermiEqDist ε z T μ) hz
      (fun j _ ↦ fermiExactDist_mem_Icc _ _)]
    intro j hj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (by simpa [fermiEqParticles_apply, fermiTotalParticles_apply] using hN) j hj
    exact Or.inl ((mul_eq_zero.mp h0).resolve_left (hz j hj).ne')

/-- Nernst Third Law: for any isothermal perturbation `ε'` preserving the lower/threshold/upper
level ordering, the low-temperature residual entropy is unchanged (`ΔS = 0` near `T = 0`), even
when `S₀ > 0`. -/
theorem nernst_isothermal_residual_entropy_invariant {ι : Type*} (s lower upper : Finset ι)
    (j₀ : ι) (ε ε' z : ι → ℝ) (N_rem : ℝ) (hj₀ : j₀ ∈ s)
    (hlow : ∀ k ∈ lower, k ∈ s ∧ ε k < ε j₀)
    (hup : ∀ k ∈ upper, k ∈ s ∧ ε j₀ < ε k)
    (hlow' : ∀ k ∈ lower, k ∈ s ∧ ε' k < ε' j₀)
    (hup' : ∀ k ∈ upper, k ∈ s ∧ ε' j₀ < ε' k)
    (hpart : ∀ k ∈ s, k ∈ lower ∨ k = j₀ ∨ k ∈ upper)
    (hz : ∀ j ∈ s, 0 < z j) (hrem0 : 0 < N_rem) (hrem1 : N_rem < z j₀) :
    let θ₀ := fermiGammaTheta (z j₀) (N_rem / z j₀)
    let μ := fun T : ℝ ↦ ε j₀ - T * θ₀
    let μ' := fun T : ℝ ↦ ε' j₀ - T * θ₀
    (∃ T₀ > 0, ∀ {T : ℝ}, 0 < T → T < T₀ →
      fermiEqEntropy s ε' z T (μ' T) = fermiEqEntropy s ε z T (μ T) ∧
      fermiEqEntropy s ε z T (μ T) = fermiGammaEntropy (z j₀) (N_rem / z j₀)) ∧
      Tendsto (fun T : ℝ ↦ fermiEqEntropy s ε' z T (μ' T) - fermiEqEntropy s ε z T (μ T))
        (𝓝[>] 0) (𝓝 0) := by
  intro θ₀ μ μ'
  obtain ⟨_, T₁, hT₁, h1⟩ := lowTemp_partial_filling s lower upper j₀ ε z N_rem hj₀ hlow hup hpart
    hz hrem0 hrem1
  obtain ⟨_, T₂, hT₂, h2⟩ := lowTemp_partial_filling s lower upper j₀ ε' z N_rem hj₀ hlow' hup'
    hpart hz hrem0 hrem1
  refine ⟨⟨min T₁ T₂, lt_min hT₁ hT₂, fun {T} hT hTT₀ ↦ ?_⟩, ?_⟩
  · have hS1 := (h1 hT (hTT₀.trans_le (min_le_left T₁ T₂))).2.2.2.2.2.1
    have hS2 := (h2 hT (hTT₀.trans_le (min_le_right T₁ T₂))).2.2.2.2.2.1
    exact ⟨hS2.trans hS1.symm, hS1⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hT₁ hT₂)] with T ⟨hT, hTT₀⟩
    have hS1 := (h1 hT (hTT₀.trans_le (min_le_left T₁ T₂))).2.2.2.2.2.1
    have hS2 := (h2 hT (hTT₀.trans_le (min_le_right T₁ T₂))).2.2.2.2.2.1
    rw [hS2, hS1, sub_self]

/-- Planck Third Law criterion: residual entropy `fermiGammaEntropy z₀ (N_rem / z₀)` vanishes
iff the threshold level is empty or full (`N_rem = 0 ∨ N_rem = z₀`), and is strictly positive iff
`0 < N_rem < z₀`. -/
theorem planck_zero_entropy_iff {z₀ N_rem : ℝ} (hz : 0 < z₀) (h0 : 0 ≤ N_rem) (h1 : N_rem ≤ z₀) :
    (fermiGammaEntropy z₀ (N_rem / z₀) = 0 ↔ N_rem = 0 ∨ N_rem = z₀) ∧
      (0 < fermiGammaEntropy z₀ (N_rem / z₀) ↔ 0 < N_rem ∧ N_rem < z₀) := by
  have hn0 : 0 ≤ N_rem / z₀ := div_nonneg h0 hz.le
  have hn1 : N_rem / z₀ ≤ 1 := (div_le_one hz).mpr h1
  have hiff0 : fermiGammaEntropy z₀ (N_rem / z₀) = 0 ↔ N_rem = 0 ∨ N_rem = z₀ := by
    constructor
    · intro hS
      by_contra hne
      push Not at hne
      have hlt0 : 0 < N_rem / z₀ := div_pos (lt_of_le_of_ne h0 (Ne.symm hne.1)) hz
      have hlt1 : N_rem / z₀ < 1 := (div_lt_one hz).mpr (lt_of_le_of_ne h1 hne.2)
      exact (fermiGammaEntropy_pos hz hlt0 hlt1).ne' hS
    · rintro (rfl | rfl)
      · simp
      · simp [div_self hz.ne']
  have hiff_pos : 0 < fermiGammaEntropy z₀ (N_rem / z₀) ↔ 0 < N_rem ∧ N_rem < z₀ := by
    constructor
    · intro hS
      refine ⟨lt_of_le_of_ne h0 (fun h ↦ by simp [← h] at hS),
        lt_of_le_of_ne h1 (fun h ↦ by simp [h, div_self hz.ne'] at hS)⟩
    · rintro ⟨hp0, hp1⟩
      exact fermiGammaEntropy_pos hz (div_pos hp0 hz) ((div_lt_one hz).mpr hp1)
  exact ⟨hiff0, hiff_pos⟩

/-- Non-vacuity witness on a three-level Fermi system (`z = ![2, 4, 2]`, `ε = ![0, 1, 2]`,
`N = 3`): exhibits the unique low-temperature chemical potential, partial-level set `{1}`,
constant positive residual entropy, and `dΩ = -S dT - N dμ`. -/
theorem fermi_fin3_nonvacuity_witness :
    let z : Fin 3 → ℝ := ![2, 4, 2]
    let ε : Fin 3 → ℝ := ![0, 1, 2]
    let s : Finset (Fin 3) := Finset.univ
    (∀ j ∈ s, 0 < z j) ∧
      ∃ T₀ > 0, ∀ {T : ℝ}, 0 < T → T < T₀ →
        let μ := 1 - T * fermiGammaTheta 4 (1 / 4)
        fermiEqParticles s ε z T μ = 3 ∧
        (∀ μ' : ℝ, fermiEqParticles s ε z T μ' = 3 → μ' = μ) ∧
        fermiPartialLevels ε z T μ = {1} ∧
        fermiEqEntropy s ε z T μ = fermiGammaEntropy 4 (1 / 4) ∧
        0 < fermiEqEntropy s ε z T μ ∧
        HasFDerivAt (fun p : ℝ × ℝ ↦ fermiGrandPotential s ε z p.1 p.2)
          ((-(fermiEqEntropy s ε z T μ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-3) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, μ) := by
  intro z ε s
  have hz : ∀ j ∈ s, 0 < z j := fun j _ ↦ by fin_cases j <;> norm_num [z]
  refine ⟨hz, ?_⟩
  have hlow : ∀ k ∈ ({0} : Finset (Fin 3)), k ∈ s ∧ ε k < ε 1 := fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; subst hk; exact ⟨Finset.mem_univ _, by norm_num [ε]⟩
  have hup : ∀ k ∈ ({2} : Finset (Fin 3)), k ∈ s ∧ ε 1 < ε k := fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; subst hk; exact ⟨Finset.mem_univ _, by norm_num [ε]⟩
  have hpart : ∀ k ∈ s, k ∈ ({0} : Finset (Fin 3)) ∨ k = 1 ∨ k ∈ ({2} : Finset (Fin 3)) :=
    fun k _ ↦ by fin_cases k <;> simp
  obtain ⟨_, T₀, hT₀, hmain⟩ := lowTemp_partial_filling s {0} {2} 1 ε z 1 (Finset.mem_univ _)
    hlow hup hpart hz (by norm_num) (by norm_num [z])
  refine ⟨T₀, hT₀, fun {T} hT hTT₀ ↦ ?_⟩
  obtain ⟨hn0, hn1, hn2, hN, huniq, hS, hSpos⟩ := hmain hT hTT₀
  have hz1 : z 1 = 4 := by norm_num [z]
  have hε1 : ε 1 = 1 := by norm_num [ε]
  have hsum0 : (∑ k ∈ ({0} : Finset (Fin 3)), z k) + 1 = 3 := by norm_num [z]
  have hμ_eq : 1 - T * fermiGammaTheta 4 (1 / 4) =
      ε 1 - T * fermiGammaTheta (z 1) (1 / z 1) := by rw [hz1, hε1]
  dsimp only at hn0 hn1 hn2 hN huniq hS
  rw [← hμ_eq] at hn0 hn1 hn2 hN huniq hS
  rw [hz1] at hn1 hS hSpos
  rw [hsum0] at hN huniq
  have hpart_eq : fermiPartialLevels ε z T (1 - T * fermiGammaTheta 4 (1 / 4)) = {1} := by
    ext j
    rw [mem_fermiPartialLevels_iff, Set.mem_singleton_iff]
    fin_cases j <;> dsimp
    · rw [hn0 0 (Finset.mem_singleton_self 0)]; norm_num
    · rw [hn1]; norm_num
    · rw [hn2 2 (Finset.mem_singleton_self 2)]; norm_num
  have hfderiv := hasFDerivAt_fermiGrandPotential s ε z hz hT
    (1 - T * fermiGammaTheta 4 (1 / 4))
  rw [hN] at hfderiv
  have hfderiv' : HasFDerivAt (fun p : ℝ × ℝ ↦ fermiGrandPotential s ε z p.1 p.2)
      ((-(fermiEqEntropy s ε z T (1 - T * fermiGammaTheta 4 (1 / 4)))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-3) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (T, 1 - T * fermiGammaTheta 4 (1 / 4)) := by
    convert hfderiv using 2
    ext
    · simp
    · simp
  exact ⟨hN, huniq, hpart_eq, hS, hS.symm ▸ hSpos, hfderiv'⟩

end Papers.arxiv_2311_03003
