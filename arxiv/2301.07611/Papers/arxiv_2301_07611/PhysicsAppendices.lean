module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07611.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2301_07611.OneDimSolutions
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Physics Appendices: Rosetta Stone Translation and Comparison with Conserved Energy

This module formalizes Appendices C (`sec:rosetta`) and D (`sec:comparison`) of
`arXiv:2301.07611v2`: the variable-correspondence formulas with buoyancy constants, rewriting
Marsico's conserved energy $E_{\mathrm{cons}}$ in terms of $(p, M)$, directional and repaired
Gâteaux derivatives of $E_{\mathrm{cons}}$, counterexamples to the two source discrepancies in
Appendix D, and comparison of $E$ and $E_{\mathrm{cons}}$.

## Main declarations

* `unsatBuoyancySq`, `satBuoyancySq`, `sign_equiv_corresp`, `corresp_q`,
  `corresp_theta_e_heaviside`, `corresp_theta_e_min0`: variable correspondence (`lemma:corresp`).
* `cor_q_theta_e`, `cor_q_water`, `cor_q_sign`: unit-constant specialization (`cor:q`).
* `consEnergyDensityVars`, `conservedEnergyVars`,
  `errata_rewriting_conserved_energy_counterexample`, `rewriting_conserved_energy_vars`,
  `consEnergyDensity`, `conservedEnergy`, `rewriting_conserved_energy_p_M`:
  conserved energy identities (`lemma:rewriting_conserved_energy`).
* `conservedEnergy_hasDerivWithinAt_Ici`, `conservedEnergy_hasDerivWithinAt_Iic`,
  `repaired_euler_lagrange_cons_en`, `errata_euler_lagrange_cons_en_counterexample`:
  directional and Gâteaux derivatives of $E_{\mathrm{cons}}$ (`cor:Euler_Lagrange_cons_en`).
* `comparison_variational_conserved_energy`, `energyDensity_vertical_hasDerivAt`,
  `consEnergyDensity_vertical_not_differentiableAt`: comparison remark (`rmk:comparison_en`).

## Source correspondence

* `JMFM_resubmission.tex` (`arXiv:2301.07611v2`):
  * Appendix C (`sec:rosetta`, lines 2138–2293): `lemma:corresp`, `cor:q`.
  * Appendix D (`sec:comparison`, lines 2300–2398): `lemma:rewriting_conserved_energy`,
    `eq:cons_en_u_theta_q`, `eq:cons_en_p_M`, `cor:Euler_Lagrange_cons_en`,
    `rmk:comparison_en`, `eq:compare_en`.

## Formalization notes

* `lemma:rewriting_conserved_energy` (`eq:cons_en_u_theta_q`): the printed coefficients have
  $B_{\theta_e}/(2N_s^2)$ instead of $B_{\theta_e}^2/(2N_s^2)$ and
  $\widetilde{B}_q/(2N_s^2)$ instead of $\widetilde{B}_q/(2N_u^2)$
  (`errata_rewriting_conserved_energy_counterexample`, `rewriting_conserved_energy_vars`).
* `cor:Euler_Lagrange_cons_en`: $E_{\mathrm{cons}}$ is not Gâteaux differentiable where
  $M = \partial_3 p \neq 0$ on a set of positive measure
  (`errata_euler_lagrange_cons_en_counterexample`); it is Gâteaux differentiable under
  $M = 0 \lor M \neq \partial_3 p$ a.e. (`repaired_euler_lagrange_cons_en`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Appendix C: Rosetta Stone Correspondence -/

/-- Unsaturated squared buoyancy frequency $N_u^2 := B_{\theta_e} C_{\theta_e} + B_q C_q$. -/
def unsatBuoyancySq (B_θe B_q C_θe C_q : ℝ) : ℝ := B_θe * C_θe + B_q * C_q

/-- Definitional unfolding of `unsatBuoyancySq`. -/
theorem unsatBuoyancySq_def :
    unsatBuoyancySq = fun B_θe B_q C_θe C_q : ℝ ↦ B_θe * C_θe + B_q * C_q := by rfl

/-- Evaluation of `unsatBuoyancySq`. -/
@[simp]
theorem unsatBuoyancySq_apply (B_θe B_q C_θe C_q : ℝ) :
    unsatBuoyancySq B_θe B_q C_θe C_q = B_θe * C_θe + B_q * C_q := by rfl

/-- Saturated squared buoyancy frequency $N_s^2 := B_{\theta_e} C_{\theta_e}$. -/
def satBuoyancySq (B_θe C_θe : ℝ) : ℝ := B_θe * C_θe

/-- Definitional unfolding of `satBuoyancySq`. -/
theorem satBuoyancySq_def : satBuoyancySq = fun B_θe C_θe : ℝ ↦ B_θe * C_θe := by rfl

/-- Evaluation of `satBuoyancySq`. -/
@[simp]
theorem satBuoyancySq_apply (B_θe C_θe : ℝ) :
    satBuoyancySq B_θe C_θe = B_θe * C_θe := by rfl

/-- Positivity of `satBuoyancySq` for positive constants. -/
theorem satBuoyancySq_pos {B_θe C_θe : ℝ} (hB : 0 < B_θe) (hC : 0 < C_θe) :
    0 < satBuoyancySq B_θe C_θe := mul_pos hB hC

/-- Positivity of `unsatBuoyancySq` for positive constants. -/
theorem unsatBuoyancySq_pos {B_θe B_q C_θe C_q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q) :
    0 < unsatBuoyancySq B_θe B_q C_θe C_q := add_pos (mul_pos hBθ hCθ) (mul_pos hBq hCq)

private lemma corresp_factor_identity {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hCθ : 0 < C_θe) (hCq : 0 < C_q) (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q)
    (hM : M = q + (C_q / C_θe) * θ_e) :
    (B_θe * C_θe / C_q) * M - dp = q * (B_θe * C_θe / C_q + B_q * heavisideUnsat q) := by
  rw [hdp, hM]; field_simp [hCθ.ne', hCq.ne']; ring

private lemma corresp_factor_pos {B_θe B_q C_θe C_q q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q) :
    0 < B_θe * C_θe / C_q + B_q * heavisideUnsat q := by
  have h1 : 0 < B_θe * C_θe / C_q := div_pos (mul_pos hBθ hCθ) hCq
  have h2 : 0 ≤ heavisideUnsat q := by rw [heavisideUnsat_apply]; split_ifs <;> norm_num
  linarith [mul_nonneg hBq.le h2]

/-- Sign equivalence $q < 0 \iff \frac{B_{\theta_e} C_{\theta_e}}{C_q} M - \partial_3 p < 0$. -/
theorem sign_equiv_corresp {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    q < 0 ↔ (B_θe * C_θe / C_q) * M - dp < 0 := by
  rw [corresp_factor_identity hCθ hCq hdp hM]
  have hp := corresp_factor_pos hBθ hBq hCθ hCq (q := q)
  exact ⟨fun hq ↦ mul_neg_of_neg_of_pos hq hp,
    fun h ↦ by by_contra hge; linarith [mul_nonneg (not_lt.1 hge) hp.le]⟩

/-- Equality $q = 0 \iff \frac{B_{\theta_e} C_{\theta_e}}{C_q} M - \partial_3 p = 0$. -/
theorem zero_equiv_corresp {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    q = 0 ↔ (B_θe * C_θe / C_q) * M - dp = 0 := by
  rw [corresp_factor_identity hCθ hCq hdp hM]
  exact (mul_eq_zero_iff_right (corresp_factor_pos hBθ hBq hCθ hCq (q := q)).ne').symm

/-- Positivity equivalence
$0 < q \iff 0 < \frac{B_{\theta_e} C_{\theta_e}}{C_q} M - \partial_3 p$. -/
theorem pos_equiv_corresp {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    0 < q ↔ 0 < (B_θe * C_θe / C_q) * M - dp := by
  rw [corresp_factor_identity hCθ hCq hdp hM]
  exact (mul_pos_iff_of_pos_right (corresp_factor_pos hBθ hBq hCθ hCq (q := q))).symm

/-- Identification of $H_u(q)$ with
$H_u(\frac{B_{\theta_e} C_{\theta_e}}{C_q} M - \partial_3 p)$. -/
theorem heavisideUnsat_corresp {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    heavisideUnsat q = heavisideUnsat ((B_θe * C_θe / C_q) * M - dp) := by
  have hs := sign_equiv_corresp hBθ hBq hCθ hCq hdp hM
  rw [heavisideUnsat_apply, heavisideUnsat_apply]
  by_cases hq : q < 0 <;> [simp [hq, hs.1 hq]; simp [hq, mt hs.2 hq]]

/-- Identification of $H_s(q)$ with
$H_s(\frac{B_{\theta_e} C_{\theta_e}}{C_q} M - \partial_3 p)$. -/
theorem heavisideSat_corresp {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    heavisideSat q = heavisideSat ((B_θe * C_θe / C_q) * M - dp) := by
  linarith [heavisideUnsat_add_heavisideSat q,
    heavisideUnsat_add_heavisideSat ((B_θe * C_θe / C_q) * M - dp),
    heavisideUnsat_corresp hBθ hBq hCθ hCq hdp hM]

/-- Formula for $q$ in terms of $M$ and $\partial_3 p$ with buoyancy constants. -/
theorem corresp_q {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    q = C_q * (heavisideUnsat q / unsatBuoyancySq B_θe B_q C_θe C_q +
        heavisideSat q / satBuoyancySq B_θe C_θe) *
      ((B_θe * C_θe / C_q) * M - dp) := by
  rw [corresp_factor_identity hCθ hCq hdp hM, unsatBuoyancySq_apply, satBuoyancySq_apply]
  have hNu := (unsatBuoyancySq_pos hBθ hBq hCθ hCq).ne'
  have hNs := (satBuoyancySq_pos hBθ hCθ).ne'
  by_cases hq : q < 0
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_le_of_gt hq]
    field_simp [hCq.ne', hNu]
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_lt.mp hq]
    field_simp [hCq.ne', hNs]

/-- Heaviside formula for $\theta_e / C_{\theta_e}$ in terms of $M$ and $\partial_3 p$. -/
theorem corresp_theta_e_heaviside {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    θ_e / C_θe =
      (1 / unsatBuoyancySq B_θe B_q C_θe C_q) * (dp + B_q * M) * heavisideUnsat q +
      (1 / satBuoyancySq B_θe C_θe) * dp * heavisideSat q := by
  rw [hdp, hM, unsatBuoyancySq_apply, satBuoyancySq_apply]
  have hNu := (unsatBuoyancySq_pos hBθ hBq hCθ hCq).ne'
  have hNs := (satBuoyancySq_pos hBθ hCθ).ne'
  by_cases hq : q < 0
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_le_of_gt hq]
    field_simp [hCθ.ne', hNu]; ring
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_lt.mp hq]; field_simp [hCθ.ne', hNs]

/-- Minimum-function formula for $\theta_e / C_{\theta_e}$ in terms of $M$ and $\partial_3 p$. -/
theorem corresp_theta_e_min0 {B_θe B_q C_θe C_q dp θ_e q M : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (hdp : dp = B_θe * θ_e - B_q * q * heavisideUnsat q) (hM : M = q + (C_q / C_θe) * θ_e) :
    θ_e / C_θe =
      (1 / satBuoyancySq B_θe C_θe) * dp +
      (1 / satBuoyancySq B_θe C_θe - 1 / unsatBuoyancySq B_θe B_q C_θe C_q) *
        min0 ((B_θe * C_θe / C_q) * M - dp) := by
  have hs := sign_equiv_corresp hBθ hBq hCθ hCq hdp hM
  have hNu := (unsatBuoyancySq_pos hBθ hBq hCθ hCq).ne'
  have hNs := (satBuoyancySq_pos hBθ hCθ).ne'
  rw [unsatBuoyancySq_apply, satBuoyancySq_apply, min0_apply]
  by_cases hq : q < 0
  · rw [min_eq_left (hs.1 hq).le, hdp, hM]; simp [heavisideUnsat_apply, hq]
    field_simp [hCθ.ne', hCq.ne', hNu, hNs]; ring
  · rw [min_eq_right (not_lt.mp (mt hs.2 hq)), hdp]; simp [heavisideUnsat_apply, hq]
    field_simp [hCθ.ne', hNs]

/-- Unit-constant formula for $\theta_e$ in terms of $M$ and $\partial_3 p$. -/
theorem cor_q_theta_e {dp θ_e q M : ℝ}
    (hdp : dp = θ_e - q * heavisideUnsat q) (hM : M = θ_e + q) :
    θ_e = dp + (1 / 2 : ℝ) * min0 (M - dp) := by
  have h := corresp_theta_e_min0 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by linarith : dp = 1 * θ_e - 1 * q * heavisideUnsat q)
    (by linarith : M = q + (1 / 1 : ℝ) * θ_e)
  simp only [satBuoyancySq_apply, unsatBuoyancySq_apply] at h
  norm_num at h; rw [min0_apply]; linarith

/-- Unit-constant formula for $q$ in terms of $M - \partial_3 p$. -/
theorem cor_q_water {dp θ_e q M : ℝ}
    (hdp : dp = θ_e - q * heavisideUnsat q) (hM : M = θ_e + q) :
    q = ((1 / 2 : ℝ) * heavisideUnsat (M - dp) + heavisideSat (M - dp)) * (M - dp) := by
  have hdp' : dp = 1 * θ_e - 1 * q * heavisideUnsat q := by linarith
  have hM' : M = q + (1 / 1 : ℝ) * θ_e := by linarith
  have h := corresp_q zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'
  have hu := heavisideUnsat_corresp zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'
  have hs := heavisideSat_corresp zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'
  simp only [satBuoyancySq_apply, unsatBuoyancySq_apply, one_mul, div_one] at h hu hs
  rw [hu, hs] at h; linarith

/-- Sign equivalence between $q$ and $M - \partial_3 p$ under unit constants. -/
theorem cor_q_sign {dp θ_e q M : ℝ}
    (hdp : dp = θ_e - q * heavisideUnsat q) (hM : M = θ_e + q) :
    (q < 0 ↔ M - dp < 0) ∧ (q = 0 ↔ M - dp = 0) ∧ (0 < q ↔ 0 < M - dp) := by
  have hdp' : dp = 1 * θ_e - 1 * q * heavisideUnsat q := by linarith
  have hM' : M = q + (1 / 1 : ℝ) * θ_e := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa using sign_equiv_corresp zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'
  · simpa using zero_equiv_corresp zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'
  · simpa using pos_equiv_corresp zero_lt_one zero_lt_one zero_lt_one zero_lt_one hdp' hM'

/-! ### 2. Appendix D: Rewriting the Conserved Energy -/

/-- Rescaled temperature coupling $\widetilde{B}_{\theta_e} :=
B_{\theta_e}(B_{\theta_e} + B_q C_q / C_{\theta_e})$. -/
def tildeBThetaE (B_θe B_q C_θe C_q : ℝ) : ℝ := B_θe * (B_θe + B_q * C_q / C_θe)

/-- Definitional unfolding of `tildeBThetaE`. -/
theorem tildeBThetaE_def :
    tildeBThetaE = fun B_θe B_q C_θe C_q : ℝ ↦ B_θe * (B_θe + B_q * C_q / C_θe) := by rfl

/-- Evaluation of `tildeBThetaE`. -/
@[simp]
theorem tildeBThetaE_apply (B_θe B_q C_θe C_q : ℝ) :
    tildeBThetaE B_θe B_q C_θe C_q = B_θe * (B_θe + B_q * C_q / C_θe) := by rfl

/-- Rescaled moisture coupling $\widetilde{B}_q :=
B_q(B_q + B_{\theta_e} C_{\theta_e} / C_q)$. -/
def tildeBQ (B_θe B_q C_θe C_q : ℝ) : ℝ := B_q * (B_q + B_θe * C_θe / C_q)

/-- Definitional unfolding of `tildeBQ`. -/
theorem tildeBQ_def :
    tildeBQ = fun B_θe B_q C_θe C_q : ℝ ↦ B_q * (B_q + B_θe * C_θe / C_q) := by rfl

/-- Evaluation of `tildeBQ`. -/
@[simp]
theorem tildeBQ_apply (B_θe B_q C_θe C_q : ℝ) :
    tildeBQ B_θe B_q C_θe C_q = B_q * (B_q + B_θe * C_θe / C_q) := by rfl

/-- Identity expressing $\widetilde{M} = b_u / N_u^2 - b_s / N_s^2$ as $-(B_q / N_u^2) M$. -/
theorem tildeM_eq {B_θe B_q C_θe C_q θ_e q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q) :
    (B_θe * θ_e - B_q * q) / unsatBuoyancySq B_θe B_q C_θe C_q -
        (B_θe * θ_e) / satBuoyancySq B_θe C_θe =
      -(B_q / unsatBuoyancySq B_θe B_q C_θe C_q) * (q + (C_q / C_θe) * θ_e) := by
  rw [unsatBuoyancySq_apply, satBuoyancySq_apply]
  field_simp [hCθ.ne', (unsatBuoyancySq_pos hBθ hBq hCθ hCq).ne', (satBuoyancySq_pos hBθ hCθ).ne']
  ring

/-- Pointwise conserved energy density of Marsico in terms of $(u, \theta_e, q)$. -/
def consEnergyDensityVars (B_θe B_q C_θe C_q : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (θ_e q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 +
    ((B_θe * θ_e - B_q * q) ^ 2 / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) * heavisideUnsat q +
    ((B_θe * θ_e) ^ 2 / (2 * satBuoyancySq B_θe C_θe)) * heavisideSat q +
    ((unsatBuoyancySq B_θe B_q C_θe C_q * satBuoyancySq B_θe C_θe) /
      (2 * (unsatBuoyancySq B_θe B_q C_θe C_q - satBuoyancySq B_θe C_θe))) *
      ((B_θe * θ_e - B_q * q) / unsatBuoyancySq B_θe B_q C_θe C_q -
        (B_θe * θ_e) / satBuoyancySq B_θe C_θe) ^ 2 * heavisideUnsat q

/-- Definitional unfolding of `consEnergyDensityVars`. -/
theorem consEnergyDensityVars_def (B_θe B_q C_θe C_q : ℝ) :
    consEnergyDensityVars B_θe B_q C_θe C_q = fun u θ_e q ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ((B_θe * θ_e - B_q * q) ^ 2 / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
          heavisideUnsat q +
        ((B_θe * θ_e) ^ 2 / (2 * satBuoyancySq B_θe C_θe)) * heavisideSat q +
        ((unsatBuoyancySq B_θe B_q C_θe C_q * satBuoyancySq B_θe C_θe) /
          (2 * (unsatBuoyancySq B_θe B_q C_θe C_q - satBuoyancySq B_θe C_θe))) *
          ((B_θe * θ_e - B_q * q) / unsatBuoyancySq B_θe B_q C_θe C_q -
            (B_θe * θ_e) / satBuoyancySq B_θe C_θe) ^ 2 * heavisideUnsat q := by rfl

/-- Pointwise evaluation of `consEnergyDensityVars`. -/
@[simp]
theorem consEnergyDensityVars_apply (B_θe B_q C_θe C_q : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (θ_e q : ℝ) :
    consEnergyDensityVars B_θe B_q C_θe C_q u θ_e q =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ((B_θe * θ_e - B_q * q) ^ 2 / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
          heavisideUnsat q +
        ((B_θe * θ_e) ^ 2 / (2 * satBuoyancySq B_θe C_θe)) * heavisideSat q +
        ((unsatBuoyancySq B_θe B_q C_θe C_q * satBuoyancySq B_θe C_θe) /
          (2 * (unsatBuoyancySq B_θe B_q C_θe C_q - satBuoyancySq B_θe C_θe))) *
          ((B_θe * θ_e - B_q * q) / unsatBuoyancySq B_θe B_q C_θe C_q -
            (B_θe * θ_e) / satBuoyancySq B_θe C_θe) ^ 2 * heavisideUnsat q := by rfl

/-- Marsico's conserved energy $E_{\mathrm{cons}}$ over $\mathbb{T}^3$ in terms of
$(u, \theta_e, q)$. -/
def conservedEnergyVars (B_θe B_q C_θe C_q : ℝ)
    (u : T3 → EuclideanSpace ℝ (Fin 3)) (θ_e q : T3 → ℝ) : ℝ :=
  ∫ x : T3, consEnergyDensityVars B_θe B_q C_θe C_q (u x) (θ_e x) (q x) ∂torusMeasure

/-- Definitional unfolding of `conservedEnergyVars`. -/
theorem conservedEnergyVars_def (B_θe B_q C_θe C_q : ℝ) :
    conservedEnergyVars B_θe B_q C_θe C_q = fun u θ_e q ↦
      ∫ x : T3, consEnergyDensityVars B_θe B_q C_θe C_q (u x) (θ_e x) (q x) ∂torusMeasure := by
  rfl

/-- Evaluation of `conservedEnergyVars`. -/
@[simp]
theorem conservedEnergyVars_apply (B_θe B_q C_θe C_q : ℝ)
    (u : T3 → EuclideanSpace ℝ (Fin 3)) (θ_e q : T3 → ℝ) :
    conservedEnergyVars B_θe B_q C_θe C_q u θ_e q =
      ∫ x : T3, consEnergyDensityVars B_θe B_q C_θe C_q (u x) (θ_e x) (q x) ∂torusMeasure := by
  rfl

/-- Pointwise repaired algebraic identity rewriting `consEnergyDensityVars` in terms of
$\|u\|^2$, $\theta_e^2$, and $q^2 H_u(q)$. -/
theorem rewriting_conserved_energy_vars_pointwise {B_θe B_q C_θe C_q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (u : EuclideanSpace ℝ (Fin 3)) (θ_e q : ℝ) :
    consEnergyDensityVars B_θe B_q C_θe C_q u θ_e q =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ((tildeBThetaE B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
            heavisideUnsat q +
          (B_θe ^ 2 / (2 * satBuoyancySq B_θe C_θe)) * heavisideSat q) * θ_e ^ 2 +
        (tildeBQ B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
          q ^ 2 * heavisideUnsat q := by
  rw [consEnergyDensityVars_apply, tildeM_eq hBθ hBq hCθ hCq, unsatBuoyancySq_apply,
    satBuoyancySq_apply, tildeBThetaE_apply, tildeBQ_apply]
  have hNu := (unsatBuoyancySq_pos hBθ hBq hCθ hCq).ne'
  have hNs := (satBuoyancySq_pos hBθ hCθ).ne'
  have hdiff : B_θe * C_θe + B_q * C_q - B_θe * C_θe ≠ 0 := by linarith [mul_pos hBq hCq]
  by_cases hq : q < 0
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_le_of_gt hq]
    field_simp [hCθ.ne', hCq.ne', hNu, hNs, hdiff]; ring
  · simp [heavisideUnsat_apply, heavisideSat_apply, hq, not_lt.mp hq]; field_simp [hNs]

private lemma aesm_heavisideUnsat {f : T3 → ℝ} (hf : AEStronglyMeasurable f torusMeasure) :
    AEStronglyMeasurable (fun x : T3 ↦ heavisideUnsat (f x)) torusMeasure := by
  have hm : MeasurableSet {x : T3 | hf.mk f x < (0 : ℝ)} :=
    measurableSet_lt hf.stronglyMeasurable_mk.measurable
      (measurable_const : Measurable fun _ : T3 ↦ (0 : ℝ))
  refine (AEStronglyMeasurable.indicator (aestronglyMeasurable_const (b := (1 : ℝ))) hm).congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  by_cases hlt : hf.mk f x < 0 <;> simp [hx, hlt, heavisideUnsat_apply]

private lemma heaviside_abs_le_one (s : ℝ) :
    |heavisideUnsat s| ≤ 1 ∧ |heavisideSat s| ≤ 1 := by
  rw [heavisideUnsat_apply, heavisideSat_apply]; split_ifs <;> norm_num

private lemma integrable_mul_bounded {a b h : T3 → ℝ}
    (ha : MemLp a 2 torusMeasure) (hb : MemLp b 2 torusMeasure)
    (hh_m : AEStronglyMeasurable h torusMeasure) (hh_bd : ∀ x, |h x| ≤ 1) :
    Integrable (fun x : T3 ↦ a x * h x * b x) torusMeasure := by
  refine Integrable.mono' (ha.norm.integrable_mul hb.norm)
    ((ha.aestronglyMeasurable.mul hh_m).mul hb.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg (a x)) (hh_bd x)) (abs_nonneg (b x))

/-- Integrability of `consEnergyDensityVars` for $L^2(\mathbb{T}^3)$ fields $(u, \theta_e, q)$. -/
theorem integrable_consEnergyDensityVars {B_θe B_q C_θe C_q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    {u : T3 → EuclideanSpace ℝ (Fin 3)} {θ_e q : T3 → ℝ}
    (hu : MemLp u 2 torusMeasure) (hθ : MemLp θ_e 2 torusMeasure)
    (hq : MemLp q 2 torusMeasure) :
    Integrable (fun x : T3 ↦ consEnergyDensityVars B_θe B_q C_θe C_q (u x) (θ_e x) (q x))
      torusMeasure := by
  have hu2 : Integrable (fun x : T3 ↦ ‖u x‖ ^ 2) torusMeasure :=
    (hu.norm.integrable_mul hu.norm).congr (Eventually.of_forall fun _ ↦ by simp [sq])
  have hqu := aesm_heavisideUnsat hq.aestronglyMeasurable
  have hqs : AEStronglyMeasurable (fun x : T3 ↦ heavisideSat (q x)) torusMeasure := by
    rw [show (fun x : T3 ↦ heavisideSat (q x)) = fun x ↦ 1 - heavisideUnsat (q x) from
      funext fun x ↦ by linarith [heavisideUnsat_add_heavisideSat (q x)]]
    exact aestronglyMeasurable_const.sub hqu
  let c₁ := tildeBThetaE B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)
  let c₂ := B_θe ^ 2 / (2 * satBuoyancySq B_θe C_θe)
  let c₃ := tildeBQ B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)
  have h2a := (integrable_mul_bounded hθ hθ hqu fun x ↦ (heaviside_abs_le_one (q x)).1).const_mul
    c₁
  have h2b := (integrable_mul_bounded hθ hθ hqs fun x ↦ (heaviside_abs_le_one (q x)).2).const_mul
    c₂
  have h3 := (integrable_mul_bounded hq hq hqu fun x ↦ (heaviside_abs_le_one (q x)).1).const_mul
    c₃
  rw [show (fun x : T3 ↦ consEnergyDensityVars B_θe B_q C_θe C_q (u x) (θ_e x) (q x)) =
      fun x ↦ (1 / 2 : ℝ) * ‖u x‖ ^ 2 + (c₁ * (θ_e x * heavisideUnsat (q x) * θ_e x) +
        c₂ * (θ_e x * heavisideSat (q x) * θ_e x)) + c₃ * (q x * heavisideUnsat (q x) * q x) from
    funext fun x ↦ by rw [rewriting_conserved_energy_vars_pointwise hBθ hBq hCθ hCq]; ring]
  exact ((hu2.const_mul _).add (h2a.add h2b)).add h3

/-- Repaired integral formula for `conservedEnergyVars` in terms of $(u, \theta_e, q)$. -/
theorem rewriting_conserved_energy_vars {B_θe B_q C_θe C_q : ℝ}
    (hBθ : 0 < B_θe) (hBq : 0 < B_q) (hCθ : 0 < C_θe) (hCq : 0 < C_q)
    (u : T3 → EuclideanSpace ℝ (Fin 3)) (θ_e q : T3 → ℝ) :
    conservedEnergyVars B_θe B_q C_θe C_q u θ_e q =
      ∫ x : T3, (1 / 2 : ℝ) * ‖u x‖ ^ 2 +
        ((tildeBThetaE B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
            heavisideUnsat (q x) +
          (B_θe ^ 2 / (2 * satBuoyancySq B_θe C_θe)) * heavisideSat (q x)) * θ_e x ^ 2 +
        (tildeBQ B_θe B_q C_θe C_q / (2 * unsatBuoyancySq B_θe B_q C_θe C_q)) *
          q x ^ 2 * heavisideUnsat (q x) ∂torusMeasure := by
  rw [conservedEnergyVars_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    rewriting_conserved_energy_vars_pointwise hBθ hBq hCθ hCq (u x) (θ_e x) (q x))

/-- Counterexample showing that the printed formula for `conservedEnergyVars` (with
$B_{\theta_e}/(2N_s^2)$ and $\widetilde{B}_q/(2N_s^2)$) differs from Marsico's conserved energy
on constant fields with $B_{\theta_e} = 2$, $B_q = C_{\theta_e} = C_q = 1$. -/
theorem errata_rewriting_conserved_energy_counterexample :
    conservedEnergyVars 2 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) ≠
      ∫ _ : T3, (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 +
        ((tildeBThetaE 2 1 1 1 / (2 * unsatBuoyancySq 2 1 1 1)) * heavisideUnsat (-1) +
          ((2 : ℝ) / (2 * satBuoyancySq 2 1)) * heavisideSat (-1)) * (1 : ℝ) ^ 2 +
        (tildeBQ 2 1 1 1 / (2 * satBuoyancySq 2 1)) * (-1 : ℝ) ^ 2 *
          heavisideUnsat (-1) ∂torusMeasure := by
  have h1 : consEnergyDensityVars 2 1 1 1 0 1 (-1) = (3 / 2 : ℝ) := by
    rw [consEnergyDensityVars_apply]
    norm_num [unsatBuoyancySq_apply, satBuoyancySq_apply, heavisideUnsat_apply,
      heavisideSat_apply]
  have h2 : (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 +
      ((tildeBThetaE 2 1 1 1 / (2 * unsatBuoyancySq 2 1 1 1)) * heavisideUnsat (-1) +
        ((2 : ℝ) / (2 * satBuoyancySq 2 1)) * heavisideSat (-1)) * (1 : ℝ) ^ 2 +
      (tildeBQ 2 1 1 1 / (2 * satBuoyancySq 2 1)) * (-1 : ℝ) ^ 2 * heavisideUnsat (-1) =
      (7 / 4 : ℝ) := by
    norm_num [tildeBThetaE_apply, tildeBQ_apply, unsatBuoyancySq_apply, satBuoyancySq_apply,
      heavisideUnsat_apply, heavisideSat_apply]
  rw [conservedEnergyVars_apply]
  simp only [h1, h2, integral_const, torusMeasure_real_univ, smul_eq_mul]
  linarith [pow_pos Real.two_pi_pos 3]

/-- Horizontal skew-gradient velocity $\nabla_h^\perp p := (-\partial_2 p, \partial_1 p, 0)$. -/
def perpHorizGradH1 (p : H1Torus) (x : T3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(partialDeriv 1 p).val x, (partialDeriv 0 p).val x, 0]

/-- Definitional unfolding of `perpHorizGradH1`. -/
theorem perpHorizGradH1_def (p : H1Torus) :
    perpHorizGradH1 p = fun x ↦
      WithLp.toLp 2 ![-(partialDeriv 1 p).val x, (partialDeriv 0 p).val x, 0] := by rfl

/-- Component evaluation of `perpHorizGradH1`. -/
@[simp]
theorem perpHorizGradH1_apply (p : H1Torus) (x : T3) (j : Fin 3) :
    perpHorizGradH1 p x j =
      (![-(partialDeriv 1 p).val x, (partialDeriv 0 p).val x, 0] : Fin 3 → ℝ) j := by rfl

/-- Squared Euclidean norm identity $|\nabla_h^\perp p|^2 + (\partial_3 p)^2 = |\nabla p|^2$. -/
theorem norm_sq_perpHorizGradH1_add_partialDeriv_two (p : H1Torus) (x : T3) :
    ‖perpHorizGradH1 p x‖ ^ 2 + (partialDeriv 2 p).val x ^ 2 = ‖gradH1 p x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, perpHorizGradH1_apply, gradH1_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Pointwise conserved energy density $e_{\mathrm{cons}}(r, u) :=
\frac{1}{2}|u|^2 + \frac{1}{4}(r + u_3)\min_0(r - u_3)$. -/
def consEnergyDensity (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * (r + u 2) * min0 (r - u 2)

/-- Definitional unfolding of `consEnergyDensity`. -/
theorem consEnergyDensity_def (r : ℝ) :
    consEnergyDensity r = fun u : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * (r + u 2) * min0 (r - u 2) := by rfl

/-- Pointwise evaluation of `consEnergyDensity`. -/
@[simp]
theorem consEnergyDensity_apply (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    consEnergyDensity r u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * (r + u 2) * min0 (r - u 2) := by rfl

/-- Conserved energy functional $E_{\mathrm{cons}}(p) :=
\int_{\mathbb{T}^3} \left(\frac{1}{2}|\nabla p|^2 +
\frac{1}{4}(M + \partial_3 p)\min_0(M - \partial_3 p)\right)$ in terms of $(p, M)$. -/
def conservedEnergy (M : L2Torus) (p : ZeroMeanH1Dot) : ℝ :=
  ∫ x : T3, consEnergyDensity (M x) (gradH1 p.toH1 x) ∂torusMeasure

/-- Definitional unfolding of `conservedEnergy`. -/
theorem conservedEnergy_def (M : L2Torus) :
    conservedEnergy M = fun p : ZeroMeanH1Dot ↦
      ∫ x : T3, consEnergyDensity (M x) (gradH1 p.toH1 x) ∂torusMeasure := by rfl

/-- Evaluation of `conservedEnergy` at `p`. -/
@[simp]
theorem conservedEnergy_apply (M : L2Torus) (p : ZeroMeanH1Dot) :
    conservedEnergy M p =
      ∫ x : T3, (1 / 2 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2 +
        (1 / 4 : ℝ) * (M x + (partialDeriv 2 p.toH1).val x) *
          min0 (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure := by
  simp only [conservedEnergy, consEnergyDensity_apply, gradH1_apply]

private lemma memLp_min0_of_memLp {f : T3 → ℝ} (hf : MemLp f 2 torusMeasure) :
    MemLp (fun x : T3 ↦ min0 (f x)) 2 torusMeasure := by
  refine MemLp.of_le_mul (c := 1) hf
    (lipschitzWith_min0.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, min0_apply]
  rcases le_total (f x) 0 with ht | ht <;> simp [ht]

/-- Integrability of $(M + \partial_3 p)\min_0(M - \partial_3 p)$ on $\mathbb{T}^3$. -/
theorem integrable_consEnergy_correction (M : L2Torus) (p : ZeroMeanH1Dot) :
    Integrable (fun x : T3 ↦
      (M x + (partialDeriv 2 p.toH1).val x) *
        min0 (M x - (partialDeriv 2 p.toH1).val x)) torusMeasure :=
  (((Lp.memLp M).add (Lp.memLp (partialDeriv 2 p.toH1).val)).integrable_mul
    (memLp_min0_of_memLp ((Lp.memLp M).sub (Lp.memLp (partialDeriv 2 p.toH1).val)))).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- Norm-plus-integral expansion of `conservedEnergy`. -/
theorem conservedEnergy_eq_half_norm_sq_add (M : L2Torus) (p : ZeroMeanH1Dot) :
    conservedEnergy M p = (1 / 2 : ℝ) * ‖p‖ ^ 2 +
      (1 / 4 : ℝ) * ∫ x : T3,
        (M x + (partialDeriv 2 p.toH1).val x) *
          min0 (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure := by
  have h1 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_gradH1 p.toH1 p.toH1).const_mul (1 / 2 : ℝ)
  have h2 : Integrable (fun x : T3 ↦
      (1 / 4 : ℝ) * (M x + (partialDeriv 2 p.toH1).val x) *
        min0 (M x - (partialDeriv 2 p.toH1).val x)) torusMeasure := by
    simpa only [mul_assoc] using (integrable_consEnergy_correction M p).const_mul (1 / 4 : ℝ)
  rw [conservedEnergy_apply, integral_add h1 h2, integral_const_mul,
    integral_norm_sq_gradH1_eq, ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy]
  rw [show ∫ x : T3, (1 / 4 : ℝ) * (M x + (partialDeriv 2 p.toH1).val x) *
      min0 (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure =
      (1 / 4 : ℝ) * ∫ x : T3, (M x + (partialDeriv 2 p.toH1).val x) *
        min0 (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure from by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)]

/-- Unit-constant simplification of `consEnergyDensityVars`. -/
theorem consEnergyDensityVars_unit (u : EuclideanSpace ℝ (Fin 3)) (θ_e q : ℝ) :
    consEnergyDensityVars 1 1 1 1 u θ_e q =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * θ_e ^ 2 +
        (1 / 2 : ℝ) * q ^ 2 * heavisideUnsat q := by
  rw [rewriting_conserved_energy_vars_pointwise zero_lt_one zero_lt_one zero_lt_one zero_lt_one]
  simp only [tildeBThetaE_apply, tildeBQ_apply, unsatBuoyancySq_apply, satBuoyancySq_apply]
  rw [show heavisideSat q = 1 - heavisideUnsat q by linarith [heavisideUnsat_add_heavisideSat q]]
  ring

/-- Pointwise equivalence between unit-constant Marsico energy density and `consEnergyDensity`
under geostrophic and hydrostatic balance. -/
theorem rewriting_conserved_energy_p_M_pointwise {p : H1Torus} {x : T3} {m θ_e q : ℝ}
    (hdp : (partialDeriv 2 p).val x = θ_e - q * heavisideUnsat q) (hM : m = θ_e + q) :
    consEnergyDensityVars 1 1 1 1 (perpHorizGradH1 p x) θ_e q =
      consEnergyDensity m (gradH1 p x) := by
  rw [consEnergyDensityVars_unit, consEnergyDensity_apply, gradH1_apply,
    ← norm_sq_perpHorizGradH1_add_partialDeriv_two p x, min0_apply]
  have hθ := cor_q_theta_e hdp hM
  have hq := cor_q_water hdp hM
  have hs := cor_q_sign hdp hM
  by_cases hlt : m - (partialDeriv 2 p).val x < 0
  · have hHu : heavisideUnsat q = 1 := by simp [heavisideUnsat_apply, hs.1.2 hlt]
    have hθv : θ_e = (partialDeriv 2 p).val x + (1 / 2 : ℝ) * (m - (partialDeriv 2 p).val x) := by
      simpa [min0_apply, hlt.le] using hθ
    have hqv : q = (1 / 2 : ℝ) * (m - (partialDeriv 2 p).val x) := by
      simpa [heavisideUnsat_apply, heavisideSat_apply, hlt, not_le_of_gt hlt] using hq
    rw [min_eq_left hlt.le, hHu, hθv, hqv]; ring
  · have hle : 0 ≤ m - (partialDeriv 2 p).val x := not_lt.mp hlt
    have hHu : heavisideUnsat q = 0 := by simp [heavisideUnsat_apply, mt hs.1.1 hlt]
    have hθv : θ_e = (partialDeriv 2 p).val x := by simpa [min0_apply, hle] using hθ
    rw [min_eq_right hle, hHu, hθv]; ring

/-- Integral equivalence between unit-constant `conservedEnergyVars` and `conservedEnergy` under
geostrophic and hydrostatic balance. -/
theorem rewriting_conserved_energy_p_M (M : L2Torus) (p : ZeroMeanH1Dot) (θ_e q : T3 → ℝ)
    (hdp : ∀ᵐ x ∂torusMeasure, (partialDeriv 2 p.toH1).val x = θ_e x - q x * heavisideUnsat (q x))
    (hM : ∀ᵐ x ∂torusMeasure, M x = θ_e x + q x) :
    conservedEnergyVars 1 1 1 1 (perpHorizGradH1 p.toH1) θ_e q = conservedEnergy M p := by
  rw [conservedEnergyVars_apply, conservedEnergy_def]
  refine integral_congr_ae ?_
  filter_upwards [hdp, hM] with x hdp_x hM_x
  exact rewriting_conserved_energy_p_M_pointwise hdp_x hM_x

/-! ### 3. Appendix D: Directional & Repaired Euler–Lagrange Derivatives of $E_{\mathrm{cons}}$ -/

/-- Pointwise right directional derivative density for the nonlinear term of $E_{\mathrm{cons}}$
at $(M, \partial_3 p)$ in direction $\partial_3 \varphi$. -/
def consEnergyRightDerivDensity (m u v : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
    if m = u then (1 / 2 : ℝ) * u * min0 (-v) else 0

/-- Definitional unfolding of `consEnergyRightDerivDensity`. -/
theorem consEnergyRightDerivDensity_def :
    consEnergyRightDerivDensity = fun m u v : ℝ ↦
      -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
        if m = u then (1 / 2 : ℝ) * u * min0 (-v) else 0 := by rfl

/-- Evaluation of `consEnergyRightDerivDensity`. -/
@[simp]
theorem consEnergyRightDerivDensity_apply (m u v : ℝ) :
    consEnergyRightDerivDensity m u v =
      -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
        if m = u then (1 / 2 : ℝ) * u * min0 (-v) else 0 := by rfl

/-- Pointwise left directional derivative density for the nonlinear term of $E_{\mathrm{cons}}$
at $(M, \partial_3 p)$ in direction $\partial_3 \varphi$. -/
def consEnergyLeftDerivDensity (m u v : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
    if m = u then -(1 / 2 : ℝ) * u * min0 v else 0

/-- Definitional unfolding of `consEnergyLeftDerivDensity`. -/
theorem consEnergyLeftDerivDensity_def :
    consEnergyLeftDerivDensity = fun m u v : ℝ ↦
      -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
        if m = u then -(1 / 2 : ℝ) * u * min0 v else 0 := by rfl

/-- Evaluation of `consEnergyLeftDerivDensity`. -/
@[simp]
theorem consEnergyLeftDerivDensity_apply (m u v : ℝ) :
    consEnergyLeftDerivDensity m u v =
      -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v +
        if m = u then -(1 / 2 : ℝ) * u * min0 v else 0 := by rfl

private def psiCons (m u v t : ℝ) : ℝ := (m + u + t * v) * min0 (m - (u + t * v))

private lemma tendsto_affine_zero {a b c : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 0) (hc : c = a) :
    Tendsto (fun t : ℝ ↦ a + b * t) l (𝓝 c) := by
  rw [hc]
  simpa using (Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) hl :
    Tendsto (fun t : ℝ ↦ a + b * t) l (𝓝 (a + b * 0)))

private lemma partialDeriv_two_add_smul_ae (p φ : ZeroMeanH1Dot) (t : ℝ) :
    ∀ᵐ x ∂torusMeasure,
      (partialDeriv 2 (p + t • φ).toH1).val x =
        (partialDeriv 2 p.toH1).val x + t * (partialDeriv 2 φ.toH1).val x := by
  have hlin : (partialDeriv 2 (p + t • φ).toH1).val =
      (partialDeriv 2 p.toH1).val + t • (partialDeriv 2 φ.toH1).val := by
    rw [ZeroMeanH1Dot.toH1_add, ZeroMeanH1Dot.toH1_smul, map_add, map_smul,
      PeriodicSobolev.val_add, PeriodicSobolev.val_smul]
  filter_upwards [Lp.coeFn_add (partialDeriv 2 p.toH1).val (t • (partialDeriv 2 φ.toH1).val),
    Lp.coeFn_smul t (partialDeriv 2 φ.toH1).val] with x hx1 hx2
  rw [hlin, hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]

private lemma integrable_psiCons (M : L2Torus) (p φ : ZeroMeanH1Dot) (t : ℝ) :
    Integrable (fun x : T3 ↦
      psiCons (M x) ((partialDeriv 2 p.toH1).val x) ((partialDeriv 2 φ.toH1).val x) t)
      torusMeasure := by
  have h1 := (Lp.memLp M).add ((Lp.memLp (partialDeriv 2 p.toH1).val).add
    ((Lp.memLp (partialDeriv 2 φ.toH1).val).const_smul t))
  have h2 := memLp_min0_of_memLp ((Lp.memLp M).sub ((Lp.memLp (partialDeriv 2 p.toH1).val).add
    ((Lp.memLp (partialDeriv 2 φ.toH1).val).const_smul t)))
  exact (h1.integrable_mul h2).congr (Eventually.of_forall fun _ ↦ by
    simp only [psiCons, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_assoc])

private lemma abs_psiCons_slope_le {m u v t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    |(1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t)| ≤
      (1 / 4 : ℝ) * (|v| * (2 * |m| + 2 * |u| + |v|)) := by
  have hdiff : psiCons m u v t - psiCons m u v 0 =
      t * v * min0 (m - (u + t * v)) +
        (m + u) * (min0 (m - (u + t * v)) - min0 (m - u)) := by
    simp only [psiCons, zero_mul, add_zero]; ring
  have htv : |t * v| ≤ |v| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right ht1 (abs_nonneg v)
  have hmin1 : |min0 (m - (u + t * v))| ≤ |m| + |u| + |v| := by
    rw [min0_apply]
    have hle : |min (m - (u + t * v)) 0| ≤ |m - (u + t * v)| := by
      rcases le_total (m - (u + t * v)) 0 with h | h <;> simp [h]
    have htri : |m - (u + t * v)| ≤ |m| + |u| + |t * v| := by
      rw [show m - (u + t * v) = m + -(u + t * v) by ring]
      linarith [abs_add_le m (-(u + t * v)), abs_neg (u + t * v), abs_add_le u (t * v)]
    linarith
  have hmin2 : |min0 (m - (u + t * v)) - min0 (m - u)| ≤ |t| * |v| := by
    have hlip := lipschitzWith_min0.dist_le_mul (m - (u + t * v)) (m - u)
    rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (m - (u + t * v)) - (m - u) = -(t * v) by ring, abs_neg, abs_mul] at hlip
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_div, hdiff]
  have hnum : |t * v * min0 (m - (u + t * v)) +
      (m + u) * (min0 (m - (u + t * v)) - min0 (m - u))| ≤
      |t| * (|v| * (2 * |m| + 2 * |u| + |v|)) :=
    calc _ ≤ |t * v * min0 (m - (u + t * v))| +
            |(m + u) * (min0 (m - (u + t * v)) - min0 (m - u))| := abs_add_le _ _
      _ = |t| * |v| * |min0 (m - (u + t * v))| +
            |m + u| * |min0 (m - (u + t * v)) - min0 (m - u)| := by simp only [abs_mul]
      _ ≤ |t| * |v| * (|m| + |u| + |v|) + (|m| + |u|) * (|t| * |v|) :=
          add_le_add (mul_le_mul_of_nonneg_left hmin1 (by positivity))
            (mul_le_mul (abs_add_le _ _) hmin2 (abs_nonneg _) (by positivity))
      _ = |t| * (|v| * (2 * |m| + 2 * |u| + |v|)) := by ring
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (abs_pos.2 ht0)).2 (by linarith [hnum]))
    (by norm_num)

private lemma ball_tv_lt {d v t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) (d / (|v| + 1))) : |t * v| < d := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; rw [abs_mul]
  linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : |v| ≤ |v| + 1)
    (abs_nonneg t), (lt_div_iff₀ (by positivity : 0 < |v| + 1)).1 ht]

private lemma tendsto_psiCons_slope_of_ne {m u v : ℝ} (hne : m ≠ u) :
    Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t))
      (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t) =
          -(1 / 2 : ℝ) * u * v + (-(1 / 4 : ℝ) * v ^ 2) * t := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0
        (div_pos (sub_pos.2 hlt) (by positivity) : 0 < (u - m) / (|v| + 1))),
        self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
      have htv := ball_tv_lt ht
      simp only [psiCons, min0_apply, zero_mul, add_zero, min_eq_left (sub_neg.2 hlt).le,
        min_eq_left (by linarith [(abs_le.1 htv.le).1] : m - (u + t * v) ≤ 0)]
      field_simp [ht0]; ring
    exact (tendsto_affine_zero nhdsWithin_le_nhds
      (by simp [heavisideUnsat_apply, sub_neg.2 hlt])).congr' (hev.mono fun _ ht ↦ ht.symm)
  · have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0
        (div_pos (sub_pos.2 hgt) (by positivity) : 0 < (m - u) / (|v| + 1)))] with t ht
      have htv := ball_tv_lt ht
      simp [psiCons, min0_apply, min_eq_right (sub_pos.2 hgt).le,
        min_eq_right (by linarith [(abs_le.1 htv.le).2] : 0 ≤ m - (u + t * v))]
    have hval : (0 : ℝ) = -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v := by
      simp [heavisideUnsat_apply, hgt.le]
    rw [← hval]; exact tendsto_const_nhds.congr' (hev.mono fun _ ht ↦ ht.symm)

private lemma min0_neg_mul {s w : ℝ} (hs : 0 ≤ s) : min0 (s * w) = s * min0 w := by
  rw [min0_apply, min0_apply]
  rcases le_total w 0 with hw | hw
  · rw [min_eq_left hw, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hs hw)]
  · rw [min_eq_right hw, min_eq_right (mul_nonneg hs hw), mul_zero]

private lemma tendsto_psiCons_slope_right (m u v : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t))
      (𝓝[>] 0) (𝓝 (consEnergyRightDerivDensity m u v)) := by
  rw [consEnergyRightDerivDensity_apply]
  by_cases heq : m = u
  · subst heq
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (1 / 4 : ℝ) * ((psiCons m m v t - psiCons m m v 0) / t) =
          (1 / 2 : ℝ) * m * min0 (-v) + ((1 / 4 : ℝ) * v * min0 (-v)) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hmin0 : min0 (0 : ℝ) = 0 := by simp [min0_apply]
      simp only [psiCons, zero_mul, add_zero, sub_self, hmin0,
        show m - (m + t * v) = t * (-v) by ring, min0_neg_mul ht.le]
      field_simp [ht.ne']; ring
    refine (tendsto_affine_zero nhdsWithin_le_nhds ?_).congr' (hev.mono fun _ ht ↦ ht.symm)
    simp only [heavisideUnsat_apply, sub_self, lt_self_iff_false, ↓reduceIte,
      mul_zero, zero_mul, zero_add]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h heq, add_zero]
    exact (tendsto_psiCons_slope_of_ne heq).mono_left (nhdsGT_le_nhdsNE 0)

private lemma tendsto_psiCons_slope_left (m u v : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t))
      (𝓝[<] 0) (𝓝 (consEnergyLeftDerivDensity m u v)) := by
  rw [consEnergyLeftDerivDensity_apply]
  by_cases heq : m = u
  · subst heq
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        (1 / 4 : ℝ) * ((psiCons m m v t - psiCons m m v 0) / t) =
          -(1 / 2 : ℝ) * m * min0 v + (-(1 / 4 : ℝ) * v * min0 v) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hmin0 : min0 (0 : ℝ) = 0 := by simp [min0_apply]
      simp only [psiCons, zero_mul, add_zero, sub_self, hmin0,
        show m - (m + t * v) = (-t) * v by ring, min0_neg_mul (neg_pos.2 ht).le]
      field_simp [ht.ne]; ring
    refine (tendsto_affine_zero nhdsWithin_le_nhds ?_).congr' (hev.mono fun _ ht ↦ ht.symm)
    simp only [heavisideUnsat_apply, sub_self, lt_self_iff_false, ↓reduceIte,
      mul_zero, zero_mul, zero_add]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h heq, add_zero]
    exact (tendsto_psiCons_slope_of_ne heq).mono_left (nhdsLT_le_nhdsNE 0)

private lemma conservedEnergy_slope_eq (M : L2Torus) (p φ : ZeroMeanH1Dot) {t : ℝ} (ht : t ≠ 0) :
    slope (fun s : ℝ ↦ conservedEnergy M (p + s • φ)) 0 t =
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * t * ‖φ‖ ^ 2) +
        ∫ x : T3, (1 / 4 : ℝ) * ((psiCons (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) t -
          psiCons (M x) ((partialDeriv 2 p.toH1).val x)
            ((partialDeriv 2 φ.toH1).val x) 0) / t) ∂torusMeasure := by
  have h0_id : p + (0 : ℝ) • φ = p := by simp
  rw [slope_def_field, sub_zero, h0_id, ← ZeroMeanH1Dot.inner_eq_integral,
    conservedEnergy_eq_half_norm_sq_add, conservedEnergy_eq_half_norm_sq_add]
  have heq_t : ∫ x : T3, (M x + (partialDeriv 2 (p + t • φ).toH1).val x) *
      min0 (M x - (partialDeriv 2 (p + t • φ).toH1).val x) ∂torusMeasure =
      ∫ x : T3, psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) t ∂torusMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [partialDeriv_two_add_smul_ae p φ t] with x hx
    simp only [psiCons, hx, add_assoc]
  have heq_0 : ∫ x : T3, (M x + (partialDeriv 2 p.toH1).val x) *
      min0 (M x - (partialDeriv 2 p.toH1).val x) ∂torusMeasure =
      ∫ x : T3, psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) 0 ∂torusMeasure :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [psiCons, zero_mul, add_zero])
  have hnorm : ‖p + t • φ‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, φ⟫_ℝ + t ^ 2 * ‖φ‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsub := (integral_sub (integrable_psiCons M p φ t) (integrable_psiCons M p φ 0)).symm
  have hscale : ((1 / 4 : ℝ) * ∫ x : T3, (psiCons (M x) ((partialDeriv 2 p.toH1).val x)
      ((partialDeriv 2 φ.toH1).val x) t -
      psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) 0) ∂torusMeasure) / t =
      ∫ x : T3, (1 / 4 : ℝ) * ((psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) t -
        psiCons (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) 0) / t) ∂torusMeasure := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm (∫ _ : T3, _ ∂torusMeasure) t⁻¹, ← mul_assoc,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [div_eq_mul_inv]; ring)
  have hq : ((1 / 2 : ℝ) * ‖p + t • φ‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2) / t =
      ⟪p, φ⟫_ℝ + (1 / 2 : ℝ) * t * ‖φ‖ ^ 2 := by rw [hnorm]; field_simp [ht]; ring
  rw [heq_t, heq_0, ← hscale, ← hsub, add_sub_add_comm, add_div, hq, ← mul_sub]

private lemma integrable_psiCons_bound (M : L2Torus) (p φ : ZeroMeanH1Dot) :
    Integrable (fun x : T3 ↦
      (1 / 4 : ℝ) * (|(partialDeriv 2 φ.toH1).val x| *
        (2 * |M x| + 2 * |(partialDeriv 2 p.toH1).val x| +
          |(partialDeriv 2 φ.toH1).val x|))) torusMeasure := by
  have hm := (Lp.memLp M).norm
  have hu := (Lp.memLp (partialDeriv 2 p.toH1).val).norm
  have hv := (Lp.memLp (partialDeriv 2 φ.toH1).val).norm
  exact ((hv.integrable_mul
    (((hm.const_smul (2 : ℝ)).add (hu.const_smul (2 : ℝ))).add hv)).const_mul
    (1 / 4 : ℝ)).congr (Eventually.of_forall fun _ ↦ rfl)

private lemma aestronglyMeasurable_psiCons_slope (M : L2Torus) (p φ : ZeroMeanH1Dot) (t : ℝ) :
    AEStronglyMeasurable (fun x : T3 ↦
      (1 / 4 : ℝ) * ((psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) t -
        psiCons (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) 0) / t)) torusMeasure := by
  have hm := (Lp.memLp M).aestronglyMeasurable
  have hu := (Lp.memLp (partialDeriv 2 p.toH1).val).aestronglyMeasurable
  have hv := (Lp.memLp (partialDeriv 2 φ.toH1).val).aestronglyMeasurable
  have hpsi (s : ℝ) : AEStronglyMeasurable (fun x : T3 ↦
      psiCons (M x) ((partialDeriv 2 p.toH1).val x) ((partialDeriv 2 φ.toH1).val x) s)
      torusMeasure :=
    ((hm.add (hu.add (hv.const_mul s))).mul
      (lipschitzWith_min0.continuous.comp_aestronglyMeasurable
        (hm.sub (hu.add (hv.const_mul s))))).congr (Eventually.of_forall fun _ ↦ by
      simp only [psiCons, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, add_assoc])
  exact (((hpsi t).sub (hpsi 0)).const_mul t⁻¹).const_mul (1 / 4 : ℝ) |>.congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm])

private lemma conservedEnergy_hasDerivWithinAt_aux (M : L2Torus) (p φ : ZeroMeanH1Dot)
    {s : Set ℝ} {l : Filter ℝ} [l.IsCountablyGenerated] {dens : ℝ → ℝ → ℝ → ℝ}
    (hs : 𝓝[s \ {0}] 0 = l) (hl_ne : ∀ᶠ t in l, t ≠ 0) (hl_bd : ∀ᶠ t in l, |t| ≤ 1)
    (hl_le : l ≤ 𝓝 (0 : ℝ))
    (hlim : ∀ m u v : ℝ,
      Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * ((psiCons m u v t - psiCons m u v 0) / t))
        l (𝓝 (dens m u v))) :
    HasDerivWithinAt (fun t : ℝ ↦ conservedEnergy M (p + t • φ))
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        ∫ x : T3, dens (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) ∂torusMeasure) s 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, hs]
  have hquad : Tendsto (fun t : ℝ ↦
      (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        ((1 / 2 : ℝ) * ‖φ‖ ^ 2) * t)
      l (𝓝 (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure)) :=
    tendsto_affine_zero hl_le rfl
  have hint : Tendsto (fun t : ℝ ↦
      ∫ x : T3, (1 / 4 : ℝ) * ((psiCons (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) t -
        psiCons (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) 0) / t) ∂torusMeasure)
      l (𝓝 (∫ x : T3, dens (M x) ((partialDeriv 2 p.toH1).val x)
        ((partialDeriv 2 φ.toH1).val x) ∂torusMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : T3 ↦ (1 / 4 : ℝ) * (|(partialDeriv 2 φ.toH1).val x| *
        (2 * |M x| + 2 * |(partialDeriv 2 p.toH1).val x| +
          |(partialDeriv 2 φ.toH1).val x|)))
      (Eventually.of_forall fun t ↦ aestronglyMeasurable_psiCons_slope M p φ t)
      ?_ (integrable_psiCons_bound M p φ) (Eventually.of_forall fun _ ↦ hlim _ _ _)
    filter_upwards [hl_ne, hl_bd] with t ht0 ht1
    exact Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_psiCons_slope_le ht0 ht1
  refine (hquad.add hint).congr' ?_
  filter_upwards [hl_ne] with t ht
  rw [conservedEnergy_slope_eq M p φ ht]; ring

/-- Unconditional right directional derivative of `conservedEnergy M` at `p` along `φ`. -/
theorem conservedEnergy_hasDerivWithinAt_Ici (M : L2Torus) (p φ : ZeroMeanH1Dot) :
    HasDerivWithinAt (fun t : ℝ ↦ conservedEnergy M (p + t • φ))
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        ∫ x : T3, consEnergyRightDerivDensity (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) ∂torusMeasure) (Ici 0) 0 := by
  refine conservedEnergy_hasDerivWithinAt_aux M p φ
    (by rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]])
    ?_ ?_ nhdsWithin_le_nhds tendsto_psiCons_slope_right
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ht.ne'
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩

/-- Unconditional left directional derivative of `conservedEnergy M` at `p` along `φ`. -/
theorem conservedEnergy_hasDerivWithinAt_Iic (M : L2Torus) (p φ : ZeroMeanH1Dot) :
    HasDerivWithinAt (fun t : ℝ ↦ conservedEnergy M (p + t • φ))
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        ∫ x : T3, consEnergyLeftDerivDensity (M x) ((partialDeriv 2 p.toH1).val x)
          ((partialDeriv 2 φ.toH1).val x) ∂torusMeasure) (Iic 0) 0 := by
  refine conservedEnergy_hasDerivWithinAt_aux M p φ
    (by rw [show Iic (0 : ℝ) \ {0} = Iio 0 by ext x; simp [lt_iff_le_and_ne]])
    ?_ ?_ nhdsWithin_le_nhds tendsto_psiCons_slope_left
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); exact ht.ne
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 zero_lt_one)] with t ht
    exact abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩

/-- Repaired Gâteaux derivative of `conservedEnergy M` at `p` under the sharp condition that
$M = 0 \lor M \neq \partial_3 p$ almost everywhere on $\mathbb{T}^3$. -/
theorem repaired_euler_lagrange_cons_en (M : L2Torus) (p φ : ZeroMeanH1Dot)
    (hae : ∀ᵐ x ∂torusMeasure, M x = 0 ∨ M x ≠ (partialDeriv 2 p.toH1).val x) :
    HasDerivAt (fun t : ℝ ↦ conservedEnergy M (p + t • φ))
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) -
        (1 / 2 : ℝ) * ∫ x : T3, (partialDeriv 2 p.toH1).val x *
          heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure) 0 := by
  have hR := hasDerivWithinAt_iff_tendsto_slope.1 (conservedEnergy_hasDerivWithinAt_Ici M p φ)
  have hL := hasDerivWithinAt_iff_tendsto_slope.1 (conservedEnergy_hasDerivWithinAt_Iic M p φ)
  rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at hR
  rw [show Iic (0 : ℝ) \ {0} = Iio 0 by ext x; simp [lt_iff_le_and_ne]] at hL
  have heq (f : ℝ → ℝ → ℝ → ℝ)
      (hf : ∀ m u v, m = 0 ∨ m ≠ u → f m u v = -(1 / 2 : ℝ) * u * heavisideUnsat (m - u) * v) :
      ∫ x : T3, f (M x) ((partialDeriv 2 p.toH1).val x) ((partialDeriv 2 φ.toH1).val x)
          ∂torusMeasure =
        -((1 / 2 : ℝ) * ∫ x : T3, (partialDeriv 2 p.toH1).val x *
          heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure) := by
    rw [← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [hf _ _ _ hx]; ring
  have hR_eq := heq consEnergyRightDerivDensity fun m u v hm ↦ by
    rw [consEnergyRightDerivDensity_apply]
    rcases hm with h0 | hne
    · by_cases h : m = u
      · simp only [h0, ← h, mul_zero, zero_mul, add_zero, ite_self]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, add_zero]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, add_zero]
  have hL_eq := heq consEnergyLeftDerivDensity fun m u v hm ↦ by
    rw [consEnergyLeftDerivDensity_apply]
    rcases hm with h0 | hne
    · by_cases h : m = u
      · simp only [h0, ← h, mul_zero, zero_mul, add_zero, ite_self]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, add_zero]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, add_zero]
  rw [hR_eq, ← sub_eq_add_neg] at hR
  rw [hL_eq, ← sub_eq_add_neg] at hL
  exact hasDerivAt_iff_tendsto_slope_left_right.2 ⟨hL, hR⟩

/-- Euler–Lagrange equation satisfied by a minimizer `p` of `conservedEnergy M` under the
repaired non-degeneracy hypothesis $M = 0 \lor M \neq \partial_3 p$ a.e. -/
theorem repaired_euler_lagrange_cons_en_min (M : L2Torus) (p : ZeroMeanH1Dot)
    (hmin : ∀ q : ZeroMeanH1Dot, conservedEnergy M p ≤ conservedEnergy M q)
    (hae : ∀ᵐ x ∂torusMeasure, M x = 0 ∨ M x ≠ (partialDeriv 2 p.toH1).val x)
    (φ : ZeroMeanH1Dot) :
    (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) -
      (1 / 2 : ℝ) * ∫ x : T3, (partialDeriv 2 p.toH1).val x *
        heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure = 0 :=
  (show IsLocalMin (fun t : ℝ ↦ conservedEnergy M (p + t • φ)) 0 from
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin (p + t • φ)).hasDerivAt_eq_zero
    (repaired_euler_lagrange_cons_en M p φ hae)

/-- Counterexample showing that `conservedEnergy M` fails to be Gâteaux differentiable at `p`
when $M = \partial_3 p \neq 0$ on a set of positive measure: taking $p$ to be a pure vertical
cosine mode and $M = \max(\partial_3 p, 0)$, the right and left directional derivatives along
$\varphi = p$ strictly differ. -/
theorem errata_euler_lagrange_cons_en_counterexample :
    ∃ (M : L2Torus) (p φ : ZeroMeanH1Dot),
      p ≠ 0 ∧ M ≠ 0 ∧
        ¬ ∃ L : ℝ, HasDerivAt (fun t : ℝ ↦ conservedEnergy M (p + t • φ)) L 0 := by
  let e3 : Fin 3 → ℤ := fun i ↦ if i = 2 then 1 else 0
  have he3_ne0 : e3 ≠ 0 := fun h ↦ by have := congrFun h 2; simp [e3] at this
  let c : (Fin 3 → ℤ) → ℝ := fun k ↦ if k = e3 ∨ k = -e3 then 1 else 0
  have hc_even : ∀ k, c (-k) = c k := fun k ↦ by
    by_cases h1 : k = e3 <;> by_cases h2 : k = -e3 <;> simp [c, h1, h2, neg_eq_iff_eq_neg]
  have hs_odd : ∀ k : Fin 3 → ℤ, (0 : ℝ) = -(0 : ℝ) := fun _ ↦ by simp
  have hsum_p : Summable fun k : Fin 3 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 * (c k ^ 2 + (0 : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {e3, -e3}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [c, hk.1, hk.2]
  let pH1 : H1Torus := PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0) hc_even hs_odd hsum_p
  have hcoeff (k) := PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 3) (L := 2 * Real.pi)
    (m := 1) c (fun _ ↦ 0) hc_even hs_odd hsum_p k
  let p : ZeroMeanH1Dot := ⟨pH1, by
    rw [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff, hcoeff 0]
    simp [c, he3_ne0.symm, (neg_ne_zero.2 he3_ne0).symm]⟩
  let gLp : L2Torus := PeriodicSobolev.toL2 (partialDeriv 2 p.toH1)
  have hg_ne0 : gLp ≠ 0 := fun h0 ↦ by
    have hs := congrArg (fun w : L2Torus ↦ torusSinCoeff w e3) h0
    rw [torusSinCoeff_zero_periodic Real.two_pi_pos] at hs
    have hsin : torusSinCoeff gLp e3 = 1 := by
      dsimp only [gLp]
      rw [PeriodicSobolev.toL2_apply, torusSinCoeff_partialDeriv, hcoeff e3]; simp [c, e3]
    linarith
  have hmemM : MemLp (fun x : T3 ↦ max (gLp x) 0) 2 torusMeasure := by
    refine MemLp.of_le_mul (c := 1) (Lp.memLp gLp)
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (Lp.memLp gLp).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact abs_le.2 ⟨le_trans (neg_nonpos.2 (abs_nonneg _)) (le_max_right _ _),
      max_le (le_abs_self _) (abs_nonneg _)⟩
  let M : L2Torus := hmemM.toLp (fun x : T3 ↦ max (gLp x) 0)
  have hM_ae : ∀ᵐ x ∂torusMeasure, M x = max (gLp x) 0 := hmemM.coeFn_toLp
  let posSq : T3 → ℝ := fun x ↦ if 0 < gLp x then gLp x ^ 2 else 0
  have hg2_int : Integrable (fun x : T3 ↦ gLp x ^ 2) torusMeasure :=
    ((Lp.memLp gLp).integrable_mul (Lp.memLp gLp)).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])
  have hposSq_int : Integrable posSq torusMeasure := by
    have hm_pos : MeasurableSet {x : T3 | (0 : ℝ) < gLp x} :=
      measurableSet_lt (measurable_const : Measurable fun _ : T3 ↦ (0 : ℝ))
        (Lp.stronglyMeasurable gLp).measurable
    refine Integrable.mono' hg2_int
      ((AEStronglyMeasurable.indicator hg2_int.aestronglyMeasurable hm_pos).congr
        (Eventually.of_forall fun x ↦ by by_cases hx : 0 < gLp x <;> simp [posSq, hx]))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : 0 < gLp x <;> simp [posSq, hx, abs_of_nonneg (sq_nonneg (gLp x)), sq_nonneg]
  have hposSq_pos : 0 < ∫ x : T3, posSq x ∂torusMeasure := by
    have hnonneg : 0 ≤ ∫ x : T3, posSq x ∂torusMeasure :=
      integral_nonneg fun x ↦ by by_cases hx : 0 < gLp x <;> simp [posSq, hx, sq_nonneg]
    refine lt_of_le_of_ne hnonneg fun heq0 ↦ hg_ne0 ?_
    have hposSq_ae0 : ∀ᵐ x ∂torusMeasure, posSq x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x ↦ by by_cases hx : 0 < gLp x <;> simp [posSq, hx, sq_nonneg])
        hposSq_int).1 heq0.symm
    have hg_le0 : ∀ᵐ x ∂torusMeasure, gLp x ≤ 0 := hposSq_ae0.mono fun x hx ↦ by
      by_contra hgt; have hpx := lt_of_not_ge hgt
      linarith [show 0 < posSq x by simp [posSq, hpx, sq_pos_of_pos hpx]]
    have hg_mean0 : ∫ x : T3, gLp x ∂torusMeasure = 0 := by
      have hzm := isPeriodicZeroMean_partialDeriv 2 p.toH1
      rw [isPeriodicZeroMean_def, periodicMean_eq_inv_mul_integral Real.two_pi_pos] at hzm
      exact (mul_eq_zero.mp hzm).resolve_left (inv_ne_zero (pow_ne_zero 3 Real.two_pi_pos.ne'))
    have hg_ae0 : ∀ᵐ x ∂torusMeasure, gLp x = 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae (hg_le0.mono fun _ hx ↦ neg_nonneg.2 hx)
        ((Lp.memLp gLp).integrable one_le_two).neg).1
        (by rw [integral_neg, hg_mean0, neg_zero])).mono fun _ hx ↦ neg_eq_zero.1 hx
    exact Lp.ext (EventuallyEq.trans hg_ae0 (Lp.coeFn_zero ℝ 2 torusMeasure).symm)
  have hM_ne0 : M ≠ 0 := fun h0 ↦ by
    have hM0 : ∀ᵐ x ∂torusMeasure, M x = 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 torusMeasure
    have hzero : ∫ x : T3, posSq x ∂torusMeasure = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hM_ae, hM0] with x hx1 hx2
      simp [posSq, not_lt_of_ge (le_trans (le_max_left _ _) (hx1.symm.trans hx2).le)])
    linarith
  refine ⟨M, p, p, fun h0 ↦ hg_ne0 (by simp [gLp, h0]), hM_ne0, fun ⟨L, hL⟩ ↦ ?_⟩
  have hR := hasDerivWithinAt_iff_tendsto_slope.1 (conservedEnergy_hasDerivWithinAt_Ici M p p)
  have hLeft := hasDerivWithinAt_iff_tendsto_slope.1 (conservedEnergy_hasDerivWithinAt_Iic M p p)
  rw [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm]] at hR
  rw [show Iic (0 : ℝ) \ {0} = Iio 0 by ext x; simp [lt_iff_le_and_ne]] at hLeft
  have hL_split := hasDerivAt_iff_tendsto_slope_left_right.1 hL
  have hdiff_eq := (tendsto_nhds_unique hL_split.2 hR).symm.trans
    (tendsto_nhds_unique hL_split.1 hLeft)
  have hg_val : ∀ x, (partialDeriv 2 p.toH1).val x = gLp x := fun x ↦ by
    simp [gLp, PeriodicSobolev.toL2_apply]
  have hI_R : ∫ x : T3, consEnergyRightDerivDensity (M x) ((partialDeriv 2 p.toH1).val x)
      ((partialDeriv 2 p.toH1).val x) ∂torusMeasure =
      -(1 / 2 : ℝ) * ∫ x : T3, posSq x ∂torusMeasure := by
    rw [← integral_const_mul]; refine integral_congr_ae (hM_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hg_val, consEnergyRightDerivDensity_apply, hx]
    by_cases hpos : 0 < gLp x
    · rw [max_eq_left hpos.le, show min0 (-gLp x) = -gLp x by
        rw [min0_apply, min_eq_left (by linarith)]]
      simp [posSq, hpos, heavisideUnsat_apply]; ring
    · rw [max_eq_right (not_lt.1 hpos)]
      by_cases h0 : gLp x = 0 <;> simp [posSq, hpos, h0, Ne.symm, heavisideUnsat_apply]
  have hI_L : ∫ x : T3, consEnergyLeftDerivDensity (M x) ((partialDeriv 2 p.toH1).val x)
      ((partialDeriv 2 p.toH1).val x) ∂torusMeasure = 0 := by
    refine integral_eq_zero_of_ae (hM_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hg_val, consEnergyLeftDerivDensity_apply, hx]
    by_cases hpos : 0 < gLp x
    · rw [max_eq_left hpos.le, show min0 (gLp x) = 0 by rw [min0_apply, min_eq_right hpos.le]]
      simp [heavisideUnsat_apply]
    · rw [max_eq_right (not_lt.1 hpos)]
      by_cases h0 : gLp x = 0 <;> simp [hpos, h0, Ne.symm, heavisideUnsat_apply]
  rw [hI_R, hI_L] at hdiff_eq
  linarith

/-! ### 4. Appendix D: Comparison of Variational and Conserved Energies -/

/-- Algebraic factorization $\min_0(s) = s H_u(s)$. -/
theorem min0_eq_mul_heavisideUnsat (s : ℝ) : min0 s = s * heavisideUnsat s := by
  rw [min0_apply, heavisideUnsat_apply]
  by_cases hs : s < 0
  · simp [hs, hs.le]
  · simp [hs, not_lt.1 hs]

/-- Algebraic decomposition of the Euler–Lagrange expression of the variational energy $E$ into
the Euler–Lagrange principal part of $E_{\mathrm{cons}}$ plus the nonlinear forcing term
$\langle PV_e - \frac{1}{2}\partial_3(M H_u), \varphi\rangle$. -/
theorem comparison_variational_conserved_energy (M : L2Torus) (PV_e : HMinus1)
    (p φ : ZeroMeanH1Dot) :
    (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure + PV_e φ =
      ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) -
        (1 / 2 : ℝ) * ∫ x : T3, (partialDeriv 2 p.toH1).val x *
          heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure) +
      (PV_e φ + (1 / 2 : ℝ) * ∫ x : T3, M x *
        heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure) := by
  have hm := Lp.memLp M
  have hu := Lp.memLp (partialDeriv 2 p.toH1).val
  have hv := Lp.memLp (partialDeriv 2 φ.toH1).val
  have hH_ae : AEStronglyMeasurable
      (fun x : T3 ↦ heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x)) torusMeasure :=
    aesm_heavisideUnsat
      ((hm.sub hu).aestronglyMeasurable.congr (Eventually.of_forall fun _ ↦ rfl))
  have hint_M := integrable_mul_bounded hm hv hH_ae fun x ↦ (heaviside_abs_le_one _).1
  have hint_p := integrable_mul_bounded hu hv hH_ae fun x ↦ (heaviside_abs_le_one _).1
  have hsplit : ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
      (partialDeriv 2 φ.toH1).val x ∂torusMeasure =
      (∫ x : T3, M x * heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure) -
      ∫ x : T3, (partialDeriv 2 p.toH1).val x *
        heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x) *
        (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    rw [← integral_sub hint_M hint_p]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [min0_eq_mul_heavisideUnsat]; ring
  rw [hsplit]; ring

private lemma hasDerivAt_min0_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ min0 t ^ 2) (2 * min0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hg : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * min0 u) u := by
      simpa [min0_apply, min_eq_left hu.le] using hasDerivAt_pow 2 u
    exact hg.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hu) fun t (ht : t < 0) ↦ by
      simp only [min0_apply, min_eq_left ht.le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [min0_apply, min_self, zero_pow two_ne_zero, sub_zero, mul_zero, zero_add]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) ((continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds))
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_pow]
    have hle : |min t 0| ≤ |t| := by rcases le_total t 0 with h | h <;> simp [h]
    calc |t|⁻¹ * |min t 0| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 := by gcongr
      _ = |t| := by
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht0), one_mul]
  · have hg : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * min0 u) u := by
      simpa [min0_apply, min_eq_right hu.le] using hasDerivAt_const u (0 : ℝ)
    exact hg.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hu) fun t (ht : 0 < t) ↦ by
      simp only [min0_apply, min_eq_right ht.le, zero_pow two_ne_zero])

/-- Global $C^1$ differentiability of the vertical part of the variational energy density
$s \mapsto \frac{1}{2} s^2 - \frac{1}{4}\min_0(r - s)^2$. -/
theorem energyDensity_vertical_hasDerivAt (r s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - (1 / 4 : ℝ) * min0 (r - t) ^ 2)
      (s + (1 / 2 : ℝ) * min0 (r - s)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) s s := by
    convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1; norm_num; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * min0 (r - t) ^ 2)
      (-(1 / 2 : ℝ) * min0 (r - s)) s := by
    convert (((hasDerivAt_min0_sq (r - s)).comp s
      ((hasDerivAt_const s r).fun_sub (hasDerivAt_id' s))).const_mul (1 / 4 : ℝ)) using 1
    · rfl
    · ring
  simpa only [neg_mul, sub_neg_eq_add] using h1.fun_sub h2

/-- Lipschitz continuity of the derivative of the vertical variational energy density,
establishing $C^{1,1}$ regularity. -/
theorem energyDensity_vertical_deriv_lipschitz (r : ℝ) :
    LipschitzWith (3 / 2 : ℝ≥0) (fun s : ℝ ↦ s + (1 / 2 : ℝ) * min0 (r - s)) := by
  intro x y
  have hlip := lipschitzWith_min0.dist_le_mul (r - x) (r - y)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show (r - x) - (r - y) = -(x - y) by ring, abs_neg] at hlip
  have hbd : dist (x + (1 / 2 : ℝ) * min0 (r - x)) (y + (1 / 2 : ℝ) * min0 (r - y)) ≤
      ((3 / 2 : ℝ≥0) : ℝ) * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    calc |x + (1 / 2 : ℝ) * min0 (r - x) - (y + (1 / 2 : ℝ) * min0 (r - y))|
        = |(x - y) + (1 / 2 : ℝ) * (min0 (r - x) - min0 (r - y))| := by ring_nf
      _ ≤ |x - y| + |(1 / 2 : ℝ) * (min0 (r - x) - min0 (r - y))| := abs_add_le _ _
      _ = |x - y| + (1 / 2 : ℝ) * |min0 (r - x) - min0 (r - y)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ |x - y| + (1 / 2 : ℝ) * |x - y| := by gcongr
      _ = ((3 / 2 : ℝ≥0) : ℝ) * |x - y| := by norm_num; ring
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal (p := 3 / 2),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbd

/-- Non-differentiability of the vertical part of the conserved energy density
$s \mapsto \frac{1}{2} s^2 + \frac{1}{4}(r + s)\min_0(r - s)$ at $s = r$ whenever $r \neq 0$,
showing it is not $C^1$. -/
theorem consEnergyDensity_vertical_not_differentiableAt {r : ℝ} (hr : r ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * (r + t) * min0 (r - t))
      r := by
  intro hdiff
  have hL := hdiff.hasDerivAt
  have hR_lim : Tendsto (fun t : ℝ ↦
      t⁻¹ • ((1 / 2 : ℝ) * (r + t) ^ 2 + (1 / 4 : ℝ) * (r + (r + t)) * min0 (r - (r + t)) -
        ((1 / 2 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * (r + r) * min0 (r - r))))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * r)) := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • ((1 / 2 : ℝ) * (r + t) ^ 2 + (1 / 4 : ℝ) * (r + (r + t)) * min0 (r - (r + t)) -
          ((1 / 2 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * (r + r) * min0 (r - r))) =
          (1 / 2 : ℝ) * r + (1 / 4 : ℝ) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [smul_eq_mul, min0_apply, sub_self, min_self, mul_zero, add_zero,
        min_eq_left (show r - (r + t) ≤ 0 by linarith)]
      field_simp [ht.ne']; ring
    exact (tendsto_affine_zero nhdsWithin_le_nhds rfl).congr' (hev.mono fun _ ht ↦ ht.symm)
  have hL_lim : Tendsto (fun t : ℝ ↦
      t⁻¹ • ((1 / 2 : ℝ) * (r + t) ^ 2 + (1 / 4 : ℝ) * (r + (r + t)) * min0 (r - (r + t)) -
        ((1 / 2 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * (r + r) * min0 (r - r))))
      (𝓝[<] 0) (𝓝 r) := by
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ),
        t⁻¹ • ((1 / 2 : ℝ) * (r + t) ^ 2 + (1 / 4 : ℝ) * (r + (r + t)) * min0 (r - (r + t)) -
          ((1 / 2 : ℝ) * r ^ 2 + (1 / 4 : ℝ) * (r + r) * min0 (r - r))) =
          r + (1 / 2 : ℝ) * t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp only [smul_eq_mul, min0_apply, sub_self, min_self, mul_zero, add_zero,
        min_eq_right (show 0 ≤ r - (r + t) by linarith)]
      field_simp [ht.ne]; ring
    exact (tendsto_affine_zero nhdsWithin_le_nhds rfl).congr' (hev.mono fun _ ht ↦ ht.symm)
  have h1 := tendsto_nhds_unique hL.tendsto_slope_zero_right hR_lim
  have h2 := tendsto_nhds_unique hL.tendsto_slope_zero_left hL_lim
  apply hr; linarith

/-- Unconditional non-degenerate joint-hypothesis witness theorem for Appendix D
(`rewriting_conserved_energy_p_M`, `repaired_euler_lagrange_cons_en`, and
`repaired_euler_lagrange_cons_en_min`):
1. Exhibits `M ≠ 0`, `p ≠ 0`, `θ_e`, `q` (with `p(x) = -cos(x₃)` and `M(x) = sin(x₃) + 3`)
   jointly satisfying `hdp`, `hM`, and `∀ᵐ x, M x ≠ (partialDeriv 2 p.toH1).val x` (since
   `M - ∂₃p ≥ 1 > 0` a.e., so `repaired_euler_lagrange_cons_en` holds on nonzero `(M, p)` with
   `M = 0 ∨ M ≠ ∂₃p` witnessed nontrivially via `M ≠ ∂₃p`).
2. Exhibits nonzero constant `M₁ ≠ 0` and `p₁ = 0` minimizing `conservedEnergy M₁` globally while
   satisfying `∀ᵐ x, M₁ x ≠ (partialDeriv 2 p₁.toH1).val x` (jointly inhabiting both `hmin` and
   `hae` in `repaired_euler_lagrange_cons_en_min` with `M₁ ≠ 0`). -/
theorem nonvacuity_physics_appendices_witness :
    (∃ (M : L2Torus) (p : ZeroMeanH1Dot) (θ_e q : T3 → ℝ),
      M ≠ 0 ∧ p ≠ 0 ∧ θ_e ≠ 0 ∧ q ≠ 0 ∧
      (∀ᵐ x ∂torusMeasure, (partialDeriv 2 p.toH1).val x = θ_e x - q x * heavisideUnsat (q x)) ∧
      (∀ᵐ x ∂torusMeasure, M x = θ_e x + q x) ∧
      (∀ᵐ x ∂torusMeasure, M x = 0 ∨ M x ≠ (partialDeriv 2 p.toH1).val x)) ∧
    (∃ (M₁ : L2Torus) (p₁ : ZeroMeanH1Dot),
      M₁ ≠ 0 ∧
      (∀ r : ZeroMeanH1Dot, conservedEnergy M₁ p₁ ≤ conservedEnergy M₁ r) ∧
      (∀ᵐ x ∂torusMeasure, M₁ x = 0 ∨ M₁ x ≠ (partialDeriv 2 p₁.toH1).val x)) := by
  let f : ℝ → ℝ := fun t ↦ -Real.cos t
  let g : ℝ → ℝ := Real.sin
  have hf_cont : Continuous f := Real.continuous_cos.neg
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by simp [f, Real.cos_periodic t]
  have hg_cont : Continuous g := Real.continuous_sin
  have hg_per : Function.Periodic g (2 * Real.pi) := Real.sin_periodic
  have hderiv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦
    (Real.hasDerivAt_cos t).fun_neg.congr_deriv (neg_neg _)
  let p : ZeroMeanH1Dot := lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv
  let mFun : ℝ → ℝ := fun t ↦ Real.sin t + 3
  have hm_cont : Continuous mFun := hg_cont.add continuous_const
  have hm_per : Function.Periodic mFun (2 * Real.pi) := fun t ↦ by simp [mFun]
  let M : L2Torus := lift1DToL2 mFun hm_cont hm_per
  have hM_ae : (M : T3 → ℝ) =ᵐ[torusMeasure] lift1DToTorus mFun hm_cont hm_per :=
    lift1DToL2_ae mFun hm_cont hm_per
  have hp_dp2_ae : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure]
      lift1DToTorus g hg_cont hg_per := by
    rw [← PeriodicSobolev.toL2_apply, toL2_partialDeriv_two_lift1DToZeroMean]
    exact lift1DToL2_ae g hg_cont hg_per
  have toTorus_surj (z : T3) : ∃ x : EuclideanSpace ℝ (Fin 3), toTorus x = z := by
    obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    exact ⟨(2 * Real.pi) • WithLp.toLp 2 y, funext fun i ↦ by simp [toTorus_apply, mul_comm]⟩
  have hm_pos (z : T3) : 2 ≤ lift1DToTorus mFun hm_cont hm_per z := by
    obtain ⟨x, rfl⟩ := toTorus_surj z
    rw [lift1DToTorus_toTorus]
    dsimp only [mFun]
    linarith [Real.neg_one_le_sin (x 2)]
  have hM_ne0 : M ≠ 0 := fun h0 ↦ by
    have hM0 : (M : T3 → ℝ) =ᵐ[torusMeasure] 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 torusMeasure
    have hge2 : ∀ᵐ z ∂torusMeasure, (2 : ℝ) ≤ 0 := by
      filter_upwards [hM_ae, hM0] with z hzM hz0
      have h3 : lift1DToTorus mFun hm_cont hm_per z = 0 := hzM.symm.trans hz0
      linarith [hm_pos z]
    have hint : (∫ _ : T3, (2 : ℝ) ∂torusMeasure) ≤ ∫ _ : T3, (0 : ℝ) ∂torusMeasure :=
      integral_mono_ae (integrable_const _) (integrable_const _) hge2
    simp only [integral_const, torusMeasure_real_univ, smul_eq_mul] at hint
    linarith [pow_pos Real.two_pi_pos 3]
  have hp_dp2_ne0 : (partialDeriv 2 p.toH1).val ≠ 0 := fun h0 ↦ by
    have hz0 : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 torusMeasure
    have hlift_ae : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (x 2)) =ᵐ[volume] 0 := by
      filter_upwards [ae_liftTorus hp_dp2_ae, ae_liftTorus hz0] with x hx1 hx2
      have h3 := hx1.symm.trans hx2
      rw [lift1DToTorus_toTorus] at h3
      exact h3
    have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (by rwa [Measure.restrict_univ])
      isOpen_univ (hg_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousOn
      continuousOn_const
    have hpt := heq (Set.mem_univ (WithLp.toLp 2 ![0, 0, Real.pi / 2]))
    have hsin : Real.sin (WithLp.toLp 2 (![0, 0, Real.pi / 2] : Fin 3 → ℝ) 2) = 1 := by simp
    change Real.sin (WithLp.toLp 2 (![0, 0, Real.pi / 2] : Fin 3 → ℝ) 2) = 0 at hpt
    rw [hsin] at hpt
    norm_num at hpt
  have hp_ne0 : p ≠ 0 := fun h0 ↦ hp_dp2_ne0 (by simp [h0])
  let dp : T3 → ℝ := fun z ↦ (partialDeriv 2 p.toH1).val z
  let θ_e : T3 → ℝ := fun z ↦ dp z + (1 / 2 : ℝ) * min0 (M z - dp z)
  let q : T3 → ℝ := fun z ↦
    ((1 / 2 : ℝ) * heavisideUnsat (M z - dp z) + heavisideSat (M z - dp z)) * (M z - dp z)
  have hpt (z : T3) : dp z = θ_e z - q z * heavisideUnsat (q z) ∧ M z = θ_e z + q z := by
    dsimp only [θ_e, q]
    rw [min0_apply, heavisideUnsat_apply, heavisideSat_apply]
    rcases lt_or_ge (M z - dp z) 0 with hs | hs
    · have hqu : (if M z - dp z < 0 then (1 : ℝ) else 0) = 1 := ite_eq_left hs
      have hqs : (if 0 ≤ M z - dp z then (1 : ℝ) else 0) = 0 := ite_eq_right (not_le.2 hs)
      have hmin : min (M z - dp z) 0 = M z - dp z := min_eq_left hs.le
      have hqlt : ((1 / 2 : ℝ) * 1 + 0) * (M z - dp z) < 0 := by linarith
      rw [hqu, hqs, hmin, heavisideUnsat_apply, ite_eq_left hqlt]
      constructor <;> ring
    · have hqu : (if M z - dp z < 0 then (1 : ℝ) else 0) = 0 := ite_eq_right (not_lt.2 hs)
      have hqs : (if 0 ≤ M z - dp z then (1 : ℝ) else 0) = 1 := ite_eq_left hs
      have hmin : min (M z - dp z) 0 = 0 := min_eq_right hs
      have hqge : ¬ ((1 / 2 : ℝ) * 0 + 1) * (M z - dp z) < 0 := not_lt.2 (by linarith)
      rw [hqu, hqs, hmin, heavisideUnsat_apply, ite_eq_right hqge]
      constructor <;> ring
  have hgt1_ae : ∀ᵐ z ∂torusMeasure, 1 ≤ M z - dp z := by
    filter_upwards [hM_ae, hp_dp2_ae] with z hzM hzp
    obtain ⟨x, rfl⟩ := toTorus_surj z
    dsimp only [dp]
    rw [hzM, hzp, lift1DToTorus_toTorus, lift1DToTorus_toTorus]
    dsimp only [mFun, g]
    linarith [Real.sin_le_one (x 2)]
  have hθ_ne0 : θ_e ≠ 0 := fun h0 ↦ by
    have hθ_eq : ((partialDeriv 2 p.toH1).val : T3 → ℝ) =ᵐ[torusMeasure] (0 : L2Torus) := by
      filter_upwards [hgt1_ae, Lp.coeFn_zero ℝ 2 torusMeasure] with z hgz hz0
      have h1 := congrFun h0 z
      dsimp only [θ_e, Pi.zero_apply, dp] at h1
      rw [min0_apply, min_eq_right (by linarith)] at h1
      rw [hz0, Pi.zero_apply]
      linarith
    exact hp_dp2_ne0 (Lp.ext hθ_eq)
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have hfalse : ∀ᵐ z ∂torusMeasure, (1 : ℝ) ≤ 0 := by
      filter_upwards [hgt1_ae] with z hgz
      have h1 := congrFun h0 z
      dsimp only [q, Pi.zero_apply] at h1
      rw [heavisideUnsat_apply, heavisideSat_apply,
        ite_eq_right (fun h ↦ absurd h (not_lt.2 (by linarith : 0 ≤ M z - dp z))),
        ite_eq_left (by linarith : 0 ≤ M z - dp z)] at h1
      linarith
    have hint : (∫ _ : T3, (1 : ℝ) ∂torusMeasure) ≤ ∫ _ : T3, (0 : ℝ) ∂torusMeasure :=
      integral_mono_ae (integrable_const _) (integrable_const _) hfalse
    simp only [integral_const, torusMeasure_real_univ, smul_eq_mul] at hint
    linarith [pow_pos Real.two_pi_pos 3]
  have hae1 : ∀ᵐ z ∂torusMeasure, M z = 0 ∨ M z ≠ dp z :=
    hgt1_ae.mono fun _ h ↦ Or.inr (by linarith)
  let M₁ : L2Torus := (memLp_const (1 : ℝ)).toLp (fun _ : T3 ↦ (1 : ℝ))
  have hM₁_ae : (M₁ : T3 → ℝ) =ᵐ[torusMeasure] fun _ : T3 ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hM₁_ne0 : M₁ ≠ 0 := fun h0 ↦ by
    have h0ae : (M₁ : T3 → ℝ) =ᵐ[torusMeasure] 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 torusMeasure
    have hfalse : ∀ᵐ _ : T3 ∂torusMeasure, (1 : ℝ) = 0 :=
      hM₁_ae.symm.trans h0ae
    have hint : (∫ _ : T3, (1 : ℝ) ∂torusMeasure) = ∫ _ : T3, (0 : ℝ) ∂torusMeasure :=
      integral_congr_ae hfalse
    simp only [integral_const, torusMeasure_real_univ, smul_eq_mul] at hint
    linarith [pow_pos Real.two_pi_pos 3]
  have hmin₁ : ∀ r : ZeroMeanH1Dot, conservedEnergy M₁ 0 ≤ conservedEnergy M₁ r := fun r ↦ by
    have h0_zero : conservedEnergy M₁ 0 = 0 := by
      rw [conservedEnergy_apply]
      refine integral_eq_zero_of_ae ?_
      have hdp0 : ((partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
        rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
        exact Lp.coeFn_zero ℝ 2 torusMeasure
      have hg0 : gradH1 (0 : ZeroMeanH1Dot).toH1 =ᵐ[torusMeasure] 0 := by
        have hcomp (j : Fin 3) :
            ((partialDeriv j (0 : ZeroMeanH1Dot).toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
          rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
          exact Lp.coeFn_zero ℝ 2 torusMeasure
        filter_upwards [ae_all_iff.2 hcomp] with x hx
        ext j; rw [gradH1_apply, hx j]; rfl
      filter_upwards [hM₁_ae, hdp0, hg0] with x hxM hxdp hxg
      rw [hxg, Pi.zero_apply, norm_zero, hxdp, hxM]
      simp [min0_apply]
    rw [h0_zero, conservedEnergy_eq_half_norm_sq_add]
    have hge_pt (m u : ℝ) : -(u ^ 2) ≤ (m + u) * min0 (m - u) := by
      rw [min0_apply]
      by_cases h : m - u ≤ 0
      · rw [min_eq_left h]
        nlinarith [sq_nonneg m]
      · rw [min_eq_right (not_le.1 h).le, mul_zero]
        nlinarith [sq_nonneg u]
    have hge_int : -(1 / 4 : ℝ) * ‖r‖ ^ 2 ≤
        (1 / 4 : ℝ) * ∫ x : T3, (M₁ x + (partialDeriv 2 r.toH1).val x) *
          min0 (M₁ x - (partialDeriv 2 r.toH1).val x) ∂torusMeasure := by
      have hint_dp : Integrable (fun x : T3 ↦ -((partialDeriv 2 r.toH1).val x ^ 2))
          torusMeasure := by
        have hsq : Integrable (fun x : T3 ↦ (partialDeriv 2 r.toH1).val x ^ 2) torusMeasure :=
          ((Lp.memLp (partialDeriv 2 r.toH1).val).integrable_mul
            (Lp.memLp (partialDeriv 2 r.toH1).val)).congr
            (Eventually.of_forall fun _ ↦ by simp [sq])
        exact hsq.neg
      have hint_main := integrable_consEnergy_correction M₁ r
      have hmono := integral_mono hint_dp hint_main (fun x ↦ hge_pt (M₁ x)
        ((partialDeriv 2 r.toH1).val x))
      have hdp_le : ∫ x : T3, (partialDeriv 2 r.toH1).val x ^ 2 ∂torusMeasure ≤ ‖r‖ ^ 2 := by
        have hid : ∫ x : T3, (partialDeriv 2 r.toH1).val x ^ 2 ∂torusMeasure =
            ‖PeriodicSobolev.toL2 (partialDeriv 2 r.toH1)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
            simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial]; ring)
        rw [hid]
        have hbd : ‖PeriodicSobolev.toL2 (partialDeriv 2 r.toH1)‖ ≤ ‖r‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
            ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
            ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, Fin.sum_univ_three]
          have h0 := sq_nonneg ‖PeriodicSobolev.toL2 (partialDeriv 0 r.toH1)‖
          have h1 := sq_nonneg ‖PeriodicSobolev.toL2 (partialDeriv 1 r.toH1)‖
          linarith
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [integral_neg] at hmono
      linarith
    linarith [sq_nonneg ‖r‖]
  have hae₁ : ∀ᵐ x ∂torusMeasure, M₁ x = 0 ∨
    M₁ x ≠ (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x := by
    have hdp0 : ((partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val : T3 → ℝ) =ᵐ[torusMeasure] 0 := by
      rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
      exact Lp.coeFn_zero ℝ 2 torusMeasure
    filter_upwards [hM₁_ae, hdp0] with x hxM hxdp
    exact Or.inr (by rw [hxM, hxdp]; norm_num)
  exact ⟨⟨M, p, θ_e, q, hM_ne0, hp_ne0, hθ_ne0, hq_ne0,
      Eventually.of_forall fun z ↦ (hpt z).1, Eventually.of_forall fun z ↦ (hpt z).2, hae1⟩,
    ⟨M₁, 0, hM₁_ne0, hmin₁, hae₁⟩⟩

end Papers.arxiv_2301_07611
