module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.DiskComparison

import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Analytic Initial-Data Examples, Disk Variance Improvement, and Joint Non-Vacuity Witness

Formalizes the polynomial-Gaussian (`\eqref{tcpolyn}`, `lines 3660–3675`) and
difference-of-two-Gaussians (`\eqref{tcdoublexp}`, `\eqref{tcdoublexpvar}`, `lines 3677–3709`)
examples in Section 4.3, the disk $2$-variance improvement `\eqref{tcboundbetter}`
(`lines 3585–3608`) in Section 4.2, and a joint intended-domain non-vacuity witness on a
supercritical disk datum in Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d
parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksPolyGaussianInitial`,
  `Papers.arxiv_2306_07076.integral_pksPolyGaussianInitial`,
  `Papers.arxiv_2306_07076.pksHeatWeight_pksPolyGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksPolyGaussianInitial`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksPolyGaussianInitial`:
  polynomial-Gaussian density example (`lines 3660–3675`, `\eqref{tcpolyn}`).
* `Papers.arxiv_2306_07076.pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.integral_pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.pksHeatWeight_pksDoubleGaussianInitial_center`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.pksUpperBoundFour_pksDoubleGaussianInitial_eq`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundFour_pksDoubleGaussianInitial`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundFour_pksDoubleGaussianInitial`:
  difference-of-two-Gaussians example (`lines 3677–3709`, `\eqref{tcdoublexp}`,
  `\eqref{tcdoublexpvar}`).
* `Papers.arxiv_2306_07076.pksUpperBoundFour_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.pksCriticalTime_le_pksUpperBoundFour_pksDiskInitial`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksUpperBoundFour_pksDiskInitial`,
  `Papers.arxiv_2306_07076.pksUpperBoundFour_lt_pksUpperBoundThree_pksDiskInitial`:
  disk variance improvement (`lines 3585–3608`, `\eqref{tcboundbetter}`).
* `Papers.arxiv_2306_07076.joint_nonvacuity_disk_witness`:
  joint intended-domain non-vacuity witness at `σ = 16`, `R = 1`, `z₀ = 0` (`M = 16π > 8π`).

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 4.2 (`lines 3585–3608`, `\eqref{tcboundbetter}`):
    `pksUpperBoundFour_pksDiskInitial_eq`, `pksCriticalTime_le_pksUpperBoundFour_pksDiskInitial`,
    `maximalExistenceTime_le_pksUpperBoundFour_pksDiskInitial`,
    `pksUpperBoundFour_lt_pksUpperBoundThree_pksDiskInitial`.
  * Section 4.3 Examples 2–3 (`lines 3660–3709`, `\eqref{tcpolyn}`, `\eqref{tcdoublexp}`,
    `\eqref{tcdoublexpvar}`): `pksPolyGaussianInitial`, `pksDoubleGaussianInitial`, and their
    blow-up bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal Nat NNReal

/-! ### 1. Polynomial-Gaussian Initial Data Example -/

section PolyGaussianExample

/-- Polynomial-Gaussian initial datum
$n_0(x) := \sigma \|x - z_0\|^{2n} \exp(-\alpha \|x - z_0\|^2)$ on $\mathbb{R}^2$. -/
def pksPolyGaussianInitial (n : ℕ) (σ α : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ * ‖x - z₀‖ ^ (2 * n) * Real.exp (-α * ‖x - z₀‖ ^ 2)

theorem pksPolyGaussianInitial_def (n : ℕ) (σ α : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksPolyGaussianInitial n σ α z₀ x =
      σ * ‖x - z₀‖ ^ (2 * n) * Real.exp (-α * ‖x - z₀‖ ^ 2) := by rfl

@[simp, grind =]
theorem pksPolyGaussianInitial_translate (n : ℕ) (σ α : ℝ)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksPolyGaussianInitial n σ α z₀ (x + z₀) = pksPolyGaussianInitial n σ α 0 x := by
  rw [pksPolyGaussianInitial_def, pksPolyGaussianInitial_def, add_sub_cancel_right, sub_zero]

/-- Pointwise nonnegativity of `pksPolyGaussianInitial` when `0 ≤ σ`. -/
theorem pksPolyGaussianInitial_nonneg (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (α : ℝ)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pksPolyGaussianInitial n σ α z₀ x := by
  rw [pksPolyGaussianInitial_def]
  exact mul_nonneg (mul_nonneg hσ (pow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le

/-- Almost-everywhere nonnegativity of `pksPolyGaussianInitial` when `0 ≤ σ`. -/
theorem pksPolyGaussianInitial_ae_nonneg (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (α : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ᵐ[volume] pksPolyGaussianInitial n σ α z₀ :=
  ae_of_all _ (pksPolyGaussianInitial_nonneg n hσ α z₀)

private lemma integrable_comp_sq_norm_two_iff (F : ℝ → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (‖x‖ ^ 2)) ↔ IntegrableOn F (Set.Ioi 0) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let g : ℝ → ℝ := fun r ↦ F (r ^ 2)
  exact (integrable_radial_two_iff hdim g).trans (integrableOn_Ioi_mul_comp_sq_iff F)

private lemma integral_comp_sq_norm_two_eq (F : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), F (‖x‖ ^ 2) = π * ∫ ρ in Set.Ioi (0 : ℝ), F ρ := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let g : ℝ → ℝ := fun r ↦ F (r ^ 2)
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (‖x‖ ^ 2)) = fun x ↦ g ‖x‖ from rfl,
    integral_radial_two_eq hdim g, ← integral_mul_comp_sq_Ioi F]
  ring

/-- Integrability of `pksPolyGaussianInitial n σ α z₀` on `ℝ²` whenever `0 < α`. -/
theorem integrable_pksPolyGaussianInitial (n : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : Integrable (pksPolyGaussianInitial n σ α z₀) := by
  let F : ℝ → ℝ := fun ρ ↦ σ * (ρ ^ n * Real.exp (-(α * ρ)))
  have hF : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (‖y‖ ^ 2)) :=
    (integrable_comp_sq_norm_two_iff F).mpr
      ((integrableOn_pow_mul_exp_neg_mul_Ioi n hα).const_mul σ)
  have heq : pksPolyGaussianInitial n σ α z₀ = fun x ↦ F (‖x + (-z₀)‖ ^ 2) := by
    ext x; dsimp only [F]; rw [pksPolyGaussianInitial_def, ← sub_eq_add_neg, pow_mul]; ring_nf
  rw [heq]; exact hF.comp_add_right (-z₀)

/-- Exact total mass of a polynomial-Gaussian initial datum:
`∫ x, pksPolyGaussianInitial n σ α z₀ x = σ * π * n! * α ^ (-((n : ℝ) + 1))` for `0 < α`. -/
theorem integral_pksPolyGaussianInitial (n : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), pksPolyGaussianInitial n σ α z₀ x =
      σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1)) := by
  let F : ℝ → ℝ := fun ρ ↦ σ * (ρ ^ n * Real.exp (-(α * ρ)))
  rw [← integral_add_right_eq_self (pksPolyGaussianInitial n σ α z₀) z₀]
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ pksPolyGaussianInitial n σ α z₀ (y + z₀)) =
      fun y ↦ F (‖y‖ ^ 2) := by
    ext y; dsimp only [F]
    rw [pksPolyGaussianInitial_translate, pksPolyGaussianInitial_def, sub_zero, pow_mul]; ring_nf
  rw [heq, integral_comp_sq_norm_two_eq F, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi n hα, Real.rpow_neg hα.le,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

/-- Centered radial symmetry of `pksPolyGaussianInitial n σ α z₀` around `z₀`. -/
theorem isRadiallySymmetricAt_pksPolyGaussianInitial (n : ℕ) (σ α : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt (pksPolyGaussianInitial n σ α z₀) z₀ := by
  rw [isRadiallySymmetricAt_iff]; intro x y hxy
  rw [pksPolyGaussianInitial_translate, pksPolyGaussianInitial_translate,
    pksPolyGaussianInitial_def, pksPolyGaussianInitial_def, sub_zero, sub_zero, hxy]

/-- Exact center heat weight of `pksPolyGaussianInitial n σ α z₀` for `0 < α` and `0 < s`. -/
theorem pksHeatWeight_pksPolyGaussianInitial_center (n : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight (pksPolyGaussianInitial n σ α z₀) z₀ s =
      σ * π * (n ! : ℝ) * (α + (4 * s)⁻¹) ^ (-((n : ℝ) + 1)) := by
  have hαs : 0 < α + (4 * s)⁻¹ := by positivity
  rw [pksHeatWeight_def, ← integral_pksPolyGaussianInitial n σ hαs z₀]
  congr 1; ext x; rw [pksPolyGaussianInitial_def, pksPolyGaussianInitial_def]
  calc Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) *
        (σ * ‖x - z₀‖ ^ (2 * n) * Real.exp (-α * ‖x - z₀‖ ^ 2))
      = σ * ‖x - z₀‖ ^ (2 * n) *
          (Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) * Real.exp (-α * ‖x - z₀‖ ^ 2)) := by ring
    _ = σ * ‖x - z₀‖ ^ (2 * n) * Real.exp (-(α + (4 * s)⁻¹) * ‖x - z₀‖ ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Critical-time upper bound for polynomial-Gaussian initial data:** for `0 < σ`, `0 < α`,
and supercritical mass `M := σ π n! α^{-(n+1)} > 8π`,
`pksCriticalTime (pksPolyGaussianInitial n σ α z₀) ≤ (4α)⁻¹ ((1/a(M))^{1/(n+1)} - 1)⁻¹`. -/
theorem pksCriticalTime_le_pksPolyGaussianInitial (n : ℕ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hM : 8 * π < σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1))) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksPolyGaussianInitial n σ α z₀) ≤
      (4 * α)⁻¹ * ((1 / pksThresholdRatio (σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1)))) ^
        (1 / ((n : ℝ) + 1)) - 1)⁻¹ := by
  have hn₀_int := integrable_pksPolyGaussianInitial n σ hα z₀
  have hn₀_nn := pksPolyGaussianInitial_ae_nonneg n hσ.le α z₀
  have hmass := integral_pksPolyGaussianInitial n σ hα z₀
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksPolyGaussianInitial n σ α z₀ x := by
    rwa [hmass]
  set M := σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1)); set a := pksThresholdRatio M
  have ha0 := pksThresholdRatio_pos hM; have ha1 := pksThresholdRatio_lt_one hM
  have hrpow_gt1 : 1 < (1 / a) ^ (1 / ((n : ℝ) + 1)) :=
    Real.one_lt_rpow ((one_lt_div ha0).mpr ha1) (one_div_pos.mpr (by positivity))
  set s₀ : ℝ := (4 * α)⁻¹ * ((1 / a) ^ (1 / ((n : ℝ) + 1)) - 1)⁻¹
  have hs₀ : 0 < s₀ := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hrpow_gt1))
  have hαs₀ : α + (4 * s₀)⁻¹ = α * (1 / a) ^ (1 / ((n : ℝ) + 1)) := by
    have h4s : (4 * s₀)⁻¹ = α * ((1 / a) ^ (1 / ((n : ℝ) + 1)) - 1) := by
      dsimp only [s₀]
      have hsub : (1 / a) ^ (1 / ((n : ℝ) + 1)) - 1 ≠ 0 := (sub_pos.mpr hrpow_gt1).ne'
      have hαne : α ≠ 0 := hα.ne'; field_simp
    rw [h4s]; ring
  have hrpow_pow : ((1 / a) ^ (1 / ((n : ℝ) + 1))) ^ (-((n : ℝ) + 1)) = a := by
    rw [← Real.rpow_mul (by positivity), show 1 / ((n : ℝ) + 1) * -((n : ℝ) + 1) = -1 by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp, Real.rpow_neg_one, one_div, inv_inv]
  have hhw : pksHeatWeight (pksPolyGaussianInitial n σ α z₀) z₀ s₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), pksPolyGaussianInitial n σ α z₀ x) := by
    rw [pksHeatWeight_pksPolyGaussianInitial_center n σ hα z₀ hs₀, hαs₀,
      Real.mul_rpow hα.le (by positivity), hrpow_pow, hmass]
    calc σ * π * (n ! : ℝ) * (α ^ (-((n : ℝ) + 1)) * a) = a * M := by dsimp only [M]; ring
      _ = pksThresholdMass M := by
          dsimp only [a]; rw [pksThresholdRatio_eq_div (by positivity),
            div_mul_cancel₀ _ (by positivity)]
  exact (pksCriticalTime_le_at hn₀_int hn₀_nn hM_gt z₀).trans_eq
    (pksCriticalTimeAt_eq_of_heatWeight_eq hn₀_int hn₀_nn hM_gt hs₀ hhw)

/-- **Maximal existence time upper bound for polynomial-Gaussian initial data**. -/
theorem maximalExistenceTime_le_pksPolyGaussianInitial (n : ℕ) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hM : 8 * π < σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1))) {z₀ : EuclideanSpace ℝ (Fin 2)}
    {T_star : ℝ≥0∞} {sol : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionUpTo (pksPolyGaussianInitial n σ α z₀) T_star sol) :
    T_star.toReal ≤ (4 * α)⁻¹ *
        ((1 / pksThresholdRatio (σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1)))) ^
          (1 / ((n : ℝ) + 1)) - 1)⁻¹ ∧
      T_star ≤ ENNReal.ofReal ((4 * α)⁻¹ *
        ((1 / pksThresholdRatio (σ * π * (n ! : ℝ) * α ^ (-((n : ℝ) + 1)))) ^
          (1 / ((n : ℝ) + 1)) - 1)⁻¹) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksPolyGaussianInitial n σ α z₀ x := by
    rwa [integral_pksPolyGaussianInitial n σ hα z₀]
  have htc := maximalExistenceTime_le_pksCriticalTime hsol hM_gt
  have hup := pksCriticalTime_le_pksPolyGaussianInitial n hσ hα hM z₀
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

end PolyGaussianExample

/-! ### 2. Difference of Two Gaussians Initial Data -/

section DoubleGaussianExample

/-- Difference-of-two-Gaussians initial datum
$n_0(x) := \frac{\sigma}{b - d}(e^{-d\|x - z_0\|^2} - e^{-b\|x - z_0\|^2})$ on $\mathbb{R}^2$. -/
def pksDoubleGaussianInitial (σ d b : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (σ / (b - d)) * (Real.exp (-d * ‖x - z₀‖ ^ 2) - Real.exp (-b * ‖x - z₀‖ ^ 2))

theorem pksDoubleGaussianInitial_def (σ d b : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksDoubleGaussianInitial σ d b z₀ x =
      (σ / (b - d)) * (Real.exp (-d * ‖x - z₀‖ ^ 2) - Real.exp (-b * ‖x - z₀‖ ^ 2)) := by rfl

@[simp, grind =]
theorem pksDoubleGaussianInitial_translate (σ d b : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksDoubleGaussianInitial σ d b z₀ (x + z₀) = pksDoubleGaussianInitial σ d b 0 x := by
  rw [pksDoubleGaussianInitial_def, pksDoubleGaussianInitial_def, add_sub_cancel_right, sub_zero]

/-- Pointwise nonnegativity of `pksDoubleGaussianInitial` when `0 ≤ σ` and `d < b`. -/
theorem pksDoubleGaussianInitial_nonneg {σ d b : ℝ} (hσ : 0 ≤ σ) (hdb : d < b)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pksDoubleGaussianInitial σ d b z₀ x := by
  rw [pksDoubleGaussianInitial_def]
  exact mul_nonneg (div_nonneg hσ (sub_pos.mpr hdb).le)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x - z₀‖])))

/-- Almost-everywhere nonnegativity of `pksDoubleGaussianInitial` when `0 ≤ σ` and `d < b`. -/
theorem pksDoubleGaussianInitial_ae_nonneg {σ d b : ℝ} (hσ : 0 ≤ σ) (hdb : d < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ᵐ[volume] pksDoubleGaussianInitial σ d b z₀ :=
  ae_of_all _ (pksDoubleGaussianInitial_nonneg hσ hdb z₀)

/-- Integrability of `pksDoubleGaussianInitial σ d b z₀` on `ℝ²` for `0 < d`, `0 < b`. -/
theorem integrable_pksDoubleGaussianInitial (σ : ℝ) {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : Integrable (pksDoubleGaussianInitial σ d b z₀) := by
  have heq : pksDoubleGaussianInitial σ d b z₀ =
      fun x ↦ (σ / (b - d)) * (pksPolyGaussianInitial 0 1 d z₀ x -
        pksPolyGaussianInitial 0 1 b z₀ x) := by
    ext x; simp [pksDoubleGaussianInitial_def, pksPolyGaussianInitial_def]
  rw [heq]
  exact ((integrable_pksPolyGaussianInitial 0 1 hd z₀).sub
    (integrable_pksPolyGaussianInitial 0 1 hb z₀)).const_mul _

/-- Exact total mass of a difference-of-two-Gaussians initial datum:
`∫ x, pksDoubleGaussianInitial σ d b z₀ x = π * σ / (d * b)` for `0 < d < b`. -/
theorem integral_pksDoubleGaussianInitial (σ : ℝ) {d b : ℝ} (hd : 0 < d) (hdb : d < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x = π * σ / (d * b) := by
  have hb : 0 < b := hd.trans hdb
  have heq : pksDoubleGaussianInitial σ d b z₀ =
      fun x ↦ (σ / (b - d)) * (pksPolyGaussianInitial 0 1 d z₀ x -
        pksPolyGaussianInitial 0 1 b z₀ x) := by
    ext x; simp [pksDoubleGaussianInitial_def, pksPolyGaussianInitial_def]
  rw [heq, integral_const_mul, integral_sub (integrable_pksPolyGaussianInitial 0 1 hd z₀)
    (integrable_pksPolyGaussianInitial 0 1 hb z₀),
    integral_pksPolyGaussianInitial 0 1 hd z₀, integral_pksPolyGaussianInitial 0 1 hb z₀]
  norm_num [Nat.factorial]; rw [Real.rpow_neg_one, Real.rpow_neg_one]
  have hdne : d ≠ 0 := hd.ne'; have hbne : b ≠ 0 := hb.ne'
  have hbd : b - d ≠ 0 := (sub_pos.mpr hdb).ne'; field_simp

/-- Centered radial symmetry of `pksDoubleGaussianInitial σ d b z₀` around `z₀`. -/
theorem isRadiallySymmetricAt_pksDoubleGaussianInitial (σ d b : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt (pksDoubleGaussianInitial σ d b z₀) z₀ := by
  rw [isRadiallySymmetricAt_iff]; intro x y hxy
  rw [pksDoubleGaussianInitial_translate, pksDoubleGaussianInitial_translate,
    pksDoubleGaussianInitial_def, pksDoubleGaussianInitial_def, sub_zero, sub_zero, hxy]

/-- Exact center heat weight of `pksDoubleGaussianInitial σ d b z₀` for `0 < d < b` and `0 < s`. -/
theorem pksHeatWeight_pksDoubleGaussianInitial_center (σ : ℝ) {d b : ℝ} (hd : 0 < d) (hdb : d < b)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight (pksDoubleGaussianInitial σ d b z₀) z₀ s =
      π * σ / ((d + (4 * s)⁻¹) * (b + (4 * s)⁻¹)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) * pksDoubleGaussianInitial σ d b z₀ x) =
      pksDoubleGaussianInitial σ (d + (4 * s)⁻¹) (b + (4 * s)⁻¹) z₀ := by
    ext x; rw [pksDoubleGaussianInitial_def, pksDoubleGaussianInitial_def]
    rw [show σ / ((b + (4 * s)⁻¹) - (d + (4 * s)⁻¹)) = σ / (b - d) by ring_nf]
    calc Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) *
          (σ / (b - d) * (Real.exp (-d * ‖x - z₀‖ ^ 2) - Real.exp (-b * ‖x - z₀‖ ^ 2)))
        = (σ / (b - d)) * (Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) * Real.exp (-d * ‖x - z₀‖ ^ 2) -
            Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) * Real.exp (-b * ‖x - z₀‖ ^ 2)) := by ring
      _ = (σ / (b - d)) * (Real.exp (-(d + (4 * s)⁻¹) * ‖x - z₀‖ ^ 2) -
            Real.exp (-(b + (4 * s)⁻¹) * ‖x - z₀‖ ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2 <;> [congr 1; congr 1] <;> ring
  rw [pksHeatWeight_def, heq, integral_pksDoubleGaussianInitial σ (by positivity)
    (by linarith : d + (4 * s)⁻¹ < b + (4 * s)⁻¹) z₀]

/-- **Critical-time upper bound for difference-of-two-Gaussians initial data:** for `0 < σ`,
`0 < d < b`, and `8 * d * b < σ`,
`pksCriticalTime (pksDoubleGaussianInitial σ d b z₀) ≤ (2 * (√((b - d)^2 + 4bd/a) - (b + d)))⁻¹`. -/
theorem pksCriticalTime_le_pksDoubleGaussianInitial {σ d b : ℝ} (hσ : 0 < σ) (hd : 0 < d)
    (hdb : d < b) (hM : 8 * d * b < σ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDoubleGaussianInitial σ d b z₀) ≤
      (2 * (Real.sqrt ((b - d) ^ 2 + 4 * b * d / pksThresholdRatio (π * σ / (d * b))) -
        (b + d)))⁻¹ := by
  have hb : 0 < b := hd.trans hdb
  have hn₀_int := integrable_pksDoubleGaussianInitial σ hd hb z₀
  have hn₀_nn := pksDoubleGaussianInitial_ae_nonneg hσ.le hdb z₀
  have hmass := integral_pksDoubleGaussianInitial σ hd hdb z₀
  have hM_pi : 8 * π < π * σ / (d * b) := by
    rw [lt_div_iff₀ (mul_pos hd hb)]; nlinarith [pi_pos]
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x := by
    rwa [hmass]
  set M := π * σ / (d * b); set a := pksThresholdRatio M
  have ha0 := pksThresholdRatio_pos hM_pi; have ha1 := pksThresholdRatio_lt_one hM_pi
  set D := (b - d) ^ 2 + 4 * b * d / a
  have hD_gt : (b + d) ^ 2 < D := by
    dsimp only [D]
    have h4 : 4 * b * d < 4 * b * d / a :=
      (lt_div_iff₀ ha0).mpr (by nlinarith [mul_pos hb hd, ha1])
    linarith [show (b + d) ^ 2 = (b - d) ^ 2 + 4 * b * d by ring]
  have hsqrt_gt : b + d < Real.sqrt D := by
    simpa only [Real.sqrt_sq (by linarith : 0 ≤ b + d)] using
      Real.sqrt_lt_sqrt (sq_nonneg (b + d)) hD_gt
  set s₀ : ℝ := (2 * (Real.sqrt D - (b + d)))⁻¹
  have hs₀ : 0 < s₀ := inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hsqrt_gt))
  set v : ℝ := (4 * s₀)⁻¹
  have hv_eq : v = (Real.sqrt D - (b + d)) / 2 := by
    dsimp only [v, s₀]; have hsub : Real.sqrt D - (b + d) ≠ 0 := (sub_pos.mpr hsqrt_gt).ne'
    field_simp; ring
  have hquad : (d + v) * (b + v) = d * b / a := by
    rw [hv_eq, show (d + (Real.sqrt D - (b + d)) / 2) * (b + (Real.sqrt D - (b + d)) / 2) =
      (Real.sqrt D ^ 2 - (b - d) ^ 2) / 4 by ring, Real.sq_sqrt (by positivity)]
    dsimp only [D]; ring
  have hhw : pksHeatWeight (pksDoubleGaussianInitial σ d b z₀) z₀ s₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x) := by
    rw [pksHeatWeight_pksDoubleGaussianInitial_center σ hd hdb z₀ hs₀]
    change π * σ / ((d + v) * (b + v)) = _
    rw [hquad, hmass]
    have hMne : M ≠ 0 := (by linarith [pi_pos] : 0 < M).ne'; have hane : a ≠ 0 := ha0.ne'
    have hdne : d ≠ 0 := hd.ne'; have hbne : b ≠ 0 := hb.ne'
    calc π * σ / (d * b / a) = a * M := by dsimp only [M]; field_simp
      _ = pksThresholdMass M := by
          dsimp only [a]; rw [pksThresholdRatio_eq_div hMne, div_mul_cancel₀ _ hMne]
  exact (pksCriticalTime_le_at hn₀_int hn₀_nn hM_gt z₀).trans_eq
    (pksCriticalTimeAt_eq_of_heatWeight_eq hn₀_int hn₀_nn hM_gt hs₀ hhw)

/-- **Maximal existence time upper bound for difference-of-two-Gaussians initial data**. -/
theorem maximalExistenceTime_le_pksDoubleGaussianInitial {σ d b : ℝ} (hσ : 0 < σ) (hd : 0 < d)
    (hdb : d < b) (hM : 8 * d * b < σ) {z₀ : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ≥0∞}
    {sol : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionUpTo (pksDoubleGaussianInitial σ d b z₀) T_star sol) :
    T_star.toReal ≤ (2 * (Real.sqrt ((b - d) ^ 2 +
        4 * b * d / pksThresholdRatio (π * σ / (d * b))) - (b + d)))⁻¹ ∧
      T_star ≤ ENNReal.ofReal (2 * (Real.sqrt ((b - d) ^ 2 +
        4 * b * d / pksThresholdRatio (π * σ / (d * b))) - (b + d)))⁻¹ := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x := by
    rw [integral_pksDoubleGaussianInitial σ hd hdb z₀, lt_div_iff₀ (mul_pos hd (hd.trans hdb))]
    nlinarith [pi_pos]
  have htc := maximalExistenceTime_le_pksCriticalTime hsol hM_gt
  have hup := pksCriticalTime_le_pksDoubleGaussianInitial hσ hd hdb hM z₀
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

/-- Centered second-moment integrability for `pksDoubleGaussianInitial σ d b z₀`. -/
theorem integrable_norm_sub_sq_mul_pksDoubleGaussianInitial (σ : ℝ) {d b : ℝ} (hd : 0 < d)
    (hb : 0 < b) (z₀ w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - w‖ ^ 2 * pksDoubleGaussianInitial σ d b z₀ x) := by
  have hpoly (α : ℝ) (hα : 0 < α) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x - w‖ ^ 2 * pksPolyGaussianInitial 0 1 α z₀ x) := by
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        2 * pksPolyGaussianInitial 1 1 α z₀ x +
          2 * ‖z₀ - w‖ ^ 2 * pksPolyGaussianInitial 0 1 α z₀ x) :=
      ((integrable_pksPolyGaussianInitial 1 1 hα z₀).const_mul 2).add
        ((integrable_pksPolyGaussianInitial 0 1 hα z₀).const_mul _)
    refine hdom.mono' (((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable.mul
        (integrable_pksPolyGaussianInitial 0 1 hα z₀).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ pksPolyGaussianInitial 0 1 α z₀ x :=
      pksPolyGaussianInitial_nonneg 0 zero_le_one α z₀ x
    have hsq : ‖x - w‖ ^ 2 ≤ 2 * ‖x - z₀‖ ^ 2 + 2 * ‖z₀ - w‖ ^ 2 := by
      have htri : ‖x - w‖ ≤ ‖x - z₀‖ + ‖z₀ - w‖ := norm_sub_le_norm_sub_add_norm_sub x z₀ w
      have h0 : 0 ≤ ‖x - w‖ := norm_nonneg _
      nlinarith [h0, sq_nonneg (‖x - z₀‖ - ‖z₀ - w‖)]
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnn]
    calc ‖x - w‖ ^ 2 * pksPolyGaussianInitial 0 1 α z₀ x
        ≤ (2 * ‖x - z₀‖ ^ 2 + 2 * ‖z₀ - w‖ ^ 2) * pksPolyGaussianInitial 0 1 α z₀ x :=
          mul_le_mul_of_nonneg_right hsq hnn
      _ = 2 * pksPolyGaussianInitial 1 1 α z₀ x +
          2 * ‖z₀ - w‖ ^ 2 * pksPolyGaussianInitial 0 1 α z₀ x := by
          simp only [pksPolyGaussianInitial_def, mul_zero, pow_zero, one_mul, mul_one]; ring
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - w‖ ^ 2 * pksDoubleGaussianInitial σ d b z₀ x) =
      fun x ↦ (σ / (b - d)) * (‖x - w‖ ^ 2 * pksPolyGaussianInitial 0 1 d z₀ x -
        ‖x - w‖ ^ 2 * pksPolyGaussianInitial 0 1 b z₀ x) := by
    ext x; simp [pksDoubleGaussianInitial_def, pksPolyGaussianInitial_def]; ring
  rw [heq]
  exact ((hpoly d hd).sub (hpoly b hb)).const_mul _

/-- Normalized barycenter of `pksDoubleGaussianInitial σ d b z₀` equals `z₀` for `σ ≠ 0` and
`0 < d < b`. -/
theorem pksVirialBarycenter_pksDoubleGaussianInitial {σ d b : ℝ} (hσ : σ ≠ 0) (hd : 0 < d)
    (hdb : d < b) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksVirialBarycenter (pksDoubleGaussianInitial σ d b z₀) = z₀ := by
  have hb : 0 < b := hd.trans hdb
  have hn₀_int := integrable_pksDoubleGaussianInitial σ hd hb z₀
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ (2 : ℝ) * pksDoubleGaussianInitial σ d b z₀ x) := by
    simpa only [sub_zero, Real.rpow_two] using
      integrable_norm_sub_sq_mul_pksDoubleGaussianInitial σ hd hb z₀ 0
  have hM : ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x ≠ 0 := by
    rw [integral_pksDoubleGaussianInitial σ hd hdb z₀]
    exact div_ne_zero (mul_ne_zero pi_ne_zero hσ) (mul_ne_zero hd.ne' hb.ne')
  exact pksVirialBarycenter_eq_of_isRadiallySymmetricAt hn₀_int hM
    (integrable_smul_of_rpow hn₀_int (by norm_num : (1 : ℝ) ≤ 2) h2_int)
    (isRadiallySymmetricAt_pksDoubleGaussianInitial σ d b z₀)

/-- Exact $2$-variance of a difference-of-two-Gaussians initial datum:
`pksBetaVariance (pksDoubleGaussianInitial σ d b z₀) 2 = (b + d) / (b * d)` for `σ ≠ 0` and
`0 < d < b`. -/
theorem pksBetaVariance_two_pksDoubleGaussianInitial {σ d b : ℝ} (hσ : σ ≠ 0) (hd : 0 < d)
    (hdb : d < b) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksBetaVariance (pksDoubleGaussianInitial σ d b z₀) 2 = (b + d) / (b * d) := by
  have hb : 0 < b := hd.trans hdb
  rw [pksBetaVariance_two, pksVirialBarycenter_pksDoubleGaussianInitial hσ hd hdb z₀,
    integral_pksDoubleGaussianInitial σ hd hdb z₀]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x - z₀‖ ^ 2 * pksDoubleGaussianInitial σ d b z₀ x) =
      fun x ↦ (σ / (b - d)) * (pksPolyGaussianInitial 1 1 d z₀ x -
        pksPolyGaussianInitial 1 1 b z₀ x) := by
    ext x; simp [pksDoubleGaussianInitial_def, pksPolyGaussianInitial_def]; ring
  rw [heq, integral_const_mul, integral_sub (integrable_pksPolyGaussianInitial 1 1 hd z₀)
    (integrable_pksPolyGaussianInitial 1 1 hb z₀),
    integral_pksPolyGaussianInitial 1 1 hd z₀, integral_pksPolyGaussianInitial 1 1 hb z₀]
  norm_num [Nat.factorial]
  have hpi : π ≠ 0 := pi_ne_zero; have hdne : d ≠ 0 := hd.ne'; have hbne : b ≠ 0 := hb.ne'
  have hbd : b - d ≠ 0 := (sub_pos.mpr hdb).ne'; field_simp; ring

/-- Exact variance upper bound `T^*_{c_4}` for `pksDoubleGaussianInitial σ d b z₀`. -/
theorem pksUpperBoundFour_pksDoubleGaussianInitial_eq {σ d b : ℝ} (hσ : σ ≠ 0) (hd : 0 < d)
    (hdb : d < b) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundFour (pksDoubleGaussianInitial σ d b z₀) =
      ((b + d) / (b * d)) / (4 * Real.log (1 + (π * σ / (d * b) - 8 * π) /
        (2 * (π * σ / (d * b))))) := by
  rw [pksUpperBoundFour_def, pksBetaVariance_two_pksDoubleGaussianInitial hσ hd hdb z₀,
    integral_pksDoubleGaussianInitial σ hd hdb z₀]

/-- **Variance critical-time bound for difference-of-two-Gaussians initial data:** for `0 < σ`,
`0 < d < b`, and `8 * d * b < σ`,
`pksCriticalTime (pksDoubleGaussianInitial σ d b z₀) ≤ ((b + d)/(bd)) / (4 ln(1 + (M-8π)/(2M)))`. -/
theorem pksCriticalTime_le_pksUpperBoundFour_pksDoubleGaussianInitial {σ d b : ℝ} (hσ : 0 < σ)
    (hd : 0 < d) (hdb : d < b) (hM : 8 * d * b < σ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDoubleGaussianInitial σ d b z₀) ≤
      ((b + d) / (b * d)) / (4 * Real.log (1 + (π * σ / (d * b) - 8 * π) /
        (2 * (π * σ / (d * b))))) := by
  have hb : 0 < b := hd.trans hdb
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x := by
    rw [integral_pksDoubleGaussianInitial σ hd hdb z₀, lt_div_iff₀ (mul_pos hd hb)]
    nlinarith [pi_pos]
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ 2 * pksDoubleGaussianInitial σ d b z₀ x) := by
    simpa only [sub_zero] using
      integrable_norm_sub_sq_mul_pksDoubleGaussianInitial σ hd hb z₀ 0
  rw [← pksUpperBoundFour_pksDoubleGaussianInitial_eq hσ.ne' hd hdb z₀]
  exact pksCriticalTime_le_pksUpperBoundFour (integrable_pksDoubleGaussianInitial σ hd hb z₀)
    (pksDoubleGaussianInitial_ae_nonneg hσ.le hdb z₀) hM_gt h2_int

/-- **Variance maximal existence time bound for difference-of-two-Gaussians initial data**. -/
theorem maximalExistenceTime_le_pksUpperBoundFour_pksDoubleGaussianInitial {σ d b : ℝ}
    (hσ : 0 < σ) (hd : 0 < d) (hdb : d < b) (hM : 8 * d * b < σ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ≥0∞} {sol : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionUpTo (pksDoubleGaussianInitial σ d b z₀) T_star sol) :
    T_star.toReal ≤ ((b + d) / (b * d)) / (4 * Real.log (1 + (π * σ / (d * b) - 8 * π) /
        (2 * (π * σ / (d * b))))) ∧
      T_star ≤ ENNReal.ofReal (((b + d) / (b * d)) /
        (4 * Real.log (1 + (π * σ / (d * b) - 8 * π) / (2 * (π * σ / (d * b)))))) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDoubleGaussianInitial σ d b z₀ x := by
    rw [integral_pksDoubleGaussianInitial σ hd hdb z₀, lt_div_iff₀ (mul_pos hd (hd.trans hdb))]
    nlinarith [pi_pos]
  have htc := maximalExistenceTime_le_pksCriticalTime hsol hM_gt
  have hup := pksCriticalTime_le_pksUpperBoundFour_pksDoubleGaussianInitial hσ hd hdb hM z₀
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

end DoubleGaussianExample

/-! ### 3. Disk Variance Improvement -/

section DiskVarianceImprovement

/-- Exact variance upper bound `T^*_{c_4}` for a disk initial datum. -/
theorem pksUpperBoundFour_pksDiskInitial_eq {σ R : ℝ} (hσ : σ ≠ 0) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundFour (pksDiskInitial σ R z₀) =
      2⁻¹ * R ^ 2 / (4 * Real.log (1 + (π * σ * R ^ 2 - 8 * π) / (2 * (π * σ * R ^ 2)))) := by
  rw [pksUpperBoundFour_def, pksBetaVariance_two_pksDiskInitial hσ hR z₀,
    integral_pksDiskInitial σ hR.le z₀]
  ring

/-- **Improved variance critical-time bound for disk initial data** via `T^*_{c_4}`. -/
theorem pksCriticalTime_le_pksUpperBoundFour_pksDiskInitial {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDiskInitial σ R z₀) ≤ pksUpperBoundFour (pksDiskInitial σ R z₀) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x := by
    rw [integral_pksDiskInitial σ hR.le z₀]; nlinarith [pi_pos]
  exact pksCriticalTime_le_pksUpperBoundFour (integrable_pksDiskInitial σ R z₀)
    (pksDiskInitial_ae_nonneg hσ.le R z₀) hM_gt
    (by simpa only [sub_zero] using integrable_norm_sub_sq_mul_pksDiskInitial σ R z₀ 0)

/-- **Improved variance maximal existence time bound for disk initial data** via `T^*_{c_4}`. -/
theorem maximalExistenceTime_le_pksUpperBoundFour_pksDiskInitial {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (hM : 8 < σ * R ^ 2) {z₀ : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ≥0∞}
    {sol : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsNonnegTwoDPKSMildSolutionUpTo (pksDiskInitial σ R z₀) T_star sol) :
    T_star.toReal ≤ pksUpperBoundFour (pksDiskInitial σ R z₀) ∧
      T_star ≤ ENNReal.ofReal (pksUpperBoundFour (pksDiskInitial σ R z₀)) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x := by
    rw [integral_pksDiskInitial σ hR.le z₀]; nlinarith [pi_pos]
  have htc := maximalExistenceTime_le_pksCriticalTime hsol hM_gt
  have hup := pksCriticalTime_le_pksUpperBoundFour_pksDiskInitial hσ hR hM z₀
  exact ⟨htc.1.trans hup, htc.2.trans (ENNReal.ofReal_le_ofReal hup)⟩

/-- **Strict improvement by half over `T^*_{c_3}`** for disk initial data. -/
theorem pksUpperBoundFour_lt_pksUpperBoundThree_pksDiskInitial {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksUpperBoundFour (pksDiskInitial σ R z₀) =
        (1 / 2 : ℝ) *
          pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) ∧
      pksUpperBoundFour (pksDiskInitial σ R z₀) <
        pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) := by
  have h4 : pksUpperBoundFour (pksDiskInitial σ R z₀) =
      (1 / 2 : ℝ) *
        pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R)) (π * σ * R ^ 2) := by
    rw [pksUpperBoundFour_pksDiskInitial_eq hσ.ne' hR z₀,
      pksUpperBoundThree_pksDiskInitial_eq σ hR.le z₀]
    ring
  have h3_pos : 0 < pksUpperBoundThree (pksMinEnclosingRadius (Metric.closedBall z₀ R))
      (π * σ * R ^ 2) := by
    rw [pksUpperBoundThree_pksDiskInitial_eq σ hR.le z₀]
    exact div_pos (sq_pos_of_pos hR)
      (mul_pos (by norm_num) (log_inv_pksThresholdRatio_pos (by nlinarith [pi_pos])))
  exact ⟨h4, by linarith⟩

end DiskVarianceImprovement

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness** on the concrete supercritical disk initial datum
`n₀ := pksDiskInitial 16 1 0` (`σ = 16`, `R = 1`, `z₀ = 0`, mass `M = 16π > 8π`): jointly verifies
`Integrable n₀`, `0 ≤ᵐ[volume] n₀`, `∫ n₀ = 16 * π > 8 * π`, finite second moment, existence of
a maximal nonnegative mild solution `(T_star, n)` with `T_star < ⊤`, and
`T_star.toReal ≤ T^*_c(n₀) ≤ T^*_{c_4}(n₀) < T^*_{c_3}(R_0(closedBall 0 1), 16π)`. -/
theorem joint_nonvacuity_disk_witness :
    let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := pksDiskInitial 16 1 0
    Integrable n₀ ∧
      0 ≤ᵐ[volume] n₀ ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x = 16 * π ∧
      8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * n₀ x) ∧
      ∃ (T_star : ℝ≥0∞) (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
        IsMaximalTwoDPKSMildSolution n₀ T_star n ∧
        T_star < ⊤ ∧
        T_star.toReal ≤ pksCriticalTime n₀ ∧
        pksCriticalTime n₀ ≤ pksUpperBoundFour n₀ ∧
        pksUpperBoundFour n₀ <
          pksUpperBoundThree
            (pksMinEnclosingRadius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
            (16 * π) := by
  intro n₀
  have hσ : (0 : ℝ) < 16 := by norm_num
  have hR : (0 : ℝ) < 1 := by norm_num
  have h8 : (8 : ℝ) < 16 * 1 ^ 2 := by norm_num
  have hn₀_int : Integrable n₀ := integrable_pksDiskInitial 16 1 0
  have hn₀_nn : 0 ≤ᵐ[volume] n₀ := pksDiskInitial_ae_nonneg hσ.le 1 0
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x = 16 * π := by
    simpa only [mul_one, one_pow, mul_comm π 16] using integral_pksDiskInitial 16 hR.le 0
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
    rw [hmass]; linarith [pi_pos]
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * n₀ x) := by
    simpa only [sub_zero] using integrable_norm_sub_sq_mul_pksDiskInitial 16 1 0 0
  obtain ⟨T_star, n, hmax, hglob⟩ := exists_maximalTwoDPKSMildSolution_dichotomy hn₀_int hn₀_nn
  have hT_lt : T_star < ⊤ := pks_maximalExistenceTime_lt_top hmax.1 hM_gt
  have hT_le := (maximalExistenceTime_le_pksCriticalTime hmax.1 hM_gt).1
  have h4 := pksCriticalTime_le_pksUpperBoundFour_pksDiskInitial hσ hR h8 0
  have h3 := (pksUpperBoundFour_lt_pksUpperBoundThree_pksDiskInitial hσ hR h8 0).2
  norm_num [mul_comm π 16] at h3
  exact ⟨hn₀_int, hn₀_nn, hmass, hM_gt, h2_int,
    ⟨T_star, n, hmax, hT_lt, hT_le, h4, h3⟩⟩

end NonVacuityWitness

end Papers.arxiv_2306_07076

end
