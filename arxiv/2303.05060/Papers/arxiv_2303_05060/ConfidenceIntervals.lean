module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gladwin James V., Thomas Xavier, Nicy
   Sebastian, "Stress-strength reliability estimation for type-1 pathway generated exponential
   distribution with applications to AIDS incubation time", arXiv:2303.05060 (v1),
   https://arxiv.org/abs/2303.05060v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05060.Information
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Probability.Quantile

/-!
# Asymptotic and Parametric Bootstrap Confidence Intervals for R

Formalizes Sections 3.2 and 3.3 of James, Xavier, and Sebastian on interval estimation for the
stress-strength reliability $R = P(X > Y)$:
- the gradient vector $G = \nabla R$ with exact partial derivatives with respect to
  $(\eta_1, \eta_2, q)$ (and zero derivatives with respect to $a, \delta, \lambda$);
- the delta-method asymptotic variance $\widehat{\mathrm{Var}}(\hat{R}) = G^T I^{-1} G$, the
  $100(1-\gamma)\%$ asymptotic confidence interval
  $\hat{R} \pm Z_{\gamma/2}\sqrt{\widehat{\mathrm{Var}}(\hat{R})}$,
  and the Gaussian pivot approximation law;
- the percentile bootstrap (`Boot-p`) and studentized bootstrap (`Boot-t`) $100(1-\gamma)\%$
  confidence intervals defined via `MeasureTheory.Measure.quantile`, together with endpoint
  ordering and studentized pivot equivalence.

## Main declarations

- `Papers.arxiv_2303_05060.pge1StressStrengthGrad`, `hasDerivAt_pge1StressStrength_eta1`,
  `hasDerivAt_pge1StressStrength_eta2`, `hasDerivAt_pge1StressStrength_q`: gradient of
  `pge1StressStrength` with exact partial derivative theorems.
- `Papers.arxiv_2303_05060.pge1DeltaVar`, `pge1AsympCI`, `pge1AsympCI_fst_le_snd`,
  `mem_Icc_pge1AsympCI_iff`, `hasLaw_pge1AsympApprox`: delta-method variance, asymptotic
  confidence interval, and normal pivot law.
- `Papers.arxiv_2303_05060.pge1BootPCI`, `pge1BootPCI_fst_le_snd`, `pge1BootTStat`,
  `pge1BootTCI`, `pge1BootTCI_fst_le_snd`, `mem_Icc_pge1BootTCI_iff`: parametric bootstrap
  confidence intervals (`Boot-p` and `Boot-t`).

## Source correspondence

Compiled from `TPE.tex` (`arXiv:2303.05060v1`), Sections 3.2
(lines 268–279) and 3.3 (lines 280–304).

## Formalization Notes

In `TPE.tex` (`arXiv:2303.05060v1`), line 272 prints $\partial R / \partial q =
(\eta_1 - \eta_2)/(\eta_1 + \eta_2 + 2(1-q))^2$ with opposite sign; differentiating
$R = (\eta_2 + 1 - q)/(\eta_1 + \eta_2 + 2(1-q))$ with respect to $q$ yields
$(\eta_2 - \eta_1)/(\eta_1 + \eta_2 + 2(1-q))^2$, as proved in
`hasDerivAt_pge1StressStrength_q`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2303_05060

/-! ### Section 3.2: Gradient of `R`, Delta-Method Variance, and Asymptotic CI -/

private lemma hasDerivAt_var (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x

/-- Gradient vector `G = (∂R/∂a, ∂R/∂δ, ∂R/∂η₁, ∂R/∂η₂, ∂R/∂lam, ∂R/∂q)` of `pge1StressStrength`. -/
noncomputable def pge1StressStrengthGrad (η₁ η₂ q : ℝ) : Fin 6 → ℝ :=
  ![0, 0, -(η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2,
    (η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2, 0,
    (η₂ - η₁) / (η₁ + η₂ + 2 * (1 - q)) ^ 2]

/-- Evaluation formula for `pge1StressStrengthGrad`. -/
@[simp]
theorem pge1StressStrengthGrad_apply (η₁ η₂ q : ℝ) :
    pge1StressStrengthGrad η₁ η₂ q =
      ![0, 0, -(η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2,
        (η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2, 0,
        (η₂ - η₁) / (η₁ + η₂ + 2 * (1 - q)) ^ 2] := by rfl

/-- Partial derivative `∂R / ∂η₁` of `pge1StressStrength`. -/
theorem hasDerivAt_pge1StressStrength_eta1 {η₁ η₂ q : ℝ}
    (hden : η₁ + η₂ + 2 * (1 - q) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ pge1StressStrength t η₂ q)
      (-(η₂ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2) η₁ := by
  simp only [pge1StressStrength_apply]
  have hd := ((hasDerivAt_var η₁).add_const η₂).add_const (2 * (1 - q))
  refine ((hasDerivAt_const η₁ (η₂ + 1 - q)).fun_div hd hden).congr_deriv ?_; ring

/-- Partial derivative `∂R / ∂η₂` of `pge1StressStrength`. -/
theorem hasDerivAt_pge1StressStrength_eta2 {η₁ η₂ q : ℝ}
    (hden : η₁ + η₂ + 2 * (1 - q) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ pge1StressStrength η₁ t q)
      ((η₁ + 1 - q) / (η₁ + η₂ + 2 * (1 - q)) ^ 2) η₂ := by
  simp only [pge1StressStrength_apply]
  have hnum := ((hasDerivAt_var η₂).add_const 1).sub_const q
  have hd := ((hasDerivAt_var η₂).const_add η₁).add_const (2 * (1 - q))
  refine (hnum.fun_div hd hden).congr_deriv ?_; ring

/-- Partial derivative `∂R / ∂q` of `pge1StressStrength`. -/
theorem hasDerivAt_pge1StressStrength_q {η₁ η₂ q : ℝ}
    (hden : η₁ + η₂ + 2 * (1 - q) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ pge1StressStrength η₁ η₂ t)
      ((η₂ - η₁) / (η₁ + η₂ + 2 * (1 - q)) ^ 2) q := by
  simp only [pge1StressStrength_apply]
  have hnum := (hasDerivAt_var q).const_sub (η₂ + 1)
  have hd := (((hasDerivAt_var q).const_sub 1).const_mul 2).const_add (η₁ + η₂)
  refine (hnum.fun_div hd hden).congr_deriv ?_; ring

/-- Delta-method variance approximation `G^T I⁻¹ G` for `R̂`. -/
noncomputable def pge1DeltaVar (invInfo : Matrix (Fin 6) (Fin 6) ℝ) (η₁ η₂ q : ℝ) : ℝ :=
  star (pge1StressStrengthGrad η₁ η₂ q) ⬝ᵥ (invInfo *ᵥ pge1StressStrengthGrad η₁ η₂ q)

/-- Evaluation formula for `pge1DeltaVar`. -/
@[simp]
theorem pge1DeltaVar_apply (invInfo : Matrix (Fin 6) (Fin 6) ℝ) (η₁ η₂ q : ℝ) :
    pge1DeltaVar invInfo η₁ η₂ q =
      star (pge1StressStrengthGrad η₁ η₂ q) ⬝ᵥ (invInfo *ᵥ pge1StressStrengthGrad η₁ η₂ q) := by
  rfl

/-- Asymptotic `100(1 - γ)%` confidence interval `R̂ ± z_{γ/2} √(Var(R̂))` for `R`. -/
noncomputable def pge1AsympCI (rHat varHat zHalf : ℝ) : ℝ × ℝ :=
  (rHat - zHalf * Real.sqrt varHat, rHat + zHalf * Real.sqrt varHat)

/-- Evaluation formula for `pge1AsympCI`. -/
@[simp]
theorem pge1AsympCI_apply (rHat varHat zHalf : ℝ) :
    pge1AsympCI rHat varHat zHalf =
      (rHat - zHalf * Real.sqrt varHat, rHat + zHalf * Real.sqrt varHat) := by rfl

/-- Endpoint ordering of `pge1AsympCI` when `0 ≤ zHalf`. -/
theorem pge1AsympCI_fst_le_snd (rHat varHat : ℝ) {zHalf : ℝ} (hz : 0 ≤ zHalf) :
    (pge1AsympCI rHat varHat zHalf).1 ≤ (pge1AsympCI rHat varHat zHalf).2 := by
  rw [pge1AsympCI_apply]
  have hs : 0 ≤ zHalf * Real.sqrt varHat := mul_nonneg hz (Real.sqrt_nonneg _)
  linarith

/-- Membership of `r` in `pge1AsympCI` is equivalent to `|(rHat - r) / √varHat| ≤ zHalf`. -/
theorem mem_Icc_pge1AsympCI_iff {r rHat varHat zHalf : ℝ} (hvar : 0 < varHat) :
    r ∈ Set.Icc (pge1AsympCI rHat varHat zHalf).1 (pge1AsympCI rHat varHat zHalf).2 ↔
      |(rHat - r) / Real.sqrt varHat| ≤ zHalf := by
  have hs : 0 < Real.sqrt varHat := Real.sqrt_pos.mpr hvar
  rw [Set.mem_Icc, pge1AsympCI_apply, abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Normal approximation law: scaling a standard normal pivot `Z ~ N(0, 1)` by `√varHat` and
centering at `r` yields `N(r, varHat)`. -/
theorem hasLaw_pge1AsympApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {r varHat : ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (hvar : 0 ≤ varHat) :
    HasLaw (fun ω ↦ r + Real.sqrt varHat * Z ω) (gaussianReal r ⟨varHat, hvar⟩) P := by
  have h1 := ProbabilityTheory.gaussianReal_const_mul hZ (Real.sqrt varHat)
  have h2 := ProbabilityTheory.gaussianReal_const_add h1 r
  rw [mul_zero, zero_add, mul_one] at h2
  rwa [show (⟨varHat, hvar⟩ : ℝ≥0) = ⟨Real.sqrt varHat ^ 2, sq_nonneg _⟩ from
    NNReal.eq (Real.sq_sqrt hvar).symm]

/-! ### Section 3.3: Parametric Bootstrap Confidence Intervals (`Boot-p` and `Boot-t`) -/

/-- Percentile bootstrap (`Boot-p`) `100(1 - γ)%` confidence interval
`(H₁⁻¹(γ / 2), H₁⁻¹(1 - γ / 2))` built from `MeasureTheory.Measure.quantile`. -/
noncomputable def pge1BootPCI (bootRDist : Measure ℝ) (γ : ℝ) : ℝ × ℝ :=
  (bootRDist.quantile (γ / 2), bootRDist.quantile (1 - γ / 2))

/-- Evaluation formula for `pge1BootPCI`. -/
@[simp]
theorem pge1BootPCI_apply (bootRDist : Measure ℝ) (γ : ℝ) :
    pge1BootPCI bootRDist γ = (bootRDist.quantile (γ / 2), bootRDist.quantile (1 - γ / 2)) := by
  rfl

/-- Endpoint ordering of the percentile bootstrap interval `pge1BootPCI` for `0 < γ ≤ 1`. -/
theorem pge1BootPCI_fst_le_snd (bootRDist : Measure ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (pge1BootPCI bootRDist γ).1 ≤ (pge1BootPCI bootRDist γ).2 := by
  rw [pge1BootPCI_apply]
  exact (bootRDist.quantile_le_iff (by linarith) (by linarith)).mpr
    ((by linarith : γ / 2 ≤ 1 - γ / 2).trans (bootRDist.le_cdf_quantile (by linarith)))

/-- Bootstrap-`t` studentized statistic `T* = √n (R̂* - R̂) / √Var(R̂*)`. -/
noncomputable def pge1BootTStat (rHat rBoot varBoot : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt n * (rBoot - rHat) / Real.sqrt varBoot

/-- Evaluation formula for `pge1BootTStat`. -/
@[simp]
theorem pge1BootTStat_apply (rHat rBoot varBoot : ℝ) (n : ℕ) :
    pge1BootTStat rHat rBoot varBoot n = Real.sqrt n * (rBoot - rHat) / Real.sqrt varBoot := by
  rfl

/-- Studentized bootstrap (`Boot-t`) `100(1 - γ)%` confidence interval
`(R̂ + H₂⁻¹(γ / 2) √(Var(R̂) / n), R̂ + H₂⁻¹(1 - γ / 2) √(Var(R̂) / n))`. -/
noncomputable def pge1BootTCI (bootTDist : Measure ℝ) (rHat varHat γ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (rHat + bootTDist.quantile (γ / 2) * Real.sqrt (varHat / n),
    rHat + bootTDist.quantile (1 - γ / 2) * Real.sqrt (varHat / n))

/-- Evaluation formula for `pge1BootTCI`. -/
@[simp]
theorem pge1BootTCI_apply (bootTDist : Measure ℝ) (rHat varHat γ : ℝ) (n : ℕ) :
    pge1BootTCI bootTDist rHat varHat γ n =
      (rHat + bootTDist.quantile (γ / 2) * Real.sqrt (varHat / n),
        rHat + bootTDist.quantile (1 - γ / 2) * Real.sqrt (varHat / n)) := by rfl

/-- Endpoint ordering of the studentized bootstrap interval `pge1BootTCI` for `0 < γ ≤ 1`. -/
theorem pge1BootTCI_fst_le_snd (bootTDist : Measure ℝ) (rHat varHat : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (pge1BootTCI bootTDist rHat varHat γ n).1 ≤ (pge1BootTCI bootTDist rHat varHat γ n).2 := by
  rw [pge1BootTCI_apply]
  have hq : bootTDist.quantile (γ / 2) ≤ bootTDist.quantile (1 - γ / 2) :=
    (bootTDist.quantile_le_iff (by linarith) (by linarith)).mpr
      ((by linarith : γ / 2 ≤ 1 - γ / 2).trans (bootTDist.le_cdf_quantile (by linarith)))
  exact add_le_add_right (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)) rHat

/-- Exact algebraic pivot inversion relating `pge1BootTStat` and `pge1BootTCI`. -/
theorem mem_Icc_pge1BootTCI_iff (bootTDist : Measure ℝ) {r rHat varHat γ : ℝ} {n : ℕ}
    (hvar : 0 < varHat) (hn : 1 ≤ n) :
    r ∈ Set.Icc (pge1BootTCI bootTDist rHat varHat γ n).1
        (pge1BootTCI bootTDist rHat varHat γ n).2 ↔
      pge1BootTStat rHat r varHat n ∈
        Set.Icc (bootTDist.quantile (γ / 2)) (bootTDist.quantile (1 - γ / 2)) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsv : 0 < Real.sqrt varHat := Real.sqrt_pos.mpr hvar
  rw [Set.mem_Icc, Set.mem_Icc, pge1BootTCI_apply, pge1BootTStat_apply, Real.sqrt_div hvar.le n,
    le_div_iff₀ hsv, div_le_iff₀ hsv]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · have h1' : bootTDist.quantile (γ / 2) * (Real.sqrt varHat / Real.sqrt n) ≤ r - rHat := by
      linarith
    rw [mul_div_assoc', div_le_iff₀ hsn] at h1'; linarith
  · have h2' : r - rHat ≤ bootTDist.quantile (1 - γ / 2) * (Real.sqrt varHat / Real.sqrt n) := by
      linarith
    rw [mul_div_assoc', le_div_iff₀ hsn] at h2'; linarith
  · have h1' : bootTDist.quantile (γ / 2) * (Real.sqrt varHat / Real.sqrt n) ≤ r - rHat := by
      rw [mul_div_assoc', div_le_iff₀ hsn]; linarith
    linarith
  · have h2' : r - rHat ≤ bootTDist.quantile (1 - γ / 2) * (Real.sqrt varHat / Real.sqrt n) := by
      rw [mul_div_assoc', le_div_iff₀ hsn]; linarith
    linarith

end Papers.arxiv_2303_05060
