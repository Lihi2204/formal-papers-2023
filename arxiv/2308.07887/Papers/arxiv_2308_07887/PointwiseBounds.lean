module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07887.Concentration
public import Papers.arxiv_2308_07887.SpectralFilters

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Pointwise Decomposition, Approximation, and Noise Propagation Bounds

Formalization of the deterministic pointwise error bounds in Section 5 of `arXiv:2308.07887v1`
(*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and Pereverzyev):

1. **Pointwise reproducing decomposition (`eq:pw_beta`, `eq:pw_decom_bound`)**:
   `abs_sub_apply_le_of_kernelSourceCondition` and `abs_beta_sub_genRegEstimator_le_add`.
2. **Pointwise approximation error (`Proposition 5.1`, `prop:pw_appro_bound`)**:
   `pw_approxBar_error_of_opMonotone` (operator monotone index functions with qualification
   `3 / 2`) and `pw_approxBar_error_of_classF` (split index-function class `F(0, c)`).
3. **Pointwise noise propagation error (`Proposition 5.2`, `prop:pw_propa_bound`)**:
   `pw_propagation_error_bound`.

## Main declarations

* `Papers.arxiv_2308_07887.abs_sub_apply_le_of_kernelSourceCondition`
* `Papers.arxiv_2308_07887.abs_beta_sub_genRegEstimator_le_add`
* `Papers.arxiv_2308_07887.pw_approxBar_error_of_opMonotone`
* `Papers.arxiv_2308_07887.pw_approxBar_error_of_classF`
* `Papers.arxiv_2308_07887.pw_propagation_error_bound`

## Source correspondence

`sec_5_pointwise.tex` (`arXiv:2308.07887v1`):
* Lines 4–17:
  `abs_sub_apply_le_of_kernelSourceCondition`, `abs_beta_sub_genRegEstimator_le_add`.
* Lines 20–113 (`\label{prop:pw_appro_bound}`, `Proposition 5.1`):
  `pw_approxBar_error_of_opMonotone`, `pw_approxBar_error_of_classF`.
* Lines 115–134 (`\label{prop:pw_propa_bound}`, `Proposition 5.2`):
  `pw_propagation_error_bound`.

## Formalization Notes

* `Proposition 5.1(2)` (`sec_5_pointwise.tex:21-23, 105`) inherits `ClassFIndexFun`
  (`IsOperatorLipschitzOn`, `ϑ(0) = 0`) from Section 3.2 and uses `‖T_p‖ ≤ κ_0^2 ≤ c` with
  `ψ(κ_0^2)` (see `README.md#formalization-notes` §3).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal CStarAlgebra

namespace Papers.arxiv_2308_07887

/-! ### 1. Pointwise Reproducing Decomposition -/

section PointwiseDecomposition

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Pointwise reproducing bound (`eq:pw_beta`, `sec_5_pointwise.tex:4-7`)**: under the kernel
source condition `K(·, x) = ξ(T_p) v_x` with `‖v_x‖ ≤ c_ker`,
`|f(x) - g(x)| ≤ c_ker * ‖ξ(T_p)(f - g)‖` for all `f, g ∈ H` and `x ∈ X`. -/
theorem abs_sub_apply_le_of_kernelSourceCondition
    {p : Measure X} {c_ker : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ) (f g : H) (x : X) :
    |f x - g x| ≤ c_ker * ‖cfc ξ (popCovOp H p) (f - g)‖ := by
  obtain ⟨v, hv_norm, hk_eq⟩ := hsrc.section_source x
  have hrep : f x - g x = ⟪RKHS.kerFun H x 1, f - g⟫_ℝ := by
    simp [inner_sub_right, RKHS.kerFun_inner]
  have hadj : ⟪cfc ξ (popCovOp H p) v, f - g⟫_ℝ = ⟪v, cfc ξ (popCovOp H p) (f - g)⟫_ℝ := by
    rw [← adjoint_inner_right, (cfc_predicate ξ (popCovOp H p)).adjoint_eq]
  rw [hrep, hk_eq, hadj]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _))

/-- **Pointwise approximation-propagation decomposition (`eq:pw_decom_bound`,
`sec_5_pointwise.tex:15-17`)**: under `KernelSourceCondition H p c_ker ξ`,
`|β(x) - β_X^λ(x)| ≤ c_ker * (‖ξ(T_p)(β - β̄^λ)‖ + ‖ξ(T_p)(β̄^λ - β_X^λ)‖)`. -/
theorem abs_beta_sub_genRegEstimator_le_add
    {p : Measure X} {c_ker : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    {n m : ℕ} (X_p : Fin n → X) (X_q : Fin m → X)
    (g : ℝ → ℝ → ℝ) (lam : ℝ) (β : H) (x : X) :
    |β x - genRegEstimator H X_p X_q g lam x| ≤
      c_ker * (‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ +
        ‖cfc ξ (popCovOp H p) (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖) := by
  calc |β x - genRegEstimator H X_p X_q g lam x|
      ≤ |β x - approxBar H X_p g lam β x| +
          |approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (β x - approxBar H X_p g lam β x)
            (approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x)
    _ ≤ c_ker * ‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ +
          c_ker * ‖cfc ξ (popCovOp H p)
            (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖ :=
        add_le_add (abs_sub_apply_le_of_kernelSourceCondition hsrc _ _ x)
          (abs_sub_apply_le_of_kernelSourceCondition hsrc _ _ x)
    _ = c_ker * (‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ +
          ‖cfc ξ (popCovOp H p)
            (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖) :=
        (mul_add _ _ _).symm

end PointwiseDecomposition

/-! ### 2. Spectral Resolvent & Functional-Calculus Helpers -/

section SpectralResolventHelpers

private lemma add_rpow_three_halves_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (lam + t) ^ (3 / 2 : ℝ) ≤ 2 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) := by
  have hlt_nn : 0 ≤ lam + t := add_nonneg hlam ht
  rw [← sq_le_sq₀ (Real.rpow_nonneg hlt_nn _) (by positivity)]
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := fun {x} hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [hsq hlt_nn]
  have hcube : (lam + t) ^ 3 ≤ 4 * (lam ^ 3 + t ^ 3) := by
    nlinarith [sq_nonneg (lam - t), mul_nonneg (sq_nonneg (lam - t)) hlt_nn]
  rw [← hsq hlam, ← hsq ht] at hcube
  nlinarith [mul_nonneg (Real.rpow_nonneg hlam (3 / 2 : ℝ)) (Real.rpow_nonneg ht (3 / 2 : ℝ))]

private lemma opNorm_cfc_xi_comp_rpow_neg_half_le {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {c_ker : ℝ} {ξ : ℝ → ℝ} (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 ‖popCovOp H p‖) :
    ‖cfc ξ (popCovOp H p) ∘L
        ((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))‖ ≤
      ξ lam / Real.sqrt lam := by
  set T : H →L[ℝ] H := popCovOp H p
  set c : ℝ := ‖T‖
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c := spectrum_subset_Icc_norm_of_nonneg hT0
  have hcont1 := continuousOn_add_rpow (c := c) hlam.1 (-(1 / 2 : ℝ))
  have hcont2 : ContinuousOn ξ (Set.Icc 0 c) :=
    ((isOperatorConcaveOn_iff c ξ).mp hsrc.xi_opConcave).1
  have hcomp_eq : cfc ξ T ∘L ((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) =
      cfc (fun t : ℝ ↦ ξ t * (lam + t) ^ (-(1 / 2 : ℝ))) T := by
    rw [add_smul_one_rpow_eq_cfc hT0 hlam.1 (-(1 / 2 : ℝ)), ← ContinuousLinearMap.mul_def,
      ← cfc_mul ξ (fun t : ℝ ↦ (lam + t) ^ (-(1 / 2 : ℝ))) T
        (hcont2.mono hspec) (hcont1.mono hspec)]
  have hφ_mono : MonotoneOn (fun t ↦ ξ t ^ 2) (Set.Icc 0 c) := fun a ha b hb hab ↦
    (sq_le_sq₀ (hsrc.xi_nonneg a ha) (hsrc.xi_nonneg b hb)).mpr (hξ_mono ha hb hab)
  have hres_bound := sup_regResidual_mul_le (isRegularizationFilter_lavrentievFilter (c := c))
    (hasQualification_lavrentievFilter (c := c)) hφ_mono (by rw [hsrc.xi_zero]; norm_num)
    hsrc.xi_sq_covered hlam
  have hB_nn : 0 ≤ ξ lam / Real.sqrt lam :=
    div_nonneg (hsrc.xi_nonneg lam ⟨hlam.1.le, hlam.2⟩) (Real.sqrt_nonneg lam)
  rw [hcomp_eq]
  refine opNorm_cfc_le_of_nonneg hT0 le_rfl hB_nn (hcont2.mul hcont1) fun t ht ↦ ?_
  have hlt_pos : 0 < lam + t := by linarith [hlam.1, ht.1]
  rw [← sq_le_sq₀ (abs_nonneg _) hB_nn, sq_abs, mul_pow, div_pow, Real.sq_sqrt hlam.1.le]
  have hpow : ((lam + t) ^ (-(1 / 2 : ℝ))) ^ 2 = (lam + t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_neg_one]
  rw [hpow, mul_comm]
  have hres_t := hres_bound t ht
  have hres_eq : regResidual lavrentievFilter lam t = lam * (lam + t)⁻¹ := by
    simp only [regResidual_apply, lavrentievFilter_apply]; field_simp [hlt_pos.ne']; ring
  rw [hres_eq, abs_mul, abs_of_nonneg (mul_nonneg hlam.1.le (inv_nonneg.mpr hlt_pos.le)),
    abs_of_nonneg (sq_nonneg _), max_self, one_mul] at hres_t
  rw [le_div_iff₀ hlam.1]; linarith

private lemma cfc_regResidual_comp_eq_sub_approxBar {X : Type*}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (X_p : Fin n → X) {c : ℝ} (hc : ‖empCovOp H X_p‖ ≤ c)
    {g : ℝ → ℝ → ℝ} {lam : ℝ} (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c)) (β : H) :
    cfc (regResidual g lam) (empCovOp H X_p) β = β - approxBar H X_p g lam β := by
  set Tx := empCovOp H X_p
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H X_p
  have hspec : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hc)
  have hres_eq : cfc (regResidual g lam) Tx = 1 - Tx * cfc (g lam) Tx := by
    have h1 : (1 : H →L[ℝ] H) = cfc (fun _ : ℝ ↦ (1 : ℝ)) Tx := by
      simpa using (cfc_const (1 : ℝ) Tx hTx0.isSelfAdjoint).symm
    have hmul : Tx * cfc (g lam) Tx = cfc (fun t : ℝ ↦ t * g lam t) Tx := by
      conv_lhs => arg 1; rw [← cfc_id' ℝ Tx]
      rw [← cfc_mul (fun t : ℝ ↦ t) (g lam) Tx continuousOn_id (hg_cont.mono hspec)]
    rw [h1, hmul, ← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t * g lam t) Tx
      continuousOn_const (continuousOn_id.mul (hg_cont.mono hspec))]
    exact cfc_congr fun t _ ↦ regResidual_apply g lam t
  have hcomm : Tx * cfc (g lam) Tx = cfc (g lam) Tx * Tx := by
    conv_lhs => arg 1; rw [← cfc_id' ℝ Tx]
    conv_rhs => arg 2; rw [← cfc_id' ℝ Tx]
    rw [← cfc_mul (fun t : ℝ ↦ t) (g lam) Tx continuousOn_id (hg_cont.mono hspec),
      ← cfc_mul (g lam) (fun t : ℝ ↦ t) Tx (hg_cont.mono hspec) continuousOn_id]
    exact cfc_congr fun t _ ↦ mul_comm t (g lam t)
  rw [hres_eq, hcomm, sub_apply, one_apply_eq_self, mul_def, comp_apply, approxBar_def]

private lemma opNorm_rpow_neg_one_comp_cfc_le {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {T : H₀ →L[ℝ] H₀} (hT0 : 0 ≤ T)
    {c lam : ℝ} (hc : ‖T‖ ≤ c) (hlam : lam ∈ Set.Ioc 0 c)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 c))
    (hφ_mono : MonotoneOn φ (Set.Icc 0 c)) (hφ0 : φ 0 = 0)
    (hcov : CoversIndexFun c 1 φ) :
    ‖((T + lam • (1 : H₀ →L[ℝ] H₀)) ^ (-1 : ℝ)) ∘L cfc φ T‖ ≤ φ lam / lam := by
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT0).trans (Set.Icc_subset_Icc_right hc)
  have hcont1 := continuousOn_add_rpow (c := c) hlam.1 (-1 : ℝ)
  have hcomp_eq : ((T + lam • (1 : H₀ →L[ℝ] H₀)) ^ (-1 : ℝ)) ∘L cfc φ T =
      cfc (fun t : ℝ ↦ (lam + t) ^ (-1 : ℝ) * φ t) T := by
    rw [add_smul_one_rpow_eq_cfc hT0 hlam.1 (-1 : ℝ), ← ContinuousLinearMap.mul_def,
      ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (-1 : ℝ)) φ T (hcont1.mono hspec) (hφ_cont.mono hspec)]
  have hres_bound := sup_regResidual_mul_le (isRegularizationFilter_lavrentievFilter (c := c))
    (hasQualification_lavrentievFilter (c := c)) hφ_mono hφ0 hcov hlam
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, (hlam.1.trans_le hlam.2).le⟩
  have hB_nn : 0 ≤ φ lam / lam :=
    div_nonneg (hφ0 ▸ hφ_mono h0_mem ⟨hlam.1.le, hlam.2⟩ hlam.1.le) hlam.1.le
  rw [hcomp_eq]
  refine opNorm_cfc_le_of_nonneg hT0 hc hB_nn (hcont1.mul hφ_cont) fun t ht ↦ ?_
  have hlt_pos : 0 < lam + t := by linarith [hlam.1, ht.1]
  have hφt_nn : 0 ≤ φ t := hφ0 ▸ hφ_mono h0_mem ht ht.1
  rw [Real.rpow_neg_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr hlt_pos.le),
    abs_of_nonneg hφt_nn]
  have hres_t := hres_bound t ht
  have hres_eq : regResidual lavrentievFilter lam t = lam * (lam + t)⁻¹ := by
    simp only [regResidual_apply, lavrentievFilter_apply]; field_simp [hlt_pos.ne']; ring
  rw [hres_eq, abs_mul, abs_of_nonneg (mul_nonneg hlam.1.le (inv_nonneg.mpr hlt_pos.le)),
    abs_of_nonneg hφt_nn, max_self, one_mul] at hres_t
  rw [le_div_iff₀ hlam.1]; linarith

private lemma sqrt_mul_self_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x * x = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

private lemma inv_sqrt_mul_rpow_three_halves_mul_inv {lam : ℝ} (hlam : 0 < lam) :
    (1 / Real.sqrt lam) * lam ^ (3 / 2 : ℝ) * (1 / lam) = 1 := by
  rw [Real.sqrt_eq_rpow, one_div (lam ^ (1 / 2 : ℝ)), ← Real.rpow_neg hlam.le,
    one_div lam, ← Real.rpow_neg_one, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
  norm_num

private lemma max_one_add_le_max_inv_mul {γ₀ γ' : ℝ} (hγ₀ : 0 < γ₀) (hγ' : 0 < γ') :
    max 1 γ₀ + γ' ≤ max (1 / γ₀) 1 * (γ₀ + γ') := by
  have hmax1 : max 1 γ₀ ≤ max (1 / γ₀) 1 * γ₀ := by
    rcases le_total γ₀ 1 with hγ1 | h1γ
    · rw [max_eq_left hγ1]
      calc (1 : ℝ) = (1 / γ₀) * γ₀ := by field_simp [hγ₀.ne']
        _ ≤ max (1 / γ₀) 1 * γ₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hγ₀.le
    · rw [max_eq_right h1γ]
      calc γ₀ = 1 * γ₀ := (one_mul _).symm
        _ ≤ max (1 / γ₀) 1 * γ₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hγ₀.le
  have hmax2 : γ' ≤ max (1 / γ₀) 1 * γ' := le_mul_of_one_le_left hγ'.le (le_max_right _ _)
  nlinarith

private lemma opNorm_comp4_le {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    (A₁ A₂ A₃ A₄ : H₀ →L[ℝ] H₀) {b₁ b₂ b₃ b₄ : ℝ}
    (hb₁ : ‖A₁‖ ≤ b₁) (hb₂ : ‖A₂‖ ≤ b₂) (hb₃ : ‖A₃‖ ≤ b₃) (hb₄ : ‖A₄‖ ≤ b₄)
    (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h3 : 0 ≤ b₃) :
    ‖A₁ ∘L (A₂ ∘L (A₃ ∘L A₄))‖ ≤ b₁ * (b₂ * (b₃ * b₄)) := by
  refine (opNorm_comp_le _ _).trans (mul_le_mul hb₁ ?_ (norm_nonneg _) h1)
  refine (opNorm_comp_le _ _).trans (mul_le_mul hb₂ ?_ (norm_nonneg _) h2)
  exact (opNorm_comp_le _ _).trans (mul_le_mul hb₃ hb₄ (norm_nonneg _) h3)

private lemma rpow_half_comp_cfc_comp_self_eq {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Tx : H₀ →L[ℝ] H₀} (hTx0 : 0 ≤ Tx)
    {c lam : ℝ} (hlam : 0 < lam) (hc : ‖Tx‖ ≤ c) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 c)) :
    ((Tx + lam • (1 : H₀ →L[ℝ] H₀)) ^ (1 / 2 : ℝ)) ∘L cfc f Tx ∘L
      (Tx + lam • (1 : H₀ →L[ℝ] H₀)) =
      cfc (fun t : ℝ ↦ f t * (lam + t) ^ (3 / 2 : ℝ)) Tx := by
  have hspec : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hc)
  have hcont_h := continuousOn_add_rpow (c := c) hlam (1 / 2 : ℝ)
  have hcont_1 : ContinuousOn (fun t : ℝ ↦ lam + t) (Set.Icc 0 c) :=
    continuousOn_const.add continuousOn_id
  rw [add_smul_one_rpow_eq_cfc hTx0 hlam (1 / 2 : ℝ),
    show Tx + lam • (1 : H₀ →L[ℝ] H₀) = cfc (fun t : ℝ ↦ lam + t) Tx from
      add_smul_one_eq_cfc hTx0.isSelfAdjoint lam,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc,
    ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) f Tx (hcont_h.mono hspec) (hf_cont.mono hspec),
    ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ) * f t) (fun t : ℝ ↦ lam + t) Tx
      ((hcont_h.mul hf_cont).mono hspec) (hcont_1.mono hspec)]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (hspec ht).1
  have hpow : (lam + t) ^ (1 / 2 : ℝ) * (lam + t) = (lam + t) ^ (3 / 2 : ℝ) := by
    have h1 : (lam + t) ^ (1 / 2 : ℝ) * (lam + t) =
        (lam + t) ^ (1 / 2 : ℝ) * (lam + t) ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add (by linarith)]; norm_num
  calc (lam + t) ^ (1 / 2 : ℝ) * f t * (lam + t)
      = f t * ((lam + t) ^ (1 / 2 : ℝ) * (lam + t)) := by ring
    _ = f t * (lam + t) ^ (3 / 2 : ℝ) := by rw [hpow]

end SpectralResolventHelpers

/-! ### 3. Pointwise Approximation and Noise Propagation Bounds (Propositions 5.1–5.2) -/

section Propositions51And52

/-- **Proposition 5.1, operator-monotone case (`prop:pw_appro_bound`,
`sec_5_pointwise.tex:24-27`)**: when `β = φ(T_p) ν_q` for an operator monotone index function `φ`
covered by qualification `1` and `g` has qualification `3 / 2`,
`‖ξ(T_p)(β - β̄^λ)‖ ≤ C₁ (γ_0 + γ_{3/2}) Ξ^{3/2} ξ(λ) φ(λ) ‖ν_q‖`. -/
theorem pw_approxBar_error_of_opMonotone.{u, v}
    {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {c_ker c γ₀ γ_half γ_neg1 γ_three_half : ℝ} {ξ φ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hφ_opMono : IsOperatorMonotoneOn.{u} c φ) (hφ0 : φ 0 = 0)
    (hφ_cov : CoversIndexFun c 1 φ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hq : HasQualification c (3 / 2 : ℝ) γ_three_half g)
    (hTc : ‖popCovOp H p‖ ≤ c) :
    ∃ C₁ > 0, ∀ {n : ℕ} (X_p : Fin n → X) {lam : ℝ} (hlam : 0 < lam),
      lam ≤ ‖popCovOp H p‖ → ‖empCovOp H X_p‖ ≤ c →
      ∀ (ν_q : H),
        let β := cfc φ (popCovOp H p) ν_q
        ‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ ≤
          C₁ * (γ₀ + γ_three_half) * (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) *
            ξ lam * φ lam * ‖ν_q‖ := by
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγ32_pos : 0 < γ_three_half :=
    ((hasQualification_iff c (3 / 2 : ℝ) γ_three_half g).mp hq).2.1
  refine ⟨2 * max (1 / γ₀) 1, by positivity, ?_⟩
  intro n X_p lam hlam hlam_T hTx_c ν_q β
  set T := popCovOp H p
  set Tx := empCovOp H X_p
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H X_p
  have hlam_c : lam ∈ Set.Ioc 0 c := ⟨hlam, hlam_T.trans hTc⟩
  set A := T + lam • (1 : H →L[ℝ] H)
  set B₀ := Tx + lam • (1 : H →L[ℝ] H)
  have hmid_norm : ‖(B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx ∘L B₀‖ ≤
      2 * (max 1 γ₀ + γ_three_half) * lam ^ (3 / 2 : ℝ) := by
    dsimp only [B₀]
    rw [rpow_half_comp_cfc_comp_self_eq hTx0 hlam hTx_c (continuousOn_regResidual (hg_cont hlam))]
    exact opNorm_cfc_le_of_nonneg hTx0 hTx_c (by positivity)
      ((continuousOn_regResidual (hg_cont hlam)).mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
          simp only [Pi.add_apply, id_eq]; exact Or.inl (by linarith [ht.1, hlam])))
      (fun t ht ↦ abs_regResidual_mul_add_rpow_three_halves_le hg hq hlam ht)
  have hb1 := opNorm_cfc_xi_comp_rpow_neg_half_le hTp hsrc hξ_mono ⟨hlam, hlam_T⟩
  have hb2 := opNorm_half_resolvent_ratio_le_sqrt_xi p hTp X_p hlam
  have hb3 : ‖(B₀ ^ (-1 : ℝ)) ∘L A‖ = xiRatioOpNorm H p X_p hlam := by
    dsimp only [B₀, A, Tx, T]
    rw [rpow_neg_one_eq_empiricalResolvent_symm X_p hlam]
    exact opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp X_p hlam
  have hb4 := opNorm_rpow_neg_one_comp_cfc_le hT0 hTc hlam_c
    ((isOperatorMonotoneOn_iff c φ).mp hφ_opMono).1 hφ_opMono.monotoneOn hφ0 hφ_cov
  set Ξ := xiRatioOpNorm H p X_p hlam
  have hΞ_nn : 0 ≤ Ξ := by dsimp only [Ξ]; rw [xiRatioOpNorm_def]; exact norm_nonneg _
  have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
  have hφlam_nn : 0 ≤ φ lam :=
    hφ0 ▸ hφ_opMono.monotoneOn ⟨le_rfl, hlam.le.trans hlam_c.2⟩ ⟨hlam.le, hlam_c.2⟩ hlam.le
  let OpChain := (cfc ξ T ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
    (((A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
      (((B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx ∘L B₀) ∘L
        (((B₀ ^ (-1 : ℝ)) ∘L A) ∘L (((A ^ (-1 : ℝ)) ∘L cfc φ T)))))
  have hvec : cfc ξ T (β - approxBar H X_p g lam β) = OpChain ν_q := by
    rw [(cfc_regResidual_comp_eq_sub_approxBar X_p hTx_c (hg_cont hlam) β).symm]
    dsimp [OpChain, β]
    rw [rpow_one_rpow_neg_one_apply hTp hlam,
      rpow_one_rpow_neg_one_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply hTp hlam]
  have hop_norm : ‖OpChain‖ ≤
      (ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
        ((2 * (max 1 γ₀ + γ_three_half) * lam ^ (3 / 2 : ℝ)) * (Ξ * (φ lam / lam)))) :=
    opNorm_comp4_le _ _ _ _ hb1 hb2 hmid_norm
      ((opNorm_comp_le _ _).trans (mul_le_mul hb3.le hb4 (norm_nonneg _) hΞ_nn))
      (by positivity) (Real.sqrt_nonneg _) (by positivity)
  have hconst_le := max_one_add_le_max_inv_mul hγ₀_pos hγ32_pos
  have hrest_nn : 0 ≤ Ξ ^ (3 / 2 : ℝ) * ξ lam * φ lam * ‖ν_q‖ := by positivity
  rw [hvec]
  calc ‖OpChain ν_q‖ ≤ ‖OpChain‖ * ‖ν_q‖ := ContinuousLinearMap.le_opNorm _ ν_q
    _ ≤ ((ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
          ((2 * (max 1 γ₀ + γ_three_half) * lam ^ (3 / 2 : ℝ)) * (Ξ * (φ lam / lam))))) * ‖ν_q‖ :=
        mul_le_mul_of_nonneg_right hop_norm (norm_nonneg ν_q)
    _ = (2 * (max 1 γ₀ + γ_three_half)) * (Real.sqrt Ξ * Ξ) *
          ((1 / Real.sqrt lam) * lam ^ (3 / 2 : ℝ) * (1 / lam)) * ξ lam * φ lam * ‖ν_q‖ := by ring
    _ = (2 * (max 1 γ₀ + γ_three_half)) * Ξ ^ (3 / 2 : ℝ) * ξ lam * φ lam * ‖ν_q‖ := by
        rw [sqrt_mul_self_eq_rpow_three_halves hΞ_nn,
          inv_sqrt_mul_rpow_three_halves_mul_inv hlam, mul_one]
    _ ≤ 2 * max (1 / γ₀) 1 * (γ₀ + γ_three_half) * Ξ ^ (3 / 2 : ℝ) * ξ lam * φ lam * ‖ν_q‖ := by
        nlinarith

/-- **Proposition 5.1, class `F(0, c)` case (`prop:pw_appro_bound`, `sec_5_pointwise.tex:21-23`)**:
when `β = φ(T_p) ν_q` for `φ = ϑ * ψ ∈ F(0, c)` with `‖T_p‖ ≤ κ_0^2 ≤ c` and qualification `s`
of `g` covering `ϑ(t) t^{3/2}` (deriving `HasQualification c (1 / 2) (max γ_0 γ_s) g` and
`CoversIndexFun c s ϑ` internally),
`‖ξ(T_p)(β - β̄^λ)‖ ≤`
`C₂ ξ(λ) (Ξ^{3/2} φ(λ) + (γ_0 + max γ_0 γ_s) Ξ^{1/2} L_ϑ ψ(κ_0^2) ‖T_p - T_{X_p}‖) ‖ν_q‖`. -/
theorem pw_approxBar_error_of_classF.{u, v}
    {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {c_ker c L_ϑ γ₀ γ_half γ_neg1 s γ_s κ₀ : ℝ}
    {ξ φ ϑ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hF : ClassFIndexFun.{u} c L_ϑ φ ϑ ψ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hq_s : HasQualification c s γ_s g)
    (hcov_theta32 : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)))
    (hcov_psi : CoversIndexFun c 1 ψ)
    (hT_le_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2) (hκ₀c : κ₀ ^ 2 ≤ c) :
    ∃ C₂ > 0, ∀ {n : ℕ} (X_p : Fin n → X) {lam : ℝ} (hlam : 0 < lam),
      lam ≤ ‖popCovOp H p‖ → ‖empCovOp H X_p‖ ≤ c →
      ∀ (ν_q : H),
        let β := cfc φ (popCovOp H p) ν_q
        ‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ ≤
          C₂ * ξ lam * ((xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) * φ lam +
            (γ₀ + max γ₀ γ_s) * (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ) * L_ϑ *
              ψ (κ₀ ^ 2) * ‖popCovOp H p - empCovOp H X_p‖) * ‖ν_q‖ := by
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγs_pos : 0 < γ_s := ((hasQualification_iff c s γ_s g).mp hq_s).2.1
  have hγh'_pos : 0 < max γ₀ γ_s := lt_of_lt_of_le hγ₀_pos (le_max_left _ _)
  refine ⟨max (4 * max γ₀ γ_s) (max (1 / γ₀) 1), by positivity, ?_⟩
  intro n X_p lam hlam hlam_T hTx_c ν_q β
  set T := popCovOp H p
  set Tx := empCovOp H X_p
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H X_p
  have hTc : ‖T‖ ≤ c := hT_le_κ₀.trans hκ₀c
  have hc_pos : 0 < c := hlam.trans_le (hlam_T.trans hTc)
  have hq_half := hasQualification_half_of_classF hc_pos hF hg hq_s hcov_theta32
  have hcov_theta := coversIndexFun_of_three_halves hcov_theta32
  have hlam_c : lam ∈ Set.Ioc 0 c := ⟨hlam, hlam_T.trans hTc⟩
  set A := T + lam • (1 : H →L[ℝ] H)
  set B₀ := Tx + lam • (1 : H →L[ℝ] H)
  have hspec_T : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT0).trans (Set.Icc_subset_Icc_right hTc)
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hTx_c)
  have hϑ_cont : ContinuousOn ϑ (Set.Icc 0 c) :=
    ((isOperatorLipschitzOn_iff c L_ϑ ϑ).mp hF.theta_opLip).2.1
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 c) :=
    ((isOperatorMonotoneOn_iff c ψ).mp hF.psi_opMono).1
  have hφ_eq : cfc φ T = cfc ϑ T * cfc ψ T := by
    rw [show cfc φ T = cfc (fun t ↦ ϑ t * ψ t) T from cfc_congr fun t _ ↦ hF.split_eq t,
      cfc_mul ϑ ψ T (hϑ_cont.mono hspec_T) (hψ_cont.mono hspec_T)]
  let w : H := cfc ψ T ν_q
  have hβ_w : β = cfc ϑ T w := by dsimp [β, w]; rw [hφ_eq, mul_def, comp_apply]
  have hsplit_vec : cfc ξ T (β - approxBar H X_p g lam β) =
      cfc ξ T (cfc (regResidual g lam) Tx (cfc ϑ Tx w)) +
        cfc ξ T (cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) w)) := by
    rw [(cfc_regResidual_comp_eq_sub_approxBar X_p hTx_c (hg_cont hlam) β).symm, hβ_w,
      ← map_add, ← map_add, ← add_apply]
    congr 2; ext v; simp
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hlam.le.trans hlam_c.2⟩
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 c) := hF.psi_opMono.monotoneOn
  have hκ₀_mem : κ₀ ^ 2 ∈ Set.Icc 0 c := ⟨sq_nonneg κ₀, hκ₀c⟩
  have hψκ₀_nn : 0 ≤ ψ (κ₀ ^ 2) := hF.psi_zero ▸ hψ_mono h0_mem hκ₀_mem hκ₀_mem.1
  have hw_norm : ‖w‖ ≤ ψ (κ₀ ^ 2) * ‖ν_q‖ := by
    have hop_le : ‖cfc ψ T‖ ≤ ψ (κ₀ ^ 2) :=
      opNorm_cfc_le_of_nonneg hT0 hT_le_κ₀ hψκ₀_nn
        (hψ_cont.mono (Set.Icc_subset_Icc_right hκ₀c)) fun t ht ↦ by
          have ht_c : t ∈ Set.Icc 0 c := ⟨ht.1, ht.2.trans hκ₀c⟩
          rw [abs_of_nonneg (hF.psi_zero ▸ hψ_mono h0_mem ht_c ht.1)]
          exact hψ_mono ht_c hκ₀_mem ht.2
    exact (ContinuousLinearMap.le_opNorm _ ν_q).trans
      (mul_le_mul_of_nonneg_right hop_le (norm_nonneg ν_q))
  set Ξ := xiRatioOpNorm H p X_p hlam
  have hΞ_nn : 0 ≤ Ξ := by dsimp only [Ξ]; rw [xiRatioOpNorm_def]; exact norm_nonneg _
  have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
  have hb1 := opNorm_cfc_xi_comp_rpow_neg_half_le hTp hsrc hξ_mono ⟨hlam, hlam_T⟩
  have hb2 := opNorm_half_resolvent_ratio_le_sqrt_xi p hTp X_p hlam
  have hb3 : ‖(B₀ ^ (-1 : ℝ)) ∘L A‖ = xiRatioOpNorm H p X_p hlam := by
    dsimp only [B₀, A, Tx, T]
    rw [rpow_neg_one_eq_empiricalResolvent_symm X_p hlam]
    exact opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp X_p hlam
  have hb4_ψ := opNorm_rpow_neg_one_comp_cfc_le hT0 hTc hlam_c hψ_cont hψ_mono hF.psi_zero hcov_psi
  have hcont_h := continuousOn_add_rpow (c := c) hlam (1 / 2 : ℝ)
  have hcont_r := continuousOn_regResidual (hg_cont hlam)
  have hϑlam_nn : 0 ≤ ϑ lam := hF.theta_zero ▸ hF.theta_mono h0_mem ⟨hlam.le, hlam_c.2⟩ hlam.le
  have hmid_norm1 : ‖(B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx ∘L cfc ϑ Tx ∘L B₀‖ ≤
      4 * max γ₀ γ_s * ϑ lam * lam ^ (3 / 2 : ℝ) := by
    have hcomp1 : cfc (regResidual g lam) Tx ∘L cfc ϑ Tx =
        cfc (regResidual g lam * ϑ) Tx := by
      rw [← ContinuousLinearMap.mul_def,
        ← cfc_mul (regResidual g lam) ϑ Tx (hcont_r.mono hspec_Tx) (hϑ_cont.mono hspec_Tx)]
      rfl
    rw [← comp_assoc (cfc (regResidual g lam) Tx), hcomp1]
    dsimp only [B₀]
    rw [rpow_half_comp_cfc_comp_self_eq hTx0 hlam hTx_c (hcont_r.mul hϑ_cont)]
    have hcont_f : ContinuousOn
        (fun t : ℝ ↦ regResidual g lam t * ϑ t * (lam + t) ^ (3 / 2 : ℝ)) (Set.Icc 0 c) :=
      (hcont_r.mul hϑ_cont).mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
        simp only [Pi.add_apply, id_eq]; exact Or.inl (by linarith [ht.1, hlam]))
    have hb_th := sup_regResidual_mul_le hg hq_s hF.theta_mono hF.theta_zero hcov_theta hlam_c
    have hth32_mono : MonotoneOn (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) (Set.Icc 0 c) :=
      fun a ha b hb hab ↦ mul_le_mul (hF.theta_mono ha hb hab)
        (Real.rpow_le_rpow ha.1 hab (by norm_num)) (Real.rpow_nonneg ha.1 _)
        (hF.theta_zero ▸ hF.theta_mono h0_mem hb hb.1)
    have hb_th32 := sup_regResidual_mul_le hg hq_s hth32_mono
      (by simp [hF.theta_zero]) hcov_theta32 hlam_c
    refine opNorm_cfc_le_of_nonneg hTx0 hTx_c (by positivity) hcont_f fun t ht ↦ ?_
    have hϑt_nn : 0 ≤ ϑ t := hF.theta_zero ▸ hF.theta_mono h0_mem ht ht.1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
    calc |regResidual g lam t * ϑ t| * (lam + t) ^ (3 / 2 : ℝ)
        ≤ |regResidual g lam t * ϑ t| * (2 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_rpow_three_halves_le hlam.le ht.1) (abs_nonneg _)
      _ = 2 * (|regResidual g lam t * ϑ t| * lam ^ (3 / 2 : ℝ) +
            |regResidual g lam t * (ϑ t * t ^ (3 / 2 : ℝ))|) := by
          rw [abs_mul, abs_of_nonneg hϑt_nn, abs_mul,
            abs_of_nonneg (mul_nonneg hϑt_nn (Real.rpow_nonneg ht.1 _))]; ring
      _ ≤ 2 * ((max γ₀ γ_s * ϑ lam) * lam ^ (3 / 2 : ℝ) +
            max γ₀ γ_s * (ϑ lam * lam ^ (3 / 2 : ℝ))) := by
          gcongr
          · exact hb_th t ht
          · exact hb_th32 t ht
      _ = 4 * max γ₀ γ_s * ϑ lam * lam ^ (3 / 2 : ℝ) := by ring
  let Op1 := (cfc ξ T ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
    (((A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
      (((B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx ∘L cfc ϑ Tx ∘L B₀) ∘L
        (((B₀ ^ (-1 : ℝ)) ∘L A) ∘L (((A ^ (-1 : ℝ)) ∘L cfc ψ T)))))
  have hterm1_vec : cfc ξ T (cfc (regResidual g lam) Tx (cfc ϑ Tx w)) = Op1 ν_q := by
    dsimp [Op1, w]
    rw [rpow_one_rpow_neg_one_apply hTp hlam,
      rpow_one_rpow_neg_one_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply hTp hlam]
  have hop1_norm : ‖Op1‖ ≤
      (ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
        ((4 * max γ₀ γ_s * ϑ lam * lam ^ (3 / 2 : ℝ)) * (Ξ * (ψ lam / lam)))) :=
    opNorm_comp4_le _ _ _ _ hb1 hb2 hmid_norm1
      ((opNorm_comp_le _ _).trans (mul_le_mul hb3.le hb4_ψ (norm_nonneg _) hΞ_nn))
      (by positivity) (Real.sqrt_nonneg _) (by positivity)
  have hterm1_bound : ‖cfc ξ T (cfc (regResidual g lam) Tx (cfc ϑ Tx w))‖ ≤
      4 * max γ₀ γ_s * ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖ := by
    rw [hterm1_vec]
    calc ‖Op1 ν_q‖ ≤ ‖Op1‖ * ‖ν_q‖ := ContinuousLinearMap.le_opNorm _ ν_q
      _ ≤ ((ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
            ((4 * max γ₀ γ_s * ϑ lam * lam ^ (3 / 2 : ℝ)) * (Ξ * (ψ lam / lam))))) * ‖ν_q‖ :=
          mul_le_mul_of_nonneg_right hop1_norm (norm_nonneg ν_q)
      _ = (4 * max γ₀ γ_s) * ξ lam * ((Real.sqrt Ξ * Ξ) * (ϑ lam * ψ lam)) *
            ((1 / Real.sqrt lam) * lam ^ (3 / 2 : ℝ) * (1 / lam)) * ‖ν_q‖ := by ring
      _ = 4 * max γ₀ γ_s * ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖ := by
          rw [sqrt_mul_self_eq_rpow_three_halves hΞ_nn, ← hF.split_eq lam,
            inv_sqrt_mul_rpow_three_halves_mul_inv hlam, mul_one]
  have hmid_norm2 : ‖(B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx‖ ≤
      (max 1 γ₀ + max γ₀ γ_s) * lam ^ (1 / 2 : ℝ) := by
    have hcfc2 : (B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx =
        cfc (fun t : ℝ ↦ regResidual g lam t * (lam + t) ^ (1 / 2 : ℝ)) Tx := by
      rw [add_smul_one_rpow_eq_cfc hTx0 hlam (1 / 2 : ℝ), ← ContinuousLinearMap.mul_def,
        ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) (regResidual g lam) Tx
          (hcont_h.mono hspec_Tx) (hcont_r.mono hspec_Tx)]
      exact cfc_congr fun t _ ↦ mul_comm _ _
    rw [hcfc2]
    exact opNorm_cfc_le_of_nonneg hTx0 hTx_c (by positivity)
      (hcont_r.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
        simp only [Pi.add_apply, id_eq]; exact Or.inl (by linarith [ht.1, hlam])))
      (fun t ht ↦ abs_regResidual_mul_add_rpow_half_le hg hq_half hlam ht)
  have hlip : ‖cfc ϑ T - cfc ϑ Tx‖ ≤ L_ϑ * ‖T - Tx‖ :=
    ((isOperatorLipschitzOn_iff c L_ϑ ϑ).mp hF.theta_opLip).2.2 H T Tx hTp.isSelfAdjoint
      (isSelfAdjoint_empCovOp H X_p) hspec_T hspec_Tx
  let Op2 := (cfc ξ T ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
    (((A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
      (((B₀ ^ (1 / 2 : ℝ)) ∘L cfc (regResidual g lam) Tx) ∘L (cfc ϑ T - cfc ϑ Tx)))
  have hterm2_vec : cfc ξ T (cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) w)) = Op2 w := by
    dsimp [Op2]
    rw [rpow_neg_half_rpow_half_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply hTp hlam]
  have hLϑ_nn : 0 ≤ L_ϑ := ((isOperatorLipschitzOn_iff c L_ϑ ϑ).mp hF.theta_opLip).1
  have hop2_norm : ‖Op2‖ ≤
      (ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
        (((max 1 γ₀ + max γ₀ γ_s) * lam ^ (1 / 2 : ℝ)) * (L_ϑ * ‖T - Tx‖))) :=
    opNorm_comp4_le _ _ _ _ hb1 hb2 hmid_norm2 hlip
      (by positivity) (Real.sqrt_nonneg _) (by positivity)
  have hlam_half_cancel : (1 / Real.sqrt lam) * lam ^ (1 / 2 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, one_div (lam ^ (1 / 2 : ℝ)),
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam _).ne']
  have hterm2_bound : ‖cfc ξ T (cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) w))‖ ≤
      max (1 / γ₀) 1 * ξ lam *
        ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖ := by
    rw [hterm2_vec]
    calc ‖Op2 w‖ ≤ ‖Op2‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
      _ ≤ ((ξ lam / Real.sqrt lam) * (Real.sqrt Ξ *
            (((max 1 γ₀ + max γ₀ γ_s) * lam ^ (1 / 2 : ℝ)) * (L_ϑ * ‖T - Tx‖)))) *
            (ψ (κ₀ ^ 2) * ‖ν_q‖) := mul_le_mul hop2_norm hw_norm (norm_nonneg w) (by positivity)
      _ = (max 1 γ₀ + max γ₀ γ_s) *
            (ξ lam * (Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖) *
            ((1 / Real.sqrt lam) * lam ^ (1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow Ξ]; ring
      _ = (max 1 γ₀ + max γ₀ γ_s) *
            (ξ lam * (Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖) := by
          rw [hlam_half_cancel, mul_one]
      _ ≤ (max (1 / γ₀) 1 * (γ₀ + max γ₀ γ_s)) *
            (ξ lam * (Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖) :=
          mul_le_mul_of_nonneg_right (max_one_add_le_max_inv_mul hγ₀_pos hγh'_pos) (by positivity)
      _ = max (1 / γ₀) 1 * ξ lam *
            ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖ := by
          ring
  set C₂ := max (4 * max γ₀ γ_s) (max (1 / γ₀) 1)
  have hφlam_nn : 0 ≤ φ lam := by
    rw [hF.split_eq lam]
    exact mul_nonneg (hF.theta_zero ▸ hF.theta_mono h0_mem ⟨hlam.le, hlam_c.2⟩ hlam.le)
      (hF.psi_zero ▸ hψ_mono h0_mem ⟨hlam.le, hlam_c.2⟩ hlam.le)
  have h1_nn : 0 ≤ ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖ := by positivity
  have h2_nn : 0 ≤ ξ lam *
      ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖ := by
    positivity
  rw [hsplit_vec]
  calc ‖cfc ξ T (cfc (regResidual g lam) Tx (cfc ϑ Tx w)) +
          cfc ξ T (cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) w))‖
      ≤ 4 * max γ₀ γ_s * (ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖) +
          max (1 / γ₀) 1 *
            (ξ lam * ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) *
              ‖ν_q‖) := by
        have := (norm_add_le _ _).trans (add_le_add hterm1_bound hterm2_bound)
        linarith [show 4 * max γ₀ γ_s * ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖ +
            max (1 / γ₀) 1 * ξ lam *
              ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖ =
            4 * max γ₀ γ_s * (ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖) +
            max (1 / γ₀) 1 *
              (ξ lam * ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) *
                ‖ν_q‖) by ring]
    _ ≤ C₂ * (ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam) * ‖ν_q‖) +
          C₂ * (ξ lam * ((γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) *
            ‖ν_q‖) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h1_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h2_nn)
    _ = C₂ * ξ lam * (Ξ ^ (3 / 2 : ℝ) * φ lam +
          (γ₀ + max γ₀ γ_s) * Ξ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * ‖T - Tx‖) * ‖ν_q‖ := by ring

/-- **Proposition 5.2 (`prop:pw_propa_bound`, `sec_5_pointwise.tex:115-118`)**: pointwise
noise propagation error bound `‖ξ(T_p)(β̄^λ - β_X^λ)‖ ≤`
`C₃ (ξ(λ)/√λ) Ξ (γ_{-1} + γ_0 + 1) ‖(λI + T_p)^{-1/2}(S_{X_q}^* S_{X_q} 1 - S_{X_p}^* S_{X_p} β)‖`.
-/
theorem pw_propagation_error_bound
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {c_ker c γ₀ γ_half γ_neg1 : ℝ} {ξ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hTc : ‖popCovOp H p‖ ≤ c) :
    ∃ C₃ > 0, ∀ {n m : ℕ} (X_p : Fin n → X) (X_q : Fin m → X) {lam : ℝ} (hlam : 0 < lam),
      lam ≤ ‖popCovOp H p‖ → ‖empCovOp H X_p‖ ≤ c →
      ∀ (β : H),
        ‖cfc ξ (popCovOp H p) (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖ ≤
          C₃ * (ξ lam / Real.sqrt lam) * xiRatioOpNorm H p X_p hlam * (γ_neg1 + γ₀ + 1) *
            ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
              (empRHS H X_q - empCovOp H X_p β)‖ := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro n m X_p X_q lam hlam hlam_T hTx_c β
  set T := popCovOp H p
  set Tx := empCovOp H X_p
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H X_p
  have hlam_c : lam ∈ Set.Ioc 0 c := ⟨hlam, hlam_T.trans hTc⟩
  set A := T + lam • (1 : H →L[ℝ] H)
  set B₀ := Tx + lam • (1 : H →L[ℝ] H)
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hTx_c)
  have hmid_cfc : (B₀ ^ (1 / 2 : ℝ)) ∘L cfc (g lam) Tx ∘L (B₀ ^ (1 / 2 : ℝ)) =
      cfc (fun t : ℝ ↦ g lam t * (lam + t)) Tx := by
    have hcont_h := continuousOn_add_rpow (c := c) hlam (1 / 2 : ℝ)
    rw [add_smul_one_rpow_eq_cfc hTx0 hlam (1 / 2 : ℝ), ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← mul_assoc,
      ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) (g lam) Tx
        (hcont_h.mono hspec_Tx) ((hg_cont hlam).mono hspec_Tx),
      ← cfc_mul (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ) * g lam t)
        (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) Tx
        ((hcont_h.mul (hg_cont hlam)).mono hspec_Tx) (hcont_h.mono hspec_Tx)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (hspec_Tx ht).1
    have hsq : (lam + t) ^ (1 / 2 : ℝ) * (lam + t) ^ (1 / 2 : ℝ) = lam + t := by
      rw [← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc (lam + t) ^ (1 / 2 : ℝ) * g lam t * (lam + t) ^ (1 / 2 : ℝ)
        = g lam t * ((lam + t) ^ (1 / 2 : ℝ) * (lam + t) ^ (1 / 2 : ℝ)) := by ring
      _ = g lam t * (lam + t) := by rw [hsq]
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγn1_pos : 0 < γ_neg1 := hg.constants_pos.2.2
  have hmid_norm : ‖(B₀ ^ (1 / 2 : ℝ)) ∘L cfc (g lam) Tx ∘L (B₀ ^ (1 / 2 : ℝ))‖ ≤
      γ_neg1 + γ₀ + 1 := by
    rw [hmid_cfc]
    exact opNorm_cfc_le_of_nonneg hTx0 hTx_c (by positivity)
      ((hg_cont hlam).mul (continuousOn_const.add continuousOn_id))
      (fun t ht ↦ abs_regFilter_mul_add_le_on_Icc hg hlam hlam_c.2 (hg_cont hlam) ht)
  have hb1 := opNorm_cfc_xi_comp_rpow_neg_half_le hTp hsrc hξ_mono ⟨hlam, hlam_T⟩
  have hb2 := opNorm_half_resolvent_ratio_le_sqrt_xi p hTp X_p hlam
  have hb3 := opNorm_half_empiricalResolvent_comp_pop_le_sqrt_xi p hTp X_p hlam
  set Ξ := xiRatioOpNorm H p X_p hlam
  have hΞ_nn : 0 ≤ Ξ := by dsimp only [Ξ]; rw [xiRatioOpNorm_def]; exact norm_nonneg _
  have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
  let OpP := (cfc ξ T ∘L (A ^ (-(1 / 2 : ℝ)))) ∘L
    (((A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
      (((B₀ ^ (1 / 2 : ℝ)) ∘L cfc (g lam) Tx ∘L (B₀ ^ (1 / 2 : ℝ))) ∘L
        ((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ)))))
  have hvec : cfc ξ T (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam) =
      -(OpP ((A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β))) := by
    rw [show approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam =
        -(cfc (g lam) Tx (empRHS H X_q - Tx β)) by
      rw [approxBar_def, genRegEstimator_def, map_sub, neg_sub], map_neg]
    congr 1; dsimp [OpP]
    rw [rpow_half_rpow_neg_half_apply hTp hlam,
      rpow_half_rpow_neg_half_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply (isPositive_empCovOp H X_p) hlam,
      rpow_neg_half_rpow_half_apply hTp hlam]
  have hop_norm : ‖OpP‖ ≤
      (ξ lam / Real.sqrt lam) * (Real.sqrt Ξ * ((γ_neg1 + γ₀ + 1) * Real.sqrt Ξ)) :=
    opNorm_comp4_le _ _ _ _ hb1 hb2 hmid_norm hb3
      (by positivity) (Real.sqrt_nonneg _) (by positivity)
  rw [hvec, norm_neg, one_mul]
  calc ‖OpP ((A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β))‖
      ≤ ‖OpP‖ * ‖(A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((ξ lam / Real.sqrt lam) * (Real.sqrt Ξ * ((γ_neg1 + γ₀ + 1) * Real.sqrt Ξ))) *
          ‖(A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β)‖ :=
        mul_le_mul_of_nonneg_right hop_norm (norm_nonneg _)
    _ = (ξ lam / Real.sqrt lam) * (Real.sqrt Ξ * Real.sqrt Ξ) * (γ_neg1 + γ₀ + 1) *
          ‖(A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β)‖ := by ring
    _ = (ξ lam / Real.sqrt lam) * Ξ * (γ_neg1 + γ₀ + 1) *
          ‖(A ^ (-(1 / 2 : ℝ))) (empRHS H X_q - Tx β)‖ := by rw [Real.mul_self_sqrt hΞ_nn]

end Propositions51And52

end Papers.arxiv_2308_07887

end
