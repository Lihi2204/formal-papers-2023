module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2309_02014.GaussianApproxMatMul
public import Papers.arxiv_2309_02014.NystromSketching
public import Papers.arxiv_2309_02014.SubsampledNewtonSampling

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Randomized Nyström Subsampled Newton Spectral Sampling

Conditional Gaussian Nyström spectral approximation, joint product-measure spectral approximation
for Nyström Subsampled Newton (NySSN) preconditioners (`proposition:NysSSNPrecond`), and concrete
`Fin 2` non-vacuity witnesses, built on `Papers.arxiv_2309_02014.NystromSketching`,
`Papers.arxiv_2309_02014.GaussianApproxMatMul`, and
`Papers.arxiv_2309_02014.SubsampledNewtonSampling` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.nystromGaussianConst`,
  `Papers.arxiv_2309_02014.nystromGaussianConst_pos`,
  `Papers.arxiv_2309_02014.nystromJointGaussianConst`,
  `Papers.arxiv_2309_02014.nystromJointGaussianConst_pos`: universal sample-complexity constants
  for conditional and joint NySSN spectral approximation.
* `Papers.arxiv_2309_02014.probReal_nystromApprox_spectralApprox_stdGaussianMatrix`:
  high-probability conditional Gaussian Nyström spectral approximation for fixed
  positive-semidefinite matrices.
* `Papers.arxiv_2309_02014.proposition_NysSSNPrecond_adaptive`,
  `Papers.arxiv_2309_02014.proposition_NysSSNPrecond`,
  `Papers.arxiv_2309_02014.proposition_NysSSNPrecond_isSpectralApprox`: adaptive two-stage
  and joint product-measure NySSN preconditioner spectral approximation
  (`proposition:NysSSNPrecond`) on GLM carriers (`glmHessian`, `glmRegHessian`,
  `ridgeLeverageCoherence`, `effectiveDim`, `effectiveDimMat`) and its `IsSpectralApprox`
  corollary.
* `Papers.arxiv_2309_02014.exists_norm_sub_nystromApprox_witness_fin_two`,
  `Papers.arxiv_2309_02014.exists_nyssn_witness_fin_two`: concrete non-vacuity witnesses
  for the Alaoui–Mahoney regularized Nyström error bound and strict-subsampling NySSN spectral
  approximation.

## Source correspondence

* `preconditioners.tex` (compiled):
  `\label{proposition:NysSSNPrecond}`
  (`Papers.arxiv_2309_02014.proposition_NysSSNPrecond_adaptive`,
  `Papers.arxiv_2309_02014.proposition_NysSSNPrecond`,
  `Papers.arxiv_2309_02014.proposition_NysSSNPrecond_isSpectralApprox`).
* `proofs_appendix.tex` (`\ifpreprint`-only proof in Appendix A,
  lines 181–236, excluded under `\preprintfalse`): proof of `\label{proposition:NysSSNPrecond}`
  combining uniform ridge-leverage subsampling with `\label{proposition:appx_mat_mu_sr}` and
  `\label{lem:reg_nys_err_bnd}`
  (`Papers.arxiv_2309_02014.probReal_nystromApprox_spectralApprox_stdGaussianMatrix`,
  `Papers.arxiv_2309_02014.proposition_NysSSNPrecond`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2309_02014

/-! ### 1. Nyström Subsampled Newton Preconditioner (`proposition:NysSSNPrecond`) -/

section NystromSSN

private lemma measurable_matrix_mul_pair {α : Type*} [MeasurableSpace α] {m k l : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} {g : α → Matrix (Fin k) (Fin l) ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) :=
  (Continuous.matrix_mul continuous_fst continuous_snd).measurable.comp (hf.prodMk hg)

private lemma measurable_matrix_transpose_apply {α : Type*} [MeasurableSpace α] {m k : ℕ}
    {f : α → Matrix (Fin m) (Fin k) ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᵀ) :=
  (Continuous.matrix_transpose continuous_id).measurable.comp hf

/-- Universal sample-complexity constant $C_{\mathrm{nys}} > 0$ for conditional Gaussian Nyström
spectral approximation (`proposition:NysSSNPrecond`). -/
def nystromGaussianConst : ℝ := 8 * gaussianApproxMatMulConst

/-- Positivity of `nystromGaussianConst`. -/
lemma nystromGaussianConst_pos : 0 < nystromGaussianConst := by
  rw [nystromGaussianConst]; exact mul_pos (by norm_num) gaussianApproxMatMulConst_pos

/-- Universal sample-complexity constant $C_{\mathrm{joint}} > 0$ for joint NySSN spectral
approximation (`proposition:NysSSNPrecond`). -/
def nystromJointGaussianConst : ℝ := 9 * nystromGaussianConst

/-- Positivity of `nystromJointGaussianConst`. -/
lemma nystromJointGaussianConst_pos : 0 < nystromJointGaussianConst := by
  rw [nystromJointGaussianConst]; exact mul_pos (by norm_num) nystromGaussianConst_pos

private lemma trace_mul_inv_add_smul_le_of_smul_ge {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    (A * (A + σ • 1)⁻¹).trace ≤ (ρ / σ) * (A * (A + ρ • 1)⁻¹).trace := by
  have h1 (τ : ℝ) (hτ : 0 < τ) :
      (A * (A + τ • 1)⁻¹).trace =
        ∑ i : Fin p, hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + τ) := by
    have hH := hA.isHermitian
    have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
    have hspec_nn : ∀ x ∈ spectrum ℝ A, 0 ≤ x := fun x hx ↦ by
      rw [hH.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx; exact hA.eigenvalues_nonneg i
    have hadd : cfc (fun x : ℝ ↦ x + τ) A = A + τ • 1 := by
      rw [cfc_add A (fun x : ℝ ↦ x) (fun _ : ℝ ↦ τ) (hcont _) (hcont _),
        cfc_id' ℝ A hH.isSelfAdjoint, cfc_const τ A hH.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    have hinv : (A + τ • 1)⁻¹ = cfc (fun x : ℝ ↦ (x + τ)⁻¹) A := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← hadd,
        cfc_inv (fun x : ℝ ↦ x + τ) A (fun x hx ↦ by linarith [hspec_nn x hx])
          (hcont _) hH.isSelfAdjoint]
    rw [hinv, hH.mul_cfc, hH.trace_cfc]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv]
  rw [h1 σ hσ, h1 ρ (lt_of_lt_of_le hσ hσρ), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlam : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
  have hden1 : 0 < hA.isHermitian.eigenvalues i + σ := by linarith
  have hden2 : 0 < hA.isHermitian.eigenvalues i + ρ := by linarith
  rw [div_le_iff₀ hden1]
  have h1 : hA.isHermitian.eigenvalues i * ((hA.isHermitian.eigenvalues i + ρ) * σ) ≤
      ρ * hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i + σ) := by
    have hdiff : ρ * hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i + σ) -
        hA.isHermitian.eigenvalues i * ((hA.isHermitian.eigenvalues i + ρ) * σ) =
        (ρ - σ) * hA.isHermitian.eigenvalues i ^ 2 := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hσρ) (sq_nonneg (hA.isHermitian.eigenvalues i))]
  have h2 : hA.isHermitian.eigenvalues i ≤
      ρ * hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i + σ) /
        ((hA.isHermitian.eigenvalues i + ρ) * σ) := by
    rw [le_div_iff₀ (mul_pos hden2 hσ)]; exact h1
  calc hA.isHermitian.eigenvalues i
      ≤ ρ * hA.isHermitian.eigenvalues i * (hA.isHermitian.eigenvalues i + σ) /
          ((hA.isHermitian.eigenvalues i + ρ) * σ) := h2
    _ = ρ / σ * (hA.isHermitian.eigenvalues i / (hA.isHermitian.eigenvalues i + ρ)) *
          (hA.isHermitian.eigenvalues i + σ) := by
        field_simp [hσ.ne', hden2.ne']

/-- **Conditional Gaussian Nyström Spectral Approximation**: for any fixed positive-semidefinite
matrix `Hhat : Matrix (Fin p) (Fin p) ℝ`, regularization `ρ > 0`, accuracy `0 < ζ₀ < 1`, and
failure probability `0 < δ < 1`, if
`nystromGaussianConst * (effectiveDimMat Hhat ρ + Real.log (2 / δ)) / ζ₀ ^ 2 ≤ r` (`0 < r`), then
under `Ω ~ TauCeti.Probability.stdGaussianMatrix p r`, with probability at least `1 - δ`,
`nystromApprox Hhat Ω + ρ • 1 ≤ Hhat + ρ • 1` and
`Hhat + ρ • 1 ≤ (1 + ζ₀) • (nystromApprox Hhat Ω + ρ • 1)`. -/
theorem probReal_nystromApprox_spectralApprox_stdGaussianMatrix {p r : ℕ} (hr : 0 < r)
    {Hhat : Matrix (Fin p) (Fin p) ℝ} (hHhat : Hhat.PosSemidef)
    {ρ ζ₀ δ : ℝ} (hρ : 0 < ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hr_size :
      nystromGaussianConst * (effectiveDimMat Hhat ρ + Real.log (2 / δ)) / ζ₀ ^ 2 ≤ (r : ℝ)) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix p r).real {Ω |
      nystromApprox Hhat Ω + ρ • 1 ≤ Hhat + ρ • 1 ∧
        Hhat + ρ • 1 ≤ (1 + ζ₀) • (nystromApprox Hhat Ω + ρ • 1)} := by
  let η : ℝ := 1 / 2
  let σ : ℝ := ζ₀ * ρ / 2
  have hσ_pos : 0 < σ := by positivity
  have hσ_le_ρ : σ ≤ ρ := by
    have h1 : ζ₀ * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hζ₀_lt.le hρ.le
    change ζ₀ * ρ / 2 ≤ ρ; linarith
  let D_σ : Matrix (Fin p) (Fin p) ℝ := Hhat * (Hhat + σ • 1)⁻¹
  have ⟨hD_psd, hD_le1, _, _, _⟩ := ridgeFilter_props hHhat hσ_pos
  have hdeff_eq : effectiveDimMat Hhat ρ = (Hhat * (Hhat + ρ • 1)⁻¹).trace := by
    rw [effectiveDimMat_def, Matrix.hermitianPseudoInverse_of_posDef
      (add_comm Hhat _ ▸ (Matrix.PosDef.one.smul hρ).add_posSemidef hHhat)]
  have hr_size' :
      nystromGaussianConst * ((Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ)) / ζ₀ ^ 2 ≤
        (r : ℝ) := by
    rwa [← hdeff_eq]
  have hd_eff_le : D_σ.trace ≤ (2 / ζ₀) * (Hhat * (Hhat + ρ • 1)⁻¹).trace := by
    have h1 := trace_mul_inv_add_smul_le_of_smul_ge hHhat hσ_pos hσ_le_ρ
    rwa [show ρ / σ = 2 / ζ₀ by dsimp only [σ]; field_simp [hρ.ne', hζ₀_pos.ne']] at h1
  have hlog_nn : 0 ≤ Real.log (2 / δ) :=
    (Real.log_pos (by rw [lt_div_iff₀ hδ_pos]; linarith)).le
  have htr_nn : 0 ≤ (Hhat * (Hhat + ρ • 1)⁻¹).trace := by
    have ⟨hDρ_psd, _, _, _, _⟩ := ridgeFilter_props hHhat hρ
    rw [hDρ_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hDρ_psd.eigenvalues_nonneg i
  have hr_amm : gaussianApproxMatMulConst * (D_σ.trace + Real.log (2 / δ)) / η ^ 2 ≤ (r : ℝ) := by
    have hinv_le : 2 / ζ₀ ≤ 2 / ζ₀ ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hζ₀_pos) (by nlinarith)
    have h2 : (1 : ℝ) ≤ 2 / ζ₀ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hζ₀_pos)]; nlinarith
    have h1 : D_σ.trace + Real.log (2 / δ) ≤
        (2 / ζ₀ ^ 2) * ((Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ)) := by
      have hA1 : D_σ.trace + Real.log (2 / δ) ≤
          (2 / ζ₀) * (Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ) :=
        add_le_add_left hd_eff_le (Real.log (2 / δ))
      have hA2 : (2 / ζ₀) * (Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ) ≤
          (2 / ζ₀ ^ 2) * (Hhat * (Hhat + ρ • 1)⁻¹).trace + (2 / ζ₀ ^ 2) * Real.log (2 / δ) :=
        add_le_add (mul_le_mul_of_nonneg_right hinv_le htr_nn) (le_mul_of_one_le_left hlog_nn h2)
      calc D_σ.trace + Real.log (2 / δ)
          ≤ (2 / ζ₀ ^ 2) * (Hhat * (Hhat + ρ • 1)⁻¹).trace + (2 / ζ₀ ^ 2) * Real.log (2 / δ) :=
            hA1.trans hA2
        _ = (2 / ζ₀ ^ 2) * ((Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ)) := by ring
    calc gaussianApproxMatMulConst * (D_σ.trace + Real.log (2 / δ)) / η ^ 2
        ≤ gaussianApproxMatMulConst *
            ((2 / ζ₀ ^ 2) * ((Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ))) / (1 / 4) := by
          change _ / (1 / 2 : ℝ) ^ 2 ≤ _ / (1 / 4 : ℝ)
          rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 gaussianApproxMatMulConst_pos.le) (by norm_num)
      _ = nystromGaussianConst *
            ((Hhat * (Hhat + ρ • 1)⁻¹).trace + Real.log (2 / δ)) / ζ₀ ^ 2 := by
          rw [nystromGaussianConst]; ring
      _ ≤ (r : ℝ) := hr_size'
  have hbase := probReal_gaussianApproxMatMul_le hr hD_psd hD_le1
    (by norm_num : (0 : ℝ) < η) (by norm_num : η < 1) hδ_pos hδ_lt hr_amm
  refine hbase.trans (measureReal_mono ?_)
  intro Ω hΩ
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hS_eq : nystromApprox Hhat ((Real.sqrt r)⁻¹ • Ω) = nystromApprox Hhat Ω :=
    nystromApprox_smul_right Hhat Ω (inv_ne_zero (Real.sqrt_pos.mpr hr_pos).ne')
  have hE_psd : (Hhat - nystromApprox Hhat Ω).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (nystromApprox_error_nonneg hHhat Ω)
  have hE_norm : ‖Hhat - nystromApprox Hhat Ω‖ ≤ ζ₀ * ρ := by
    have hΩ' : ‖CFC.sqrt (Hhat * (Hhat + σ • 1)⁻¹) * ((Real.sqrt r)⁻¹ • Ω) *
        ((Real.sqrt r)⁻¹ • Ω)ᵀ * CFC.sqrt (Hhat * (Hhat + σ • 1)⁻¹) -
        Hhat * (Hhat + σ • 1)⁻¹‖ ≤ η := hΩ
    have h1 := norm_sub_nystromApprox_le hHhat ((Real.sqrt r)⁻¹ • Ω) hσ_pos
      (by norm_num : η < 1) hΩ'
    rw [hS_eq, show σ / (1 - η) = ζ₀ * ρ by dsimp only [σ, η]; ring] at h1
    exact h1
  have hlow : nystromApprox Hhat Ω + ρ • 1 ≤ Hhat + ρ • 1 :=
    add_le_add_left (nystromApprox_le hHhat Ω) _
  refine ⟨hlow, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Subsingleton.elim (Hhat + ρ • 1) 0, Subsingleton.elim (nystromApprox Hhat Ω + ρ • 1) 0,
      smul_zero]
  have _ : NeZero p := ⟨hp.ne'⟩
  have hE_le : Hhat - nystromApprox Hhat Ω ≤ (ζ₀ * ρ) • 1 :=
    ((norm_le_iff_neg_smul_le_and_le_smul
      (Matrix.isHermitian_iff_isSymm.mp hE_psd.isHermitian) (ζ₀ * ρ)).mp hE_norm).2
  set P_nys := nystromApprox Hhat Ω + ρ • 1
  have hP_ge : ρ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P_nys := by
    have h0 := add_le_add_left (posSemidef_nystromApprox hHhat Ω).nonneg (ρ • 1)
    rwa [zero_add] at h0
  have hE_le_P : Hhat - nystromApprox Hhat Ω ≤ ζ₀ • P_nys :=
    hE_le.trans ((smul_smul ζ₀ ρ 1).symm.trans_le (loewner_smul_le_smul_left hζ₀_pos.le hP_ge))
  have h1 := add_le_add_left hE_le_P P_nys
  have h2 : Hhat - nystromApprox Hhat Ω + P_nys = Hhat + ρ • 1 := by
    dsimp only [P_nys]; rw [← add_assoc, sub_add_cancel]
  have h3 : ζ₀ • P_nys + P_nys = (1 + ζ₀) • P_nys := by rw [add_smul, one_smul, add_comm]
  rwa [h2, h3] at h1

private lemma nyssn_combine_spectral_bounds {p : ℕ} {H Hhat P_nys : Matrix (Fin p) (Fin p) ℝ}
    {ν ρ ζ₀ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hHhat_psd : Hhat.PosSemidef) (hP_psd : P_nys.PosSemidef)
    (hlow_samp : (1 - ζ₀ / 3) • (Hhat + ν • 1) ≤ H + ν • 1)
    (hhigh_samp : H + ν • 1 ≤ (1 + ζ₀ / 3) • (Hhat + ν • 1))
    (hlow_nys : P_nys ≤ Hhat + ρ • 1)
    (hhigh_nys : Hhat + ρ • 1 ≤ (1 + ζ₀ / 3) • P_nys) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    (1 - ζ) • P_nys ≤ H + ν • 1 ∧ H + ν • 1 ≤ (1 + ζ) • P_nys := by
  intro ζ
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  have hratio_le1 : ν / ρ ≤ 1 := (div_le_one hρ).mpr hνρ
  have hratio_pos : 0 < ν / ρ := div_pos hν hρ
  have hHhat_scale : (ν / ρ) • (Hhat + ρ • 1) ≤ Hhat + ν • 1 := by
    rw [smul_add, smul_smul (ν / ρ) ρ 1, div_mul_cancel₀ ν hρ.ne']
    exact add_le_add_left
      (by simpa only [one_smul] using loewner_smul_le_smul_of_posSemidef hratio_le1 hHhat_psd) _
  have h1ζ : 1 - ζ = (ν / ρ) * (1 - ζ₀) := by change 1 - (1 - (1 - ζ₀) * (ν / ρ)) = _; ring
  have hlow_final : (1 - ζ) • P_nys ≤ H + ν • 1 := by
    have h1 : (1 - ζ₀) • P_nys ≤ (1 - ζ₀ / 3) • P_nys :=
      loewner_smul_le_smul_of_posSemidef (by linarith) hP_psd
    calc (1 - ζ) • P_nys = (ν / ρ) • ((1 - ζ₀) • P_nys) := by rw [h1ζ, smul_smul]
      _ ≤ (ν / ρ) • ((1 - ζ₀ / 3) • P_nys) := loewner_smul_le_smul_left hratio_pos.le h1
      _ ≤ (ν / ρ) • ((1 - ζ₀ / 3) • (Hhat + ρ • 1)) :=
          loewner_smul_le_smul_left hratio_pos.le (loewner_smul_le_smul_left (by linarith) hlow_nys)
      _ = (1 - ζ₀ / 3) • ((ν / ρ) • (Hhat + ρ • 1)) := by rw [smul_smul, smul_smul, mul_comm]
      _ ≤ (1 - ζ₀ / 3) • (Hhat + ν • 1) := loewner_smul_le_smul_left (by linarith) hHhat_scale
      _ ≤ H + ν • 1 := hlow_samp
  have hhigh_final : H + ν • 1 ≤ (1 + ζ) • P_nys := by
    have hsq : (1 + ζ₀ / 3) * (1 + ζ₀ / 3) ≤ 1 + ζ := by
      have hζ0_le : ζ₀ ≤ ζ := by
        change ζ₀ ≤ 1 - (1 - ζ₀) * (ν / ρ)
        linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 1 - ζ₀) hratio_le1]
      have h1 : (1 + ζ₀ / 3) * (1 + ζ₀ / 3) = 1 + (2 / 3) * ζ₀ + (1 / 9) * ζ₀ ^ 2 := by ring
      have h2 : ζ₀ ^ 2 ≤ ζ₀ := by nlinarith
      linarith
    calc H + ν • 1 ≤ (1 + ζ₀ / 3) • (Hhat + ν • 1) := hhigh_samp
      _ ≤ (1 + ζ₀ / 3) • (Hhat + ρ • 1) :=
          loewner_smul_le_smul_left (by linarith) (add_le_add_right
            (loewner_smul_le_smul_of_posSemidef hνρ Matrix.PosDef.one.posSemidef) _)
      _ ≤ (1 + ζ₀ / 3) • ((1 + ζ₀ / 3) • P_nys) :=
          loewner_smul_le_smul_left (by linarith) hhigh_nys
      _ = ((1 + ζ₀ / 3) * (1 + ζ₀ / 3)) • P_nys := smul_smul _ _ _
      _ ≤ (1 + ζ) • P_nys := loewner_smul_le_smul_of_posSemidef hsq hP_psd
  exact ⟨hlow_final, hhigh_final⟩

/-- **Nyström Subsampled Newton Preconditioner Spectral Approximation — Adaptive Two-Stage Form
(`proposition:NysSSNPrecond`)**: for a generalized linear model with design matrix
`A : Matrix (Fin n) (Fin p) ℝ`, nonnegative scalar second derivatives `φ''`, regularization
`ρ ≥ ν > 0`, accuracy `0 < ζ₀ < 1`, and failure parameter `0 < δ < 1`, if the Hessian batch size
`b_H` satisfies
`32 * (χ^ν(M) * d_eff^ν(M)) * log (8 * (d_eff^ν(M) + 1) / δ) / (ζ₀ / 3) ^ 2 ≤ b_H`
(with `M = diag(√φ''(A w)) * A`) and the sketch rank `r σ` selected from the realized subsampled
Hessian `Hhat σ = glmHessian (A.submatrix (fun t ↦ σ (e t)) id) (fun t ↦ φ'' (σ (e t))) w`
satisfies `nystromJointGaussianConst * (effectiveDimMat (Hhat σ) ρ + log (4 / δ)) / ζ₀ ^ 2 ≤ r σ`,
then the two-stage probability of `ζ`-spectral approximation for
`nystromApprox (Hhat (perm ω)) Ω + ρ • 1` relative to `glmRegHessian A φ'' ν w`
(`ζ = 1 - (1 - ζ₀) * (ν / ρ)`) is at least `1 - δ`. -/
theorem proposition_NysSSNPrecond_adaptive {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {n p b_H : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (e : Fin b_H ↪ Fin n) {perm : Ω₀ → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ₀)
    {ν ρ ζ₀ δ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hb_size :
      let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      32 * (ridgeLeverageCoherence M ν * effectiveDim M ν) *
        Real.log (4 * (effectiveDim M ν + 1) / (δ / 2)) / (ζ₀ / 3) ^ 2 ≤ (b_H : ℝ))
    (r : Equiv.Perm (Fin n) → ℕ) (hr : ∀ σ : Equiv.Perm (Fin n), 0 < r σ)
    (hr_size : ∀ σ : Equiv.Perm (Fin n),
      let B := fun t ↦ σ (e t)
      let Hhat := glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w
      nystromJointGaussianConst * (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 ≤
        (r σ : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    1 - δ ≤ ∫ ω, (TauCeti.Probability.stdGaussianMatrix p (r (perm ω))).real {Ω |
      let B := fun t ↦ perm ω (e t)
      let P_nys := nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w) Ω + ρ • 1
      (1 - ζ) • P_nys ≤ glmRegHessian A φ'' ν w ∧
        glmRegHessian A φ'' ν w ≤ (1 + ζ) • P_nys} ∂μ₀ := by
  intro ζ
  have _ : IsProbabilityMeasure μ₀ := hperm.isProbabilityMeasure
  let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
  let H : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • (Mᵀ * M)
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  let ζ' : ℝ := ζ₀ / 3
  have hζ'_pos : 0 < ζ' := by positivity
  have hζ'_lt : ζ' < 1 := by change ζ₀ / 3 < 1; linarith
  obtain ⟨hL_nn, hL_lev, htr⟩ := ridgeLeverageCoherence_mul_effectiveDim_bounds hn M hν
  have hreg : glmRegHessian A φ'' ν w = H + ν • 1 := by
    rw [glmRegHessian_def, glmHessian_def, transpose_mul_glmHessianDiag_mul_eq_gram hφ'']
  have hb_size' :
      32 * (ridgeLeverageCoherence M ν * effectiveDim M ν) *
        Real.log (4 * (((n : ℝ)⁻¹ • (Mᵀ * M) *
          ((n : ℝ)⁻¹ • (Mᵀ * M) + ν • 1)⁻¹).trace + 1) / (δ / 2)) / ζ' ^ 2 ≤ (b_H : ℝ) := by
    rwa [htr]
  let E_samp : Set Ω₀ := {ω |
    (1 - ζ') • (subsampledGram M (perm ω) e + ν • 1) ≤ H + ν • 1 ∧
      H + ν • 1 ≤ (1 + ζ') • (subsampledGram M (perm ω) e + ν • 1)}
  have hE_meas : MeasurableSet E_samp :=
    hperm.measurable_preimage {σ : Equiv.Perm (Fin n) |
      (1 - ζ') • (subsampledGram M σ e + ν • 1) ≤ H + ν • 1 ∧
        H + ν • 1 ≤ (1 + ζ') • (subsampledGram M σ e + ν • 1)}
  have hE_prob : 1 - δ / 2 ≤ μ₀.real E_samp :=
    probReal_subsampledGram_spectralApprox hn hp hb M e hperm hν hζ'_pos hζ'_lt
      (half_pos hδ_pos) hL_nn hL_lev hb_size'
  let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    (TauCeti.Probability.stdGaussianMatrix p (r σ)).real {Ω |
      let B := fun t ↦ σ (e t)
      let P_nys := nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w) Ω + ρ • 1
      (1 - ζ) • P_nys ≤ glmRegHessian A φ'' ν w ∧
        glmRegHessian A φ'' ν w ≤ (1 + ζ) • P_nys}
  have hslice (ω : Ω₀) (hω : ω ∈ E_samp) : 1 - δ / 2 ≤ f (perm ω) := by
    let Hhat := subsampledGram M (perm ω) e
    have hHhat_eq : glmHessian (A.submatrix (fun t ↦ perm ω (e t)) id)
        (fun t ↦ φ'' (perm ω (e t))) w = Hhat :=
      glmHessian_submatrix_eq_subsampledGram A w hφ'' (perm ω) e
    have hHhat_psd : Hhat.PosSemidef := posSemidef_subsampledGram M (perm ω) e
    have hr_cond :
        nystromGaussianConst * (effectiveDimMat Hhat ρ + Real.log (2 / (δ / 2))) / ζ' ^ 2 ≤
          (r (perm ω) : ℝ) := by
      have h1 : nystromJointGaussianConst *
          (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 ≤ (r (perm ω) : ℝ) := by
        simpa only [hHhat_eq] using hr_size (perm ω)
      have h2 : (2 : ℝ) / (δ / 2) = 4 / δ := by ring
      have h3 : nystromGaussianConst *
            (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ' ^ 2 =
          nystromJointGaussianConst *
            (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 := by
        dsimp only [ζ']; rw [nystromJointGaussianConst]; ring
      rw [h2, h3]; exact h1
    have hcond := probReal_nystromApprox_spectralApprox_stdGaussianMatrix (hr (perm ω)) hHhat_psd hρ
      hζ'_pos hζ'_lt (half_pos hδ_pos) (by linarith) hr_cond
    refine hcond.trans (measureReal_mono fun Ω hΩ ↦ ?_)
    dsimp only [Set.mem_ofPred_eq] at hΩ ⊢
    rw [hHhat_eq, hreg]
    have hP_psd : (nystromApprox Hhat Ω + ρ • 1).PosSemidef :=
      (posSemidef_nystromApprox hHhat_psd Ω).add (Matrix.PosDef.one.smul hρ).posSemidef
    exact nyssn_combine_spectral_bounds hν hνρ hζ₀_pos hζ₀_lt hHhat_psd hP_psd
      hω.1 hω.2 hΩ.1 hΩ.2
  have hf_nn : ∀ ω : Ω₀, 0 ≤ f (perm ω) := fun _ ↦ measureReal_nonneg
  have hf_int : Integrable (fun ω ↦ f (perm ω)) μ₀ := hperm.integrable_comp f
  have hlow_ind : ∫ ω in E_samp, (1 - δ / 2 : ℝ) ∂μ₀ ≤ ∫ ω in E_samp, f (perm ω) ∂μ₀ :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ₀ E_samp)) hf_int.integrableOn
      hE_meas fun ω hω ↦ hslice ω hω
  have hset_le : ∫ ω in E_samp, f (perm ω) ∂μ₀ ≤ ∫ ω, f (perm ω) ∂μ₀ :=
    setIntegral_le_integral hf_int (ae_of_all μ₀ hf_nn)
  have hconst_eval : ∫ _ω in E_samp, (1 - δ / 2 : ℝ) ∂μ₀ = μ₀.real E_samp * (1 - δ / 2) := by
    rw [setIntegral_const, smul_eq_mul]
  have hprod_le : (1 - δ / 2) * (1 - δ / 2) ≤ μ₀.real E_samp * (1 - δ / 2) :=
    mul_le_mul_of_nonneg_right hE_prob (by linarith)
  have hcomb : (1 - δ / 2) * (1 - δ / 2) ≤ ∫ ω, f (perm ω) ∂μ₀ := by
    linarith [hconst_eval]
  have hres : 1 - δ ≤ ∫ ω, f (perm ω) ∂μ₀ := by nlinarith [sq_nonneg δ]
  simpa only [f] using hres

/-- **Nyström Subsampled Newton Preconditioner Spectral Approximation — Joint Product-Measure Form
(`proposition:NysSSNPrecond`)**: under `μ₀.prod (stdGaussianMatrix p r)`, if `b_H` satisfies the
uniform ridge-leverage batch-size condition for `M = diag(√φ''(A w)) * A` at `ν` (accuracy
`ζ₀ / 3`, failure `δ / 2`) and `r` satisfies the Gaussian Nyström rank condition at `ρ ≥ ν`
on every subsample batch `perm ω` realizing the `(ζ₀ / 3)`-spectral approximation of
`glmRegHessian A φ'' ν w`, then `nystromApprox Hhat Ω + ρ • 1` is a `ζ`-spectral approximation
of `glmRegHessian A φ'' ν w` (`ζ = 1 - (1 - ζ₀) * (ν / ρ)`) with probability at least `1 - δ`. -/
theorem proposition_NysSSNPrecond {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {n p b_H r : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H) (hr : 0 < r)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (e : Fin b_H ↪ Fin n) {perm : Ω₀ → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ₀)
    {ν ρ ζ₀ δ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hb_size :
      let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      32 * (ridgeLeverageCoherence M ν * effectiveDim M ν) *
        Real.log (4 * (effectiveDim M ν + 1) / (δ / 2)) / (ζ₀ / 3) ^ 2 ≤ (b_H : ℝ))
    (hr_size : ∀ ω : Ω₀,
      let B := fun t ↦ perm ω (e t)
      let Hhat := glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w
      (1 - ζ₀ / 3) • (Hhat + ν • 1) ≤ glmRegHessian A φ'' ν w →
      glmRegHessian A φ'' ν w ≤ (1 + ζ₀ / 3) • (Hhat + ν • 1) →
      nystromJointGaussianConst * (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 ≤
        (r : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    let μ := μ₀.prod (TauCeti.Probability.stdGaussianMatrix p r)
    1 - δ ≤ μ.real {q : Ω₀ × Matrix (Fin p) (Fin r) ℝ |
      let B := fun t ↦ perm q.1 (e t)
      let P_nys := nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w) q.2 + ρ • 1
      (1 - ζ) • P_nys ≤ glmRegHessian A φ'' ν w ∧
        glmRegHessian A φ'' ν w ≤ (1 + ζ) • P_nys} := by
  intro ζ μ
  have _ : IsProbabilityMeasure μ₀ := hperm.isProbabilityMeasure
  let μG := TauCeti.Probability.stdGaussianMatrix p r
  let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
  let H : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • (Mᵀ * M)
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  let ζ' : ℝ := ζ₀ / 3
  have hζ'_pos : 0 < ζ' := by positivity
  have hζ'_lt : ζ' < 1 := by change ζ₀ / 3 < 1; linarith
  obtain ⟨hL_nn, hL_lev, htr⟩ := ridgeLeverageCoherence_mul_effectiveDim_bounds hn M hν
  have hreg : glmRegHessian A φ'' ν w = H + ν • 1 := by
    rw [glmRegHessian_def, glmHessian_def, transpose_mul_glmHessianDiag_mul_eq_gram hφ'']
  have hb_size' :
      32 * (ridgeLeverageCoherence M ν * effectiveDim M ν) *
        Real.log (4 * (((n : ℝ)⁻¹ • (Mᵀ * M) *
          ((n : ℝ)⁻¹ • (Mᵀ * M) + ν • 1)⁻¹).trace + 1) / (δ / 2)) / ζ' ^ 2 ≤ (b_H : ℝ) := by
    rwa [htr]
  let E_samp : Set Ω₀ := {ω |
    (1 - ζ') • (subsampledGram M (perm ω) e + ν • 1) ≤ H + ν • 1 ∧
      H + ν • 1 ≤ (1 + ζ') • (subsampledGram M (perm ω) e + ν • 1)}
  have hE_meas : MeasurableSet E_samp :=
    hperm.measurable_preimage {σ : Equiv.Perm (Fin n) |
      (1 - ζ') • (subsampledGram M σ e + ν • 1) ≤ H + ν • 1 ∧
        H + ν • 1 ≤ (1 + ζ') • (subsampledGram M σ e + ν • 1)}
  have hE_prob : 1 - δ / 2 ≤ μ₀.real E_samp :=
    probReal_subsampledGram_spectralApprox hn hp hb M e hperm hν hζ'_pos hζ'_lt
      (half_pos hδ_pos) hL_nn hL_lev hb_size'
  let Good : Set (Ω₀ × Matrix (Fin p) (Fin r) ℝ) := {q |
    let B := fun t ↦ perm q.1 (e t)
    let P_nys := nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w) q.2 + ρ • 1
    (1 - ζ) • P_nys ≤ glmRegHessian A φ'' ν w ∧
      glmRegHessian A φ'' ν w ≤ (1 + ζ) • P_nys}
  have hGood_meas : MeasurableSet Good := by
    let g₁ : Ω₀ → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ subsampledGram M (perm ω) e
    have hg₁ : Measurable g₁ :=
      fun t _ ↦ hperm.measurable_preimage ((fun σ ↦ subsampledGram M σ e) ⁻¹' t)
    have h_nys : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦
        nystromApprox (g₁ q.1) q.2) := by
      have hm1 : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦ g₁ q.1 * q.2) :=
        measurable_matrix_mul_pair (hg₁.comp measurable_fst) measurable_snd
      have hm2t : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦ q.2ᵀ) :=
        measurable_matrix_transpose_apply measurable_snd
      have hm2 : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦
          (q.2ᵀ * g₁ q.1 * q.2).hermitianPseudoInverse) :=
        Matrix.measurable_hermitianPseudoInverse.comp
          (measurable_matrix_mul_pair
            (measurable_matrix_mul_pair hm2t (hg₁.comp measurable_fst)) measurable_snd)
      have hm3 : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦ (g₁ q.1 * q.2)ᵀ) :=
        measurable_matrix_transpose_apply hm1
      simpa only [nystromApprox_def] using
        measurable_matrix_mul_pair (measurable_matrix_mul_pair hm1 hm2) hm3
    have h_low_m : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦
        H + ν • 1 - (1 - ζ) • (nystromApprox (g₁ q.1) q.2 + ρ • 1)) :=
      measurable_const.sub ((h_nys.add measurable_const).const_smul (1 - ζ))
    have h_high_m : Measurable (fun q : Ω₀ × Matrix (Fin p) (Fin r) ℝ ↦
        (1 + ζ) • (nystromApprox (g₁ q.1) q.2 + ρ • 1) - (H + ν • 1)) :=
      ((h_nys.add measurable_const).const_smul (1 + ζ)).sub measurable_const
    have hGood_eq : Good = (fun q ↦ H + ν • 1 - (1 - ζ) • (nystromApprox (g₁ q.1) q.2 + ρ • 1)) ⁻¹'
        {X | X.PosSemidef} ∩
        (fun q ↦ (1 + ζ) • (nystromApprox (g₁ q.1) q.2 + ρ • 1) - (H + ν • 1)) ⁻¹'
          {X | X.PosSemidef} := by
      ext q
      simp only [Good, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ← Matrix.le_iff]
      rw [glmHessian_submatrix_eq_subsampledGram A w hφ'' (perm q.1) e, hreg]
    rw [hGood_eq]
    exact (isClosed_setOfPred_posSemidef.measurableSet.preimage h_low_m).inter
      (isClosed_setOfPred_posSemidef.measurableSet.preimage h_high_m)
  have hslice (ω : Ω₀) (hω : ω ∈ E_samp) : 1 - δ / 2 ≤ μG.real (Prod.mk ω ⁻¹' Good) := by
    let Hhat := subsampledGram M (perm ω) e
    have hHhat_eq : glmHessian (A.submatrix (fun t ↦ perm ω (e t)) id)
        (fun t ↦ φ'' (perm ω (e t))) w = Hhat :=
      glmHessian_submatrix_eq_subsampledGram A w hφ'' (perm ω) e
    have hHhat_psd : Hhat.PosSemidef := posSemidef_subsampledGram M (perm ω) e
    have hr_cond :
        nystromGaussianConst * (effectiveDimMat Hhat ρ + Real.log (2 / (δ / 2))) / ζ' ^ 2 ≤
          (r : ℝ) := by
      have hω1 : (1 - ζ₀ / 3) • (Hhat + ν • 1) ≤ glmRegHessian A φ'' ν w := by
        rw [hreg]; exact hω.1
      have hω2 : glmRegHessian A φ'' ν w ≤ (1 + ζ₀ / 3) • (Hhat + ν • 1) := by
        rw [hreg]; exact hω.2
      have h1 : nystromJointGaussianConst *
          (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 ≤ (r : ℝ) := by
        simpa only [hHhat_eq] using hr_size ω (hHhat_eq ▸ hω1) (hHhat_eq ▸ hω2)
      have h2 : (2 : ℝ) / (δ / 2) = 4 / δ := by ring
      have h3 : nystromGaussianConst *
            (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ' ^ 2 =
          nystromJointGaussianConst *
            (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 := by
        dsimp only [ζ']; rw [nystromJointGaussianConst]; ring
      rw [h2, h3]; exact h1
    have hcond := probReal_nystromApprox_spectralApprox_stdGaussianMatrix hr hHhat_psd hρ
      hζ'_pos hζ'_lt (half_pos hδ_pos) (by linarith) hr_cond
    refine hcond.trans (measureReal_mono fun Ω hΩ ↦ ?_)
    change nystromApprox Hhat Ω + ρ • 1 ≤ Hhat + ρ • 1 ∧
      Hhat + ρ • 1 ≤ (1 + ζ') • (nystromApprox Hhat Ω + ρ • 1) at hΩ
    change (1 - ζ) • (nystromApprox (glmHessian (A.submatrix (fun t ↦ perm ω (e t)) id)
        (fun t ↦ φ'' (perm ω (e t))) w) Ω + ρ • 1) ≤ glmRegHessian A φ'' ν w ∧
      glmRegHessian A φ'' ν w ≤
        (1 + ζ) • (nystromApprox (glmHessian (A.submatrix (fun t ↦ perm ω (e t)) id)
          (fun t ↦ φ'' (perm ω (e t))) w) Ω + ρ • 1)
    rw [hHhat_eq, hreg]
    have hP_psd : (nystromApprox Hhat Ω + ρ • 1).PosSemidef :=
      (posSemidef_nystromApprox hHhat_psd Ω).add (Matrix.PosDef.one.smul hρ).posSemidef
    exact nyssn_combine_spectral_bounds hν hνρ hζ₀_pos hζ₀_lt hHhat_psd hP_psd
      hω.1 hω.2 hΩ.1 hΩ.2
  have hprod_meas : μ Good = ∫⁻ ω, μG (Prod.mk ω ⁻¹' Good) ∂μ₀ :=
    Measure.prod_apply hGood_meas
  have h_enn : ENNReal.ofReal ((1 - δ / 2) * (1 - δ / 2)) ≤ μ Good := by
    rw [hprod_meas]
    calc ENNReal.ofReal ((1 - δ / 2) * (1 - δ / 2))
        = ENNReal.ofReal (1 - δ / 2) * ENNReal.ofReal (1 - δ / 2) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ μ₀ E_samp * ENNReal.ofReal (1 - δ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ E_samp)]
          exact ENNReal.ofReal_le_ofReal hE_prob
      _ = ∫⁻ _ in E_samp, ENNReal.ofReal (1 - δ / 2) ∂μ₀ := by rw [setLIntegral_const]; ring
      _ ≤ ∫⁻ ω in E_samp, μG (Prod.mk ω ⁻¹' Good) ∂μ₀ := by
          refine setLIntegral_mono' hE_meas fun ω hω ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μG _)]
          exact ENNReal.ofReal_le_ofReal (hslice ω hω)
      _ ≤ ∫⁻ ω, μG (Prod.mk ω ⁻¹' Good) ∂μ₀ := setLIntegral_le_lintegral _ _
  have h_real : (1 - δ / 2) * (1 - δ / 2) ≤ μ.real Good := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ Good)).mp h_enn
  nlinarith [sq_nonneg δ]

/-- **`IsSpectralApprox` corollary of `proposition_NysSSNPrecond`
(`proposition:NysSSNPrecond`)**. -/
theorem proposition_NysSSNPrecond_isSpectralApprox {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} {n p b_H r : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b_H) (hr : 0 < r)
    (A : Matrix (Fin n) (Fin p) ℝ) {φ'' : Fin n → ℝ → ℝ} (w : EuclideanSpace ℝ (Fin p))
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i))
    (e : Fin b_H ↪ Fin n) {perm : Ω₀ → Equiv.Perm (Fin n)} (hperm : IsUniformFintype perm μ₀)
    {ν ρ ζ₀ δ : ℝ} (hν : 0 < ν) (hνρ : ν ≤ ρ) (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hb_size :
      let M := Matrix.diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A
      32 * (ridgeLeverageCoherence M ν * effectiveDim M ν) *
        Real.log (4 * (effectiveDim M ν + 1) / (δ / 2)) / (ζ₀ / 3) ^ 2 ≤ (b_H : ℝ))
    (hr_size : ∀ ω : Ω₀,
      let B := fun t ↦ perm ω (e t)
      let Hhat := glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w
      (1 - ζ₀ / 3) • (Hhat + ν • 1) ≤ glmRegHessian A φ'' ν w →
      glmRegHessian A φ'' ν w ≤ (1 + ζ₀ / 3) • (Hhat + ν • 1) →
      nystromJointGaussianConst * (effectiveDimMat Hhat ρ + Real.log (4 / δ)) / ζ₀ ^ 2 ≤
        (r : ℝ)) :
    let ζ := 1 - (1 - ζ₀) * (ν / ρ)
    let μ := μ₀.prod (TauCeti.Probability.stdGaussianMatrix p r)
    1 - δ ≤ μ.real {q : Ω₀ × Matrix (Fin p) (Fin r) ℝ |
      let B := fun t ↦ perm q.1 (e t)
      IsSpectralApprox ζ
        (nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) w) q.2 + ρ • 1)
        (glmRegHessian A φ'' ν w)} := by
  intro ζ _
  have _ : IsProbabilityMeasure μ₀ := hperm.isProbabilityMeasure
  have hρ : 0 < ρ := lt_of_lt_of_le hν hνρ
  have hζ_pos : 0 < ζ := by
    dsimp only [ζ]
    linarith [mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 1 - ζ₀) ((div_le_one hρ).mpr hνρ)]
  have hζ_lt : ζ < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hζ₀_lt) (div_pos hν hρ))
  exact (proposition_NysSSNPrecond hn hp hb hr A w hφ'' e hperm hν hνρ hζ₀_pos hζ₀_lt hδ_pos hδ_lt
    hb_size hr_size).trans (measureReal_mono fun _ hq ↦ ⟨hζ_pos, hζ_lt, hq.1, hq.2⟩)

end NystromSSN

/-! ### 2. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Positive `Fin 2` non-vacuity witness for Alaoui–Mahoney regularized Nyström error
(`lem:reg_nys_err_bnd`): for `H = diagonal ![2, 0]` and `Ω` with column `(1, 0)ᵀ` (`r = 1`),
`D_σ = diagonal ![2 / 3, 0]` at `σ = 1`, `‖CFC.sqrt D_σ * Ω * Ωᵀ * CFC.sqrt D_σ - D_σ‖ = 0`,
and `‖H - nystromApprox H Ω‖ ≤ 1 / (1 - 0)`. -/
theorem exists_norm_sub_nystromApprox_witness_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 1) ℝ),
      let σ : ℝ := 1
      let D_σ := H * (H + σ • 1)⁻¹
      H.PosSemidef ∧ H ≠ 0 ∧ Ω ≠ 0 ∧
        ‖CFC.sqrt D_σ * Ω * Ωᵀ * CFC.sqrt D_σ - D_σ‖ = 0 ∧
        ‖H - nystromApprox H Ω‖ ≤ σ / (1 - 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let Ω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hH_psd : H.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hH_ne0 : H ≠ 0 := fun h ↦ by simpa [H] using congrFun (congrFun h 0) 0
  have hΩ_ne0 : Ω ≠ 0 := fun h ↦ by simpa [Ω] using congrFun (congrFun h 0) 0
  have hH1_inv : (H + (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![1 / 3, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, Matrix.mul_apply]
  have hD_eq : H * (H + (1 : ℝ) • 1)⁻¹ = Matrix.diagonal ![2 / 3, 0] := by
    rw [hH1_inv]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, Matrix.mul_apply]
  have hR_eq : CFC.sqrt (H * (H + (1 : ℝ) • 1)⁻¹) =
      Matrix.diagonal ![Real.sqrt (2 / 3), 0] := by
    rw [hD_eq]
    have h1 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![2 / 3, 0] :=
      Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num)
    have h2 : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal ![Real.sqrt (2 / 3), 0] :=
      Matrix.nonneg_iff_posSemidef.mpr (by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;>
          [exact Real.sqrt_nonneg _; exact le_rfl])
    exact (CFC.sqrt_eq_iff (Matrix.diagonal ![2 / 3, 0])
      (Matrix.diagonal ![Real.sqrt (2 / 3), 0]) h1 h2).mpr (by
        ext i j; fin_cases i <;> fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
            Matrix.cons_val_zero]
          exact Real.mul_self_sqrt (by norm_num)
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply]
        · simp [Matrix.mul_apply])
  have happrox :
      ‖CFC.sqrt (H * (H + (1 : ℝ) • 1)⁻¹) * Ω * Ωᵀ *
          CFC.sqrt (H * (H + (1 : ℝ) • 1)⁻¹) - H * (H + (1 : ℝ) • 1)⁻¹‖ = 0 := by
    rw [hR_eq, hD_eq]
    have heq : Matrix.diagonal ![Real.sqrt (2 / 3), 0] * Ω * Ωᵀ *
        Matrix.diagonal ![Real.sqrt (2 / 3), 0] - Matrix.diagonal ![2 / 3, 0] = 0 := by
      have hΩΩ : Ω * Ωᵀ = Matrix.diagonal ![(1 : ℝ), 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, Matrix.mul_apply]
      rw [Matrix.mul_assoc (Matrix.diagonal ![Real.sqrt (2 / 3), 0]) Ω,
        Matrix.mul_assoc (Matrix.diagonal ![Real.sqrt (2 / 3), 0]) (Ω * Ωᵀ), hΩΩ]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.sub_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, one_mul,
          Matrix.zero_apply]
        rw [Real.mul_self_sqrt (by norm_num), sub_self]
      · simp
      · simp
      · simp
    rw [heq, norm_zero]
  exact ⟨H, Ω, hH_psd, hH_ne0, hΩ_ne0, happrox,
    norm_sub_nystromApprox_le hH_psd Ω one_pos zero_lt_one happrox.le⟩

private lemma effectiveDimMat_le_dim {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) : effectiveDimMat H ρ ≤ (p : ℝ) := by
  rw [effectiveDimMat_eq_sum_eigenvalues hH hρ]
  calc ∑ j : Fin p, hH.isHermitian.eigenvalues j / (hH.isHermitian.eigenvalues j + ρ)
      ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have hlam : 0 ≤ hH.isHermitian.eigenvalues j := hH.eigenvalues_nonneg j
        exact (div_le_one (by linarith)).mpr (by linarith)
    _ = (p : ℝ) := by simp

/-- **Strict-subsampling (`b_H = 2 < n = 3`, `p = 2`) non-vacuity witness** directly invoking
`proposition_NysSSNPrecond_isSpectralApprox` on a concrete GLM (`A ≠ 0`, `φ'' = 1`, `ν = ρ = 1`,
`ζ₀ = 1 / 2`, `δ = 1 / 2`) where `nystromApprox` varies across permutations. -/
theorem exists_nyssn_witness_fin_two :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (μ₀ : Measure Ω₀) (perm : Ω₀ → Equiv.Perm (Fin 3))
      (A : Matrix (Fin 3) (Fin 2) ℝ) (r : ℕ),
      0 < r ∧
      let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
      let φ'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
      let M := Matrix.diagonal (fun i : Fin 3 ↦ Real.sqrt (φ'' i ((A *ᵥ (0 : Fin 2 → ℝ)) i))) * A
      IsUniformFintype perm μ₀ ∧ A ≠ 0 ∧
        (∃ (ω₁ ω₂ : Ω₀) (Ω : Matrix (Fin 2) (Fin r) ℝ),
          nystromApprox (glmHessian (A.submatrix (fun t ↦ perm ω₁ (e t)) id)
            (fun t ↦ φ'' (perm ω₁ (e t))) 0) Ω ≠
            nystromApprox (glmHessian (A.submatrix (fun t ↦ perm ω₂ (e t)) id)
              (fun t ↦ φ'' (perm ω₂ (e t))) 0) Ω) ∧
        32 * (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
          Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 / 2 : ℝ)) / ((1 / 2 : ℝ) / 3) ^ 2 ≤ 2 ∧
        (∀ ω : Ω₀,
          nystromJointGaussianConst * (effectiveDimMat (glmHessian
            (A.submatrix (fun t ↦ perm ω (e t)) id) (fun t ↦ φ'' (perm ω (e t))) 0) 1 +
            Real.log (4 / (1 / 2 : ℝ))) / (1 / 2 : ℝ) ^ 2 ≤ (r : ℝ)) ∧
        1 - (1 / 2 : ℝ) ≤ (μ₀.prod (TauCeti.Probability.stdGaussianMatrix 2 r)).real
          {q : Ω₀ × Matrix (Fin 2) (Fin r) ℝ |
            let B := fun t ↦ perm q.1 (e t)
            IsSpectralApprox (1 - (1 - (1 / 2 : ℝ)) * (1 / 1))
              (nystromApprox (glmHessian (A.submatrix B id) (fun t ↦ φ'' (B t)) 0) q.2 +
                (1 : ℝ) • 1)
              (glmRegHessian A φ'' 1 0)} := by
  let mSpace : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let mSing : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ₀, _, hperm⟩ := @exists_isUniformFintype _ _ _ mSpace mSing
  let A : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 / 100
      else if i.val = 1 ∧ j.val = 1 then 1 / 100 else 0
  let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
  let φ'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 1
  set M := Matrix.diagonal (fun i : Fin 3 ↦ Real.sqrt (φ'' i ((A *ᵥ (0 : Fin 2 → ℝ)) i))) * A
  let r : ℕ :=
    Nat.ceil (nystromJointGaussianConst * (2 + Real.log 8) / (1 / 2 : ℝ) ^ 2) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [A] at h00
  let Ω_w : Matrix (Fin 2) (Fin r) ℝ := Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  have hdiff :
      nystromApprox (glmHessian (A.submatrix (fun t ↦ (1 : Equiv.Perm (Fin 3)) (e t)) id)
          (fun t ↦ φ'' ((1 : Equiv.Perm (Fin 3)) (e t))) 0) Ω_w ≠
        nystromApprox (glmHessian (A.submatrix (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) id)
          (fun t ↦ φ'' ((Equiv.swap (0 : Fin 3) 2) (e t))) 0) Ω_w := by
    have hs0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := Equiv.swap_apply_left 0 2
    have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hH2_row0 : ∀ j : Fin 2,
        glmHessian (A.submatrix (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) id)
          (fun t ↦ φ'' ((Equiv.swap (0 : Fin 3) 2) (e t))) 0 0 j = 0 := by
      intro j
      rw [glmHessian_eq_sum_vecMulVec]
      simp [Matrix.smul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, e, hs0, hs1, A, φ'']
    have hnys2 :
        nystromApprox (glmHessian (A.submatrix (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) id)
          (fun t ↦ φ'' ((Equiv.swap (0 : Fin 3) 2) (e t))) 0) Ω_w = 0 := by
      set H2 := glmHessian (A.submatrix (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) id)
        (fun t ↦ φ'' ((Equiv.swap (0 : Fin 3) 2) (e t))) 0
      have hH2Ω : H2 * Ω_w = 0 := by
        ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        have hk0 : ∀ (x : Fin 2), x ≠ 0 → Ω_w x k = 0 := fun x hx ↦ by
          dsimp only [Ω_w]; rw [Matrix.of_apply, ite_eq_right_iff]
          exact fun h ↦ False.elim (hx (Fin.ext h.1))
        have hcol1 : Ω_w 1 k = 0 := hk0 1 (by decide)
        rw [hcol1, mul_zero, add_zero]
        have hsym2 : H2ᵀ = H2 := (isSymm_glmHessian
          (A.submatrix (fun t ↦ (Equiv.swap (0 : Fin 3) 2) (e t)) id)
          (fun t ↦ φ'' ((Equiv.swap (0 : Fin 3) 2) (e t))) 0).eq
        have hi0 : H2 i 0 = 0 := by
          have := congrFun (congrFun hsym2 i) 0
          rw [Matrix.transpose_apply] at this
          rw [← this]; exact hH2_row0 i
        rw [hi0, zero_mul]
      rw [nystromApprox_def, hH2Ω, Matrix.zero_mul, Matrix.zero_mul]
    have hH1_mat :
        glmHessian (A.submatrix (fun t ↦ (1 : Equiv.Perm (Fin 3)) (e t)) id)
          (fun t ↦ φ'' ((1 : Equiv.Perm (Fin 3)) (e t))) 0 =
        Matrix.diagonal ![(1 / 20000 : ℝ), 1 / 20000] := by
      rw [glmHessian_eq_sum_vecMulVec]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply, e, A, φ''] <;>
        norm_num
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hnys2, hH1_mat, nystromApprox_def] at h00
    set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 20000 : ℝ), 1 / 20000]
    have hDO : D * Ω_w = (1 / 20000 : ℝ) • Ω_w := by
      ext i k; fin_cases i <;> simp [D, Ω_w, Matrix.mul_apply, Fin.sum_univ_two]
    let d_mat : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j : Fin r ↦ if j.val = 0 then (1 / 20000 : ℝ) else 0
    let d_pinv : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun j : Fin r ↦ if j.val = 0 then (20000 : ℝ) else 0
    have hOD : Ω_wᵀ * (D * Ω_w) = d_mat := by
      ext j₁ j₂; rw [hDO, Matrix.mul_apply, Fin.sum_univ_two]
      have hrow1 (j : Fin r) : Ω_w 1 j = 0 := by
        dsimp only [Ω_w]; rw [Matrix.of_apply, ite_eq_right_iff]; exact fun h ↦ by omega
      have h0_eq : ∀ j : Fin r, j.val = 0 → Ω_w 0 j = 1 := fun j hj0 ↦ by
        dsimp only [Ω_w]; rw [Matrix.of_apply, ite_eq_left_iff]; exact fun h ↦ absurd ⟨rfl, hj0⟩ h
      have h0_ne : ∀ j : Fin r, j.val ≠ 0 → Ω_w 0 j = 0 := fun j hj0 ↦ by
        dsimp only [Ω_w]; rw [Matrix.of_apply, ite_eq_right_iff]; exact fun h ↦ absurd h.2 hj0
      simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hrow1, mul_zero, add_zero]
      by_cases hj : j₁ = j₂
      · subst hj
        by_cases hj0 : j₁.val = 0
        · rw [h0_eq j₁ hj0, mul_one, one_mul]
          simp only [d_mat, Matrix.diagonal_apply_eq, hj0, ↓reduceIte]
        · rw [h0_ne j₁ hj0, mul_zero, zero_mul]
          simp only [d_mat, Matrix.diagonal_apply_eq, hj0, ↓reduceIte]
      · simp only [d_mat, Matrix.diagonal_apply_ne _ hj]
        by_cases hj1 : j₁.val = 0
        · have hj2 : j₂.val ≠ 0 := fun h ↦ hj (Fin.ext (hj1.trans h.symm))
          rw [h0_ne j₂ hj2, mul_zero, mul_zero]
        · rw [h0_ne j₁ hj1, zero_mul]
    have hpinv : d_mat.hermitianPseudoInverse = d_pinv := by
      have hm1 : d_mat * d_pinv =
          Matrix.diagonal fun j : Fin r ↦ if j.val = 0 then (1 : ℝ) else 0 := by
        ext j₁ j₂; rw [Matrix.diagonal_mul_diagonal]
        by_cases hj : j₁ = j₂
        · subst hj
          by_cases hj0 : j₁.val = 0
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte]; norm_num
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte, mul_zero]
        · simp only [Matrix.diagonal_apply_ne _ hj]
      have hm2 : d_pinv * d_mat =
          Matrix.diagonal fun j : Fin r ↦ if j.val = 0 then (1 : ℝ) else 0 := by
        ext j₁ j₂; rw [Matrix.diagonal_mul_diagonal]
        by_cases hj : j₁ = j₂
        · subst hj
          by_cases hj0 : j₁.val = 0
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte]; norm_num
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte, mul_zero]
        · simp only [Matrix.diagonal_apply_ne _ hj]
      refine (Matrix.eq_hermitianPseudoInverse_of_penrose (Matrix.isHermitian_diagonal _)
        ?_ ?_ (hm1 ▸ Matrix.isHermitian_diagonal _) (hm2 ▸ Matrix.isHermitian_diagonal _)).symm
      · rw [hm1, Matrix.diagonal_mul_diagonal]
        ext j₁ j₂; by_cases hj : j₁ = j₂
        · subst hj
          by_cases hj0 : j₁.val = 0
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte, one_mul]
          · simp only [Matrix.diagonal_apply_eq, hj0, ↓reduceIte, zero_mul]
        · simp only [Matrix.diagonal_apply_ne _ hj]
      · rw [hm2, Matrix.diagonal_mul_diagonal]
        ext j₁ j₂; by_cases hj : j₁ = j₂
        · subst hj
          by_cases hj0 : j₁.val = 0
          · simp only [d_pinv, Matrix.diagonal_apply_eq, hj0, ↓reduceIte, one_mul]
          · simp only [d_pinv, Matrix.diagonal_apply_eq, hj0, ↓reduceIte, zero_mul]
        · simp only [d_pinv, Matrix.diagonal_apply_ne _ hj]
    have hM_eq : Ω_wᵀ * D * Ω_w = d_mat := (Matrix.mul_assoc _ _ _).trans hOD
    rw [hM_eq, hpinv, hDO] at h00
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.zero_apply] at h00
    have hΩ_ne : ∀ b : Fin r, b ≠ ⟨0, hr_pos⟩ → Ω_w 0 b = 0 := fun b hb ↦ by
      dsimp only [Ω_w]; rw [Matrix.of_apply, ite_eq_right_iff]
      exact fun h ↦ absurd (Fin.ext h.2) hb
    have hsum : (∑ x : Fin r, (∑ x_1 : Fin r,
        (1 / 20000 : ℝ) * Ω_w 0 x_1 * d_pinv x_1 x) * ((1 / 20000 : ℝ) * Ω_w 0 x)) = 1 / 20000 := by
      rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
      · rw [Finset.sum_eq_single ⟨0, hr_pos⟩]
        · simp [Ω_w, d_pinv]
        · intro b _ hb; rw [hΩ_ne b hb, mul_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro b _ hb; rw [hΩ_ne b hb, mul_zero, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum] at h00
    norm_num at h00
  have hcoh_le : ridgeLeverageCoherence M 1 * effectiveDim M 1 ≤ 1 / 10000 := by
    have h1 := ridgeLeverageCoherence_mul_effectiveDim_glm_le A (φ'' := φ'') 0 (ν := 1)
      (L_max := 1 / 10000) (by decide) one_pos (fun _ ↦ zero_le_one) fun i ↦ by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> simp [A, φ''] <;> norm_num
    simpa [M] using h1
  have hdeff_le : effectiveDim M 1 ≤ 3 := by simpa using effectiveDim_le_samples M zero_le_one
  have hdeff_nn : 0 ≤ effectiveDim M 1 := effectiveDim_nonneg M zero_le_one
  have hlog_le : Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 / 2 : ℝ)) ≤ 6 := by
    have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
      rw [← Real.exp_nat_mul] at hpow
      exact (by norm_num : (64 : ℝ) ≤ (2 : ℝ) ^ 6).trans (by simpa using hpow)
    refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
    linarith
  have hlog_nn : 0 ≤ Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 / 2 : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hb_size :
      32 * (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
        Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 / 2 : ℝ)) / ((1 / 2 : ℝ) / 3) ^ 2 ≤ 2 := by
    have hmul : (ridgeLeverageCoherence M 1 * effectiveDim M 1) *
        Real.log (4 * (effectiveDim M 1 + 1) / (1 / 2 / 2 : ℝ)) ≤ (1 / 10000 : ℝ) * 6 :=
      mul_le_mul hcoh_le hlog_le hlog_nn (by norm_num)
    rw [show ((1 / 2 : ℝ) / 3) ^ 2 = 1 / 36 by norm_num, div_eq_mul_inv]
    linarith
  have hr_size : ∀ ω : Equiv.Perm (Fin 3),
      nystromJointGaussianConst * (effectiveDimMat (glmHessian
        (A.submatrix (fun t ↦ ω (e t)) id) (fun t ↦ φ'' (ω (e t))) 0) 1 +
        Real.log (4 / (1 / 2 : ℝ))) / (1 / 2 : ℝ) ^ 2 ≤ (r : ℝ) := by
    intro ω
    have hHω_psd : (glmHessian (A.submatrix (fun t ↦ ω (e t)) id)
        (fun t ↦ φ'' (ω (e t))) 0).PosSemidef := posSemidef_glmHessian fun _ ↦ zero_le_one
    have hd_le2 : effectiveDimMat (glmHessian (A.submatrix (fun t ↦ ω (e t)) id)
        (fun t ↦ φ'' (ω (e t))) 0) 1 ≤ 2 := by
      simpa using effectiveDimMat_le_dim hHω_psd one_pos
    have h4div : (4 : ℝ) / (1 / 2 : ℝ) = 8 := by norm_num
    have hnum_le : nystromJointGaussianConst * (effectiveDimMat (glmHessian
        (A.submatrix (fun t ↦ ω (e t)) id) (fun t ↦ φ'' (ω (e t))) 0) 1 +
        Real.log (4 / (1 / 2 : ℝ))) / (1 / 2 : ℝ) ^ 2 ≤
        nystromJointGaussianConst * (2 + Real.log 8) / (1 / 2 : ℝ) ^ 2 := by
      rw [h4div]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
        nystromJointGaussianConst_pos.le) (by positivity)
    exact hnum_le.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  have hprob := @proposition_NysSSNPrecond_isSpectralApprox _ mSpace μ₀ 3 2 2 r
    (by decide) (by decide) (by decide) hr_pos A φ'' 0 (fun _ ↦ zero_le_one) e id hperm
    1 1 (1 / 2) (1 / 2) one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hb_size fun ω _ _ ↦ hr_size ω
  exact ⟨Equiv.Perm (Fin 3), mSpace, μ₀, id, A, r, hr_pos, hperm, hA_ne,
    ⟨1, Equiv.swap 0 2, Ω_w, hdiff⟩, hb_size, hr_size, hprob⟩

end Witnesses

end Papers.arxiv_2309_02014
