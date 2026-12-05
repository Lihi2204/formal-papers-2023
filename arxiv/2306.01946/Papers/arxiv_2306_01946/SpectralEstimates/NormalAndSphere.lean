/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.SpectralEstimates.IsotropicAndDiag

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normal and Uniform-Sphere Preconditioner Eigenvalue Estimates

Formalization of the Gamma-function eigenvalue lower and upper bounds of Lemma
`\label{lem:ev-estimates-M-normal-dist}` in Section 3.2 of `arXiv:2306.01946v2`:

1. **Standard Gaussian (`rdPrecondMatrix_stdGaussian_eigen_estimates`)**: for `2 < d` and
   `Aᵀ * A = U * diagonal lam * Uᵀ` with `U ∈ orthogonalGroup (Fin d) ℝ` and `∀ j, 0 < lam j`,
   `rdPrecondMatrix A (stdGaussian _)` is simultaneously diagonalized by `U` with eigenvalues
   `mu i` satisfying the Cauchy–Schwarz Gamma-function lower bound and AM–GM Gamma-function upper
   bound.
2. **Uniform sphere of radius `√d` (`rdPrecondMatrix_scaledSphereMeasure_eigen_estimates`)**:
   identical simultaneous diagonalization and Gamma-function eigenvalue bounds for
   `rdPrecondMatrix A (scaledSphereMeasure d)`.

## Main declarations

- `rdPrecondMatrix_stdGaussian_eigen_estimates`
- `rdPrecondMatrix_scaledSphereMeasure_eigen_estimates`

## Source correspondence (`ip_article.tex`)

- `\label{lem:ev-estimates-M-normal-dist}` (lines 798–849):
  `rdPrecondMatrix_stdGaussian_eigen_estimates`,
  `rdPrecondMatrix_scaledSphereMeasure_eigen_estimates`.

## Formalization Notes

- **Erratum 7 (`\label{lem:ev-estimates-M-normal-dist}`, line 798)**: replaces `m > d` with
  `∀ j, 0 < lam j` (covering `m ≥ d` with full column rank).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

section GammaEigenvalueEstimates

private lemma gamma_half_ratio_le_four_div_pi {d : ℕ} (hd : 2 ≤ d) :
    Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) ≤ 4 / Real.pi := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrec (k : ℕ) (hk : 1 ≤ k) :
      Real.Gamma (((k + 2 : ℕ) : ℝ) / 2) / Real.Gamma ((((k + 2 : ℕ) : ℝ) + 1) / 2) ≤
        Real.Gamma ((k : ℝ) / 2) / Real.Gamma (((k : ℝ) + 1) / 2) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [show (((k + 2 : ℕ) : ℝ) / 2) = (k : ℝ) / 2 + 1 from by push_cast; ring,
      show ((((k + 2 : ℕ) : ℝ) + 1) / 2) = ((k : ℝ) + 1) / 2 + 1 from by push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      show ((k : ℝ) / 2 * Real.Gamma ((k : ℝ) / 2)) /
          (((k : ℝ) + 1) / 2 * Real.Gamma (((k : ℝ) + 1) / 2)) =
        ((k : ℝ) / ((k : ℝ) + 1)) *
          (Real.Gamma ((k : ℝ) / 2) / Real.Gamma (((k : ℝ) + 1) / 2)) from by field_simp]
    exact mul_le_of_le_one_left
      (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le)
      ((div_le_one (by positivity)).mpr (by linarith))
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · omega
    · rw [show ((2 : ℕ) : ℝ) / 2 = 1 from by norm_num,
        show (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 from by norm_num,
        Real.Gamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        show 1 / ((1 / 2 : ℝ) * Real.sqrt Real.pi) = 2 / Real.sqrt Real.pi from by ring,
        div_le_div_iff₀ (Real.sqrt_pos.mpr hpi_pos) hpi_pos]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hpi_pos.le]
      nlinarith [Real.pi_lt_four]
    · rcases eq_or_lt_of_le (show 3 ≤ k + 3 by omega) with hk3 | hk3
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 from by norm_num,
          show (((3 : ℕ) : ℝ) + 1) / 2 = 1 + 1 from by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, Real.Gamma_one_half_eq, one_mul, div_one,
          one_div, inv_mul_eq_div, div_le_div_iff₀ two_pos hpi_pos]
        have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
          rw [← Real.sqrt_sq zero_le_two]
          exact Real.sqrt_lt_sqrt hpi_pos.le (by linarith [Real.pi_lt_four])
        nlinarith [Real.pi_lt_four]
      · exact (hrec (k + 1) (by omega)).trans (ih (k + 1) (by omega) (by omega))

private lemma stdGaussian_pi_lower_bound {d : ℕ} [NeZero d] (hd2 : 2 ≤ d)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j) (i : Fin d) :
    (2 * ∑ j : Fin d, lam j)⁻¹ *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤
      ∫ z : Fin d → ℝ, z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let D : (Fin d → ℝ) → ℝ := fun z ↦ ∑ j : Fin d, lam j * z j ^ 2
  let f : (Fin d → ℝ) → ℝ := fun z ↦ |z i| / Real.sqrt (D z)
  let g : (Fin d → ℝ) → ℝ := fun z ↦ Real.sqrt (D z)
  have hD_nn (z : Fin d → ℝ) : 0 ≤ D z :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _)
  have hfg (z : Fin d → ℝ) : f z * g z = |z i| := by
    dsimp only [f, g]
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hDz_pos : 0 < D z := lt_of_lt_of_le (mul_pos (hlam i) (sq_pos_iff.mpr hzi))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _)) (Finset.mem_univ i))
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hDz_pos).ne']
  have hf_sq (z : Fin d → ℝ) : f z ^ 2 = z i ^ 2 / D z := by
    dsimp only [f]
    by_cases hDz : D z = 0
    · have hterm := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg (z j)))
        (Finset.mem_univ i)
      have hzi_sq : z i ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (hlam i)
      have hzi : z i = 0 := sq_eq_zero_iff.mp (le_antisymm hzi_sq (sq_nonneg _))
      simp [hzi, hDz]
    · rw [div_pow, sq_abs, Real.sq_sqrt (hD_nn z)]
  have hg_sq (z : Fin d → ℝ) : g z ^ 2 = D z := Real.sq_sqrt (hD_nn z)
  have hf_bound (z : Fin d → ℝ) : ‖f z‖ ≤ Real.sqrt (lam i)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [hf_sq]
    by_cases hDz : D z = 0
    · simp [hDz, (hlam i).le]
    · have hDz_pos : 0 < D z := lt_of_le_of_ne (hD_nn z) (Ne.symm hDz)
      have hterm := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg (z j)))
        (Finset.mem_univ i)
      rw [div_le_iff₀ hDz_pos]
      calc
        z i ^ 2 = (lam i)⁻¹ * (lam i * z i ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hlam i).ne', one_mul]
        _ ≤ (lam i)⁻¹ * D z := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr (hlam i).le)
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  have hmem_f : MemLp f 2 γd :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (Real.sqrt (lam i)⁻¹)
      (Eventually.of_forall hf_bound)
  have hz_sq_int (j : Fin d) : Integrable (fun z : Fin d → ℝ ↦ z j ^ 2) γd := by
    have h1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      simpa only [id_eq, ← sq] using
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    exact integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) h1
  have hmem_g : MemLp g 2 γd := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    simpa only [hg_sq] using integrable_finsetSum Finset.univ fun j _ ↦ (hz_sq_int j).const_mul _
  set A := ∫ z, f z ^ 2 ∂γd
  set B := ∫ z, f z * g z ∂γd
  set C := ∫ z, g z ^ 2 ∂γd
  have hB_eq : B = Real.sqrt (2 / Real.pi) := by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    rw [show B = ∫ z, |z i| ∂γd from integral_congr_ae (Eventually.of_forall hfg),
      show ∫ z : Fin d → ℝ, |z i| ∂γd = ∫ t : ℝ, |t| ∂gaussianReal 0 1 from by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (continuous_abs.measurable.aestronglyMeasurable)],
      integral_abs_gaussianReal 1]
    simp
  have hC_eq : C = ∑ j : Fin d, lam j := by
    have heval (j : Fin d) : ∫ z : Fin d → ℝ, z j ^ 2 ∂γd = 1 := by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
      rw [show ∫ z : Fin d → ℝ, z j ^ 2 ∂γd = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 from by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (continuous_pow 2).measurable.aestronglyMeasurable],
        integral_sq_gaussianReal 0 1]
      simp
    calc
      C = ∫ z, ∑ j : Fin d, lam j * z j ^ 2 ∂γd := integral_congr_ae (Eventually.of_forall hg_sq)
      _ = ∑ j : Fin d, lam j * ∫ z, z j ^ 2 ∂γd := by
          rw [integral_finsetSum Finset.univ fun j _ ↦ (hz_sq_int j).const_mul _]
          simp_rw [integral_const_mul]
      _ = ∑ j : Fin d, lam j := by simp [heval]
  have hC_pos : 0 < C := hC_eq ▸ Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  have hfg_int : Integrable (fun z ↦ f z * g z) γd := hmem_f.integrable_mul hmem_g
  have hdisc : 0 ≤ C * (A * C - B ^ 2) := by
    have hexp : ∫ z, (C * f z - B * g z) ^ 2 ∂γd = C * (A * C - B ^ 2) := by
      rw [integral_congr_ae (Eventually.of_forall fun z ↦
        show (C * f z - B * g z) ^ 2 =
          (C ^ 2 * f z ^ 2 - (2 * C * B) * (f z * g z)) + B ^ 2 * g z ^ 2 from by ring)]
      rw [integral_add (f := fun z ↦ C ^ 2 * f z ^ 2 - (2 * C * B) * (f z * g z))
          ((hmem_f.integrable_sq.const_mul _).sub (hfg_int.const_mul _))
          (hmem_g.integrable_sq.const_mul _),
        integral_sub (f := fun z ↦ C ^ 2 * f z ^ 2) (g := fun z ↦ (2 * C * B) * (f z * g z))
          (hmem_f.integrable_sq.const_mul _) (hfg_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      change C ^ 2 * A - (2 * C * B) * B + B ^ 2 * C = C * (A * C - B ^ 2); ring
    linarith [integral_nonneg (μ := γd) fun z ↦ sq_nonneg (C * f z - B * g z)]
  have hcs : B ^ 2 ≤ A * C := sub_nonneg.mp <| nonneg_of_mul_nonneg_right hdisc hC_pos
  have hA_eq : A = ∫ z : Fin d → ℝ, z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2) ∂γd :=
    integral_congr_ae (Eventually.of_forall hf_sq)
  rw [hB_eq, Real.sq_sqrt (by positivity), hC_eq, hA_eq] at hcs
  have hhalf : (1 / 2 : ℝ) * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤
      2 / Real.pi :=
    (mul_le_mul_of_nonneg_left (gamma_half_ratio_le_four_div_pi hd2) (by norm_num)).trans_eq
      (by ring)
  have hsum_pos : 0 < ∑ j : Fin d, lam j := hC_eq ▸ hC_pos
  calc
    (2 * ∑ j : Fin d, lam j)⁻¹ * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))
        = (∑ j : Fin d, lam j)⁻¹ *
            ((1 / 2 : ℝ) * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2))) := by
          rw [mul_inv]; ring
    _ ≤ (∑ j : Fin d, lam j)⁻¹ * (2 / Real.pi) :=
        mul_le_mul_of_nonneg_left hhalf (inv_nonneg.mpr hsum_pos.le)
    _ ≤ ∫ z : Fin d → ℝ, z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2) ∂γd := by
        rw [← div_eq_inv_mul, div_le_iff₀ hsum_pos]; exact hcs

private lemma integrable_rayleigh_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : Type*} [Fintype n] (f : n → α → ℝ)
    (hf : ∀ j, Measurable (f j)) {lam : n → ℝ} (hlam : ∀ j, 0 < lam j) (i : n) :
    Integrable (fun x ↦ f i x ^ 2 / ∑ j, lam j * f j x ^ 2) μ := by
  have hm : Measurable (fun x ↦ f i x ^ 2 / ∑ j, lam j * f j x ^ 2) :=
    ((hf i).pow_const 2).div (Finset.measurable_sum _ fun j _ ↦ ((hf j).pow_const 2).const_mul _)
  refine Integrable.of_bound hm.aestronglyMeasurable (lam i)⁻¹ (Eventually.of_forall fun x ↦ ?_)
  have hsum_nn : 0 ≤ ∑ j, lam j * f j x ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hsum_nn)]
  by_cases hsq : f i x ^ 2 = 0
  · simp [hsq, (hlam i).le]
  · exact (div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (hlam i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hsq)))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg (f j x)))
        (Finset.mem_univ i))).trans_eq (by
      rw [div_eq_mul_inv, mul_inv, mul_comm (lam i)⁻¹, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul])

private lemma rademacher_or_gaussian_rpow_eq (a t : ℝ) :
    Real.exp (-(t ^ 2 / 2)) * (t ^ 2) ^ a = |t| ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  rw [show -(t ^ 2 / 2) = -(1 / 2 : ℝ) * t ^ 2 by ring, ← sq_abs t, ← Real.rpow_natCast |t| 2,
    ← Real.rpow_mul (abs_nonneg t)]
  simp [mul_comm]

private lemma integrable_sq_rpow_gaussianReal {a : ℝ} (ha : -1 / 2 < a) :
    Integrable (fun t : ℝ ↦ (t ^ 2) ^ a) (gaussianReal 0 1) := by
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one, mul_assoc]
  refine Integrable.const_mul ?_ _
  simp_rw [rademacher_or_gaussian_rpow_eq a]
  have h_pos := integrable_rpow_mul_exp_neg_mul_sq one_half_pos (by linarith : -1 < 2 * a)
  have hIoi : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (Set.Ioi 0) :=
    h_pos.integrableOn.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIio : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      (Set.Iio 0) :=
    h_pos.comp_neg.integrableOn.congr_fun (fun t ht ↦ by
      dsimp only; rw [abs_of_neg ht, neg_sq]) measurableSet_Iio
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

private lemma integral_sq_rpow_gaussianReal {a : ℝ} (ha : -1 / 2 < a) :
    ∫ t : ℝ, (t ^ 2) ^ a ∂gaussianReal 0 1 =
      (2 : ℝ) ^ a * Real.Gamma (a + 1 / 2) / Real.sqrt Real.pi := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one, mul_assoc, integral_const_mul,
    rademacher_or_gaussian_rpow_eq a]
  have h_abs : ∫ t : ℝ, |t| ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
      2 * ∫ t : ℝ in Set.Ioi 0, t ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← integral_comp_abs (f := fun y : ℝ ↦ y ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * y ^ 2))]
    congr 1; ext t; rw [sq_abs]
  have hIoi : ∫ t : ℝ in Set.Ioi 0, t ^ (2 * a) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
      (1 / 2 : ℝ) ^ (-(2 * a + 1) / 2) * (1 / 2) * Real.Gamma ((2 * a + 1) / 2) := by
    rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * a) (b := 1 / 2)
      two_pos (by linarith) one_half_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_two]
  have hsqrt_2pi : (Real.sqrt (2 * Real.pi))⁻¹ =
      (2 : ℝ) ^ (-1 / 2 : ℝ) * (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv, Real.inv_sqrt_eq_rpow]
  have hhalf_pow : (1 / 2 : ℝ) ^ (-(2 * a + 1) / 2) = (2 : ℝ) ^ (a + 1 / 2) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
  have h2_pow : (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 * ((2 : ℝ) ^ (a + 1 / 2) * (1 / 2))) =
      (2 : ℝ) ^ a := by
    calc (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 * ((2 : ℝ) ^ (a + 1 / 2) * (1 / 2)))
        = (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (a + 1 / 2) := by ring
      _ = (2 : ℝ) ^ ((-1 / 2 : ℝ) + (a + 1 / 2)) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ a := by congr 1; ring
  rw [h_abs, hIoi, hsqrt_2pi, hhalf_pow, show (2 * a + 1) / 2 = a + 1 / 2 by ring,
    show (2 : ℝ) ^ (-1 / 2 : ℝ) * (Real.sqrt Real.pi)⁻¹ *
        (2 * ((2 : ℝ) ^ (a + 1 / 2) * (1 / 2) * Real.Gamma (a + 1 / 2))) =
      ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 * ((2 : ℝ) ^ (a + 1 / 2) * (1 / 2)))) *
        Real.Gamma (a + 1 / 2) * (Real.sqrt Real.pi)⁻¹ by ring, h2_pow, ← div_eq_mul_inv]

private lemma stdGaussian_pi_upper_bound {d : ℕ} (hd : 2 < d)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j) (i : Fin d) :
    ∫ z : Fin d → ℝ, z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
      ((d : ℝ) * (∏ j : Fin d, lam j) ^ ((d : ℝ)⁻¹))⁻¹ *
        Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (3 / 2 - (d : ℝ)⁻¹) *
        Real.Gamma (1 / 2 - (d : ℝ)⁻¹) ^ (d - 1) := by
  let _ : NeZero d := ⟨by omega⟩
  let γd : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hprod_lam_pos : 0 < ∏ j : Fin d, lam j := Finset.prod_pos fun j _ ↦ hlam j
  have h_ae_ne : ∀ᵐ z ∂γd, ∀ j : Fin d, z j ≠ 0 := by
    rw [ae_all_iff]; intro j
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hzero : γd ((fun z : Fin d → ℝ ↦ z j) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0),
        (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).map_eq, measure_singleton]
    rw [ae_iff]; convert hzero using 2; ext z; simp
  let b : Fin d → ℝ := fun j ↦ if j = i then 1 - (d : ℝ)⁻¹ else -(d : ℝ)⁻¹
  have hb_gt (j : Fin d) : -1 / 2 < b j := by
    have hinv_lt : (d : ℝ)⁻¹ < 1 / 2 := by
      rw [one_div, inv_lt_inv₀ hd_pos zero_lt_two]; exact_mod_cast hd
    by_cases hj : j = i <;> simp only [b, hj, ↓reduceIte] <;> linarith
  have hprod_int : Integrable (fun z : Fin d → ℝ ↦ ∏ j : Fin d, (z j ^ 2) ^ (b j)) γd :=
    Integrable.fintype_prod fun j ↦ integrable_sq_rpow_gaussianReal (hb_gt j)
  have hlhs_int : Integrable (fun z : Fin d → ℝ ↦ z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2)) γd :=
    integrable_rayleigh_bound γd (fun j z ↦ z j) measurable_pi_apply hlam i
  let C := ((d : ℝ) * (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹)⁻¹
  have hpt_ae : (fun z : Fin d → ℝ ↦ z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2)) ≤ᵐ[γd]
      fun z ↦ C * ∏ j : Fin d, (z j ^ 2) ^ (b j) := by
    filter_upwards [h_ae_ne] with z hz
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin d ↦ (d : ℝ)⁻¹) (fun j ↦ lam j * z j ^ 2)
      (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) (by simp [hd_pos.ne'])
      (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg _))
    rw [show (∑ j : Fin d, (d : ℝ)⁻¹ * (lam j * z j ^ 2)) =
        (d : ℝ)⁻¹ * ∑ j : Fin d, lam j * z j ^ 2 from by rw [Finset.mul_sum],
      show (∏ j : Fin d, (lam j * z j ^ 2) ^ (d : ℝ)⁻¹) =
        (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ * ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹ from by
          rw [← Real.finsetProd_rpow Finset.univ lam (fun j _ ↦ (hlam j).le),
            ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ Real.mul_rpow (hlam j).le (sq_nonneg _)] at hgm
    have hden_ge : (d : ℝ) * (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ *
          ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹ ≤
        ∑ j : Fin d, lam j * z j ^ 2 := by
      calc (d : ℝ) * (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ * ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹
          = (d : ℝ) * ((∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ *
              ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹) := mul_assoc _ _ _
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹ * ∑ j : Fin d, lam j * z j ^ 2) :=
            mul_le_mul_of_nonneg_left hgm hd_pos.le
        _ = ∑ j : Fin d, lam j * z j ^ 2 := by
            rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
    have hlhs_pos : 0 < (d : ℝ) * (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ *
        ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹ :=
      mul_pos (mul_pos hd_pos (Real.rpow_pos_of_pos hprod_lam_pos _))
        (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hz j)) _)
    refine (div_le_div_of_nonneg_left (sq_nonneg _) hlhs_pos hden_ge).trans_eq ?_
    have hinv_prod : (∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹)⁻¹ =
        ∏ j : Fin d, (z j ^ 2) ^ (-(d : ℝ)⁻¹) := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_neg (sq_nonneg (z j)) _).symm
    have hsplit : z i ^ 2 * ∏ j : Fin d, (z j ^ 2) ^ (-(d : ℝ)⁻¹) =
        ∏ j : Fin d, (z j ^ 2) ^ (b j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (z j ^ 2) ^ (-(d : ℝ)⁻¹))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (z j ^ 2) ^ (b j)) (Finset.mem_univ i),
        ← mul_assoc]
      have hi_eq : z i ^ 2 * (z i ^ 2) ^ (-(d : ℝ)⁻¹) = (z i ^ 2) ^ (b i) := by
        conv_lhs => lhs; rw [← Real.rpow_one (z i ^ 2)]
        rw [← Real.rpow_add (sq_pos_of_ne_zero (hz i))]; simp [b, sub_eq_add_neg]
      rw [hi_eq]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by simp [b, (Finset.mem_erase.mp hj).1])
    rw [show z i ^ 2 / ((d : ℝ) * (∏ j : Fin d, lam j) ^ (d : ℝ)⁻¹ *
          ∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹) =
        C * (z i ^ 2 * (∏ j : Fin d, (z j ^ 2) ^ (d : ℝ)⁻¹)⁻¹) from by
          dsimp only [C]; rw [div_eq_mul_inv, mul_inv]; ring, hinv_prod, hsplit]
  have hmono := integral_mono_ae hlhs_int (hprod_int.const_mul C) hpt_ae
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun j t ↦ (t ^ 2) ^ (b j)] at hmono
  refine hmono.trans_eq ?_
  have hi_val : ∫ t : ℝ, (t ^ 2) ^ (b i) ∂gaussianReal 0 1 =
      2 ^ (1 - (d : ℝ)⁻¹) * Real.Gamma (3 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi := by
    have hb_i : b i = 1 - (d : ℝ)⁻¹ := by simp [b]
    rw [hb_i, integral_sq_rpow_gaussianReal (hb_i ▸ hb_gt i),
      show 1 - (d : ℝ)⁻¹ + 1 / 2 = 3 / 2 - (d : ℝ)⁻¹ by ring]
  have hj_val (j : Fin d) (hj : j ∈ Finset.univ.erase i) :
      ∫ t : ℝ, (t ^ 2) ^ (b j) ∂gaussianReal 0 1 =
        2 ^ (-(d : ℝ)⁻¹) * Real.Gamma (1 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hb_j : b j = -(d : ℝ)⁻¹ := by simp [b, hji]
    rw [hb_j, integral_sq_rpow_gaussianReal (hb_j ▸ hb_gt j),
      show -(d : ℝ)⁻¹ + 1 / 2 = 1 / 2 - (d : ℝ)⁻¹ by ring]
  have hprod_eval : (∏ j : Fin d, ∫ t : ℝ, (t ^ 2) ^ (b j) ∂gaussianReal 0 1) =
      (2 ^ (1 - (d : ℝ)⁻¹) * Real.Gamma (3 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi) *
        (2 ^ (-(d : ℝ)⁻¹) * Real.Gamma (1 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ ∫ t : ℝ, (t ^ 2) ^ (b j) ∂gaussianReal 0 1) (Finset.mem_univ i),
      hi_val, Finset.prod_congr rfl hj_val, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have h2_pow : (2 : ℝ) ^ (1 - (d : ℝ)⁻¹) * ((2 : ℝ) ^ (-(d : ℝ)⁻¹)) ^ (d - 1) = 1 := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos,
      Nat.cast_sub (by omega), Nat.cast_one,
      show (1 - (d : ℝ)⁻¹) + -(d : ℝ)⁻¹ * ((d : ℝ) - 1) = 0 from by
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp; ring, Real.rpow_zero]
  have hpi_pow : (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt Real.pi)⁻¹) ^ (d - 1) =
      Real.pi ^ (-(d : ℝ) / 2) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    exact Real.inv_sqrt_pow_eq_rpow Real.pi_pos.le d
  rw [hprod_eval, show C *
        ((2 ^ (1 - (d : ℝ)⁻¹) * Real.Gamma (3 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi) *
          (2 ^ (-(d : ℝ)⁻¹) * Real.Gamma (1 / 2 - (d : ℝ)⁻¹) / Real.sqrt Real.pi) ^ (d - 1)) =
      C * ((2 : ℝ) ^ (1 - (d : ℝ)⁻¹) * ((2 : ℝ) ^ (-(d : ℝ)⁻¹)) ^ (d - 1)) *
        ((Real.sqrt Real.pi)⁻¹ * ((Real.sqrt Real.pi)⁻¹) ^ (d - 1)) *
        Real.Gamma (3 / 2 - (d : ℝ)⁻¹) * Real.Gamma (1 / 2 - (d : ℝ)⁻¹) ^ (d - 1) from by
      rw [div_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv]; ring, h2_pow, mul_one, hpi_pow]

/-- Standard Gaussian preconditioner eigenvalue bounds: for `2 < d` and `Aᵀ * A = U * diagonal lam *
Uᵀ` with `U ∈ orthogonalGroup (Fin d) ℝ` and `∀ j, 0 < lam j`, `rdPrecondMatrix A (stdGaussian
_)` is simultaneously diagonalized by `U` with eigenvalues `mu i` satisfying the Gamma-function
lower and upper estimates. -/
theorem rdPrecondMatrix_stdGaussian_eigen_estimates {m d : ℕ} (hd : 2 < d)
    (A : Matrix (Fin m) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j : Fin d, 0 < lam j) (hATA : Aᵀ * A = U * diagonal lam * Uᵀ) :
    let u : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (U.col i)
    let mu : Fin d → ℝ := fun i ↦
      ∫ x, ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))
    rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin d))) = U * diagonal mu * Uᵀ ∧
      (∀ i : Fin d,
        (rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin d)))).toEuclideanLin (u i) =
          mu i • u i) ∧
      (∀ i : Fin d,
        (2 * ∑ j : Fin d, lam j)⁻¹ *
            (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤ mu i) ∧
      (∀ i : Fin d,
        mu i ≤ ((d : ℝ) * (∏ j : Fin d, lam j) ^ ((d : ℝ)⁻¹))⁻¹ *
          Real.pi ^ (-(d : ℝ) / 2) *
          Real.Gamma (3 / 2 - (d : ℝ)⁻¹) *
          Real.Gamma (1 / 2 - (d : ℝ)⁻¹) ^ (d - 1)) := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨hdiag, heig⟩ := rdPrecondMatrix_stdGaussian_simultaneous_diag A hU hlam hATA
  have hmu_eq (i : Fin d) :
      (∫ x, ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ ^ 2 /
          (∑ j : Fin d, lam j * ⟪WithLp.toLp 2 (U.col j), x⟫_ℝ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ∫ z : Fin d → ℝ, z i ^ 2 / (∑ j : Fin d, lam j * z j ^ 2)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    simpa only [sq] using rayleigh_stdGaussian_eq_pi hU lam i i
  refine ⟨hdiag, heig, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only; rw [hmu_eq i]; exact stdGaussian_pi_lower_bound (by omega : 2 ≤ d) hlam i
  · dsimp only; rw [hmu_eq i]; exact stdGaussian_pi_upper_bound hd hlam i

/-- Uniform-sphere preconditioner eigenvalue bounds: for `2 < d` and `Aᵀ * A = U * diagonal lam *
Uᵀ` with `U ∈ orthogonalGroup (Fin d) ℝ` and `∀ j, 0 < lam j`, `rdPrecondMatrix A
(scaledSphereMeasure d)` has the same simultaneous diagonalization and eigenvalue bounds as
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem rdPrecondMatrix_scaledSphereMeasure_eigen_estimates {m d : ℕ} (hd : 2 < d)
    (A : Matrix (Fin m) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j : Fin d, 0 < lam j) (hATA : Aᵀ * A = U * diagonal lam * Uᵀ) :
    let u : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (U.col i)
    let mu : Fin d → ℝ := fun i ↦
      ∫ x, ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2) ∂scaledSphereMeasure d
    rdPrecondMatrix A (scaledSphereMeasure d) = U * diagonal mu * Uᵀ ∧
      (∀ i : Fin d,
        (rdPrecondMatrix A (scaledSphereMeasure d)).toEuclideanLin (u i) = mu i • u i) ∧
      (∀ i : Fin d,
        (2 * ∑ j : Fin d, lam j)⁻¹ *
            (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) ≤ mu i) ∧
      (∀ i : Fin d,
        mu i ≤ ((d : ℝ) * (∏ j : Fin d, lam j) ^ ((d : ℝ)⁻¹))⁻¹ *
          Real.pi ^ (-(d : ℝ) / 2) *
          Real.Gamma (3 / 2 - (d : ℝ)⁻¹) *
          Real.Gamma (1 / 2 - (d : ℝ)⁻¹) ^ (d - 1)) := by
  let _ : NeZero d := ⟨by omega⟩
  dsimp only
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (U.col i)
  obtain ⟨hdiag, heig, hlo, hhi⟩ := rdPrecondMatrix_stdGaussian_eigen_estimates hd A hU hlam hATA
  have hinj : Function.Injective A.toEuclideanLin := injective_of_diagonal_gram hU hlam hATA
  have hM_eq := (rdPrecondMatrix_scaledSphereMeasure_eq_stdGaussian A
    (integrable_rdPrecondMatrix_of_injective A _ hinj)).2
  have hmu_eq (i : Fin d) :
      (∫ x, ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ ^ 2 /
          (∑ j : Fin d, lam j * ⟪WithLp.toLp 2 (U.col j), x⟫_ℝ ^ 2) ∂scaledSphereMeasure d) =
        ∫ x, ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ ^ 2 /
            (∑ j : Fin d, lam j * ⟪WithLp.toLp 2 (U.col j), x⟫_ℝ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    (integral_inner_sq_div_sum_scaledSphereMeasure_eq_stdGaussian u lam i
      (integrable_rayleigh_bound _ (fun j x ↦ ⟪u j, x⟫_ℝ)
        (fun j ↦ (continuous_const.inner continuous_id).measurable) hlam i)).2
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hM_eq, funext hmu_eq]; exact hdiag
  · rw [hM_eq, hmu_eq i]; exact heig i
  · rw [hmu_eq i]; exact hlo i
  · rw [hmu_eq i]; exact hhi i

end GammaEigenvalueEstimates

end Papers.arxiv_2306_01946

end

end
