module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.ViscousDuhamel

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Viscous Fixed Point, Lemma 4.1, and Tame Moser $k = 5$ Propagation

Uniform-in-$(\sigma, T)$ Banach fixed-point theorem in `ViscousFourierPair`, tame Moser $k = 5$
propagation along Picard iterates, and proofs of both the sharper bare-$\hat{\psi}_0$ and
$(1 + \sigma \|\xi\|)$-weighted forms of Lemma 4.1 (`\eqref{viscoNL2}` and `\eqref{viscoNLinf}`,
`arXiv:2310.06449v1`, Sections 1.3 and 4.1).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology
  WeightedFourierSpace

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k

private theorem ae_ae_of_enorm_lt_top {c T : ℝ} {k : ℕ} {F : Plane → ℝ → ℂ}
    (hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Icc 0 T))))
    (hF : weightedFourierENorm c T k F < ⊤) : ∀ᵐ ξ ∂volume, ∀ᵐ s ∂volume, s ∈ Icc 0 T →
      (1 + ‖ξ‖) ^ k * ‖F ξ s‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ s := by
  let ν : Measure ℝ := volume.restrict (Icc 0 T); let G := hFm.mk (Function.uncurry F)
  have hFG_sξ : ∀ᵐ s ∂ν, ∀ᵐ ξ ∂volume, F ξ s = G (ξ, s) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := (volume : Measure Plane))
      ).quasiMeasurePreserving.ae hFm.ae_eq_mk)
  have hG_sξ : ∀ᵐ s ∂ν, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖G (ξ, s)‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T ξ s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hFG_sξ] with s hs hGs
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hF hs, hGs] with ξ hξ hGξ; rwa [← hGξ]
  have hms : MeasurableSet {z : Plane × ℝ |
      (1 + ‖z.1‖) ^ k * ‖G z‖ ≤ weightedFourierNorm c T k F * fbDecayWeight c T z.1 z.2} :=
    measurableSet_le ((((continuous_const.add continuous_fst.norm).pow k).measurable).mul
      hFm.stronglyMeasurable_mk.norm.measurable) (measurable_const.mul
      (by simp_rw [fbDecayWeight_def]; fun_prop :
        Continuous fun z : Plane × ℝ ↦ fbDecayWeight c T z.1 z.2).measurable)
  filter_upwards [(Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := ν) hms).mpr hG_sξ,
    Measure.ae_ae_of_ae_prod hFm.ae_eq_mk] with ξ hGξ hFGξ
  refine (ae_restrict_iff' measurableSet_Icc).mp ?_
  filter_upwards [hGξ, hFGξ] with s hs hFGs; change F ξ s = G (ξ, s) at hFGs; rwa [hFGs]

/-! ### Standalone tame Moser $k = 5$ induction step on `viscousDuhamelMap` -/

private lemma visc_moser5_step {ρm ρbar cPsiSq σ T S M₅ : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hσ : 0 ≤ σ) (hT : 0 < T)
    {ψ0Hat φTHat : Plane → ℂ}
    (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
    (hS : 0 ≤ S) (hψ0_S : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ S)
    (hφT_S : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ S)
    (hM₅ : 0 ≤ M₅) (hψ0_5 : ∀ ξ, (1 + ‖ξ‖) ^ 5 * ‖ψ0Hat ξ‖ ≤ M₅)
    (hφT_5 : ∀ ξ, (1 + ‖ξ‖) ^ 5 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₅)
    {R_uniq : ℝ} (hRuniq_pos : 0 < R_uniq) (hRuniq_14 : R_uniq ≤ 1 / 4)
    (hRuniq_Knl :
      let c := viscousNonlinearDecayRate ρm ρbar
      let K₀ := viscousLinearBoundConst ρm ρbar
      let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
      let C_S := 2 * (K₀ + 1) * (Q + 1)
      let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
        (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
      let K_nl := C_S * (2 * CP / c) * (2 * nlQuarticConst ρm ρbar cPsiSq)
      R_uniq ≤ 1 / (24 * K_nl))
    {q : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T}
    (hq_norm : ‖q‖ ≤ R_uniq / 2)
    (ih : ∀ s ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi q ξ s‖ + ‖viscPairScaledPhi q ξ s‖) ≤
        (4 * viscousLinearBoundConst ρm ρbar * M₅) *
          fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ s) :
    ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi (viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT
          ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S q) ξ t‖ +
        ‖viscPairScaledPhi (viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT
          ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S q) ξ t‖) ≤
        (4 * viscousLinearBoundConst ρm ρbar * M₅) *
          fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t := by
  let c := viscousNonlinearDecayRate ρm ρbar
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ
  let K₀ := viscousLinearBoundConst ρm ρbar
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let C_S := 2 * (K₀ + 1) * (Q + 1)
  let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
    (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
  let K_D := 2 * CP / c
  let K_nl := C_S * K_D * (2 * nlQuarticConst ρm ρbar cPsiSq)
  have hQn := nlQuarticConst_pos ρm ρbar cPsiSq
  have hCP : 0 < CP := by dsimp [CP]; positivity
  have hKD : 0 < K_D := by dsimp [K_D]; positivity
  have hCS : 0 < C_S := by dsimp [C_S, Q]; positivity
  have hKnl : 0 < K_nl := by dsimp [K_nl]; positivity
  let B5_max : ℝ := 4 * K₀ * M₅
  have hB5_nn : 0 ≤ B5_max := by dsimp [B5_max]; positivity
  have hψ5_ae : ∀ s ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * ‖viscPairPsi q ξ s‖ ≤ B5_max * fbDecayWeight c T ξ s :=
    fun s hs ↦ (ih s hs).mono fun ξ hξ ↦
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (ppos ξ 5).le).trans hξ
  have hg5_ae : ∀ s ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * ‖viscPairGradPhi σ q ξ s‖ ≤ B5_max * fbDecayWeight c T ξ s :=
    fun s hs ↦ (ih s hs).mono fun ξ hξ ↦
      (mul_le_mul_of_nonneg_left ((norm_viscPairGradPhi_le hσ q ξ s).trans
        (le_add_of_nonneg_left (norm_nonneg _))) (ppos ξ 5).le).trans hξ
  have hψ5_en : weightedFourierENorm c T 5 (viscPairPsi q) < ⊤ :=
    (weightedFourierENorm_le_of_ae_bound
      (fun s hs ↦ aestronglyMeasurable_viscPairPsi q hs) hψ5_ae).trans_lt ENNReal.ofReal_lt_top
  have hg5_en : weightedFourierENorm c T 5 (viscPairGradPhi σ q) < ⊤ :=
    (weightedFourierENorm_le_of_ae_bound
      (fun s hs ↦ aestronglyMeasurable_viscPairGradPhi σ q hs) hg5_ae).trans_lt
      ENNReal.ofReal_lt_top
  have hψ5_n : weightedFourierNorm c T 5 (viscPairPsi q) ≤ B5_max :=
    weightedFourierNorm_le_of_ae_bound hB5_nn
      (fun s hs ↦ aestronglyMeasurable_viscPairPsi q hs) hψ5_ae
  have hg5_n : weightedFourierNorm c T 5 (viscPairGradPhi σ q) ≤ B5_max :=
    weightedFourierNorm_le_of_ae_bound hB5_nn
      (fun s hs ↦ aestronglyMeasurable_viscPairGradPhi σ q hs) hg5_ae
  have hψ3_n : weightedFourierNorm c T 3 (viscPairPsi q) ≤ R_uniq / 2 := by
    refine (weightedFourierNorm_le_of_ae_bound (norm_nonneg q)
      (fun s hs ↦ aestronglyMeasurable_viscPairPsi q hs) fun s hs ↦
      Eventually.of_forall fun ξ ↦ ?_).trans hq_norm
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (ppos ξ 3).le).trans (viscPair_pointwise_sum_le q hs ξ)
  have hg3_n : weightedFourierNorm c T 3 (viscPairGradPhi σ q) ≤ R_uniq / 2 := by
    refine (weightedFourierNorm_le_of_ae_bound (norm_nonneg q)
      (fun s hs ↦ aestronglyMeasurable_viscPairGradPhi σ q hs) fun s hs ↦
      Eventually.of_forall fun ξ ↦ ?_).trans hq_norm
    exact (mul_le_mul_of_nonneg_left ((norm_viscPairGradPhi_le hσ q ξ s).trans
      (le_add_of_nonneg_left (norm_nonneg _))) (ppos ξ 3).le).trans
      (viscPair_pointwise_sum_le q hs ξ)
  have hnl5 := weightedFourierNorm_five_nl_le hc.le ρm ρbar cPsiSq hψ5_en hg5_en
  let Y3 := weightedFourierNorm c T 3 (viscPairPsi q) +
    weightedFourierNorm c T 3 (viscPairGradPhi σ q)
  let Y5 := weightedFourierNorm c T 5 (viscPairPsi q) +
    weightedFourierNorm c T 5 (viscPairGradPhi σ q)
  let B5_nl := nlQuarticConst ρm ρbar cPsiSq * Y5 * (Y3 + Y3 ^ 2 + Y3 ^ 3)
  let L5 : ℝ := K_D * (2 * B5_nl)
  have hY3_nn : 0 ≤ Y3 := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  have hY5_nn : 0 ≤ Y5 := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  have hB5_nl_nn : 0 ≤ B5_nl := by dsimp [B5_nl]; positivity
  have hL5_nn : 0 ≤ L5 := by dsimp [L5]; positivity
  have hY3_le : Y3 ≤ R_uniq := (add_le_add hψ3_n hg3_n).trans_eq (by ring)
  have hY5_le : Y5 ≤ 2 * B5_max := (add_le_add hψ5_n hg5_n).trans_eq (by ring)
  have hCSL5_le : C_S * L5 ≤ (3 / 4) * B5_max := by
    have hpoly : Y3 + Y3 ^ 2 + Y3 ^ 3 ≤ 3 * R_uniq := by
      have h1 : Y3 + Y3 ^ 2 + Y3 ^ 3 ≤ R_uniq + R_uniq ^ 2 + R_uniq ^ 3 := by gcongr
      nlinarith [sq_nonneg R_uniq, hRuniq_pos.le, hRuniq_14]
    have hK_le : K_nl * (Y3 + Y3 ^ 2 + Y3 ^ 3) ≤ 1 / 8 := by
      calc K_nl * (Y3 + Y3 ^ 2 + Y3 ^ 3)
          ≤ K_nl * (3 * R_uniq) := mul_le_mul_of_nonneg_left hpoly hKnl.le
        _ ≤ K_nl * (3 * (1 / (24 * K_nl))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRuniq_Knl zero_le_three) hKnl.le
        _ = 1 / 8 := by field_simp [hKnl.ne']; ring
    have heq : C_S * L5 = (K_nl * (Y3 + Y3 ^ 2 + Y3 ^ 3)) * Y5 := by
      dsimp [L5, B5_nl, K_nl]; ring
    calc C_S * L5 = (K_nl * (Y3 + Y3 ^ 2 + Y3 ^ 3)) * Y5 := heq
      _ ≤ (1 / 8) * (2 * B5_max) :=
          mul_le_mul hK_le hY5_le hY5_nn (by norm_num)
      _ ≤ (3 / 4) * B5_max := by linarith
  have hlam_re (ξ : Plane) :
      (lambda1Sigma ρm ρbar σ ξ).re ≤ -2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ∧
      2 * c * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤ (lambda2Sigma ρm ρbar σ ξ).re := by
    rw [lambda1Sigma_re, lambda2Sigma_re]
    dsimp [c]; rw [viscousNonlinearDecayRate_def, viscousDecayRate_def]
    have := viscousThetaLower_mul_le_re hρ₀ hρ hσ ξ
    exact ⟨by linarith, by linarith⟩
  have hPj_bound {ξ : Plane} (hξ : ξ ≠ 0) (v0 v1 : ℂ) (j : Fin 2) :
      ‖(eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![v0, v1]) j‖ ≤
        CP * (‖v0‖ / (‖ξ‖ + σ * ‖ξ‖ ^ 2) + ‖v1‖) := by
    have hhr : 0 < ‖ξ‖ + σ * ‖ξ‖ ^ 2 :=
      add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hξ) (by positivity)
    have hθ_ge : viscousThetaLower ρm ρbar * (‖ξ‖ + σ * ‖ξ‖ ^ 2) ≤
        ‖thetaSigma ρm ρbar σ ξ‖ :=
      (viscousThetaLower_mul_le_re hρ₀ hρ hσ ξ).trans
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hθ_pos : 0 < ‖thetaSigma ρm ρbar σ ξ‖ := (mul_pos hL hhr).trans_le hθ_ge
    have hp0 := norm_eigenMatrixSigma_row0_le hρ₀ hρ hσ ξ 0
    have hp1 := norm_eigenMatrixSigma_row0_le hρ₀ hρ hσ ξ 1
    simp only [eigenMatrixSigma_apply, Fin.isValue, reduceIte, one_ne_zero,
      eigenVec1Sigma_def, eigenVec2Sigma_def, Matrix.cons_val_zero, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hf.le] at hp0 hp1
    have hqp : ‖thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) +
        ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) :=
      le_of_mul_le_mul_left (hp0.trans_eq (by ring)) hf
    have hqm : ‖thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) -
        ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤
        (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) := by
      have hneg : ‖-thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) +
          ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ =
          ‖thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) -
            ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [hneg] at hp1
      exact le_of_mul_le_mul_left (hp1.trans_eq (by ring)) hf
    have hc0_le : 1 / (saturation ρm ρbar * ‖thetaSigma ρm ρbar σ ξ‖) * ‖v0‖ ≤
        (1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar)) *
          (‖v0‖ / (‖ξ‖ + σ * ‖ξ‖ ^ 2)) := by
      rw [one_div, one_div, mul_div_assoc']
      refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hθ_ge hf.le)) (norm_nonneg _)).trans_eq ?_
      field_simp [hf.ne', hL.ne', hhr.ne']
    have hc0_CP : 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) ≤ CP :=
      le_add_of_nonneg_right (by positivity)
    have hc1_CP : (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar ≤ CP :=
      le_add_of_nonneg_left (by positivity)
    have ht0 : 1 / (saturation ρm ρbar * ‖thetaSigma ρm ρbar σ ξ‖) * ‖v0‖ ≤
        CP * (‖v0‖ / (‖ξ‖ + σ * ‖ξ‖ ^ 2)) :=
      hc0_le.trans (mul_le_mul_of_nonneg_right hc0_CP (div_nonneg (norm_nonneg v0) hhr.le))
    rcases fin2 j with rfl | rfl <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        eigenMatrixInvSigma_apply, one_ne_zero, reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> refine (norm_add_le _ _).trans ?_ <;>
      simp only [norm_mul, norm_div, norm_one, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hf.le]
    · have hd_le : ‖thetaSigma ρm ρbar σ ξ / 2 - I * (ρbar : ℂ) * (ξ 0 : ℂ) -
          ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ / ‖thetaSigma ρm ρbar σ ξ‖ ≤
          (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar :=
        (div_le_div_iff₀ hθ_pos hL).mpr <|
          (mul_le_mul_of_nonneg_right hqm hL.le).trans <|
            (le_of_eq (by ring)).trans <|
              mul_le_mul_of_nonneg_left hθ_ge (by positivity)
      exact (add_le_add ht0
        (mul_le_mul_of_nonneg_right (hd_le.trans hc1_CP) (norm_nonneg v1))).trans_eq
        (mul_add _ _ _).symm
    · have hd_le : ‖thetaSigma ρm ρbar σ ξ / 2 + I * (ρbar : ℂ) * (ξ 0 : ℂ) +
          ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ / ‖thetaSigma ρm ρbar σ ξ‖ ≤
          (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar :=
        (div_le_div_iff₀ hθ_pos hL).mpr <|
          (mul_le_mul_of_nonneg_right hqp hL.le).trans <|
            (le_of_eq (by ring)).trans <|
              mul_le_mul_of_nonneg_left hθ_ge (by positivity)
      exact (add_le_add ht0
        (mul_le_mul_of_nonneg_right (hd_le.trans hc1_CP) (norm_nonneg v1))).trans_eq
        (mul_add _ _ _).symm
  -- Now introduce F1q and F2q with ZERO linarith/nlinarith below this line!
  let q' := viscPairToInviscid hσ q
  obtain ⟨hc0, hc1, hc2, hm0, hm1, hm2, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q' q' le_rfl le_rfl
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hc0 hc1 hc2 hm0 hm1 hm2
  let F1q := nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)
  let F2q := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)
  have hcF1q (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
      fun _ _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hmF1q (s : ℝ) (hs : s ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ F1q ξ s) volume :=
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul (hm0 s hs)).add
      (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul (hm1 s hs))).congr
      (Eventually.of_forall fun ξ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply])
  have hF1q_5 : ∀ s ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * ‖F1q ξ s‖ ≤ (2 * B5_nl) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) *
        fbDecayWeight c T ξ s := fun s hs ↦ by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hnl5.1 hs,
      ae_bound_of_weightedFourierENorm_lt_top hnl5.2.1 hs] with ξ h0 h1
    have htri : ‖F1q ξ s‖ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) *
        (‖nl1Flux0 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q) ξ s‖ +
          ‖nl1Flux1 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q) ξ s‖) :=
      (norm_nl1Hat_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hσ (sq_nonneg ‖ξ‖)))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hb0 := h0.trans (mul_le_mul_of_nonneg_right hnl5.2.2.2.1 (fbDecayWeight_nonneg c T ξ s))
    have hb1 := h1.trans (mul_le_mul_of_nonneg_right hnl5.2.2.2.2.1 (fbDecayWeight_nonneg c T ξ s))
    calc (1 + ‖ξ‖) ^ 5 * ‖F1q ξ s‖
        ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ((1 + ‖ξ‖) ^ 5 *
            ‖nl1Flux0 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q) ξ s‖ +
            (1 + ‖ξ‖) ^ 5 *
            ‖nl1Flux1 ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q) ξ s‖) :=
          (mul_le_mul_of_nonneg_left htri (ppos ξ 5).le).trans_eq (by ring)
      _ ≤ (‖ξ‖ + σ * ‖ξ‖ ^ 2) *
            (B5_nl * fbDecayWeight c T ξ s + B5_nl * fbDecayWeight c T ξ s) :=
          mul_le_mul_of_nonneg_left (add_le_add hb0 hb1)
            (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ (sq_nonneg ‖ξ‖)))
      _ = (2 * B5_nl) * (‖ξ‖ + σ * ‖ξ‖ ^ 2) * fbDecayWeight c T ξ s := by ring
  have hF2q_5 : ∀ s ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 5 * ‖F2q ξ s‖ ≤ (2 * B5_nl) * fbDecayWeight c T ξ s := fun s hs ↦ by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hnl5.2.2.1 hs] with ξ h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (hnl5.2.2.2.2.2.trans (le_mul_of_one_le_left hB5_nl_nn one_le_two))
      (fbDecayWeight_nonneg c T ξ s))
  have hS5 := viscousInhomog_weightedFourierNorm_le hρ₀ hρ hσ hT 5
    (aestronglyMeasurable_uncurry_of_continuousOn hcF1q hmF1q)
    (aestronglyMeasurable_uncurry_of_continuousOn hc2 hm2) hmF1q hm2
    (mul_nonneg zero_le_two hB5_nl_nn) (mul_nonneg zero_le_two hB5_nl_nn) hF1q_5 hF2q_5
  rw [max_self] at hS5
  have hS12_en : weightedFourierENorm c T 5 (viscousDuhamelS1 ρm ρbar σ F1q F2q) < ⊤ ∧
      weightedFourierENorm c T 5 (viscousDuhamelS2 ρm ρbar σ T F1q F2q) < ⊤ := by
    have hθm : Measurable (thetaSigma ρm ρbar σ) :=
      (continuous_thetaSigma hρ₀.le hρ.le σ).measurable
    have hlam1m := (continuous_lambda1Sigma hρ₀.le hρ.le σ).measurable
    have hlam2m := (continuous_lambda2Sigma hρ₀.le hρ.le σ).measurable
    have hξ0m : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
    have hsm : Measurable (fun ξ : Plane ↦ ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (continuous_const.mul (continuous_norm.pow 2)).measurable
    have hPinv_m (i j : Fin 2) :
        Measurable (fun ξ : Plane ↦ eigenMatrixInvSigma ρm ρbar σ ξ i j) := by
      rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
        simp only [eigenMatrixInvSigma_apply, Fin.isValue, reduceIte, one_ne_zero]
      · exact (measurable_const (a := (1 : ℂ))).div
          ((measurable_const (a := (saturation ρm ρbar : ℂ))).mul hθm)
      · exact (((hθm.div_const 2).sub
          ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).sub hsm).div hθm
      · exact (measurable_const (a := (-1 : ℂ))).div
          ((measurable_const (a := (saturation ρm ρbar : ℂ))).mul hθm)
      · exact (((hθm.div_const 2).add
          ((measurable_const (a := I * (ρbar : ℂ))).mul hξ0m)).add hsm).div hθm
    let G (j : Fin 2) : Plane → ℝ → ℂ := fun ξ s ↦
      (eigenMatrixInvSigma ρm ρbar σ ξ *ᵥ ![F1q ξ s, F2q ξ s]) j
    have hGm (j : Fin 2) : AEStronglyMeasurable (Function.uncurry (G j))
        (volume.prod (volume.restrict (Icc 0 T))) := by
      simp only [Function.uncurry_def, G, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ((hPinv_m j 0).aestronglyMeasurable.comp_fst.mul
        (aestronglyMeasurable_uncurry_of_continuousOn hcF1q hmF1q)).add
        ((hPinv_m j 1).aestronglyMeasurable.comp_fst.mul
          (aestronglyMeasurable_uncurry_of_continuousOn hc2 hm2))
    have hGs (j : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 T) :
        AEStronglyMeasurable (fun ξ ↦ G j ξ s) volume := by
      simp only [G, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ((hPinv_m j 0).aestronglyMeasurable.mul (hmF1q s hs)).add
        ((hPinv_m j 1).aestronglyMeasurable.mul (hm2 s hs))
    have hG_en (j : Fin 2) : weightedFourierENorm c T 5 (G j) < ⊤ := by
      refine (weightedFourierENorm_le_of_ae_bound (M := 4 * CP * B5_nl)
        (hGs j) fun s hs ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      filter_upwards [Measure.ae_ne (volume : Measure Plane) 0, hF1q_5 s hs,
        hF2q_5 s hs] with ξ hξ h1 h2
      have hhr : 0 < ‖ξ‖ + σ * ‖ξ‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hξ) (mul_nonneg hσ (sq_nonneg ‖ξ‖))
      have h1d : (1 + ‖ξ‖) ^ 5 * (‖F1q ξ s‖ / (‖ξ‖ + σ * ‖ξ‖ ^ 2)) ≤
          2 * B5_nl * fbDecayWeight c T ξ s := by
        rw [mul_div_assoc', div_le_iff₀ hhr]; exact h1.trans_eq (by ring)
      calc (1 + ‖ξ‖) ^ 5 * ‖G j ξ s‖
          ≤ CP * ((1 + ‖ξ‖) ^ 5 * (‖F1q ξ s‖ / (‖ξ‖ + σ * ‖ξ‖ ^ 2)) +
              (1 + ‖ξ‖) ^ 5 * ‖F2q ξ s‖) :=
            (mul_le_mul_of_nonneg_left (hPj_bound hξ (F1q ξ s) (F2q ξ s) j)
              (ppos ξ 5).le).trans_eq (by ring)
        _ ≤ CP * (2 * B5_nl * fbDecayWeight c T ξ s + 2 * B5_nl * fbDecayWeight c T ξ s) :=
            mul_le_mul_of_nonneg_left (add_le_add h1d h2) hCP.le
        _ = 4 * CP * B5_nl * fbDecayWeight c T ξ s := by ring
    have hrm_w : AEStronglyMeasurable (fun ξ : Plane ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
      (Complex.continuous_ofReal.comp
        (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    have he1 : weightedFourierENorm c T 5 (fun ξ (s : ℝ) ↦ ∫ u in (0 : ℝ)..s,
        cexp (lambda1Sigma ρm ρbar σ ξ * ((s : ℂ) - u)) *
          ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * G 0 ξ u) < ⊤ := by
      refine (weightedFourierENorm_le_of_ae_bound (M := (1 / c) * weightedFourierNorm c T 5 (G 0))
        (fun s hs ↦
          aestronglyMeasurable_forwardDuhamel hlam1m.aestronglyMeasurable hrm_w (hGm 0) hs)
        fun s hs ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      filter_upwards [ae_ae_of_enorm_lt_top (hGm 0) (hG_en 0)] with ξ hξ
      exact (forwardDuhamel_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one
        (weightedFourierNorm_nonneg c T 5 (G 0)) (hlam_re ξ).1 hs
        (by filter_upwards [hξ] with u hu huT; rw [fbSplitWeight_one_one]; exact hu huT)
        ).trans_eq (by rw [fbSplitWeight_one_one]; ring)
    have he2 : weightedFourierENorm c T 5 (fun ξ (s : ℝ) ↦ ∫ u in s..T,
        cexp (-lambda2Sigma ρm ρbar σ ξ * ((u : ℂ) - s)) *
          ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * G 1 ξ u) < ⊤ := by
      refine (weightedFourierENorm_le_of_ae_bound (M := (1 / c) * weightedFourierNorm c T 5 (G 1))
        (fun s hs ↦
          aestronglyMeasurable_backwardDuhamel hlam2m.aestronglyMeasurable hrm_w (hGm 1) hs)
        fun s hs ↦ ?_).trans_lt ENNReal.ofReal_lt_top
      filter_upwards [ae_ae_of_enorm_lt_top (hGm 1) (hG_en 1)] with ξ hξ
      exact (backwardDuhamel_fbSplitWeight_le (ε₁ := 1) (ε₂ := 1) hc hσ zero_le_one zero_le_one
        (weightedFourierNorm_nonneg c T 5 (G 1)) (hlam_re ξ).2 hs
        (by filter_upwards [hξ] with u hu huT; rw [fbSplitWeight_one_one]; exact hu huT)
        ).trans_eq (by rw [fbSplitWeight_one_one]; ring)
    refine ⟨?_, ?_⟩
    · exact (show viscousDuhamelS1 ρm ρbar σ F1q F2q = fun ξ (s : ℝ) ↦ ∫ u in (0 : ℝ)..s,
        cexp (lambda1Sigma ρm ρbar σ ξ * ((s : ℂ) - u)) *
          ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * G 0 ξ u from
        funext fun ξ ↦ funext fun s ↦ viscousDuhamelS1_def _ _ _ _ _ ξ s) ▸ he1
    · rw [show viscousDuhamelS2 ρm ρbar σ T F1q F2q = -fun ξ (s : ℝ) ↦ ∫ u in s..T,
        cexp (-lambda2Sigma ρm ρbar σ ξ * ((u : ℂ) - s)) *
          ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * G 1 ξ u from
        funext fun ξ ↦ funext fun s ↦ viscousDuhamelS2_def _ _ _ _ _ _ ξ s,
        weightedFourierENorm_neg]
      exact he2
  intro t ht
  filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hS12_en.1 ⟨hT.le, le_rfl⟩,
    ae_bound_of_weightedFourierENorm_lt_top hS12_en.2 ⟨le_rfl, hT.le⟩,
    ae_bound_of_weightedFourierENorm_lt_top hS12_en.1 ht,
    ae_bound_of_weightedFourierENorm_lt_top hS12_en.2 ht] with ξ hS1T hS20 hS1t hS2t
  have bS1T : (1 + ‖ξ‖) ^ 5 * ‖viscousDuhamelS1 ρm ρbar σ F1q F2q ξ T‖ ≤
      L5 * fbSplitWeight c T 1 1 ξ T := by
    rw [fbSplitWeight_one_one]
    exact hS1T.trans (mul_le_mul_of_nonneg_right hS5.1 (fbDecayWeight_nonneg c T ξ T))
  have bS20 : (1 + ‖ξ‖) ^ 5 * ‖viscousDuhamelS2 ρm ρbar σ T F1q F2q ξ 0‖ ≤
      L5 * fbSplitWeight c T 1 1 ξ 0 := by
    rw [fbSplitWeight_one_one]
    exact hS20.trans (mul_le_mul_of_nonneg_right hS5.2 (fbDecayWeight_nonneg c T ξ 0))
  have bS1t : (1 + ‖ξ‖) ^ 5 * ‖viscousDuhamelS1 ρm ρbar σ F1q F2q ξ t‖ ≤
      L5 * fbSplitWeight c T 1 1 ξ t := by
    rw [fbSplitWeight_one_one]
    exact hS1t.trans (mul_le_mul_of_nonneg_right hS5.1 (fbDecayWeight_nonneg c T ξ t))
  have bS2t : (1 + ‖ξ‖) ^ 5 * ‖viscousDuhamelS2 ρm ρbar σ T F1q F2q ξ t‖ ≤
      L5 * fbSplitWeight c T 1 1 ξ t := by
    rw [fbSplitWeight_one_one]
    exact hS2t.trans (mul_le_mul_of_nonneg_right hS5.2 (fbDecayWeight_nonneg c T ξ t))
  have hinh := viscous_duhamel_to_inhomog_fbSplit_le hρ₀ hρ hσ hT hM₅ hM₅
    zero_le_one zero_le_one hL5_nn 5 (nl1Hat_zero_freq _ _ _ _) hψ0_5 hφT_5 ht
    (fun _ ↦ bS1T) (fun _ ↦ bS20) (fun _ ↦ bS1t) (fun _ ↦ bS2t)
  rw [viscPsi_viscousDuhamelMap ht, viscScaledPhi_viscousDuhamelMap ht, norm_mul,
    Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ (sq_nonneg ‖ξ‖)))]
  have hwM : K₀ * fbSplitWeight c T M₅ M₅ ξ t = (1 / 4) * B5_max * fbDecayWeight c T ξ t := by
    rw [fbSplitWeight_apply, fbDecayWeight_def]; dsimp [B5_max]; ring
  rw [hwM, fbSplitWeight_one_one] at hinh
  exact hinh.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hCSL5_le (fbDecayWeight_nonneg c T ξ t))).trans_eq (by ring))

/-! ### Uniform-in-$(\sigma, T)$ viscous Banach fixed point -/

/-- Uniform-in-$(\sigma, T)$ existence and contraction uniqueness in `ViscousFourierPair` with
separated `(ε₁, ε₂)` `fbSplitWeight` propagation AND tame Moser $k = 5$ propagation. -/
theorem exists_viscousFixedPointPair_fbSplitWeight {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) (cPsiSq : ℝ) :
    ∃ K_sp > 0, ∃ M_sp > 0, ∃ R_uniq > 0, ∃ K₅ > 0,
      ∀ {σ T : ℝ}, 0 ≤ σ → 0 < T → ∀ (ψ0Hat φTHat : Plane → ℂ),
        AEStronglyMeasurable ψ0Hat volume → AEStronglyMeasurable φTHat volume →
        IsConjSymm ψ0Hat → IsConjSymm φTHat →
        ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → 0 ≤ ε₂ → ε₁ + ε₂ ≤ M_sp →
        (∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ ε₁) →
        (∀ ξ, (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ ε₂) →
        (∃ p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T,
          ‖p‖ ≤ K_sp * (ε₁ + ε₂) ∧ ‖p‖ ≤ R_uniq / 2 ∧
          (∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairPsi p ξ t) = viscPairPsi p (-ξ) t) ∧
          (∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairScaledPhi p ξ t) = viscPairScaledPhi p (-ξ) t) ∧
          (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
            (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
              K_sp * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T ε₁ ε₂ ξ t) ∧
          (∀ ξ, ∀ t ∈ Icc 0 T,
            viscPairPsi p ξ t = viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat
              (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
              (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t ∧
            viscPairScaledPhi p ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
              viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
                (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t) ∧
          (∀ {M₅ : ℝ}, 0 ≤ M₅ →
            (∀ ξ, (1 + ‖ξ‖) ^ 5 * ‖ψ0Hat ξ‖ ≤ M₅) →
            (∀ ξ, (1 + ‖ξ‖) ^ 5 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₅) →
            ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
              (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
                K₅ * M₅ * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t)) ∧
        (∀ {p q : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T},
          ‖p‖ ≤ R_uniq → ‖q‖ ≤ R_uniq →
          (∀ ξ, ∀ t ∈ Icc 0 T,
            viscPairPsi p ξ t = viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat
              (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
              (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t ∧
            viscPairScaledPhi p ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
              viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
                (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t) →
          (∀ ξ, ∀ t ∈ Icc 0 T,
            viscPairPsi q ξ t = viscousInhomogPsi ρm ρbar σ T ψ0Hat φTHat
              (nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q))
              (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)) ξ t ∧
            viscPairScaledPhi q ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
              viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
                (nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)) ξ t) →
          p = q) := by
  let c := viscousNonlinearDecayRate ρm ρbar
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hL := viscousThetaLower_pos hρ₀ hρ
  have hU := viscousThetaUpper_pos hρ₀ hρ
  let K₀ := viscousLinearBoundConst ρm ρbar
  have hK₀ : 1 ≤ K₀ := one_le_viscousLinearBoundConst ρm ρbar
  let Q := saturation ρm ρbar * (viscousThetaUpper ρm ρbar / 2 + ρbar + 1)
  let C_S := 2 * (K₀ + 1) * (Q + 1)
  let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
    (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
  let K_D := 2 * CP / c
  have hQn : 0 < nlQuarticConst ρm ρbar cPsiSq := nlQuarticConst_pos ρm ρbar cPsiSq
  have hCP : 0 < CP := by dsimp [CP]; positivity
  have hKD : 0 < K_D := by dsimp [K_D]; positivity
  have hCS : 0 < C_S := by dsimp [C_S, Q]; positivity
  obtain ⟨hKnl, hmap_props⟩ := viscMap_bound_and_lip hρ₀ hρ cPsiSq
  let K_nl := C_S * K_D * (2 * nlQuarticConst ρm ρbar cPsiSq)
  let K_sp : ℝ := 2 * K₀
  have hKsp : 0 < K_sp := by dsimp [K_sp]; linarith
  let C_sp : ℝ := C_S * K_D * nlQuarticConst ρm ρbar cPsiSq
  have hCsp : 0 < C_sp := by dsimp [C_sp]; positivity
  let R_uniq : ℝ := min (1 / 4) (1 / (24 * K_nl))
  have hRuniq : 0 < R_uniq := lt_min (by norm_num) (by positivity)
  let R₀ : ℝ := min (R_uniq / 2) (1 / (16 * C_sp))
  have hR₀ : 0 < R₀ := lt_min (half_pos hRuniq) (by positivity)
  let M_sp : ℝ := R₀ / K_sp
  have hMsp : 0 < M_sp := div_pos hR₀ hKsp
  let K₅ : ℝ := 4 * K₀
  have hK₅ : 0 < K₅ := by dsimp [K₅]; linarith
  have hRuniq_Knl : K_nl * (R_uniq + R_uniq ^ 2 + R_uniq ^ 3) ≤ 1 / 2 := by
    have h1 : R_uniq ≤ 1 / 4 := min_le_left _ _
    have hpoly : R_uniq + R_uniq ^ 2 + R_uniq ^ 3 ≤ 3 * R_uniq := by
      nlinarith [sq_nonneg R_uniq, hRuniq.le, h1]
    have h2 : R_uniq ≤ 1 / (24 * K_nl) := min_le_right _ _
    calc K_nl * (R_uniq + R_uniq ^ 2 + R_uniq ^ 3)
        ≤ K_nl * (3 * R_uniq) := mul_le_mul_of_nonneg_left hpoly hKnl.le
      _ ≤ K_nl * (3 * (1 / (24 * K_nl))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 zero_le_three) hKnl.le
      _ = 1 / 8 := by
          have hk : K_nl ≠ 0 := hKnl.ne'
          field_simp [hk]; norm_num
      _ ≤ 1 / 2 := by norm_num
  refine ⟨K_sp, hKsp, M_sp, hMsp, R_uniq, hRuniq, K₅, hK₅,
    fun {σ T} hσ hT ψ0Hat φTHat hψ0_m hφT_m hψ0_c hφT_c {ε₁ ε₂} hε₁ hε₂ hS_le hψ0_b hφT_b ↦ ?_⟩
  let S : ℝ := ε₁ + ε₂
  have hS : 0 ≤ S := add_nonneg hε₁ hε₂
  have hψ0_S (ξ : Plane) : (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ S :=
    (hψ0_b ξ).trans (le_add_of_nonneg_right hε₂)
  have hφT_S (ξ : Plane) : (1 + ‖ξ‖) ^ 3 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ S :=
    (hφT_b ξ).trans (le_add_of_nonneg_left hε₁)
  let map := viscousDuhamelMap ρm ρbar cPsiSq σ T hρ₀ hρ hσ hT ψ0Hat φTHat hψ0_m hφT_m hS
    hψ0_S hφT_S
  refine ⟨?_, ?_⟩
  · let R : ℝ := K_sp * S
    have hR_nn : 0 ≤ R := mul_nonneg hKsp.le hS
    have hR_le_R0 : R ≤ R₀ := by
      calc R = K_sp * S := rfl
        _ ≤ K_sp * M_sp := mul_le_mul_of_nonneg_left hS_le hKsp.le
        _ = R₀ := mul_div_cancel₀ _ hKsp.ne'
    have hR_le_Runiq2 : R ≤ R_uniq / 2 := hR_le_R0.trans (min_le_left _ _)
    have hR_le_Runiq : R ≤ R_uniq := hR_le_Runiq2.trans (half_le_self hRuniq.le)
    have hR_Knl : K_nl * (R + R ^ 2 + R ^ 3) ≤ 1 / 2 := by
      have hpoly : R + R ^ 2 + R ^ 3 ≤ R_uniq + R_uniq ^ 2 + R_uniq ^ 3 := by gcongr
      exact (mul_le_mul_of_nonneg_left hpoly hKnl.le).trans hRuniq_Knl
    let B : Set (ViscousFourierPair c T) := {p | ‖p‖ ≤ R ∧
      ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
          K_sp * fbSplitWeight c T ε₁ ε₂ ξ t}
    have hB_comp : IsComplete B := (isClosed_viscSplitBall hc).isComplete
    have hB_zero : (0 : ViscousFourierPair c T) ∈ B :=
      ⟨by rw [norm_zero]; exact hR_nn, fun t _ ξ ↦ by
        simp only [viscPairPsi_zero, viscPairScaledPhi_zero, Pi.zero_apply, norm_zero, add_zero,
          mul_zero]
        exact mul_nonneg hKsp.le (fbSplitWeight_nonneg hε₁ hε₂ c T ξ t)⟩
    have hB_self : Set.MapsTo map B B := fun p ⟨hp_n, hp_sp⟩ ↦ by
      refine ⟨?_, fun t ht ξ ↦ ?_⟩
      · have hbd := (hmap_props hσ hT ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S p p hp_n hp_n).1
        have hnl : K_nl * ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) ≤ (1 / 2) * R := by
          have hp_poly : ‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3 ≤ R + R ^ 2 + R ^ 3 := by gcongr
          calc K_nl * ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)
              = (K_nl * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)) * ‖p‖ := by ring
            _ ≤ (1 / 2) * R := mul_le_mul
                ((mul_le_mul_of_nonneg_left hp_poly hKnl.le).trans hR_Knl) hp_n
                (norm_nonneg p) (by norm_num)
        have hK0S : K₀ * S = (1 / 2) * R := by dsimp only [R, K_sp]; ring
        exact hbd.trans ((add_le_add (le_of_eq hK0S) hnl).trans_eq (by ring))
      · have hnl_pt (s : ℝ) (hs : s ∈ Icc 0 T) :=
          nl_fbSplitWeight_le hc.le hε₁ hε₂ ρm ρbar cPsiSq hKsp.le hs
            (aestronglyMeasurable_viscPairPsi p hs) (aestronglyMeasurable_viscPairGradPhi σ p hs)
            (Eventually.of_forall fun ν ↦ (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (norm_nonneg _)) (ppos ν 3).le).trans (hp_sp s hs ν))
            (Eventually.of_forall fun ν ↦ (mul_le_mul_of_nonneg_left
              ((norm_viscPairGradPhi_le hσ p ν s).trans (le_add_of_nonneg_left (norm_nonneg _)))
              (ppos ν 3).le).trans (hp_sp s hs ν))
        let M_nl_sp := 2 * (nlQuarticConst ρm ρbar cPsiSq * K_sp ^ 2 * S * (1 + K_sp * S) ^ 2)
        have hM_nl_sp : 0 ≤ M_nl_sp := by dsimp only [M_nl_sp]; positivity
        have hS_sp {ν : Plane} (hν : ν ≠ 0) {t' : ℝ} (ht' : t' ∈ Icc 0 T) :
            (1 + ‖ν‖) ^ 3 * ‖viscousDuhamelS1 ρm ρbar σ
                (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ν t'‖ ≤
              (K_D * M_nl_sp) * fbSplitWeight c T ε₁ ε₂ ν t' ∧
            (1 + ‖ν‖) ^ 3 * ‖viscousDuhamelS2 ρm ρbar σ T
                (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
                (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ν t'‖ ≤
              (K_D * M_nl_sp) * fbSplitWeight c T ε₁ ε₂ ν t' := by
          refine viscousDuhamel_fbSplitWeight_le hρ₀ hρ hσ hε₁ hε₂ hM_nl_sp hν ht'
            (Eventually.of_forall fun s hs ↦ ?_) (Eventually.of_forall fun s hs ↦ ?_)
          · have htri : ‖nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖ ≤
                (‖ν‖ + σ * ‖ν‖ ^ 2) *
                  (‖nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖ +
                    ‖nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖) :=
              (norm_nl1Hat_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right (by positivity)) (by positivity))
            calc (1 + ‖ν‖) ^ 3 * ‖nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖
                ≤ (‖ν‖ + σ * ‖ν‖ ^ 2) * ((1 + ‖ν‖) ^ 3 *
                    ‖nl1Flux0 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖ +
                    (1 + ‖ν‖) ^ 3 * ‖nl1Flux1 ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p) ν s‖) :=
                  (mul_le_mul_of_nonneg_left htri (ppos ν 3).le).trans_eq (by ring)
              _ ≤ (‖ν‖ + σ * ‖ν‖ ^ 2) * ((M_nl_sp / 2) * fbSplitWeight c T ε₁ ε₂ ν s +
                    (M_nl_sp / 2) * fbSplitWeight c T ε₁ ε₂ ν s) :=
                  mul_le_mul_of_nonneg_left (add_le_add
                    (((hnl_pt s hs).2.2.2 ν).1.trans_eq (by dsimp only [M_nl_sp]; ring))
                    (((hnl_pt s hs).2.2.2 ν).2.1.trans_eq (by dsimp only [M_nl_sp]; ring)))
                    (by positivity)
              _ = M_nl_sp * (‖ν‖ + σ * ‖ν‖ ^ 2) * fbSplitWeight c T ε₁ ε₂ ν s := by ring
          · exact ((hnl_pt s hs).2.2.2 ν).2.2.trans
              (mul_le_mul_of_nonneg_right (half_le_self hM_nl_sp |>.trans_eq'
                (by dsimp only [M_nl_sp]; ring)) (fbSplitWeight_nonneg hε₁ hε₂ c T ν s))
        have hinh := viscous_duhamel_to_inhomog_fbSplit_le (ξ := ξ) hρ₀ hρ hσ hT hε₁ hε₂ hε₁ hε₂
          (mul_nonneg hKD.le hM_nl_sp) 3 (nl1Hat_zero_freq _ _ _ _) hψ0_b hφT_b ht
          (fun hν ↦ (hS_sp hν ⟨hT.le, le_rfl⟩).1) (fun hν ↦ (hS_sp hν ⟨le_rfl, hT.le⟩).2)
          (fun hν ↦ (hS_sp hν ht).1) (fun hν ↦ (hS_sp hν ht).2)
        have hR_one : K_sp * S ≤ 1 :=
          hR_le_Runiq.trans ((min_le_left _ _).trans (by norm_num))
        have hR_csp : K_sp * S ≤ 1 / (16 * C_sp) := hR_le_R0.trans (min_le_right _ _)
        have hCSL : C_S * (K_D * M_nl_sp) ≤ K_sp / 2 := by
          have h1 : (1 + K_sp * S) ^ 2 ≤ 4 := by
            calc (1 + K_sp * S) ^ 2 ≤ (1 + 1) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (add_le_add_right hR_one 1) 2
              _ = 4 := by norm_num
          have h2 : C_S * (K_D * M_nl_sp) =
              (2 * C_sp * K_sp) * (K_sp * S) * (1 + K_sp * S) ^ 2 := by
            dsimp only [M_nl_sp, C_sp]; ring
          have h3 : (2 * C_sp * K_sp) * (K_sp * S) * (1 + K_sp * S) ^ 2 ≤
              (2 * C_sp * K_sp) * (1 / (16 * C_sp)) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_csp (by positivity)) h1
              (by positivity) (by positivity)
          exact h2.trans_le (h3.trans_eq (by
            have hc_ne : C_sp ≠ 0 := hCsp.ne'
            field_simp [hc_ne]; norm_num))
        have hK0_half : K₀ ≤ K_sp / 2 := le_of_eq (by dsimp only [K_sp]; ring)
        have hw_nn := fbSplitWeight_nonneg hε₁ hε₂ c T ξ t
        rw [viscPsi_viscousDuhamelMap ht, viscScaledPhi_viscousDuhamelMap ht, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hinh.trans ((add_le_add (mul_le_mul_of_nonneg_right hK0_half hw_nn)
          (mul_le_mul_of_nonneg_right hCSL hw_nn)).trans_eq (by ring))
    let mapB := hB_self.restrict map B B
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) mapB := by
      refine ⟨by norm_num, fun p q ↦ ?_⟩
      rw [Subtype.edist_eq, edist_dist, edist_dist]
      have hlip := (hmap_props hσ hT ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S p.1 q.1 p.2.1 q.2.1).2
      have hd : dist (map p.1) (map q.1) ≤ (1 / 2 : ℝ) * dist p.1 q.1 := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (hlip.trans_eq (mul_right_comm _ _ _)).trans
          (mul_le_mul_of_nonneg_right hR_Knl (norm_nonneg _))
      exact ENNReal.ofReal_le_ofReal hd |>.trans_eq (by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Subtype.dist_eq,
          show ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
            rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp]; rfl)
    obtain ⟨pB, hpB_mem, hp_fix, hp_tend, _⟩ :=
      hcontr.exists_fixedPoint' hB_comp hB_self hB_zero (edist_ne_top 0 (map 0))
    have hpt_tend (ξ : Plane) {t : ℝ} (ht : t ∈ Icc 0 T) :
        Tendsto (fun n ↦ viscPairPsi (map^[n] 0) ξ t) atTop (𝓝 (viscPairPsi pB ξ t)) ∧
        Tendsto (fun n ↦ viscPairScaledPhi (map^[n] 0) ξ t) atTop
          (𝓝 (viscPairScaledPhi pB ξ t)) := by
      have hw := fbDecayWeight_le_two hc.le ξ ht
      have hp1 : 1 ≤ (1 + ‖ξ‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ξ])
      refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hsub := viscPair_pointwise_sum_le (map^[n] 0 - pB) ht ξ
        have hnorm : ‖viscPairPsi (map^[n] 0) ξ t - viscPairPsi pB ξ t‖ ≤
            2 * ‖map^[n] 0 - pB‖ := by
          calc ‖viscPairPsi (map^[n] 0) ξ t - viscPairPsi pB ξ t‖
              = ‖viscPairPsi (map^[n] 0 - pB) ξ t‖ := by rw [viscPairPsi_sub]; rfl
            _ ≤ ‖viscPairPsi (map^[n] 0 - pB) ξ t‖ +
                  ‖viscPairScaledPhi (map^[n] 0 - pB) ξ t‖ :=
                le_add_of_nonneg_right (norm_nonneg _)
            _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
            _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight c T ξ t := hsub
            _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
            _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
        have hlt := hN n hn; rw [dist_eq_norm] at hlt ⊢; linarith
      · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hsub := viscPair_pointwise_sum_le (map^[n] 0 - pB) ht ξ
        have hnorm : ‖viscPairScaledPhi (map^[n] 0) ξ t - viscPairScaledPhi pB ξ t‖ ≤
            2 * ‖map^[n] 0 - pB‖ := by
          calc ‖viscPairScaledPhi (map^[n] 0) ξ t - viscPairScaledPhi pB ξ t‖
              = ‖viscPairScaledPhi (map^[n] 0 - pB) ξ t‖ := by rw [viscPairScaledPhi_sub]; rfl
            _ ≤ ‖viscPairPsi (map^[n] 0 - pB) ξ t‖ +
                  ‖viscPairScaledPhi (map^[n] 0 - pB) ξ t‖ :=
                le_add_of_nonneg_left (norm_nonneg _)
            _ ≤ (1 + ‖ξ‖) ^ 3 * _ := le_mul_of_one_le_left (by positivity) hp1
            _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight c T ξ t := hsub
            _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
            _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
        have hlt := hN n hn; rw [dist_eq_norm] at hlt ⊢; linarith
    have hiter_conj : ∀ n : ℕ,
        (∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairPsi (map^[n] 0) ξ t) =
          viscPairPsi (map^[n] 0) (-ξ) t) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairScaledPhi (map^[n] 0) ξ t) =
          viscPairScaledPhi (map^[n] 0) (-ξ) t) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        let q := map^[n] 0
        have hgrad_cs : ∀ ν, ∀ s ∈ Icc 0 T, ∀ j : Fin 2,
            star (viscPairGradPhi σ q ν s j) = viscPairGradPhi σ q (-ν) s j := fun ν s hs j ↦ by
          by_cases hν : ν = 0
          · subst hν; simp [viscPairGradPhi_apply]
          · simp only [viscPairGradPhi_apply, hν, neg_eq_zero, ↓reduceIte]
            have hn : ((-ν) j : ℂ) = -(ν j : ℂ) := by simp
            have hsφ_conj : (starRingEnd ℂ) (viscPairScaledPhi q ν s) =
                viscPairScaledPhi q (-ν) s :=
              (congr_fun RCLike.star_def _).symm.trans (ih.2 ν s hs)
            simp only [RCLike.star_def, map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
              norm_neg, hn, hsφ_conj]
            ring
        let q' := viscPairToInviscid hσ q
        obtain ⟨hc0, hc1, hc2, _, _, _, _, _, _⟩ :=
          nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q' q' le_rfl le_rfl
        rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hc0 hc1 hc2
        have hcF1 (ξ : Plane) : ContinuousOn
            (nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q) ξ) (Icc 0 T) :=
          (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
            ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
            fun _ _ ↦ by simp only [nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
        have hF1_s (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :=
          star_nl1Hat (ρm := ρm) (ρbar := ρbar)
            (fun ν ↦ ih.1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) ξ
        have hF2_s (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :=
          star_nl2HatGen (ρm := ρm) (ρbar := ρbar) (cP := cPsiSq)
            (fun ν ↦ ih.1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) ξ
        refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht ↦ ?_⟩
        · rw [viscPsi_viscousDuhamelMap ht, viscPsi_viscousDuhamelMap ht]
          exact (star_viscousInhomog_of_cont hρ₀ hρ hσ hT
            ((isConjSymm_iff _).mp hψ0_c) ((isConjSymm_iff _).mp hφT_c)
            hcF1 hc2 hF1_s hF2_s ξ ht).1
        · rw [viscScaledPhi_viscousDuhamelMap ht, viscScaledPhi_viscousDuhamelMap ht]
          have hΦ_conj : (starRingEnd ℂ) (viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
              (nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q))
              (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)) ξ t) =
            viscousInhomogPhi ρm ρbar σ T ψ0Hat φTHat
              (nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q))
              (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)) (-ξ) t :=
            (congr_fun RCLike.star_def _).symm.trans
              (star_viscousInhomog_of_cont hρ₀ hρ hσ hT
                ((isConjSymm_iff _).mp hψ0_c) ((isConjSymm_iff _).mp hφT_c)
                hcF1 hc2 hF1_s hF2_s ξ ht).2
          dsimp only [q] at hΦ_conj
          simp only [RCLike.star_def, map_mul, Complex.conj_ofReal, norm_neg, hΦ_conj]
    have hp_cs1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        star (viscPairPsi pB ξ t) = viscPairPsi pB (-ξ) t :=
      tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt_tend ξ ht).1)
        (((hpt_tend (-ξ) ht).1).congr fun n ↦ ((hiter_conj n).1 ξ t ht).symm)
    have hp_cs2 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        star (viscPairScaledPhi pB ξ t) = viscPairScaledPhi pB (-ξ) t :=
      tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt_tend ξ ht).2)
        (((hpt_tend (-ξ) ht).2).congr fun n ↦ ((hiter_conj n).2 ξ t ht).symm)
    have hiter_in_B : ∀ n : ℕ, map^[n] 0 ∈ B := fun n ↦ by
      induction n with
      | zero => exact hB_zero
      | succ n ih => simpa only [Function.iterate_succ_apply'] using hB_self ih
    have hmoser5 : ∀ {M₅ : ℝ}, 0 ≤ M₅ →
        (∀ ξ, (1 + ‖ξ‖) ^ 5 * ‖ψ0Hat ξ‖ ≤ M₅) →
        (∀ ξ, (1 + ‖ξ‖) ^ 5 * ((‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φTHat ξ‖) ≤ M₅) →
        ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
          (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi pB ξ t‖ + ‖viscPairScaledPhi pB ξ t‖) ≤
            K₅ * M₅ * fbDecayWeight c T ξ t := by
      intro M₅ hM₅ hψ0_5 hφT_5
      have hiter5 : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
          (1 + ‖ξ‖) ^ 5 * (‖viscPairPsi (map^[n] 0) ξ t‖ +
            ‖viscPairScaledPhi (map^[n] 0) ξ t‖) ≤
            (4 * K₀ * M₅) * fbDecayWeight c T ξ t := by
        intro n; induction n with
        | zero =>
          intro t _
          refine Eventually.of_forall fun ξ ↦ ?_
          simp only [Function.iterate_zero_apply, viscPairPsi_zero, viscPairScaledPhi_zero,
            Pi.zero_apply, norm_zero, add_zero, mul_zero]
          exact mul_nonneg (mul_nonneg hK₅.le hM₅) (fbDecayWeight_nonneg c T ξ t)
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact visc_moser5_step hρ₀ hρ hσ hT hψ0_m hφT_m hS hψ0_S hφT_S hM₅ hψ0_5 hφT_5
            hRuniq (min_le_left _ _) (min_le_right _ _)
            ((hiter_in_B n).1.trans hR_le_Runiq2) ih
      intro t ht
      filter_upwards [ae_all_iff.mpr fun n ↦ hiter5 n t ht] with ξ hξ_n
      have htend : Tendsto (fun n ↦ (1 + ‖ξ‖) ^ 5 *
          (‖viscPairPsi (map^[n] 0) ξ t‖ + ‖viscPairScaledPhi (map^[n] 0) ξ t‖)) atTop
          (𝓝 ((1 + ‖ξ‖) ^ 5 * (‖viscPairPsi pB ξ t‖ + ‖viscPairScaledPhi pB ξ t‖))) :=
        tendsto_const_nhds.mul (((hpt_tend ξ ht).1.norm).add ((hpt_tend ξ ht).2.norm))
      exact le_of_tendsto htend (Eventually.of_forall hξ_n)
    refine ⟨pB, hpB_mem.1, hpB_mem.1.trans hR_le_Runiq2, hp_cs1, hp_cs2, hpB_mem.2,
      fun ξ t ht ↦ ⟨by conv_lhs => rw [← hp_fix.eq]; exact viscPsi_viscousDuhamelMap ht,
        by conv_lhs => rw [← hp_fix.eq]; exact viscScaledPhi_viscousDuhamelMap ht⟩,
      hmoser5⟩
  · intro p q hp hq hp_bvp hq_bvp
    have hp_eq : p = map p :=
      viscPair_ext
        (fun ξ t ht ↦ (hp_bvp ξ t ht).1.trans (viscPsi_viscousDuhamelMap ht).symm)
        (fun ξ t ht ↦ (hp_bvp ξ t ht).2.trans (viscScaledPhi_viscousDuhamelMap ht).symm)
    have hq_eq : q = map q :=
      viscPair_ext
        (fun ξ t ht ↦ (hq_bvp ξ t ht).1.trans (viscPsi_viscousDuhamelMap ht).symm)
        (fun ξ t ht ↦ (hq_bvp ξ t ht).2.trans (viscScaledPhi_viscousDuhamelMap ht).symm)
    have hlip := (hmap_props hσ hT ψ0Hat φTHat hψ0_m hφT_m hS hψ0_S hφT_S p q hp hq).2
    dsimp only [map] at hp_eq hq_eq
    rw [← hp_eq, ← hq_eq] at hlip
    have hhalf : ‖p - q‖ ≤ (1 / 2) * ‖p - q‖ :=
      (hlip.trans_eq (mul_right_comm _ _ _)).trans
        (mul_le_mul_of_nonneg_right hRuniq_Knl (norm_nonneg _))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (p - q)]))

/-! ### Fourier-reconstructed viscous solution predicates and Lemma 4.1 -/

/-- Parameterized Fourier-reconstructed classical solution predicate on $\mathbb{R}^2 \times [0, T]$
for `IsPerturbationGenSol` ($\sigma > 0$) in the contraction ball of radius `R` in
`ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T`. -/
@[expose] def IsFourierViscousGenSol (ρm ρbar cPsiSq R σ T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop :=
  IsPerturbationGenSol ρm ρbar cPsiSq σ T ψ₀ φT ψ φ ∧
    ∃ (ψHat φHat : Plane → ℝ → ℂ),
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
      (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
      (∀ ξ : Plane, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
            ![nl1Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t,
              nl2HatGen ρm ρbar cPsiSq ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t]) t) ∧
      (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
      (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume ∧
        Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
      (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) ≤
          R * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x)

/-- Fourier-reconstructed classical solution predicate on $\mathbb{R}^2 \times [0, T]$ for
`IsPerturbationSol ρm ρbar σ T ψ₀ φT ψ φ` ($\sigma > 0$, Lemma 4.1 and Theorem 1.3). -/
@[expose] def IsFourierViscousSol (ρm ρbar R σ T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop :=
  IsPerturbationSol ρm ρbar σ T ψ₀ φT ψ φ ∧
    ∃ (ψHat φHat : Plane → ℝ → ℂ),
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
      (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
      (∀ ξ : Plane, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
          (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![ψHat ξ t, φHat ξ t] +
            ![nl1Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t,
              nl2Hat ρm ρbar ψHat
                (fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat ν s)) ξ t]) t) ∧
      (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
      (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume ∧
        Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
      (∀ t ∈ Icc 0 T, ∀ ξ : Plane,
        (1 + ‖ξ‖) ^ 3 * (‖ψHat ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖φHat ξ t‖) ≤
          R * fbDecayWeight (viscousNonlinearDecayRate ρm ρbar) T ξ t) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x)

theorem isFourierViscousSol_iff_gen (ρm ρbar R σ T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) :
    IsFourierViscousSol ρm ρbar R σ T ψ₀ φT ψ φ ↔
      IsFourierViscousGenSol ρm ρbar (1 / (2 * saturation ρm ρbar)) R σ T ψ₀ φT ψ φ := by
  rw [IsFourierViscousSol, IsFourierViscousGenSol, nl2Hat_def]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact { contDiff_ψ := h.contDiff_ψ, contDiff_φ := h.contDiff_φ, diff_φ := h.diff_φ,
            cont_t_ψ := h.cont_t_ψ, cont_t_φ := h.cont_t_φ, diff_t_ψ := h.diff_t_ψ,
            diff_t_φ := h.diff_t_φ, eq_ψ := h.eq_ψ,
            eq_φ := fun x t ht ↦ by rw [nl2Gen_eq_nl2]; exact h.eq_φ x t ht,
            init_ψ := h.init_ψ, term_φ := h.term_φ }
  · exact isPerturbationSol_of_gen

private lemma nl_slice_congr_visc (ρm ρbar cPsiSq : ℝ) {ψ₁ ψ₂ : Plane → ℝ → ℂ}
    {g₁ g₂ : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ν : Plane, ψ₁ ν t = ψ₂ ν t) (hg : ∀ ν : Plane, g₁ ν t = g₂ ν t) (ξ : Plane) :
    nl1Hat ρm ρbar ψ₁ g₁ ξ t = nl1Hat ρm ρbar ψ₂ g₂ ξ t ∧
      nl2HatGen ρm ρbar cPsiSq ψ₁ g₁ ξ t = nl2HatGen ρm ρbar cPsiSq ψ₂ g₂ ξ t := by
  have hfc {u₁ u₂ v₁ v₂ : Plane → ℝ → ℂ} (hu : ∀ ν, u₁ ν t = u₂ ν t)
      (hv : ∀ ν, v₁ ν t = v₂ ν t) (μ : Plane) : freqConv u₁ v₁ μ t = freqConv u₂ v₂ μ t := by
    simp only [freqConv_apply]
    exact integral_congr_ae (Eventually.of_forall fun ν ↦ by dsimp only; rw [hu ν, hv (μ - ν)])
  let G1 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₁ ν s j
  let G2 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₂ ν s j
  have hg0 : ∀ ν, G1 0 ν t = G2 0 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 0) (hg ν)
  have hg1 : ∀ ν, G1 1 ν t = G2 1 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 1) (hg ν)
  have hψ2 : ∀ μ, freqConv ψ₁ ψ₁ μ t = freqConv ψ₂ ψ₂ μ t := hfc hψ hψ
  have hψ3 : ∀ μ, freqConv ψ₁ (freqConv ψ₁ ψ₁) μ t = freqConv ψ₂ (freqConv ψ₂ ψ₂) μ t := hfc hψ hψ2
  have hgsq : ∀ μ, gradSqHat g₁ μ t = gradSqHat g₂ μ t := fun μ ↦ by
    simp only [gradSqHat_apply]; exact congr_arg₂ (· + ·) (hfc hg0 hg0 μ) (hfc hg1 hg1 μ)
  refine ⟨?_, ?_⟩
  · simp only [nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply]
    change I * (ξ 0 : ℂ) * (((ρbar / saturation ρm ρbar - 2 : ℝ) : ℂ) * freqConv ψ₁ ψ₁ ξ t +
        ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (freqConv ψ₁ ψ₁) ξ t +
        ((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 0) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 0) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 0) ξ t) +
      I * (ξ 1 : ℂ) * (((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 1) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 1) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 1) ξ t) = _
    rw [hψ2 ξ, hψ3 ξ, hfc hψ hg0 ξ, hfc hψ2 hg0 ξ, hfc hψ3 hg0 ξ,
      hfc hψ hg1 ξ, hfc hψ2 hg1 ξ, hfc hψ3 hg1 ξ]
  · simp only [nl2HatGen_apply]
    change ((1 / 2 * saturation ρm ρbar ^ 2 : ℝ) : ℂ) * gradSqHat g₁ ξ t +
      ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (gradSqHat g₁) ξ t +
      ((-saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (gradSqHat g₁) ξ t +
      (cPsiSq : ℂ) * freqConv ψ₁ ψ₁ ξ t +
      ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv (G1 0) (freqConv ψ₁ ψ₁) ξ t +
      ((-2 : ℝ) : ℂ) * freqConv (G1 0) ψ₁ ξ t = _
    rw [hgsq ξ, hfc hψ2 hgsq ξ, hfc hψ hgsq ξ, hψ2 ξ, hfc hg0 hψ2 ξ, hfc hg0 hψ ξ]

/-- Parameterized uniform-in-$(\sigma, T)$ viscous stability theorem for arbitrary valid initial
norm majorant $\varepsilon_1 \ge \|(1 + \|\xi\|)^3 \hat{\psi}_0\|_{L^\infty(\mathbb{R}^2)}$,
simultaneously yielding both the bare-$\hat{\psi}_0$ and $(1 + \sigma \|\xi\|)$-weighted forms of
Lemma 4.1 (`PaperStabGMP.tex:1105-1133`) and Theorem 1.3 Part 1 (`PaperStabGMP.tex:358-378`). -/
theorem viscous_gen_stability_core {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_uniq > 0, ∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
      ∀ {ε₁ : ℝ}, lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ≤ ε₁ →
      ε₁ + lpInfNorm (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierViscousGenSol ρm ρbar cPsiSq R_uniq σ T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
              lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (ε₁ / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
              lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (ε₁ / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                (1 + T - t) ^ 2)) := by
  let c := viscousNonlinearDecayRate ρm ρbar
  have hc : 0 < c := viscousNonlinearDecayRate_pos hρ₀ hρ
  obtain ⟨K_sp, hKsp, M_sp, hMsp, R_uniq, hRuniq, _, _, hfp⟩ :=
    exists_viscousFixedPointPair_fbSplitWeight hρ₀ hρ cPsiSq
  let ε₀ : ℝ := min M_sp (R_uniq / (2 * K_sp))
  have hε₀ : 0 < ε₀ := lt_min hMsp (div_pos hRuniq (mul_pos two_pos hKsp))
  let K : ℝ := max (7 * splitDecayTwoConst c * K_sp) (7 * splitDecayInfConst c * K_sp)
  have hK : 0 < K := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (splitDecayTwoConst_pos hc)) hKsp) (le_max_left _ _)
  refine ⟨ε₀, hε₀, K, hK, R_uniq, hRuniq, fun {σ T} hσ hT {ψ₀ φT} hψ0_cont hψ0_int hdφT hφT_int
    hψ0_mem hφT_mem {ε₁} hε₁_ge hsmall ↦ ?_⟩
  obtain ⟨hε₁_raw, hψH_cont, hψH_cs, hψH_int, hψH_pt_raw⟩ :=
    fourierHatReal_psi0_reg hψ0_int hψ0_mem
  obtain ⟨hε₂, hφH_cont, hφH_cs, hφH_int, _, hφH_pt⟩ :=
    fourierHatReal_viscous_phiT_reg hσ.le hφT_int hφT_mem
  let ε₂ := lpInfNorm (fun ξ : Plane ↦
    ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)
  have hε₁ : 0 ≤ ε₁ := hε₁_raw.trans hε₁_ge
  have hψH_pt (ξ : Plane) : (1 + ‖ξ‖) ^ 3 * ‖fourierHatReal ψ₀ ξ‖ ≤ ε₁ :=
    (hψH_pt_raw ξ).trans hε₁_ge
  have hsum_Msp : ε₁ + ε₂ ≤ M_sp := hsmall.trans (min_le_left _ _)
  have hsum_R : K_sp * (ε₁ + ε₂) ≤ R_uniq / 2 := by
    have h1 : ε₁ + ε₂ ≤ R_uniq / (2 * K_sp) := hsmall.trans (min_le_right _ _)
    calc K_sp * (ε₁ + ε₂) ≤ K_sp * (R_uniq / (2 * K_sp)) :=
          mul_le_mul_of_nonneg_left h1 hKsp.le
      _ = R_uniq / 2 := by field_simp [hKsp.ne']
  have hsum_R_full : K_sp * (ε₁ + ε₂) ≤ R_uniq := hsum_R.trans (half_le_self hRuniq.le)
  have hfp_inst := hfp hσ.le hT (fourierHatReal ψ₀) (fourierHatReal φT)
    hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable
    hψH_cs hφH_cs hε₁ hε₂ hsum_Msp hψH_pt hφH_pt
  obtain ⟨⟨p, _, hp_norm2, hp_cs1, hp_cs2, hp_sp, hp_bvp, _⟩, huniq⟩ := hfp_inst
  have hp_norm_R : ‖p‖ ≤ R_uniq := hp_norm2.trans (half_le_self hRuniq.le)
  let p' := viscPairToInviscid hσ.le p
  obtain ⟨hc0, hc1, hc2, hm0, hm1, hm2, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq p' p' le_rfl le_rfl
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hc0 hc1 hc2 hm0 hm1 hm2
  let F1p := nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)
  let F2p := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)
  have hcF1 (ξ : Plane) : ContinuousOn (F1p ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
      fun _ _ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hmF1 (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ F1p ξ t) volume :=
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul (hm0 t ht)).add
      (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul (hm1 t ht))).congr
      (Eventually.of_forall fun ξ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply])
  have hmeas_inh := aestronglyMeasurable_viscousInhomog hρ₀ hρ hσ.le hT
    hψH_cont.aestronglyMeasurable hφH_cont.aestronglyMeasurable hcF1 hc2 hmF1 hm2
  let Ψ := viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let Φ := viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let gΦ : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * Φ ν s)
  have hgΦ_eq (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
      viscPairGradPhi σ p ν s = gΦ ν s := by
    rw [viscPairGradPhi_apply]
    split_ifs with hν
    · subst hν; ext j; simp [gΦ]
    · ext j; dsimp only [gΦ]
      rw [(hp_bvp ν s hs).2]
      have hrne : (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hν) (mul_nonneg hσ.le (sq_nonneg ‖ν‖))).ne'
      dsimp only [Φ, F1p, F2p]
      rw [← mul_assoc (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
  have hbvp_all (ξ : Plane) := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ.le hT
    (fourierHatReal ψ₀) (fourierHatReal φT) (hcF1 ξ) (hc2 ξ)
  have hΨ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Ψ ξ t) := by
    rw [isConjSymm_iff]; intro ξ; dsimp only [Ψ, F1p, F2p]
    rw [← (hp_bvp ξ t ht).1, ← (hp_bvp (-ξ) t ht).1]; exact hp_cs1 ξ t ht
  have hΦ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Φ ξ t) := by
    have hgrad_cs : ∀ ν, ∀ s ∈ Icc 0 T, ∀ j : Fin 2,
        star (viscPairGradPhi σ p ν s j) = viscPairGradPhi σ p (-ν) s j := fun ν s hs j ↦ by
      by_cases hν : ν = 0
      · subst hν; simp [viscPairGradPhi_apply]
      · simp only [viscPairGradPhi_apply, hν, neg_eq_zero, ↓reduceIte]
        have hn : ((-ν) j : ℂ) = -(ν j : ℂ) := by simp
        have hsφ_conj : (starRingEnd ℂ) (viscPairScaledPhi p ν s) = viscPairScaledPhi p (-ν) s :=
          (congr_fun RCLike.star_def _).symm.trans (hp_cs2 ν s hs)
        simp only [RCLike.star_def, map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
          norm_neg, hn, hsφ_conj]
        ring
    have hF1_s (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :=
      star_nl1Hat (ρm := ρm) (ρbar := ρbar)
        (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) ξ
    have hF2_s (ξ : Plane) (s : ℝ) (hs : s ∈ Icc 0 T) :=
      star_nl2HatGen (ρm := ρm) (ρbar := ρbar) (cP := cPsiSq)
        (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) ξ
    rw [isConjSymm_iff]; intro ξ
    exact (star_viscousInhomog_of_cont hρ₀ hρ hσ.le hT
      ((isConjSymm_iff _).mp hψH_cs) ((isConjSymm_iff _).mp hφH_cs)
      hcF1 hc2 hF1_s hF2_s ξ ht).2
  have hsp_ΨΦ (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ t‖) ≤
        K_sp * fbSplitWeight c T ε₁ ε₂ ξ t := by
    have h := hp_sp t ht ξ; dsimp only [Ψ, Φ, F1p, F2p]
    rw [(hp_bvp ξ t ht).1, (hp_bvp ξ t ht).2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))] at h
    exact h
  have hdec_R (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ t‖) ≤
        R_uniq * fbDecayWeight c T ξ t := by
    have hw : fbSplitWeight c T ε₁ ε₂ ξ t ≤ (ε₁ + ε₂) * fbDecayWeight c T ξ t := by
      rw [fbSplitWeight_apply, fbDecayWeight_def, add_mul, mul_add, mul_add]
      exact add_le_add (le_add_of_nonneg_right (mul_nonneg hε₁ (Real.exp_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg hε₂ (Real.exp_nonneg _)))
    exact (hsp_ΨΦ t ht ξ).trans
      ((mul_le_mul_of_nonneg_left hw hKsp.le).trans
        (by rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hsum_R_full (fbDecayWeight_nonneg c T ξ t)))
  have hode_ΨΦ (ξ : Plane) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ![Ψ ξ s, Φ ξ s])
        (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![Ψ ξ t, Φ ξ t] +
          ![nl1Hat ρm ρbar Ψ gΦ ξ t, nl2HatGen ρm ρbar cPsiSq Ψ gΦ ξ t]) t := by
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hnl1_eq, hnl2_eq⟩ := nl_slice_congr_visc ρm ρbar cPsiSq
      (fun ν ↦ (hp_bvp ν t ht_cc).1) (fun ν ↦ hgΦ_eq ν ht_cc) ξ
    rw [← hnl1_eq, ← hnl2_eq]
    exact (hbvp_all ξ).2.1 t ht
  have hbridge := isPerturbationGenSol_of_fourierBVP (cPsiSq := cPsiSq) (σ := σ) (c := c)
    (M := R_uniq) hρ₀ hρ hσ.le hT hc hRuniq.le hψ0_cont hψ0_int hψH_int hdφT hφT_int hφH_int
    hΨ_cs hΦ_cs (fun t ht ↦ (hmeas_inh t ht).1) (fun t ht ↦ (hmeas_inh t ht).2.1)
    hdec_R (fun ξ ↦ (hbvp_all ξ).1) hode_ΨΦ
    (fun ξ ↦ (hbvp_all ξ).2.2.1) (fun ξ ↦ (hbvp_all ξ).2.2.2.1)
  let ψ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Ψ ξ t) x else 0
  let φ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Φ ξ t) x else 0
  have hFsol : IsFourierViscousGenSol ρm ρbar cPsiSq R_uniq σ T ψ₀ φT ψ φ :=
    ⟨hbridge.1, Ψ, Φ, hΨ_cs, hΦ_cs, fun ξ ↦ (hbvp_all ξ).1, hode_ΨΦ,
      fun ξ ↦ (hbvp_all ξ).2.2.1, fun ξ ↦ (hbvp_all ξ).2.2.2.1, hbridge.2.2, hdec_R,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩
  refine ⟨(ψ, φ), ⟨fun x t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩, hFsol, hbridge.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · have hdec1 := physical_decay_of_fbSplitWeight hc hσ.le hε₁ hε₂ hKsp.le ht
      (hmeas_inh t ht).1 (hbridge.2.2 t ht).2.1 (hsp_ΨΦ t ht)
    have hdec2 := viscous_hessian_decay_of_fbSplitWeight hc hσ hε₁ hε₂ hKsp.le ht
      (hbridge.2.2 t ht).2.1 fun ξ ↦
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (ppos ξ 3).le).trans (hsp_ΨΦ t ht ξ)
    have hψ_t : (fun x ↦ ψ x t) = fourierInvHatReal (fun ξ ↦ Ψ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have hφ_t : (fun x ↦ φ x t) = fourierInvHatReal (fun ξ ↦ Φ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hψ_t, hφ_t]
    have hrhs2_nn : 0 ≤ ε₁ / (1 + t) + ε₂ / (1 + T - t) :=
      add_nonneg (div_nonneg hε₁ (add_nonneg zero_le_one ht.1))
        (div_nonneg hε₂ (by
          rw [show 1 + T - t = 1 + (T - t) by ring]
          exact add_nonneg zero_le_one (sub_nonneg.mpr ht.2)))
    have hrhsInf_nn : 0 ≤ ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2 :=
      add_nonneg (div_nonneg hε₁ (sq_nonneg _)) (div_nonneg hε₂ (sq_nonneg _))
    have hsum2 : lpTwoNorm (fourierInvHatReal fun ξ ↦ Ψ ξ t) +
          lpTwoNorm (gradient (fourierInvHatReal fun ξ ↦ Φ ξ t)) +
          lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fourierInvHatReal fun ξ ↦ Φ ξ t) x) ≤
        (7 * splitDecayTwoConst c * K_sp) * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) :=
      (add_le_add hdec1.2.2.2.2.1 hdec2.2.2.1).trans_eq (by dsimp only [ε₂]; ring)
    have hsumInf : lpInfNorm (fourierInvHatReal fun ξ ↦ Ψ ξ t) +
          lpInfNorm (gradient (fourierInvHatReal fun ξ ↦ Φ ξ t)) +
          lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fourierInvHatReal fun ξ ↦ Φ ξ t) x) ≤
        (7 * splitDecayInfConst c * K_sp) * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) :=
      (add_le_add hdec1.2.2.2.2.2 hdec2.2.2.2).trans_eq (by dsimp only [ε₂]; ring)
    refine ⟨hdec1.1, hdec1.2.1, hdec1.2.2.1, hdec1.2.2.2.1, hdec2.1, hdec2.2.1,
      hsum2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs2_nn),
      hsumInf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrhsInf_nn)⟩
  · rintro ⟨ψ', φ'⟩ ⟨hzero', hFsol', _, _⟩
    rcases hFsol' with ⟨_, ψHat', φHat', _, _, hcont', hode', h0', hT', hint', hbd', hrec1',
      hrec2'⟩
    let sΦ' : Plane → ℝ → ℂ := fun ν s ↦ ((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ) * φHat' ν s
    have hψ'_cont (ξ : Plane) : ContinuousOn (ψHat' ξ) (Icc 0 T) :=
      ((continuous_apply 0).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hφ'_cont (ξ : Plane) : ContinuousOn (φHat' ξ) (Icc 0 T) :=
      ((continuous_apply 1).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hsΦ'_cont (ξ : Plane) : ContinuousOn (sΦ' ξ) (Icc 0 T) :=
      continuousOn_const.mul (hφ'_cont ξ)
    have hrm : Measurable (fun ξ : Plane ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable
    have hsΦ'_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ sΦ' ξ t) volume :=
      hrm.aestronglyMeasurable.mul (hint' t ht).2.1.aestronglyMeasurable
    let q : ViscousFourierPair c T := ofViscPairSliceSum ψHat' sΦ' hψ'_cont hsΦ'_cont
      (fun t ht ↦ (hint' t ht).1.aestronglyMeasurable) hsΦ'_m hRuniq.le
      (fun t ht ξ ↦ by
        dsimp only [sΦ']
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))]
        exact hbd' t ht ξ)
    have hq_norm : ‖q‖ ≤ R_uniq := norm_ofViscPairSliceSum_le
    have hq_psi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : viscPairPsi q ν s = ψHat' ν s :=
      viscPairPsi_ofViscPairSliceSum ν hs
    have hq_sphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : viscPairScaledPhi q ν s = sΦ' ν s :=
      viscPairScaledPhi_ofViscPairSliceSum ν hs
    have hq_gphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
        viscPairGradPhi σ q ν s =
          WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat' ν s) := by
      rw [viscPairGradPhi_apply]
      split_ifs with hν
      · subst hν; ext j; simp
      · ext j; dsimp only
        rw [hq_sphi ν hs]; dsimp only [sΦ']
        have hrne : (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
          (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hν) (mul_nonneg hσ.le (sq_nonneg ‖ν‖))).ne'
        rw [← mul_assoc (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
    let q' := viscPairToInviscid hσ.le q
    obtain ⟨hcq0, hcq1, hcq2, _, _, _, _, _, _⟩ :=
      nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q' q' le_rfl le_rfl
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcq0 hcq1 hcq2
    let F1q := nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)
    have hcqF1 (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq1 ξ))).congr
        fun _ _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hq_traj (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ![ψHat' ξ t, φHat' ξ t] =
          ![viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t,
            viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t] := by
      refine (viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ.le hT (fourierHatReal ψ₀)
        (fourierHatReal φT) (hcqF1 ξ) (hcq2 ξ)).2.2.2.2
        (fun s ↦ ![ψHat' ξ s, φHat' ξ s]) (hcont' ξ) (fun s hs ↦ ?_) (h0' ξ) (hT' ξ) t ht
      have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      obtain ⟨h1, h2⟩ := nl_slice_congr_visc (ψ₁ := ψHat') (ψ₂ := viscPairPsi q)
        (g₁ := fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat' ν s))
        (g₂ := viscPairGradPhi σ q) ρm ρbar cPsiSq
        (fun ν ↦ (hq_psi ν hs_cc).symm) (fun ν ↦ (hq_gphi ν hs_cc).symm) ξ
      dsimp only [F1q, F2q]
      rw [← h1, ← h2]
      exact hode' ξ s hs
    have hq_traj0 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ψHat' ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 0
    have hq_traj1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        φHat' ξ t = viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 1
    have hq_bvp (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        viscPairPsi q ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀)
          (fourierHatReal φT) F1q F2q ξ t ∧
        viscPairScaledPhi q ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t :=
      ⟨(hq_psi ξ ht).trans (hq_traj0 ξ t ht),
        (hq_sphi ξ ht).trans (by dsimp only [sΦ']; rw [hq_traj1 ξ t ht])⟩
    have hqp : q = p := huniq hq_norm hp_norm_R hq_bvp hp_bvp
    have hF1_eq : F1q = F1p := by dsimp only [F1q, F1p]; rw [hqp]
    have hF2_eq : F2q = F2p := by dsimp only [F2q, F2p]; rw [hqp]
    have hΨ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ ψHat' ξ t) = fun ξ ↦ Ψ ξ t :=
      funext fun ξ ↦ (hq_traj0 ξ t ht).trans (by dsimp only [Ψ]; rw [hF1_eq, hF2_eq])
    have hΦ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ φHat' ξ t) = fun ξ ↦ Φ ξ t :=
      funext fun ξ ↦ (hq_traj1 ξ t ht).trans (by dsimp only [Φ]; rw [hF1_eq, hF2_eq])
    dsimp only at hzero' hrec1' hrec2'
    have heq_f : ψ' = ψ ∧ φ' = φ := by
      constructor <;> ext x t <;> by_cases ht : t ∈ Icc 0 T
      · rw [hrec1' x t ht, hΨ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).1]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
      · rw [hrec2' x t ht, hΦ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).2]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
    exact Prod.ext heq_f.1 heq_f.2

/-- **Lemma 4.1 (Sharper Bare-$\hat{\psi}_0$ Form)** (`PaperStabGMP.tex:1105-1133`):
Uniform-in-$(\sigma, T)$ viscous perturbation stability on $\mathbb{R}^2 \times [0, T]$ with bare
$(1 + \|\xi\|)^3 \hat{\psi}_0$ in both the smallness hypothesis and the $L^2$ / $L^\infty$ decay
bounds. -/
theorem viscous_perturbation_stability_bare {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_uniq > 0, ∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume →
      MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierViscousSol ρm ρbar R_uniq σ T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
              lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
              lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) /
                (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                (1 + T - t) ^ 2)) := by
  obtain ⟨ε₀, hε₀, K, hK, R_uniq, hR, hcore⟩ :=
    viscous_gen_stability_core hρ₀ hρ (1 / (2 * saturation ρm ρbar))
  refine ⟨ε₀, hε₀, K, hK, R_uniq, hR,
    fun {σ T} hσ hT {ψ₀ φT} hψc hψi hdφ hφi hψm hφm hsm ↦ ?_⟩
  simpa only [isFourierViscousSol_iff_gen] using
    hcore hσ hT hψc hψi hdφ hφi hψm hφm le_rfl hsm

/-- **Lemma 4.1 / Theorem 1.3 Part 1** (`\label{voices}`, `\eqref{viscoNL2}`, `\eqref{viscoNLinf}`,
`PaperStabGMP.tex:358-378` and `1105-1133`):
Uniform-in-$(\sigma, T)$ viscous perturbation stability on $\mathbb{R}^2 \times [0, T]$ with
$(1 + \|\xi\|)^3 (1 + \sigma \|\xi\|) \hat{\psi}_0$ and
$(1 + \|\xi\|)^3 (\|\xi\| + \sigma \|\xi\|^2) \hat{\varphi}_T$. -/
theorem viscous_perturbation_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∃ R_uniq > 0, ∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierViscousSol ρm ρbar R_uniq σ T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
              lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
              lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                (1 + T - t) ^ 2)) := by
  obtain ⟨ε₀, hε₀, K, hK, R_uniq, hR, hcore⟩ :=
    viscous_gen_stability_core hρ₀ hρ (1 / (2 * saturation ρm ρbar))
  refine ⟨ε₀, hε₀, K, hK, R_uniq, hR,
    fun {σ T} hσ hT {ψ₀ φT} hψc hψi hdφ hφi hψm_σ hφm hsm ↦ ?_⟩
  have hc_ψ : Continuous (fourierHatReal ψ₀) := continuous_fourierHatReal hψi
  have hcw_bare : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul hc_ψ
  have hle_pt (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ‖ ≤
      ‖((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
      Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (ppos ξ 3).le (by linarith [mul_nonneg hσ.le (norm_nonneg ξ)]))
      (norm_nonneg _)
  have hψm_bare : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume :=
    hψm_σ.mono hcw_bare.aestronglyMeasurable (Eventually.of_forall hle_pt)
  have hlp_le : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ≤
      lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) := by
    rw [lpInfNorm_def, lpInfNorm_def]
    exact ENNReal.toReal_mono hψm_σ.eLpNorm_lt_top.ne
      (eLpNorm_mono hcw_bare.aestronglyMeasurable hle_pt)
  simpa only [isFourierViscousSol_iff_gen] using
    hcore hσ hT hψc hψi hdφ hφi hψm_bare hφm hlp_le hsm

/-- Exact viscous Generalized Hughes PDE stability corollary (`IsGHSystemSol`, $\sigma > 0$,
$\beta = 2$) around $(\bar{\rho}, x_0 / f(\bar{\rho}))$ using the exact HJB $\psi^2$ coefficient
$1 / (2 f(\bar{\rho})^2)$ (`PaperStabGMP.tex:214`). -/
theorem viscous_ghSystem_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ {σ T : ℝ}, 0 < σ → 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume →
      Differentiable ℝ φT → Integrable φT volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume →
      MemLp (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume →
      lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
        lpInfNorm (fun ξ : Plane ↦
          ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ≤ ε₀ →
      ∃ ψ φ : Plane → ℝ → ℝ,
        IsGHSystemSol ρm σ T (fun x ↦ ρbar + ψ₀ x)
          (fun x ↦ x 0 / saturation ρm ρbar + φT x)
          (fun x t ↦ ρbar + ψ x t) (fun x t ↦ x 0 / saturation ρm ρbar + φ x t) ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ ψ x t) 2 volume ∧ MemLp (fun x ↦ ψ x t) ∞ volume ∧
          MemLp (gradient fun x ↦ φ x t) 2 volume ∧
          MemLp (gradient fun x ↦ φ x t) ∞ volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ y t) x) 2 volume ∧
          MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ y t) x) ∞ volume ∧
          lpTwoNorm (fun x ↦ ψ x t) + lpTwoNorm (gradient fun x ↦ φ x t) +
              lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ ψ x t) + lpInfNorm (gradient fun x ↦ φ x t) +
              lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ φ y t) x) ≤
            K * (lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
              lpInfNorm (fun ξ : Plane ↦
                ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
                (1 + T - t) ^ 2)) := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  obtain ⟨ε₀, hε₀, K, hK, _, _, hcore⟩ :=
    viscous_gen_stability_core hρ₀ hρ (1 / (2 * saturation ρm ρbar ^ 2))
  refine ⟨ε₀, hε₀, K, hK, fun {σ T} hσ hT {ψ₀ φT} hψc hψi hdφ hφi hψm_σ hφm hsm ↦ ?_⟩
  have hcw_bare : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul (continuous_fourierHatReal hψi)
  have hle_pt (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ‖ ≤
      ‖((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
      Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (ppos ξ 3).le (by linarith [mul_nonneg hσ.le (norm_nonneg ξ)]))
      (norm_nonneg _)
  have hψm_bare : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume :=
    hψm_σ.mono hcw_bare.aestronglyMeasurable (Eventually.of_forall hle_pt)
  have hlp_le : lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ≤
      lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) := by
    rw [lpInfNorm_def, lpInfNorm_def]
    exact ENNReal.toReal_mono hψm_σ.eLpNorm_lt_top.ne
      (eLpNorm_mono hcw_bare.aestronglyMeasurable hle_pt)
  obtain ⟨⟨ψ, φ⟩, ⟨_, hFsol, hana, hdec⟩, _⟩ :=
    hcore hσ hT hψc hψi hdφ hφi hψm_bare hφm hlp_le hsm
  exact ⟨ψ, φ, isGHSystemSol_of_gen hf hFsol.1, hana, hdec⟩

end Papers.arxiv_2310_06449
