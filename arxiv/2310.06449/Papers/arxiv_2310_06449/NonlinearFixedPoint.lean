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

public import Papers.arxiv_2310_06449.FourierCalculus
public import Papers.arxiv_2310_06449.NonlinearDuhamelBounds

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Inviscid Duhamel Contraction and Fixed Point

Definition of the nonlinear Duhamel fixed-point map `nonlinearDuhamelMap` on
`WeightedFourierPair (nonlinearDecayRate ρm ρbar) T`, Lipschitz contraction estimates, and
existence of the conjugate-symmetric fixed point `exists_inviscidFixedPointPair`
(`arXiv:2310.06449v1`, Section 3.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real Topology WeightedFourierSpace

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma neg_sub_neg_eq (a b : ℂ) : -a - -b = -(a - b) := by ring
private lemma star_mul_c (a b : ℂ) : star (a * b) = star a * star b := by
  rw [star_mul, mul_comm]
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_mk {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

theorem exists_inviscid_consts {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K₀ > 0, ∃ C₁ > 0,
      (∀ {T : ℝ}, 0 < T → ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (a b : Plane → ℂ) (ξ : Plane),
        ‖linearFourierPsi ρm ρbar T a b ξ t‖ + ‖ξ‖ * ‖linearFourierPhi ρm ρbar T a b ξ t‖ ≤
          K₀ * (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) * ‖a ξ‖ +
            Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖b ξ‖))) ∧
      C₁ = (2 * (K₀ * (eigenMatrixBoundConst ρm ρbar + 1) + eigenMatrixBoundConst ρm ρbar)) *
        (3 * invEigenMatrixBoundConst ρm ρbar / nonlinearDecayRate ρm ρbar) := by
  obtain ⟨K₀, hK₀, hlin⟩ := linearFourier_pointwise_decay_rate hρ₀ hρ
  have hPC := eigenMatrixBoundConst_pos hρ₀ hρ
  have hPI := invEigenMatrixBoundConst_pos hρ₀ hρ
  have hc := nonlinearDecayRate_pos hρ₀ hρ
  exact ⟨K₀, hK₀, _, by positivity, hlin, rfl⟩

/-- Nonlinear fixed-point operator mapping $p \in \mathrm{WeightedFourierPair}(c, T)$ to the
$(\hat{\psi}, \widehat{\nabla \varphi})$ Duhamel trajectory (`PaperStabGMP.tex:1036-1070`). -/
def nonlinearDuhamelMap (ρm ρbar cPsiSq T : ℝ) (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
    (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
    (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀)
    (p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T) :
    WeightedFourierPair (nonlinearDecayRate ρm ρbar) T := by
  let c := nonlinearDecayRate ρm ρbar
  let F1 := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
  let F2 := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
  let ψOut : Plane → ℝ → ℂ := inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2
  let gφOut : Plane → ℝ → ComplexPlane := fun ξ t ↦
    WithLp.toLp 2 (fun j : Fin 2 ↦
      I * (ξ j : ℂ) * inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t)
  have hS := duhamelS_weightedFourierNorm_le hρ₀ hρ hT cPsiSq (p := p) (q := 0) le_rfl
    (by rw [norm_zero]; exact norm_nonneg p)
  have hF10 (t : ℝ) : F1 0 t = 0 := nl1Hat_zero_freq _ _ _ _ _
  have hF1_zero_p : nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
      (pairGradPhi (0 : WeightedFourierPair c T)) = 0 := by simp [pairPsi_zero, pairGradPhi_zero]
  have hF2_zero_p : nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
      (pairGradPhi (0 : WeightedFourierPair c T)) = 0 := by simp [pairPsi_zero, pairGradPhi_zero]
  have hS1_zero : duhamelS1 ρm ρbar (nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
      (pairGradPhi (0 : WeightedFourierPair c T)))
      (nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T))) = 0 := by
    rw [hF1_zero_p, hF2_zero_p]; ext ξ t
    simp only [duhamelS1_def, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, intervalIntegral.integral_zero]
  have hS2_zero : duhamelS2 ρm ρbar T (nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
      (pairGradPhi (0 : WeightedFourierPair c T)))
      (nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T))) = 0 := by
    rw [hF1_zero_p, hF2_zero_p]; ext ξ t
    simp only [duhamelS2_def, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, intervalIntegral.integral_zero,
      neg_zero]
  have hS1_pwb : HasPointwiseWeightedBound c T 3 (duhamelS1 ρm ρbar F1 F2)
      (3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq *
        ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)) := by
    simpa only [hS1_zero, sub_zero, norm_zero] using hS.2.2.2.2.1
  have hS2_pwb : HasPointwiseWeightedBound c T 3 (duhamelS2 ρm ρbar T F1 F2)
      (3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq *
        ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)) := by
    simpa only [hS2_zero, sub_zero, norm_zero] using hS.2.2.2.2.2
  have hc_pos : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  have hf_ne : (saturation ρm ρbar : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [saturation_def]; linarith)
  have hξ0m : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hξ1m : Measurable (fun ξ : Plane ↦ (ξ 1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hθm : Measurable (thetaFreq ρm ρbar) := (continuous_thetaFreq ρm ρbar).measurable
  have hPm (i j : Fin 2) : Measurable (fun ξ : Plane ↦ eigenMatrix ρm ρbar ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [eigenMatrix_apply, Fin.isValue, reduceIte, one_ne_zero, eigenVec1_def,
        eigenVec2_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).add
        (measurable_const.mul hξ0m))
    · exact measurable_const.mul (((Complex.continuous_ofReal.measurable.comp hθm).neg).add
        (measurable_const.mul hξ0m))
    · exact measurable_const
    · exact measurable_const
  have hinv_m : Measurable (fun ξ : Plane ↦ ((‖ξ‖ : ℂ))⁻¹) :=
    measurable_inv.comp (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
  have hlam1m : Measurable (lambda1 ρm ρbar) := by
    have : lambda1 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) * (-(thetaFreq ρm ρbar ξ : ℂ) +
        2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) := funext (lambda1_def ρm ρbar)
    rw [this]; exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).neg.add
      (measurable_const.mul hξ0m))
  have hlam2m : Measurable (lambda2 ρm ρbar) := by
    have : lambda2 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) * ((thetaFreq ρm ρbar ξ : ℂ) +
        2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) := funext (lambda2_def ρm ρbar)
    rw [this]; exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).add
      (measurable_const.mul hξ0m))
  have hdenm : Measurable (linearDenom ρm ρbar T) := by
    have : linearDenom ρm ρbar T = fun ξ ↦
        (thetaFreq ρm ρbar ξ : ℂ) * (1 + cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) +
          2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) *
            (1 - cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) := funext (linearDenom_def ρm ρbar T)
    rw [this]
    have hθC := Complex.continuous_ofReal.measurable.comp hθm
    have hexp : Measurable (fun ξ : Plane ↦ cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) :=
      Complex.continuous_exp.measurable.comp (hθC.neg.mul (measurable_const (a := (T : ℂ))))
    exact (hθC.mul ((measurable_const (a := (1 : ℂ))).add hexp)).add
      (((measurable_const (a := 2 * I * (ρbar : ℂ))).mul hξ0m).mul
        ((measurable_const (a := (1 : ℂ))).sub hexp))
  have hEψ_m : AEStronglyMeasurable (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2) volume := by
    have hm := hψ0_m.sub ((hPm 0 1).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hS.2.2.2.1 0 ⟨le_rfl, hT.le⟩)))
    refine hm.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
      fun ξ (hξ : ξ ≠ 0) ↦ ?_)
    rw [inhomogEffPsi0_def]; simp only [hξ, ↓reduceIte, Pi.sub_apply, Pi.mul_apply]; rfl
  have hEφ_m : AEStronglyMeasurable (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) volume := by
    have hm := hφT_m.sub (hinv_m.aestronglyMeasurable.mul (hS.2.2.1 T ⟨hT.le, le_rfl⟩))
    refine hm.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
      fun ξ (hξ : ξ ≠ 0) ↦ ?_)
    rw [inhomogEffPhiT_def]; simp only [hξ, ↓reduceIte, Pi.sub_apply, Pi.mul_apply]; rfl
  have hlin_m (a b : Plane → ℂ) (ha : AEStronglyMeasurable a volume)
      (hb : AEStronglyMeasurable b volume) (t : ℝ) :
      AEStronglyMeasurable (fun ξ ↦ linearFourierPsi ρm ρbar T a b ξ t) volume ∧
        AEStronglyMeasurable (fun ξ ↦ linearFourierPhi ρm ρbar T a b ξ t) volume := by
    have hθC := Complex.continuous_ofReal.measurable.comp hθm
    have hU0_m : AEStronglyMeasurable (linearModeU0 ρm ρbar T a b) volume := by
      have h1 : (linearModeU0 ρm ρbar T a b) = fun ξ ↦ if ξ = 0 then 0 else
          (2 / (saturation ρm ρbar : ℂ) * a ξ +
            cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) *
              ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) * b ξ) *
            (linearDenom ρm ρbar T ξ)⁻¹ := by
        ext ξ; rcases eq_or_ne ξ 0 with rfl | hξ
        · simp [linearModeU0_def]
        · simp only [hξ, ↓reduceIte, ← div_eq_mul_inv]
          exact linearModeU0_eq (by rw [saturation_def]; linarith) (thetaFreq_pos hρ₀ hρ hξ).ne'
      have hm : AEStronglyMeasurable (fun ξ ↦
          (2 / (saturation ρm ρbar : ℂ) * a ξ +
            cexp (-lambda2 ρm ρbar ξ * (T : ℂ)) *
              ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) * b ξ) *
            (linearDenom ρm ρbar T ξ)⁻¹) volume :=
        (((measurable_const.aestronglyMeasurable.mul ha).add
          (((Complex.continuous_exp.measurable.comp (hlam2m.neg.mul measurable_const)).mul
            (hθC.sub (measurable_const.mul hξ0m))).aestronglyMeasurable.mul hb)).mul
          hdenm.inv.aestronglyMeasurable)
      rw [h1]
      exact hm.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
        fun ξ (hξ : ξ ≠ 0) ↦ by simp only [hξ, ↓reduceIte])
    have hVT_m : AEStronglyMeasurable (linearModeVT ρm ρbar T a b) volume := by
      have h1 : (linearModeVT ρm ρbar T a b) = fun ξ ↦ if ξ = 0 then 0 else
          (-2 / (saturation ρm ρbar : ℂ) * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) * a ξ +
            ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) * b ξ) *
              (linearDenom ρm ρbar T ξ)⁻¹ := by
        ext ξ; rcases eq_or_ne ξ 0 with rfl | hξ
        · simp [linearModeVT_def]
        · simp only [hξ, ↓reduceIte, ← div_eq_mul_inv]
          exact linearModeVT_eq (by rw [saturation_def]; linarith) (thetaFreq_pos hρ₀ hρ hξ).ne'
      have hm : AEStronglyMeasurable (fun ξ ↦
          (-2 / (saturation ρm ρbar : ℂ) * cexp (lambda1 ρm ρbar ξ * (T : ℂ)) * a ξ +
            ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) * b ξ) *
            (linearDenom ρm ρbar T ξ)⁻¹) volume :=
        (((((measurable_const.mul (Complex.continuous_exp.measurable.comp
          (hlam1m.mul measurable_const))).aestronglyMeasurable).mul ha)).add
          ((hθC.add (measurable_const.mul hξ0m)).aestronglyMeasurable.mul hb)).mul
          hdenm.inv.aestronglyMeasurable
      rw [h1]
      exact hm.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
        fun ξ (hξ : ξ ≠ 0) ↦ by simp only [hξ, ↓reduceIte])
    have he1 : AEStronglyMeasurable (fun ξ ↦ cexp (lambda1 ρm ρbar ξ * (t : ℂ)) *
        linearModeU0 ρm ρbar T a b ξ) volume :=
      (Complex.continuous_exp.measurable.comp
        (hlam1m.mul measurable_const)).aestronglyMeasurable.mul
        hU0_m
    have he2 : AEStronglyMeasurable (fun ξ ↦ cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) *
        linearModeVT ρm ρbar T a b ξ) volume :=
      (Complex.continuous_exp.measurable.comp
        (hlam2m.neg.mul measurable_const)).aestronglyMeasurable.mul hVT_m
    refine ⟨?_, ?_⟩
    · refine (((hPm 0 0).aestronglyMeasurable.mul he1).add
        ((hPm 0 1).aestronglyMeasurable.mul he2)).congr
        (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ ?_)
      simp only [linearFourierPsi_def, hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.mul_apply]
    · refine (he1.add he2).congr
        (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ ?_)
      simp only [linearFourierPhi_def, hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, eigenMatrix_apply, one_ne_zero, eigenVec1_def, eigenVec2_def,
        Matrix.cons_val_one, one_mul, Matrix.cons_val_zero, Pi.add_apply]
  have hψOut_c (ξ : Plane) : ContinuousOn (ψOut ξ) (Icc 0 T) := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine (continuousOn_const (c := ψ0Hat 0)).congr fun t _ ↦ ?_
      simp only [ψOut, inhomogFourierPsi_def, ↓reduceIte, hF10, intervalIntegral.integral_zero,
        add_zero]
    · obtain ⟨hcp0, hcp1, hcp2, _, _, _, _, _, _⟩ :=
        nl_pair_lipschitz_and_reg hc_pos.le ρm ρbar cPsiSq p p le_rfl le_rfl
      have hF1c : ContinuousOn (F1 ξ) (Icc 0 T) :=
        (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcp0 ξ)).add
          ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcp1 ξ))).congr
          fun s _ ↦ by simp only [F1, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
      exact ((continuous_apply 0).comp_continuousOn
        (inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT ψ0Hat φTHat hF1c (hcp2 ξ)).1).congr
        fun _ _ ↦ rfl
  have hgφOut_c (ξ : Plane) : ContinuousOn (gφOut ξ) (Icc 0 T) := by
    have hφ_c : ContinuousOn (inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ) (Icc 0 T) := by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · have h0 : ∀ t ∈ Icc 0 T,
            inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 0 t =
              φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 -
                ∫ s in t..T, F2 0 s := fun t _ ↦ by
          simp only [inhomogFourierPhi_def, ↓reduceIte, hF10, intervalIntegral.integral_zero,
            mul_zero, add_zero]
        obtain ⟨_, _, hcp2, _, _, _, _, _, _⟩ :=
          nl_pair_lipschitz_and_reg hc_pos.le ρm ρbar cPsiSq p p le_rfl le_rfl
        have hF20_u : ContinuousOn (F2 0) (uIcc 0 T) := by
          rw [uIcc_of_le hT.le]; exact hcp2 0
        have hi2 : ContinuousOn (fun t ↦ ∫ s in t..T, F2 0 s) (Icc 0 T) := by
          simpa only [uIcc_of_le hT.le] using
            intervalIntegral.continuousOn_primitive_interval_left hF20_u.integrableOn_Icc
        have hlin0 : ContinuousOn
            (fun t : ℝ ↦ φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0)
            (Icc 0 T) :=
          (by fun_prop : Continuous fun t : ℝ ↦
            φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0).continuousOn
        exact (hlin0.sub hi2).congr fun t ht ↦ by simp only [h0 t ht, Pi.sub_apply]
      · obtain ⟨hcp0, hcp1, hcp2, _, _, _, _, _, _⟩ :=
          nl_pair_lipschitz_and_reg hc_pos.le ρm ρbar cPsiSq p p le_rfl le_rfl
        have hF1c : ContinuousOn (F1 ξ) (Icc 0 T) :=
          (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcp0 ξ)).add
            ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcp1 ξ))).congr
            fun s _ ↦ by simp only [F1, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
        exact ((continuous_apply 1).comp_continuousOn
          (inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT ψ0Hat φTHat hF1c (hcp2 ξ)).1).congr
          fun _ _ ↦ rfl
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul hφ_c)
  have hψOut_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ ψOut ξ t) volume := by
    have hm1 := (hlin_m _ _ hEψ_m hEφ_m t).1
    have hPS0 := ((hPm 0 0).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hS.2.2.1 t ht))).add ((hPm 0 1).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hS.2.2.2.1 t ht)))
    refine (hm1.add hPS0).congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
      fun ξ (hξ : ξ ≠ 0) ↦ ?_)
    simp only [ψOut, inhomogFourierPsi_def, hξ, ↓reduceIte, Pi.add_apply, Pi.mul_apply, mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have hgφOut_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ gφOut ξ t) volume := by
    have hm2 := (hlin_m _ _ hEψ_m hEφ_m t).2
    have hPS1 := ((hPm 1 0).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hS.2.2.1 t ht))).add ((hPm 1 1).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hS.2.2.2.1 t ht)))
    have hφm : AEStronglyMeasurable
        (fun ξ ↦ inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t) volume :=
      (hm2.add hPS1).congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
        fun ξ (hξ : ξ ≠ 0) ↦ by
          simp only [inhomogFourierPhi_def, hξ, ↓reduceIte, Pi.add_apply, Pi.mul_apply, mulVec,
            dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          rfl)
    have hcont : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.comp_aestronglyMeasurable ((((measurable_const (a := I)).mul hξ0m
      ).aestronglyMeasurable.mul hφm).prodMk (((measurable_const (a := I)).mul hξ1m
      ).aestronglyMeasurable.mul hφm))).congr
      (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp [gφOut])
  let K₀ := (linearFourier_pointwise_decay_rate hρ₀ hρ).choose
  have hK₀_spec := (linearFourier_pointwise_decay_rate hρ₀ hρ).choose_spec
  have hK₀ : 0 < K₀ := hK₀_spec.1
  let L := 3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq *
    ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)
  let C_S := 2 * (K₀ * (eigenMatrixBoundConst ρm ρbar + 1) + eigenMatrixBoundConst ρm ρbar)
  have hL_nn : 0 ≤ L := pwb_nn hS1_pwb
  have hC_nn : 0 ≤ C_S := by
    have := eigenMatrixBoundConst_pos hρ₀ hρ
    exact mul_nonneg zero_le_two (by positivity)
  have hpt : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖ψOut ξ t‖ + ‖gφOut ξ t‖) ≤ (K₀ * M₀ + C_S * L) * fbDecayWeight c T ξ t :=
    fun t ht ξ ↦ by
      have hg_norm : ‖gφOut ξ t‖ =
          ‖ξ‖ * ‖inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖ :=
        norm_gmul ξ _
      rw [hg_norm]
      exact duhamel_to_inhomog_pt_le hρ₀ hρ hT hL_nn hS1_pwb hS2_pwb hF10 K₀ hK₀
        (fun {s} hs a b ν ↦ hK₀_spec.2 hT hs a b ν) hM₀ hψ0_b hφT_b t ht ξ
  exact ofPairSliceSum ψOut gφOut hψOut_c hgφOut_c hψOut_m hgφOut_m (by positivity) hpt

theorem pairPsi_nonlinearDuhamelMap {ρm ρbar cPsiSq T : ℝ} {hρ₀ : 0 < ρbar}
    {hρ : ρbar < ρm / 2} {hT : 0 < T} {ψ0Hat φTHat : Plane → ℂ}
    {hψ0_m : AEStronglyMeasurable ψ0Hat volume} {hφT_m : AEStronglyMeasurable φTHat volume}
    {M₀ : ℝ} {hM₀ : 0 ≤ M₀}
    {hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀}
    {hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀}
    {p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T} {ξ : Plane} {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    pairPsi (nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
      hψ0_b hφT_b p) ξ t =
      inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
        (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
        (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t := by
  rw [nonlinearDuhamelMap, pairPsi_ofPairSliceSum _ ht]

theorem pairGradPhi_nonlinearDuhamelMap {ρm ρbar cPsiSq T : ℝ} {hρ₀ : 0 < ρbar}
    {hρ : ρbar < ρm / 2} {hT : 0 < T} {ψ0Hat φTHat : Plane → ℂ}
    {hψ0_m : AEStronglyMeasurable ψ0Hat volume} {hφT_m : AEStronglyMeasurable φTHat volume}
    {M₀ : ℝ} {hM₀ : 0 ≤ M₀}
    {hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀}
    {hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀}
    {p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T} {ξ : Plane} {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    pairGradPhi (nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
      hψ0_b hφT_b p) ξ t =
      WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
          (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t) := by
  rw [nonlinearDuhamelMap, pairGradPhi_ofPairSliceSum _ ht]

private lemma duhamel_diff_bounds {ρm ρbar cPsiSq T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) (p q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T) {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    let c := nonlinearDecayRate ρm ρbar
    let K_S := 3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq
    let L := K_S * ‖p - q‖ * (R + R ^ 2 + R ^ 3)
    let F1p := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
    let F2p := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
    let F1q := nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)
    HasPointwiseWeightedBound c T 3 (duhamelS1 ρm ρbar (F1p - F1q) (F2p - F2q)) L ∧
      HasPointwiseWeightedBound c T 3 (duhamelS2 ρm ρbar T (F1p - F1q) (F2p - F2q)) L ∧
      (∀ ξ : Plane, ∀ t ∈ Icc 0 T,
        duhamelS1 ρm ρbar F1p F2p ξ t - duhamelS1 ρm ρbar F1q F2q ξ t =
          duhamelS1 ρm ρbar (F1p - F1q) (F2p - F2q) ξ t) ∧
      (∀ ξ : Plane, ∀ t ∈ Icc 0 T,
        duhamelS2 ρm ρbar T F1p F2p ξ t - duhamelS2 ρm ρbar T F1q F2q ξ t =
          duhamelS2 ρm ρbar T (F1p - F1q) (F2p - F2q) ξ t) := by
  intro c K_S L F1p F2p F1q F2q
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  have hS := duhamelS_weightedFourierNorm_le hρ₀ hρ hT cPsiSq hp hq
  obtain ⟨hcp0, hcp1, hcp2, _, _, _, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq p q hp hq
  obtain ⟨hcq0, hcq1, hcq2, _, _, _, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc.le ρm ρbar cPsiSq q p hq hp
  have hcp_nl1 (ξ : Plane) : ContinuousOn (F1p ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcp0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcp1 ξ))).congr
      fun s _ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hcq_nl1 (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq1 ξ))).congr
      fun s _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  let Pinv := eigenMatrixInv ρm ρbar
  have hS1_eq (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) : duhamelS1 ρm ρbar F1p F2p ξ t -
      duhamelS1 ρm ρbar F1q F2q ξ t = duhamelS1 ρm ρbar (F1p - F1q) (F2p - F2q) ξ t := by
    rw [duhamelS1_def, duhamelS1_def, duhamelS1_def]
    have hint_p := intervalInt_s1 ht.1 (lambda1 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcp_nl1 ξ).mono (Icc_subset_Icc_right ht.2)) ((hcp2 ξ).mono (Icc_subset_Icc_right ht.2))
    have hint_q := intervalInt_s1 ht.1 (lambda1 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcq_nl1 ξ).mono (Icc_subset_Icc_right ht.2)) ((hcq2 ξ).mono (Icc_subset_Icc_right ht.2))
    rw [← intervalIntegral.integral_sub hint_p hint_q]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.sub_apply, Pinv]; ring
  have hS2_eq (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) : duhamelS2 ρm ρbar T F1p F2p ξ t -
      duhamelS2 ρm ρbar T F1q F2q ξ t = duhamelS2 ρm ρbar T (F1p - F1q) (F2p - F2q) ξ t := by
    rw [duhamelS2_def, duhamelS2_def, duhamelS2_def]
    have hint_p := intervalInt_s2 ht.2 (lambda2 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcp_nl1 ξ).mono (Icc_subset_Icc_left ht.1)) ((hcp2 ξ).mono (Icc_subset_Icc_left ht.1))
    have hint_q := intervalInt_s2 ht.2 (lambda2 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcq_nl1 ξ).mono (Icc_subset_Icc_left ht.1)) ((hcq2 ξ).mono (Icc_subset_Icc_left ht.1))
    rw [neg_sub_neg_eq, ← intervalIntegral.integral_sub hint_p hint_q]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.sub_apply, Pinv]; ring
  have hL : 0 ≤ L := pwb_nn hS.2.2.2.2.1
  refine ⟨pwb_mk hL fun t ht ξ ↦ ?_, pwb_mk hL fun t ht ξ ↦ ?_, hS1_eq, hS2_eq⟩
  · rw [← hS1_eq ξ t ht]; exact pwb_le hS.2.2.2.2.1 ht ξ
  · rw [← hS2_eq ξ t ht]; exact pwb_le hS.2.2.2.2.2 ht ξ

/-- Existence of canonical linear and nonlinear fixed-point constants `(K₀, K_nl)` for
`nonlinearDuhamelMap` under $0 < \bar{\rho} < \rho_m / 2$. -/
theorem exists_nonlinearDuhamelMap_consts {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    ∃ K₀ > 0, ∃ K_nl > 0,
      (∀ (T : ℝ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
        (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
        {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
        (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
        (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀)
        (p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T),
        ‖nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
          hψ0_b hφT_b p‖ ≤ K₀ * M₀ + K_nl * (‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4)) ∧
      (∀ (T : ℝ) (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ)
        (hψ0_m : AEStronglyMeasurable ψ0Hat volume) (hφT_m : AEStronglyMeasurable φTHat volume)
        {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
        (hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
        (hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀)
        {R : ℝ} (p q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T),
        ‖p‖ ≤ R → ‖q‖ ≤ R →
        ‖nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
            hψ0_b hφT_b p -
          nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
            hψ0_b hφT_b q‖ ≤
          K_nl * (R + R ^ 2 + R ^ 3) * ‖p - q‖) := by
  obtain ⟨K₀, hK₀, C₁, hC₁, hlin, hC₁_eq⟩ := exists_inviscid_consts hρ₀ hρ
  let c := nonlinearDecayRate ρm ρbar
  let K_nl := C₁ * nlQuarticConst ρm ρbar cPsiSq
  have hQ := nlQuarticConst_pos ρm ρbar cPsiSq
  have hKnl : 0 < K_nl := mul_pos hC₁ hQ
  refine ⟨K₀, hK₀, K_nl, hKnl, ?_, ?_⟩
  · intro T hT ψ0Hat φTHat hψ0_m hφT_m M₀ hM₀ hψ0_b hφT_b p
    let map := nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
      hψ0_b hφT_b
    let F1 := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
    let F2 := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
    have hS := duhamelS_weightedFourierNorm_le hρ₀ hρ hT cPsiSq (p := p) (q := 0) le_rfl
      (by rw [norm_zero]; exact norm_nonneg p)
    have hF1_zero : nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T)) = 0 := by simp [pairPsi_zero, pairGradPhi_zero]
    have hF2_zero : nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T)) = 0 := by simp [pairPsi_zero, pairGradPhi_zero]
    have hS1_zero : duhamelS1 ρm ρbar (nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T)))
        (nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
          (pairGradPhi (0 : WeightedFourierPair c T))) = 0 := by
      rw [hF1_zero, hF2_zero]; ext ξ t
      simp only [duhamelS1_def, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
        intervalIntegral.integral_zero]
    have hS2_zero : duhamelS2 ρm ρbar T (nl1Hat ρm ρbar (pairPsi (0 : WeightedFourierPair c T))
        (pairGradPhi (0 : WeightedFourierPair c T)))
        (nl2HatGen ρm ρbar cPsiSq (pairPsi (0 : WeightedFourierPair c T))
          (pairGradPhi (0 : WeightedFourierPair c T))) = 0 := by
      rw [hF1_zero, hF2_zero]; ext ξ t
      simp only [duhamelS2_def, Pi.zero_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
        intervalIntegral.integral_zero, neg_zero]
    let L := 3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq *
      ‖p‖ * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3)
    have hS1_pwb : HasPointwiseWeightedBound c T 3 (duhamelS1 ρm ρbar F1 F2) L := by
      simpa only [hS1_zero, sub_zero, norm_zero] using hS.2.2.2.2.1
    have hS2_pwb : HasPointwiseWeightedBound c T 3 (duhamelS2 ρm ρbar T F1 F2) L := by
      simpa only [hS2_zero, sub_zero, norm_zero] using hS.2.2.2.2.2
    have hL : 0 ≤ L := pwb_nn hS1_pwb
    refine WeightedFourierSpace.norm_le_of_bound (map p) (pwb_mk (by positivity) fun t ht ξ ↦ ?_)
    have hpt := duhamel_to_inhomog_pt_le hρ₀ hρ hT hL hS1_pwb hS2_pwb (nl1Hat_zero_freq _ _ _ _)
      K₀ hK₀ (fun {s} hs a b ν ↦ hlin hT hs a b ν) hM₀ hψ0_b hφT_b t ht ξ
    rw [WithLp.prod_norm_eq_of_L1,
      show (WeightedFourierSpace.toFun (map p) ξ t).fst = pairPsi (map p) ξ t from
        (pairPsi_apply (map p) ξ t).symm,
      show (WeightedFourierSpace.toFun (map p) ξ t).snd = pairGradPhi (map p) ξ t from
        (pairGradPhi_apply (map p) ξ t).symm]
    rw [pairPsi_nonlinearDuhamelMap ht, pairGradPhi_nonlinearDuhamelMap ht, norm_gmul]
    exact hpt.trans_eq (by dsimp only [K_nl, L, c]; rw [hC₁_eq]; ring)
  · intro T hT ψ0Hat φTHat hψ0_m hφT_m M₀ hM₀ hψ0_b hφT_b R p q hp hq
    let map := nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
      hψ0_b hφT_b
    let F1p := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
    let F2p := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
    let F1q := nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)
    have hdiff := duhamel_diff_bounds (cPsiSq := cPsiSq) hρ₀ hρ hT p q hp hq
    obtain ⟨hS1d, hS2d, hS1eq, hS2eq⟩ := hdiff
    let L := 3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq *
      ‖p - q‖ * (R + R ^ 2 + R ^ 3)
    have hL : 0 ≤ L := pwb_nn hS1d
    have hR : 0 ≤ R := (norm_nonneg p).trans hp
    refine WeightedFourierSpace.norm_le_of_bound (map p - map q)
      (pwb_mk (by positivity) fun t ht ξ ↦ ?_)
    have hpt := duhamel_to_inhomog_pt_le (ψ0Hat := 0) (φTHat := 0) hρ₀ hρ hT hL hS1d hS2d
      (fun s ↦ by
        change nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p) 0 s -
          nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) 0 s = 0
        rw [nl1Hat_zero_freq, nl1Hat_zero_freq, sub_self])
      K₀ hK₀ (fun {s} hs a b ν ↦ hlin hT hs a b ν) le_rfl
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl])
      (fun _ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero, le_rfl])
      t ht ξ
    have heff0 : inhomogEffPsi0 ρm ρbar T 0 (F1p - F1q) (F2p - F2q) =
        inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p - inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [inhomogEffPsi0_def, ↓reduceIte, Pi.zero_apply, Pi.sub_apply, sub_self]
      · dsimp only [F1p, F2p, F1q, F2q]
        simp only [inhomogEffPsi0_def, hν, ↓reduceIte, Pi.zero_apply, Pi.sub_apply]
        rw [← hS2eq ν 0 ⟨le_rfl, hT.le⟩]; ring
    have heffT : inhomogEffPhiT ρm ρbar 0 (F1p - F1q) (F2p - F2q) T =
        inhomogEffPhiT ρm ρbar φTHat F1p F2p T - inhomogEffPhiT ρm ρbar φTHat F1q F2q T := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [inhomogEffPhiT_def, ↓reduceIte, Pi.zero_apply, Pi.sub_apply, sub_self]
      · dsimp only [F1p, F2p, F1q, F2q]
        simp only [inhomogEffPhiT_def, hν, ↓reduceIte, Pi.zero_apply, Pi.sub_apply]
        rw [← hS1eq ν T ⟨hT.le, le_rfl⟩]; ring
    have hsub_psi : pairPsi (map p - map q) ξ t =
        inhomogFourierPsi ρm ρbar T 0 0 (F1p - F1q) (F2p - F2q) ξ t := by
      rw [pairPsi_sub]; simp only [Pi.sub_apply]
      rw [pairPsi_nonlinearDuhamelMap ht, pairPsi_nonlinearDuhamelMap ht]
      rcases eq_or_ne ξ 0 with rfl | hξ
      · rw [inhomogFourierPsi_def, inhomogFourierPsi_def, inhomogFourierPsi_def]
        simp only [↓reduceIte, Pi.zero_apply, Pi.sub_apply, F1p, F1q, nl1Hat_zero_freq, sub_self,
          intervalIntegral.integral_zero, add_zero]
      · have hl_sub : linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
              (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t -
            linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
              (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t =
            linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T 0 (F1p - F1q) (F2p - F2q))
              (inhomogEffPhiT ρm ρbar 0 (F1p - F1q) (F2p - F2q) T) ξ t := by
          rw [heff0, heffT]
          simp only [linearFourierPsi_def, hξ, ↓reduceIte, linearModeU0_def, linearModeVT_def,
            mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.sub_apply]; ring
        simp only [inhomogFourierPsi_def, hξ, ↓reduceIte]
        rw [show (linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
              (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t + _) -
            (linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
              (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t + _) =
            (linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
              (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t -
             linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
              (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t) +
            ((eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1p F2p ξ t,
              ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1p F2p ξ t]) 0 -
             (eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1q F2q ξ t,
              ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1q F2q ξ t]) 0) by ring, hl_sub]
        congr 1
        dsimp only [F1p, F2p, F1q, F2q]
        rw [← hS1eq ξ t ht, ← hS2eq ξ t ht]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
    have hsub_phi : pairGradPhi (map p - map q) ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
        inhomogFourierPhi ρm ρbar T 0 0 (F1p - F1q) (F2p - F2q) ξ t) := by
      rw [pairGradPhi_sub]; simp only [Pi.sub_apply]
      rw [pairGradPhi_nonlinearDuhamelMap ht, pairGradPhi_nonlinearDuhamelMap ht]
      have hphi_sub : inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1p F2p ξ t -
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1q F2q ξ t =
          inhomogFourierPhi ρm ρbar T 0 0 (F1p - F1q) (F2p - F2q) ξ t := by
        rcases eq_or_ne ξ 0 with rfl | hξ
        · have hint_p2 : IntervalIntegrable (F2p 0) volume t T := by
            refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.2]
            exact ((nl_pair_lipschitz_and_reg (nonlinearDecayRate_pos hρ₀ hρ).le ρm ρbar
              cPsiSq p p le_rfl le_rfl).2.2.1 0).mono (Icc_subset_Icc_left ht.1)
          have hint_q2 : IntervalIntegrable (F2q 0) volume t T := by
            refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.2]
            exact (nl_pair_lipschitz_and_reg (nonlinearDecayRate_pos hρ₀ hρ).le ρm ρbar
              cPsiSq q q le_rfl le_rfl).2.2.1 0 |>.mono (Icc_subset_Icc_left ht.1)
          rw [inhomogFourierPhi_def, inhomogFourierPhi_def, inhomogFourierPhi_def]
          simp only [↓reduceIte, Pi.zero_apply, F1p, F1q, Pi.sub_apply, nl1Hat_zero_freq,
            sub_self, intervalIntegral.integral_zero, mul_zero, add_zero]
          have hf2_sub : (∫ s in t..T, (F2p 0 s - F2q 0 s)) =
              (∫ s in t..T, F2p 0 s) - ∫ s in t..T, F2q 0 s :=
            intervalIntegral.integral_sub hint_p2 hint_q2
          rw [hf2_sub]; ring
        · have hl_sub : linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
                (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t -
              linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
                (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t =
              linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T 0 (F1p - F1q) (F2p - F2q))
                (inhomogEffPhiT ρm ρbar 0 (F1p - F1q) (F2p - F2q) T) ξ t := by
            rw [heff0, heffT]
            simp only [linearFourierPhi_def, hξ, ↓reduceIte, linearModeU0_def, linearModeVT_def,
              mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, eigenMatrix_apply, one_ne_zero,
              eigenVec1_def, eigenVec2_def, Matrix.cons_val_one, one_mul, Matrix.cons_val_zero,
              Pi.sub_apply]; ring
          simp only [inhomogFourierPhi_def, hξ, ↓reduceIte]
          rw [show (linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
                (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t + _) -
              (linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
                (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t + _) =
              (linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1p F2p)
                (inhomogEffPhiT ρm ρbar φTHat F1p F2p T) ξ t -
               linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1q F2q)
                (inhomogEffPhiT ρm ρbar φTHat F1q F2q T) ξ t) +
              ((eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1p F2p ξ t,
                ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1p F2p ξ t]) 1 -
               (eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1q F2q ξ t,
                ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1q F2q ξ t]) 1) by ring, hl_sub]
          congr 1
          dsimp only [F1p, F2p, F1q, F2q]
          rw [← hS1eq ξ t ht, ← hS2eq ξ t ht]
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, eigenMatrix_apply, one_ne_zero, eigenVec1_def, eigenVec2_def]; ring
      ext j; rw [PiLp.sub_apply]; dsimp only; rw [← hphi_sub]; ring
    rw [WithLp.prod_norm_eq_of_L1,
      show (WeightedFourierSpace.toFun (map p - map q) ξ t).fst =
        pairPsi (map p - map q) ξ t from (pairPsi_apply (map p - map q) ξ t).symm,
      show (WeightedFourierSpace.toFun (map p - map q) ξ t).snd =
        pairGradPhi (map p - map q) ξ t from (pairGradPhi_apply (map p - map q) ξ t).symm]
    rw [hsub_psi, hsub_phi, norm_gmul]
    exact hpt.trans_eq (by dsimp only [K_nl, L, c]; rw [hC₁_eq]; ring)

/-- Existence and uniqueness on a closed ball in `WeightedFourierPair`
of the nonlinear Duhamel fixed point solving the frequency-space forward-backward BVP and
preserving `IsConjSymm` (`PaperStabGMP.tex:1036-1080`). -/
theorem exists_inviscidFixedPointPair {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (cPsiSq : ℝ) :
    ∃ K_R > 0, ∃ M_max > 0, ∀ {T : ℝ}, 0 < T → ∀ (ψ0Hat φTHat : Plane → ℂ),
      AEStronglyMeasurable ψ0Hat volume → AEStronglyMeasurable φTHat volume →
      IsConjSymm ψ0Hat → IsConjSymm φTHat →
      ∀ {M₀ : ℝ}, 0 ≤ M₀ → M₀ ≤ M_max →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀) →
      (∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀) →
      ∃ p : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T,
        ‖p‖ ≤ K_R * M₀ ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi p ξ t) = pairPsi p (-ξ) t) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
          star (pairGradPhi p ξ t j) = pairGradPhi p (-ξ) t j) ∧
        (∀ ξ, ∀ t ∈ Icc 0 T, pairPsi p ξ t = inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
            (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t ∧
          pairGradPhi p ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
            inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
              (nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p))
              (nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)) ξ t)) := by
  obtain ⟨K₀, hK₀, K_nl, hKnl, hmap_bd, hmap_lip⟩ :=
    exists_nonlinearDuhamelMap_consts hρ₀ hρ cPsiSq
  let K_R : ℝ := 2 * K₀
  let R₀ : ℝ := min (1 / 2) (1 / (6 * K_nl))
  let M_max : ℝ := R₀ / K_R
  have hKR : 0 < K_R := mul_pos two_pos hK₀
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (by positivity)
  have hM_max : 0 < M_max := div_pos hR₀ hKR
  refine ⟨K_R, hKR, M_max, hM_max, fun {T} hT ψ0Hat φTHat hψ0_m hφT_m hψ0_c hφT_c
      {M₀} hM₀ hM₀_le hψ0_b hφT_b ↦ ?_⟩
  let R : ℝ := K_R * M₀
  have hR_nn : 0 ≤ R := mul_nonneg hKR.le hM₀
  have hR_le : R ≤ R₀ := by
    calc R = K_R * M₀ := rfl
      _ ≤ K_R * M_max := mul_le_mul_of_nonneg_left hM₀_le hKR.le
      _ = R₀ := mul_div_cancel₀ _ hKR.ne'
  have hR_half : R ≤ 1 / 2 := hR_le.trans (min_le_left _ _)
  have hR_Knl : K_nl * (R + R ^ 2 + R ^ 3) ≤ 1 / 2 := by
    have hpoly : R + R ^ 2 + R ^ 3 ≤ 3 * R := by nlinarith [sq_nonneg R]
    have hK_le : K_nl * (3 * R) ≤ 1 / 2 := by
      have h1 : R ≤ 1 / (6 * K_nl) := hR_le.trans (min_le_right _ _)
      calc K_nl * (3 * R) ≤ K_nl * (3 * (1 / (6 * K_nl))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_three) hKnl.le
        _ = 1 / 2 := by field_simp [hKnl.ne']; ring
    exact (mul_le_mul_of_nonneg_left hpoly hKnl.le).trans hK_le
  let map := nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
    hψ0_b hφT_b
  let B := Metric.closedBall (0 : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T) R
  have hB_self : Set.MapsTo map B B := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
    have hbd := hmap_bd T hT ψ0Hat φTHat hψ0_m hφT_m hM₀ hψ0_b hφT_b p
    have hp_poly : ‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4 = (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) * ‖p‖ := by ring
    have hnl : K_nl * (‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4) ≤ (1 / 2) * R := by
      calc K_nl * (‖p‖ ^ 2 + ‖p‖ ^ 3 + ‖p‖ ^ 4)
          = K_nl * (‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3) * ‖p‖ := by rw [hp_poly, mul_assoc]
        _ ≤ K_nl * (R + R ^ 2 + R ^ 3) * R := by
            have h1 : ‖p‖ + ‖p‖ ^ 2 + ‖p‖ ^ 3 ≤ R + R ^ 2 + R ^ 3 := by gcongr
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hKnl.le) hp (norm_nonneg p)
              (by positivity)
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hR_Knl hR_nn
    have hK0M : K₀ * M₀ = (1 / 2) * R := by dsimp [R, K_R]; ring
    linarith
  have hB_comp : IsComplete B :=
    isClosed_closedBall.isComplete
  have hB_zero : (0 : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T) ∈ B :=
    Metric.mem_closedBall_self hR_nn
  let mapB := hB_self.restrict map B B
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) mapB := by
    refine ⟨by norm_num, fun p q ↦ ?_⟩
    rw [Subtype.edist_eq, edist_dist, edist_dist]
    have hp_le : ‖p.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp p.2; rwa [dist_zero_right] at h
    have hq_le : ‖q.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp q.2; rwa [dist_zero_right] at h
    have hlip := hmap_lip T hT ψ0Hat φTHat hψ0_m hφT_m hM₀ hψ0_b hφT_b p.1 q.1 hp_le hq_le
    have hd : dist (map p.1) (map q.1) ≤ (1 / 2 : ℝ) * dist p.1 q.1 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip.trans (mul_le_mul_of_nonneg_right hR_Knl (norm_nonneg _))
    exact ENNReal.ofReal_le_ofReal hd |>.trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Subtype.dist_eq,
        show ENNReal.ofReal (1 / 2) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
          rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp]; rfl)
  obtain ⟨pB, hpB_mem, hp_fix, hp_tend, _⟩ :=
    hcontr.exists_fixedPoint' hB_comp hB_self hB_zero (edist_ne_top 0 (map 0))
  have hconj_step : ∀ q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T,
      ((∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi q ξ t) = pairPsi q (-ξ) t) ∧
       (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2, star (pairGradPhi q ξ t j) = pairGradPhi q (-ξ) t j)) →
      (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi (map q) ξ t) = pairPsi (map q) (-ξ) t) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
        star (pairGradPhi (map q) ξ t j) = pairGradPhi (map q) (-ξ) t j) := by
    intro q ⟨hq1, hq2⟩
    have hF1 : ∀ ξ s, star (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) ξ s) =
        nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl1Hat (fun ν ↦ hq1 ν s hs) (fun ν j ↦ hq2 ν s hs j) ξ
      · simp [pairPsi_apply, pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem, hs,
          nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply, freqConv_apply]
    have hF2 : ∀ ξ s, star (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q) ξ s) =
        nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q) (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl2HatGen (fun ν ↦ hq1 ν s hs) (fun ν j ↦ hq2 ν s hs j) ξ
      · simp [pairPsi_apply, pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem, hs,
          nl2HatGen_apply, gradSqHat_apply, freqConv_apply]
    have hψ0s : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ) := (isConjSymm_iff ψ0Hat).mp hψ0_c
    have hφTs : ∀ ξ, star (φTHat ξ) = φTHat (-ξ) := (isConjSymm_iff φTHat).mp hφT_c
    refine ⟨fun ξ t ht ↦ ?_, fun ξ t ht j ↦ ?_⟩
    · rw [pairPsi_nonlinearDuhamelMap ht, pairPsi_nonlinearDuhamelMap ht]
      exact (star_inhomogFourier hψ0s hφTs hF1 hF2 ξ t).1
    · rw [pairGradPhi_nonlinearDuhamelMap ht, pairGradPhi_nonlinearDuhamelMap ht]
      have hn : ((-ξ) j : ℂ) = -(ξ j : ℂ) := by simp
      have hphi := (star_inhomogFourier (ρm := ρm) (ρbar := ρbar) (T := T) hψ0s hφTs hF1 hF2 ξ t).2
      dsimp only
      simp only [star_mul_c, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal, hn]
      rw [← RCLike.star_def, hphi]; ring
  have hiter_conj : ∀ n : ℕ,
      (∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi (map^[n] 0) ξ t) = pairPsi (map^[n] 0) (-ξ) t) ∧
      (∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
        star (pairGradPhi (map^[n] 0) ξ t j) = pairGradPhi (map^[n] 0) (-ξ) t j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hconj_step _ ih
  have hp_star1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
      star (pairPsi pB ξ t) = pairPsi pB (-ξ) t := by
    have hpt (ν : Plane) : Filter.Tendsto (fun n ↦ pairPsi (map^[n] 0) ν t) atTop
        (𝓝 (pairPsi pB ν t)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub := pair_pointwise_sum_le (map^[n] 0 - pB) ht ν
      have hw := fbDecayWeight_le_two (nonlinearDecayRate_pos hρ₀ hρ).le ν ht
      have hp1 : 1 ≤ (1 + ‖ν‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ν])
      have hnorm : ‖pairPsi (map^[n] 0) ν t - pairPsi pB ν t‖ ≤ 2 * ‖map^[n] 0 - pB‖ := by
        calc ‖pairPsi (map^[n] 0) ν t - pairPsi pB ν t‖
            = ‖pairPsi (map^[n] 0 - pB) ν t‖ := by rw [pairPsi_sub]; rfl
          _ ≤ ‖pairPsi (map^[n] 0 - pB) ν t‖ + ‖pairGradPhi (map^[n] 0 - pB) ν t‖ :=
              le_add_of_nonneg_right (norm_nonneg _)
          _ ≤ (1 + ‖ν‖) ^ 3 * (‖pairPsi (map^[n] 0 - pB) ν t‖ +
                ‖pairGradPhi (map^[n] 0 - pB) ν t‖) := le_mul_of_one_le_left (by positivity) hp1
          _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight (nonlinearDecayRate ρm ρbar) T ν t := hsub
          _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
      have hlt := hN n hn
      rw [dist_eq_norm] at hlt ⊢
      linarith
    exact tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt ξ))
      ((hpt (-ξ)).congr fun n ↦ ((hiter_conj n).1 ξ t ht).symm)
  have hp_star2 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) (j : Fin 2) :
      star (pairGradPhi pB ξ t j) = pairGradPhi pB (-ξ) t j := by
    have hpt (ν : Plane) : Filter.Tendsto (fun n ↦ pairGradPhi (map^[n] 0) ν t j) atTop
        (𝓝 (pairGradPhi pB ν t j)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp_tend (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub := pair_pointwise_sum_le (map^[n] 0 - pB) ht ν
      have hw := fbDecayWeight_le_two (nonlinearDecayRate_pos hρ₀ hρ).le ν ht
      have hp1 : 1 ≤ (1 + ‖ν‖) ^ 3 := one_le_pow₀ (by linarith [norm_nonneg ν])
      have hnorm : ‖pairGradPhi (map^[n] 0) ν t j - pairGradPhi pB ν t j‖ ≤
          2 * ‖map^[n] 0 - pB‖ := by
        calc ‖pairGradPhi (map^[n] 0) ν t j - pairGradPhi pB ν t j‖
            = ‖pairGradPhi (map^[n] 0 - pB) ν t j‖ := by rw [pairGradPhi_sub]; rfl
          _ ≤ ‖pairGradPhi (map^[n] 0 - pB) ν t‖ := PiLp.norm_apply_le _ j
          _ ≤ ‖pairPsi (map^[n] 0 - pB) ν t‖ + ‖pairGradPhi (map^[n] 0 - pB) ν t‖ :=
              le_add_of_nonneg_left (norm_nonneg _)
          _ ≤ (1 + ‖ν‖) ^ 3 * (‖pairPsi (map^[n] 0 - pB) ν t‖ +
                ‖pairGradPhi (map^[n] 0 - pB) ν t‖) := le_mul_of_one_le_left (by positivity) hp1
          _ ≤ ‖map^[n] 0 - pB‖ * fbDecayWeight (nonlinearDecayRate ρm ρbar) T ν t := hsub
          _ ≤ ‖map^[n] 0 - pB‖ * 2 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ = 2 * ‖map^[n] 0 - pB‖ := mul_comm _ _
      have hlt := hN n hn
      rw [dist_eq_norm] at hlt ⊢
      linarith
    exact tendsto_nhds_unique (continuous_star.continuousAt.tendsto.comp (hpt ξ))
      ((hpt (-ξ)).congr fun n ↦ ((hiter_conj n).2 ξ t ht j).symm)
  refine ⟨pB, ?_, hp_star1, hp_star2, fun ξ t ht ↦ ?_⟩
  · have h := Metric.mem_closedBall.mp hpB_mem; rwa [dist_zero_right] at h
  · refine ⟨?_, ?_⟩
    · conv_lhs => rw [← hp_fix.eq]
      exact pairPsi_nonlinearDuhamelMap ht
    · conv_lhs => rw [← hp_fix.eq]
      exact pairGradPhi_nonlinearDuhamelMap ht

/-- Extensionality of `WeightedFourierPair` from equality of `(pairPsi, pairGradPhi)` on
`Icc 0 T`. -/
theorem weightedFourierPair_ext {c T : ℝ} {p q : WeightedFourierPair c T}
    (hψ : ∀ ξ : Plane, ∀ t ∈ Icc 0 T, pairPsi p ξ t = pairPsi q ξ t)
    (hg : ∀ ξ : Plane, ∀ t ∈ Icc 0 T, pairGradPhi p ξ t = pairGradPhi q ξ t) :
    p = q := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (WeightedFourierSpace.norm_le_of_bound (p - q)
    (pwb_mk le_rfl fun t ht ξ ↦ ?_)))
  rw [WithLp.prod_norm_eq_of_L1,
    show (WeightedFourierSpace.toFun (p - q) ξ t).fst = pairPsi (p - q) ξ t from
      (pairPsi_apply (p - q) ξ t).symm,
    show (WeightedFourierSpace.toFun (p - q) ξ t).snd = pairGradPhi (p - q) ξ t from
      (pairGradPhi_apply (p - q) ξ t).symm]
  simp only [pairPsi_sub, pairGradPhi_sub, Pi.sub_apply, hψ ξ t ht, hg ξ t ht,
    sub_self, norm_zero, add_zero, mul_zero, zero_mul, le_rfl]

/-- Any `WeightedFourierPair` solving the pointwise Duhamel fixed-point equations on `Icc 0 T`
is a fixed point of `nonlinearDuhamelMap`. -/
theorem eq_nonlinearDuhamelMap_of_bvp {ρm ρbar cPsiSq T : ℝ} {hρ₀ : 0 < ρbar}
    {hρ : ρbar < ρm / 2} {hT : 0 < T} {ψ0Hat φTHat : Plane → ℂ}
    {hψ0_m : AEStronglyMeasurable ψ0Hat volume} {hφT_m : AEStronglyMeasurable φTHat volume}
    {M₀ : ℝ} {hM₀ : 0 ≤ M₀}
    {hψ0_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀}
    {hφT_b : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀}
    {q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T}
    (hbvp : ∀ ξ, ∀ t ∈ Icc 0 T, pairPsi q ξ t = inhomogFourierPsi ρm ρbar T ψ0Hat φTHat
        (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q))
        (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)) ξ t ∧
      pairGradPhi q ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat
          (nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)) ξ t)) :
    q = nonlinearDuhamelMap ρm ρbar cPsiSq T hρ₀ hρ hT ψ0Hat φTHat hψ0_m hφT_m hM₀
      hψ0_b hφT_b q :=
  weightedFourierPair_ext
    (fun ξ t ht ↦ (hbvp ξ t ht).1.trans (pairPsi_nonlinearDuhamelMap ht).symm)
    (fun ξ t ht ↦ (hbvp ξ t ht).2.trans (pairGradPhi_nonlinearDuhamelMap ht).symm)

end Papers.arxiv_2310_06449
