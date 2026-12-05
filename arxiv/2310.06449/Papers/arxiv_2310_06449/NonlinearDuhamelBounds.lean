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

public import Papers.arxiv_2310_06449.NonlinearDuhamel

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Inviscid Duhamel Contraction and Split-Exponential Fixed Point

Nonlinear quartic Duhamel estimate (Lemma 3.5), conjugate-symmetry preservation (`IsConjSymm`),
Banach contraction existence of the fixed point `inviscidFixedPointPair` in
`WeightedFourierPair (nonlinearDecayRate ρm ρbar) T` (`ContractingWith`), and `(ε₁, ε₂)`
split-weight propagation (`fbSplitWeight`) under standard Lean axioms (`arXiv:2310.06449v1`,
Section 3.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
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

private lemma contOn_pinv {s : Set ℝ} (M : Matrix (Fin 2) (Fin 2) ℂ) {f g : ℝ → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (j : Fin 2) :
    ContinuousOn (fun t ↦ (M *ᵥ ![f t, g t]) j) s :=
  (((continuousOn_const (c := M j 0)).mul hf).add
    ((continuousOn_const (c := M j 1)).mul hg)).congr fun t _ ↦ by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.mul_apply]

private lemma neg_sub_neg_eq (a b : ℂ) : -a - -b = -(a - b) := by ring
private lemma pinv_zero_mulVec (ρm ρbar : ℝ) (z : ℂ) (j : Fin 2) :
    (eigenMatrixInv ρm ρbar 0 *ᵥ ![0, z]) j = 0 := by
  simp [eigenMatrixInv_apply, mulVec, dotProduct]

lemma intervalInt_s1 {t : ℝ} (ht : 0 ≤ t) (μ z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 t)) (hg : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun s ↦ cexp (μ * ((t : ℂ) - s)) * z * (M *ᵥ ![f s, g s]) 0)
      volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht]
  exact ((Complex.continuous_exp.comp (continuous_const.mul (continuous_const.sub
    Complex.continuous_ofReal))).mul continuous_const).continuousOn.mul (contOn_pinv M hf hg 0)

lemma intervalInt_s2 {t T : ℝ} (ht : t ≤ T) (μ z : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc t T)) (hg : ContinuousOn g (Icc t T)) :
    IntervalIntegrable (fun s ↦ cexp (-μ * ((s : ℂ) - t)) * z * (M *ᵥ ![f s, g s]) 1)
      volume t T := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht]
  exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.sub
    continuous_const))).mul continuous_const).continuousOn.mul (contOn_pinv M hf hg 1)

/-! ### Lemma 3.5: Inverse basis-change and quartic Duhamel bounds -/

/-- Explicit $P^{-1}$ norm constant for Lemma 3.5 Duhamel nonlinear estimate. -/
def invEigenMatrixBoundConst (ρm ρbar : ℝ) : ℝ :=
  2 * (1 / (saturation ρm ρbar * thetaLowerConst ρm ρbar) +
    (1 / thetaLowerConst ρm ρbar + 2 * ρbar) / thetaLowerConst ρm ρbar)

theorem invEigenMatrixBoundConst_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < invEigenMatrixBoundConst ρm ρbar := by
  have hfsat : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  rw [invEigenMatrixBoundConst]; positivity

theorem invEigenMatrix_pt_le {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    {ξ : Plane} (hξ : ξ ≠ 0) (v0 v1 : ℂ) (j : Fin 2) :
    ‖(eigenMatrixInv ρm ρbar ξ *ᵥ ![v0, v1]) j‖ ≤
      invEigenMatrixBoundConst ρm ρbar * (‖v0‖ / ‖ξ‖ + ‖v1‖) := by
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hθ_ge : thetaLowerConst ρm ρbar * ‖ξ‖ ≤ thetaFreq ρm ρbar ξ :=
    thetaLowerConst_mul_norm_le hρ₀ hρ ξ
  have hθpos : 0 < thetaFreq ρm ρbar ξ := thetaFreq_pos hρ₀ hρ hξ
  obtain ⟨hp, hm⟩ := norm_theta_pm_two_I_bound hρ₀ hρ ξ
  let A : ℝ := 1 / (saturation ρm ρbar * thetaLowerConst ρm ρbar)
  let B : ℝ := (1 / thetaLowerConst ρm ρbar + 2 * ρbar) / thetaLowerConst ρm ρbar
  have hA : A ≤ invEigenMatrixBoundConst ρm ρbar := by
    have hB0 : 0 ≤ B := by positivity
    change A ≤ 2 * (A + B)
    linarith [show 0 ≤ A by positivity]
  have hB : B ≤ invEigenMatrixBoundConst ρm ρbar := by
    have hA0 : 0 ≤ A := by positivity
    change B ≤ 2 * (A + B)
    linarith [show 0 ≤ B by positivity]
  have hc0 : ‖v0‖ / (saturation ρm ρbar * thetaFreq ρm ρbar ξ) ≤ A * (‖v0‖ / ‖ξ‖) := by
    rw [show A * (‖v0‖ / ‖ξ‖) = ‖v0‖ / (saturation ρm ρbar * (thetaLowerConst ρm ρbar * ‖ξ‖)) by
      dsimp [A]; ring]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hθ_ge hf.le)
  have hc1_sub : ‖((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) /
      (2 * thetaFreq ρm ρbar ξ)‖ ≤ B := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hθpos]
    have hdiv : ‖(thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ /
        (2 * thetaFreq ρm ρbar ξ) ≤
        ((1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖) / (thetaLowerConst ρm ρbar * ‖ξ‖) :=
      div_le_div₀ (by positivity) hm (by positivity) (by nlinarith)
    exact hdiv.trans_eq (by dsimp [B]; field_simp [hξpos.ne', hcθ.ne'])
  have hc1_add : ‖((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)) /
      (2 * thetaFreq ρm ρbar ξ)‖ ≤ B := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hθpos]
    have hdiv : ‖(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ /
        (2 * thetaFreq ρm ρbar ξ) ≤
        ((1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖) / (thetaLowerConst ρm ρbar * ‖ξ‖) :=
      div_le_div₀ (by positivity) hp (by positivity) (by nlinarith)
    exact hdiv.trans_eq (by dsimp [B]; field_simp [hξpos.ne', hcθ.ne'])
  have h1 := mul_le_mul_of_nonneg_right hA (div_nonneg (norm_nonneg v0) hξpos.le)
  have h2 := mul_le_mul_of_nonneg_right hB (norm_nonneg v1)
  rw [mul_add]
  rcases fin2 j with rfl | rfl <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, eigenMatrixInv_apply,
      one_ne_zero, reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    refine (norm_add_le _ _).trans ?_
  · rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθpos, one_div,
      ← div_eq_inv_mul]
    have h3 := mul_le_mul_of_nonneg_right hc1_sub (norm_nonneg v1)
    linarith
  · rw [norm_mul, norm_mul, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hf, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθpos,
      one_div, ← div_eq_inv_mul]
    have h3 := mul_le_mul_of_nonneg_right hc1_add (norm_nonneg v1)
    linarith

/-- Explicit nonlinear Duhamel constant combining $P$, $P^{-1}$, $1/c$, and quartic convolution. -/
def nlDuhamelConst (ρm ρbar cPsiSq : ℝ) : ℝ :=
  eigenMatrixBoundConst ρm ρbar *
    (2 * (3 * invEigenMatrixBoundConst ρm ρbar / nonlinearDecayRate ρm ρbar) *
      nlQuarticConst ρm ρbar cPsiSq)

theorem nlDuhamelConst_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (cPsiSq : ℝ) :
    0 < nlDuhamelConst ρm ρbar cPsiSq := by
  have := eigenMatrixBoundConst_pos hρ₀ hρ
  have := invEigenMatrixBoundConst_pos hρ₀ hρ
  have := nonlinearDecayRate_pos hρ₀ hρ
  have := nlQuarticConst_pos ρm ρbar cPsiSq
  rw [nlDuhamelConst]; positivity

/-- Lemma 3.5: regularity and quartic Lipschitz weighted bounds on nonlinear Duhamel modes
`duhamelS1` and `duhamelS2` (`PaperStabGMP.tex:984-1035`). -/
theorem duhamelS_weightedFourierNorm_le {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) (cPsiSq : ℝ) {p q : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    let c := nonlinearDecayRate ρm ρbar
    let K_S := 3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq
    let L := K_S * ‖p - q‖ * (R + R ^ 2 + R ^ 3)
    let F1p : Plane → ℝ → ℂ := nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p)
    let F2p : Plane → ℝ → ℂ := nl2HatGen ρm ρbar cPsiSq (pairPsi p) (pairGradPhi p)
    let F1q : Plane → ℝ → ℂ := nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q)
    let F2q : Plane → ℝ → ℂ := nl2HatGen ρm ρbar cPsiSq (pairPsi q) (pairGradPhi q)
    (∀ ξ, ContinuousOn (duhamelS1 ρm ρbar F1p F2p ξ) (Icc 0 T)) ∧
    (∀ ξ, ContinuousOn (duhamelS2 ρm ρbar T F1p F2p ξ) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ duhamelS1 ρm ρbar F1p F2p ξ t) volume) ∧
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ duhamelS2 ρm ρbar T F1p F2p ξ t) volume) ∧
    HasPointwiseWeightedBound c T 3 (duhamelS1 ρm ρbar F1p F2p - duhamelS1 ρm ρbar F1q F2q) L ∧
    HasPointwiseWeightedBound c T 3
      (duhamelS2 ρm ρbar T F1p F2p - duhamelS2 ρm ρbar T F1q F2q) L := by
  intro c K_S L F1p F2p F1q F2q
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  have hQ := nlQuarticConst_pos ρm ρbar cPsiSq
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  obtain ⟨hcp0, hcp1, hcp2, hmp0, hmp1, hmp2, hd0, hd1, hd2⟩ :=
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
  have hcontS (ξ : Plane) : ContinuousOn (duhamelS1 ρm ρbar F1p F2p ξ) (Icc 0 T) ∧
      ContinuousOn (duhamelS2 ρm ρbar T F1p F2p ξ) (Icc 0 T) := by
    have hgc0 := contOn_pinv (Pinv ξ) (hcp_nl1 ξ) (hcp2 ξ) 0
    have hgc1 := contOn_pinv (Pinv ξ) (hcp_nl1 ξ) (hcp2 ξ) 1
    have hc1 := continuousOn_forwardDuhamel hT.le (lambda1 ρm ρbar) (fun ν ↦ (‖ν‖ : ℂ))
      (F := fun ν s ↦ (Pinv ν *ᵥ ![F1p ν s, F2p ν s]) 0) (ξ := ξ) hgc0
    have hc2 := (continuousOn_backwardDuhamel hT.le (lambda2 ρm ρbar) (fun ν ↦ (‖ν‖ : ℂ))
      (F := fun ν s ↦ (Pinv ν *ᵥ ![F1p ν s, F2p ν s]) 1) (ξ := ξ) hgc1).neg
    exact ⟨hc1.congr fun t _ ↦ by simp only [duhamelS1_def, Pinv],
      hc2.congr fun t _ ↦ by simp only [duhamelS2_def, Pinv, Pi.neg_apply]⟩
  have hθm : Measurable (thetaFreq ρm ρbar) := (continuous_thetaFreq ρm ρbar).measurable
  have hξ0m : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hξ1m : Measurable (fun ξ : Plane ↦ (ξ 1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hPinv_m (i j : Fin 2) : Measurable (fun ξ : Plane ↦ Pinv ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [Pinv, eigenMatrixInv_apply, Fin.isValue, reduceIte, one_ne_zero]
    · exact measurable_const.div
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hθm))
    · exact ((Complex.continuous_ofReal.measurable.comp hθm).sub
        (measurable_const.mul hξ0m)).div
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hθm))
    · exact measurable_const.div
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hθm))
    · exact ((Complex.continuous_ofReal.measurable.comp hθm).add
        (measurable_const.mul hξ0m)).div
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hθm))
  have hG_unc (j : Fin 2) : AEStronglyMeasurable
      (Function.uncurry fun ξ s ↦ (Pinv ξ *ᵥ ![F1p ξ s, F2p ξ s]) j)
      (volume.prod (volume.restrict (Icc 0 T))) := by
    have hF1s (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ F1p ξ t) volume :=
      ((((measurable_const (a := I)).mul hξ0m).aestronglyMeasurable.mul (hmp0 t ht)).add
        (((measurable_const (a := I)).mul hξ1m).aestronglyMeasurable.mul (hmp1 t ht))).congr
        (Eventually.of_forall fun ξ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply])
    have hF1u := aestronglyMeasurable_uncurry_of_continuousOn hcp_nl1 hF1s
    have hF2u := aestronglyMeasurable_uncurry_of_continuousOn hcp2 hmp2
    simp only [Function.uncurry_def, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((hPinv_m j 0).aestronglyMeasurable.comp_fst.mul hF1u).add
      ((hPinv_m j 1).aestronglyMeasurable.comp_fst.mul hF2u)
  have hμ1m : AEStronglyMeasurable (lambda1 ρm ρbar) volume := by
    have : lambda1 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) * (-(thetaFreq ρm ρbar ξ : ℂ) +
        2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) := funext (lambda1_def ρm ρbar)
    rw [this]
    exact (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).neg.add
      (measurable_const.mul hξ0m))).aestronglyMeasurable
  have hμ2m : AEStronglyMeasurable (lambda2 ρm ρbar) volume := by
    have : lambda2 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) * ((thetaFreq ρm ρbar ξ : ℂ) +
        2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) := funext (lambda2_def ρm ρbar)
    rw [this]
    exact (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).add
      (measurable_const.mul hξ0m))).aestronglyMeasurable
  have hnr_m : AEStronglyMeasurable (fun ξ : Plane ↦ (‖ξ‖ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable
  have hmeasS1 (t : ℝ) (ht : t ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ξ ↦ duhamelS1 ρm ρbar F1p F2p ξ t) volume :=
    (aestronglyMeasurable_forwardDuhamel hμ1m hnr_m (hG_unc 0) ht).congr
      (Eventually.of_forall fun ξ ↦ by simp only [duhamelS1_def, Pinv])
  have hmeasS2 (t : ℝ) (ht : t ∈ Icc 0 T) :
      AEStronglyMeasurable (fun ξ ↦ duhamelS2 ρm ρbar T F1p F2p ξ t) volume :=
    ((aestronglyMeasurable_backwardDuhamel hμ2m hnr_m (hG_unc 1) ht).neg).congr
      (Eventually.of_forall fun ξ ↦ by simp only [duhamelS2_def, Pinv, Pi.neg_apply])
  let d10 := nl1Flux0 ρm ρbar (pairPsi p) (pairGradPhi p) -
    nl1Flux0 ρm ρbar (pairPsi q) (pairGradPhi q)
  let d11 := nl1Flux1 ρm ρbar (pairPsi p) (pairGradPhi p) -
    nl1Flux1 ρm ρbar (pairPsi q) (pairGradPhi q)
  let L0 := nlQuarticConst ρm ρbar cPsiSq * ‖p - q‖ * (R + R ^ 2 + R ^ 3)
  have hL0 : 0 ≤ L0 := pwb_nn hd0
  have hPI := invEigenMatrixBoundConst_pos hρ₀ hρ
  have hKS_nn : 0 ≤ K_S := mul_nonneg (div_nonneg (mul_nonneg zero_le_three hPI.le) hc.le) hQ.le
  have hL_nn : 0 ≤ L := mul_nonneg (mul_nonneg hKS_nn (norm_nonneg _)) (by positivity)
  have hd_diff (j : Fin 2) : HasPointwiseWeightedBound c T 3
      (fun ξ s ↦ (Pinv ξ *ᵥ ![F1p ξ s - F1q ξ s, F2p ξ s - F2q ξ s]) j)
      (3 * invEigenMatrixBoundConst ρm ρbar * L0) :=
    pwb_mk (by positivity) fun s hs ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hf1z : F1p 0 s - F1q 0 s = 0 := by
        change nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p) 0 s -
          nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) 0 s = 0
        rw [nl1Hat_zero_freq, nl1Hat_zero_freq, sub_self]
      have h20 : (Pinv 0 *ᵥ ![F1p 0 s - F1q 0 s, F2p 0 s - F2q 0 s]) j = 0 := by
        rw [hf1z]; exact pinv_zero_mulVec ρm ρbar _ j
      simp only [h20, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (fbDecayWeight_nonneg _ _ _ _)
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hnl1_le : (1 + ‖ξ‖) ^ 3 * (‖F1p ξ s - F1q ξ s‖ / ‖ξ‖) ≤
          2 * L0 * fbDecayWeight c T ξ s := by
        have hsub : F1p ξ s - F1q ξ s = I * (ξ 0 : ℂ) * d10 ξ s + I * (ξ 1 : ℂ) * d11 ξ s := by
          change nl1Hat ρm ρbar (pairPsi p) (pairGradPhi p) ξ s -
            nl1Hat ρm ρbar (pairPsi q) (pairGradPhi q) ξ s = _
          simp only [nl1Hat_apply, d10, d11, Pi.sub_apply]; ring
        have htri : ‖F1p ξ s - F1q ξ s‖ ≤ ‖ξ‖ * (‖d10 ξ s‖ + ‖d11 ξ s‖) := by
          rw [hsub]; refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (abs_c_le ξ 0) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_c_le ξ 1) (norm_nonneg _))
        have hdiv : ‖F1p ξ s - F1q ξ s‖ / ‖ξ‖ ≤ ‖d10 ξ s‖ + ‖d11 ξ s‖ :=
          (div_le_iff₀ hξpos).mpr (htri.trans_eq (mul_comm _ _))
        calc (1 + ‖ξ‖) ^ 3 * (‖F1p ξ s - F1q ξ s‖ / ‖ξ‖)
            ≤ (1 + ‖ξ‖) ^ 3 * (‖d10 ξ s‖ + ‖d11 ξ s‖) :=
              mul_le_mul_of_nonneg_left hdiv (ppos ξ 3).le
          _ = (1 + ‖ξ‖) ^ 3 * ‖d10 ξ s‖ + (1 + ‖ξ‖) ^ 3 * ‖d11 ξ s‖ := by ring
          _ ≤ L0 * fbDecayWeight c T ξ s + L0 * fbDecayWeight c T ξ s :=
              add_le_add (pwb_le hd0 hs ξ) (pwb_le hd1 hs ξ)
          _ = 2 * L0 * fbDecayWeight c T ξ s := by ring
      have hnl2_le : (1 + ‖ξ‖) ^ 3 * ‖F2p ξ s - F2q ξ s‖ ≤ L0 * fbDecayWeight c T ξ s :=
        pwb_le hd2 hs ξ
      have hpt := invEigenMatrix_pt_le hρ₀ hρ hξ (F1p ξ s - F1q ξ s) (F2p ξ s - F2q ξ s) j
      have hCP := (invEigenMatrixBoundConst_pos hρ₀ hρ).le
      calc (1 + ‖ξ‖) ^ 3 * ‖(Pinv ξ *ᵥ ![F1p ξ s - F1q ξ s, F2p ξ s - F2q ξ s]) j‖
          ≤ (1 + ‖ξ‖) ^ 3 * (invEigenMatrixBoundConst ρm ρbar *
              (‖F1p ξ s - F1q ξ s‖ / ‖ξ‖ + ‖F2p ξ s - F2q ξ s‖)) :=
            mul_le_mul_of_nonneg_left hpt (ppos ξ 3).le
        _ = invEigenMatrixBoundConst ρm ρbar *
              ((1 + ‖ξ‖) ^ 3 * (‖F1p ξ s - F1q ξ s‖ / ‖ξ‖) +
                (1 + ‖ξ‖) ^ 3 * ‖F2p ξ s - F2q ξ s‖) := by ring
        _ ≤ invEigenMatrixBoundConst ρm ρbar *
              (2 * L0 * fbDecayWeight c T ξ s + L0 * fbDecayWeight c T ξ s) :=
            mul_le_mul_of_nonneg_left (add_le_add hnl1_le hnl2_le) hCP
        _ = 3 * invEigenMatrixBoundConst ρm ρbar * L0 * fbDecayWeight c T ξ s := by ring
  have hL_eq : 3 * invEigenMatrixBoundConst ρm ρbar * L0 / c = L := by
    change 3 * invEigenMatrixBoundConst ρm ρbar *
      (nlQuarticConst ρm ρbar cPsiSq * ‖p - q‖ * (R + R ^ 2 + R ^ 3)) / c =
      (3 * invEigenMatrixBoundConst ρm ρbar / c * nlQuarticConst ρm ρbar cPsiSq) *
        ‖p - q‖ * (R + R ^ 2 + R ^ 3)
    ring
  have hS1_diff : HasPointwiseWeightedBound c T 3
      (duhamelS1 ρm ρbar F1p F2p - duhamelS1 ρm ρbar F1q F2q) L := by
    refine pwb_mk hL_nn fun t ht ξ ↦ ?_
    have hint_p := intervalInt_s1 ht.1 (lambda1 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcp_nl1 ξ).mono (Icc_subset_Icc_right ht.2)) ((hcp2 ξ).mono (Icc_subset_Icc_right ht.2))
    have hint_q := intervalInt_s1 ht.1 (lambda1 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcq_nl1 ξ).mono (Icc_subset_Icc_right ht.2)) ((hcq2 ξ).mono (Icc_subset_Icc_right ht.2))
    have hsub : (duhamelS1 ρm ρbar F1p F2p - duhamelS1 ρm ρbar F1q F2q) ξ t =
        ∫ s in (0 : ℝ)..t, cexp (lambda1 ρm ρbar ξ * ((t : ℂ) - s)) *
          ((‖ξ‖ + 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (Pinv ξ *ᵥ ![F1p ξ s - F1q ξ s, F2p ξ s - F2q ξ s]) 0 := by
      change duhamelS1 ρm ρbar F1p F2p ξ t - duhamelS1 ρm ρbar F1q F2q ξ t = _
      rw [duhamelS1_def, duhamelS1_def, ← intervalIntegral.integral_sub hint_p hint_q]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [zero_mul, add_zero, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hsub]
    have hfw := forwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := 0) (ε₁ := 1) (ε₂ := 1)
      (M := 3 * invEigenMatrixBoundConst ρm ρbar * L0) hc le_rfl zero_le_one zero_le_one
      (pwb_nn (hd_diff 0)) (μ := lambda1 ρm ρbar)
      (F := fun ν s ↦ (Pinv ν *ᵥ ![F1p ν s - F1q ν s, F2p ν s - F2q ν s]) 0)
      (by simpa only [zero_mul, add_zero] using lambda1_re_le_nonlinearDecayRate hρ₀ hρ ξ) ht
      (Eventually.of_forall fun s hs ↦ by
        rw [fbSplitWeight_one_one]; exact pwb_le (hd_diff 0) hs ξ)
    rw [fbSplitWeight_one_one, hL_eq] at hfw
    exact hfw
  have hS2_diff : HasPointwiseWeightedBound c T 3
      (duhamelS2 ρm ρbar T F1p F2p - duhamelS2 ρm ρbar T F1q F2q) L := by
    refine pwb_mk hL_nn fun t ht ξ ↦ ?_
    have hint_p := intervalInt_s2 ht.2 (lambda2 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcp_nl1 ξ).mono (Icc_subset_Icc_left ht.1)) ((hcp2 ξ).mono (Icc_subset_Icc_left ht.1))
    have hint_q := intervalInt_s2 ht.2 (lambda2 ρm ρbar ξ) (‖ξ‖ : ℂ) (Pinv ξ)
      ((hcq_nl1 ξ).mono (Icc_subset_Icc_left ht.1)) ((hcq2 ξ).mono (Icc_subset_Icc_left ht.1))
    have hsub : ‖(duhamelS2 ρm ρbar T F1p F2p - duhamelS2 ρm ρbar T F1q F2q) ξ t‖ =
        ‖∫ s in t..T, cexp (-lambda2 ρm ρbar ξ * ((s : ℂ) - t)) *
          ((‖ξ‖ + 0 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (Pinv ξ *ᵥ ![F1p ξ s - F1q ξ s, F2p ξ s - F2q ξ s]) 1‖ := by
      change ‖duhamelS2 ρm ρbar T F1p F2p ξ t - duhamelS2 ρm ρbar T F1q F2q ξ t‖ = _
      rw [duhamelS2_def, duhamelS2_def, neg_sub_neg_eq, norm_neg,
        ← intervalIntegral.integral_sub hint_p hint_q]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [zero_mul, add_zero, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pinv]; ring
    rw [hsub]
    have hbw := backwardDuhamel_fbSplitWeight_le (c := c) (T := T) (σ := 0) (ε₁ := 1) (ε₂ := 1)
      (M := 3 * invEigenMatrixBoundConst ρm ρbar * L0) hc le_rfl zero_le_one zero_le_one
      (pwb_nn (hd_diff 1)) (μ := lambda2 ρm ρbar)
      (F := fun ν s ↦ (Pinv ν *ᵥ ![F1p ν s - F1q ν s, F2p ν s - F2q ν s]) 1)
      (by simpa only [zero_mul, add_zero] using nonlinearDecayRate_le_lambda2_re hρ₀ hρ ξ) ht
      (Eventually.of_forall fun s hs ↦ by
        rw [fbSplitWeight_one_one]; exact pwb_le (hd_diff 1) hs ξ)
    rw [fbSplitWeight_one_one, hL_eq] at hbw
    exact hbw
  exact ⟨fun ξ ↦ (hcontS ξ).1, fun ξ ↦ (hcontS ξ).2, hmeasS1, hmeasS2, hS1_diff, hS2_diff⟩

/-! ### Conjugate symmetry, Banach contraction fixed point, and split-weight propagation -/

private lemma star_cexp_eq (z : ℂ) : star (cexp z) = cexp (star z) := (Complex.exp_conj z).symm
private lemma star_mul_c (a b : ℂ) : star (a * b) = star a * star b := star_mul' a b
private lemma star_ofReal_eq (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  simp [RCLike.star_def]
private lemma neg_plane_zero (ξ : Plane) : (-ξ) 0 = -(ξ 0) := rfl

private lemma star_lambda_eq (ρm ρbar : ℝ) (ξ : Plane) :
    star (lambda1 ρm ρbar ξ) = lambda1 ρm ρbar (-ξ) ∧
      star (lambda2 ρm ρbar ξ) = lambda2 ρm ρbar (-ξ) := by
  constructor <;>
    simp only [lambda1_def, lambda2_def, thetaFreq_neg, neg_plane_zero, Complex.ofReal_neg,
    star_mul_c, star_add, star_neg, star_div₀, star_one, star_ofNat, RCLike.star_def,
    Complex.conj_I, Complex.conj_ofReal] <;> ring

private lemma star_eigenMatrix_entry (ρm ρbar : ℝ) (ξ : Plane) (i j : Fin 2) :
    star (eigenMatrix ρm ρbar ξ i j) = eigenMatrix ρm ρbar (-ξ) i j := by
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp only [eigenMatrix_apply, Fin.isValue, reduceIte, one_ne_zero, eigenVec1_def, eigenVec2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, thetaFreq_neg, neg_plane_zero, Complex.ofReal_neg,
      star_add, star_mul_c, star_div₀, star_neg, star_one, star_ofNat, RCLike.star_def,
      Complex.conj_I, Complex.conj_ofReal] <;> ring

private lemma star_eigenMatrixInv_entry (ρm ρbar : ℝ) (ξ : Plane) (i j : Fin 2) :
    star (eigenMatrixInv ρm ρbar ξ i j) = eigenMatrixInv ρm ρbar (-ξ) i j := by
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp only [eigenMatrixInv_apply, Fin.isValue, reduceIte, one_ne_zero, thetaFreq_neg,
      neg_plane_zero, Complex.ofReal_neg, star_div₀, star_add, star_sub, star_mul_c, star_neg,
      star_one, star_ofNat, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal] <;> ring

theorem star_duhamelS1 {ρm ρbar : ℝ} {F1 F2 : Plane → ℝ → ℂ}
    (hF1 : ∀ ξ s, star (F1 ξ s) = F1 (-ξ) s) (hF2 : ∀ ξ s, star (F2 ξ s) = F2 (-ξ) s)
    (ξ : Plane) (t : ℝ) :
    star (duhamelS1 ρm ρbar F1 F2 ξ t) = duhamelS1 ρm ρbar F1 F2 (-ξ) t := by
  rw [duhamelS1_def, duhamelS1_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← RCLike.star_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_mul_c, star_add, star_cexp_eq, (star_lambda_eq ρm ρbar ξ).1,
    star_sub, star_ofReal_eq, norm_neg, star_eigenMatrixInv_entry ρm ρbar ξ 0 0,
    star_eigenMatrixInv_entry ρm ρbar ξ 0 1, hF1 ξ s, hF2 ξ s]

theorem star_duhamelS2 {ρm ρbar T : ℝ} {F1 F2 : Plane → ℝ → ℂ}
    (hF1 : ∀ ξ s, star (F1 ξ s) = F1 (-ξ) s) (hF2 : ∀ ξ s, star (F2 ξ s) = F2 (-ξ) s)
    (ξ : Plane) (t : ℝ) :
    star (duhamelS2 ρm ρbar T F1 F2 ξ t) = duhamelS2 ρm ρbar T F1 F2 (-ξ) t := by
  rw [duhamelS2_def, duhamelS2_def, star_neg, RCLike.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← RCLike.star_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_mul_c, star_add, star_cexp_eq, star_neg,
    (star_lambda_eq ρm ρbar ξ).2, star_sub, star_ofReal_eq, norm_neg,
    star_eigenMatrixInv_entry ρm ρbar ξ 1 0, star_eigenMatrixInv_entry ρm ρbar ξ 1 1,
    hF1 ξ s, hF2 ξ s]

theorem star_inhomogEff {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ}
    (hψ0 : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφT : ∀ ξ, star (φTHat ξ) = φTHat (-ξ))
    (hF1 : ∀ ξ s, star (F1 ξ s) = F1 (-ξ) s) (hF2 : ∀ ξ s, star (F2 ξ s) = F2 (-ξ) s)
    (ξ : Plane) :
    star (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ) =
      inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 (-ξ) ∧
    star (inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ) =
      inhomogEffPhiT ρm ρbar φTHat F1 F2 T (-ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [inhomogEffPsi0_def, inhomogEffPhiT_def, hψ0 0, hφT 0]
  · have hn := neg_ne_zero.mpr hξ
    refine ⟨?_, ?_⟩
    · simp only [inhomogEffPsi0_def, hξ, hn, ↓reduceIte, star_sub, star_mul_c, star_inv₀,
        star_ofReal_eq, norm_neg, hψ0 ξ, star_eigenMatrix_entry ρm ρbar ξ 0 1,
        star_duhamelS2 hF1 hF2 ξ 0]
    · simp only [inhomogEffPhiT_def, hξ, hn, ↓reduceIte, star_sub, star_mul_c, star_inv₀,
        star_ofReal_eq, hφT ξ, norm_neg, star_duhamelS1 hF1 hF2 ξ T]

theorem star_inhomogFourier {ρm ρbar T : ℝ} {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ}
    (hψ0 : ∀ ξ, star (ψ0Hat ξ) = ψ0Hat (-ξ)) (hφT : ∀ ξ, star (φTHat ξ) = φTHat (-ξ))
    (hF1 : ∀ ξ s, star (F1 ξ s) = F1 (-ξ) s) (hF2 : ∀ ξ s, star (F2 ξ s) = F2 (-ξ) s)
    (ξ : Plane) (t : ℝ) :
    star (inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t) =
      inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 (-ξ) t ∧
    star (inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t) =
      inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 (-ξ) t := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0ψ : star (ψ0Hat 0) = ψ0Hat 0 := by simpa using hψ0 0
    have h0φ : star (φTHat 0) = φTHat 0 := by simpa using hφT 0
    have h0F1 : ∀ s, star (F1 0 s) = F1 0 s := fun s ↦ by simpa using hF1 0 s
    have h0F2 : ∀ s, star (F2 0 s) = F2 0 s := fun s ↦ by simpa using hF2 0 s
    refine ⟨?_, ?_⟩
    · simp only [inhomogFourierPsi_def, ↓reduceIte, neg_zero, star_add, h0ψ]
      congr 1; rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
      exact intervalIntegral.integral_congr fun s _ ↦ by simpa [RCLike.star_def] using h0F1 s
    · have hi1 : star (∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) =
          ∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u := by
        rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← intervalIntegral.intervalIntegral_conj]
        exact intervalIntegral.integral_congr fun u _ ↦ by simpa [RCLike.star_def] using h0F1 u
      have hi2 : star (∫ s in t..T, F2 0 s) = ∫ s in t..T, F2 0 s := by
        rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
        exact intervalIntegral.integral_congr fun s _ ↦ by simpa [RCLike.star_def] using h0F2 s
      simp only [inhomogFourierPhi_def, ↓reduceIte, neg_zero, star_sub, star_add, star_mul_c,
        star_div₀, star_one, star_ofReal_eq, h0ψ, h0φ, hi1, hi2]
  · have hn := neg_ne_zero.mpr hξ
    have hEψ (ν : Plane) :=
      (star_inhomogEff (ρm := ρm) (ρbar := ρbar) (T := T) hψ0 hφT hF1 hF2 ν).1
    have hEφ (ν : Plane) :=
      (star_inhomogEff (ρm := ρm) (ρbar := ρbar) (T := T) hψ0 hφT hF1 hF2 ν).2
    refine ⟨?_, ?_⟩
    · simp only [inhomogFourierPsi_def, hξ, hn, ↓reduceIte, star_add,
        star_linearFourierPsi hEψ hEφ ξ t]
      congr 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_add, star_mul_c, star_inv₀, star_ofReal_eq, norm_neg,
        star_eigenMatrix_entry ρm ρbar ξ 0 0, star_eigenMatrix_entry ρm ρbar ξ 0 1,
        star_duhamelS1 hF1 hF2 ξ t, star_duhamelS2 hF1 hF2 ξ t]
    · simp only [inhomogFourierPhi_def, hξ, hn, ↓reduceIte, star_add,
        star_linearFourierPhi hEψ hEφ ξ t]
      congr 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_add, star_mul_c, star_inv₀, star_ofReal_eq, norm_neg,
        star_eigenMatrix_entry ρm ρbar ξ 1 0, star_eigenMatrix_entry ρm ρbar ξ 1 1,
        star_duhamelS1 hF1 hF2 ξ t, star_duhamelS2 hF1 hF2 ξ t]

theorem duhamel_to_inhomog_pt_le {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) {ψ0Hat φTHat : Plane → ℂ} {F1 F2 : Plane → ℝ → ℂ} {L : ℝ}
    (hL : 0 ≤ L) (hS1 : HasPointwiseWeightedBound (nonlinearDecayRate ρm ρbar) T 3
      (duhamelS1 ρm ρbar F1 F2) L)
    (hS2 : HasPointwiseWeightedBound (nonlinearDecayRate ρm ρbar) T 3
      (duhamelS2 ρm ρbar T F1 F2) L)
    (hF10 : ∀ t, F1 0 t = 0)
    (K : ℝ) (hK : 0 < K)
    (hlin : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (a b : Plane → ℂ) (ξ : Plane),
      ‖linearFourierPsi ρm ρbar T a b ξ t‖ + ‖ξ‖ * ‖linearFourierPhi ρm ρbar T a b ξ t‖ ≤
        K * (Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) * ‖a ξ‖ +
          Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖b ξ‖)))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hψ0 : ∀ ξ, (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ ≤ M₀)
    (hφT : ∀ ξ, (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) ≤ M₀) :
    let c := nonlinearDecayRate ρm ρbar
    let P_const := (eigenMatrixBoundConst ρm ρbar + 1)
    let C := 2 * (K * P_const + eigenMatrixBoundConst ρm ρbar)
    ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖ +
        ‖ξ‖ * ‖inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖) ≤
        (K * M₀ + C * L) * fbDecayWeight c T ξ t := by
  intro c P_const C t ht ξ
  have hc : 0 < c := nonlinearDecayRate_pos hρ₀ hρ
  have hcl : c ≤ linearDecayRate ρm ρbar := nonlinearDecayRate_le_linearDecayRate hρ₀ hρ
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  let A : ℝ := saturation ρm ρbar / 2 * (1 / thetaLowerConst ρm ρbar + 2 * ρbar)
  have hA : 0 ≤ A := by positivity
  have hA1 : A + 1 ≤ eigenMatrixBoundConst ρm ρbar := by
    rw [eigenMatrixBoundConst_def]; dsimp [A]
    linarith [mul_nonneg hf.le (by positivity : 0 ≤ 1 / thetaLowerConst ρm ρbar + 2 * ρbar)]
  have hPC : 0 ≤ eigenMatrixBoundConst ρm ρbar :=
    (eigenMatrixBoundConst_pos hρ₀ hρ).le
  have hC : 0 ≤ C := by dsimp [C, P_const]; positivity
  have hexp_le1 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) ≤
      Real.exp (-c * ‖ξ‖ * t) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hcl (mul_nonneg (norm_nonneg ξ) ht.1)
    linarith
  have hexp_le2 : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) ≤
      Real.exp (-c * ‖ξ‖ * (T - t)) := by
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right hcl (mul_nonneg (norm_nonneg ξ) (sub_nonneg.mpr ht.2))
    linarith
  have hexp_sum : Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t) +
      Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t)) ≤ fbDecayWeight c T ξ t := by
    rw [fbDecayWeight_def]; exact add_le_add hexp_le1 hexp_le2
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hP0 : inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 0 t = ψ0Hat 0 := by
      simp [inhomogFourierPsi_def, hF10]
    have h0w : fbDecayWeight c T 0 t = 2 := by simp [fbDecayWeight_def]; norm_num
    rw [hP0, norm_zero, zero_mul, add_zero, h0w, add_zero, one_pow, one_mul]
    have h1 : ‖ψ0Hat 0‖ ≤ M₀ := by simpa only [norm_zero, add_zero, one_pow, one_mul] using hψ0 0
    have hK1 : 1 ≤ K := by
      have hlin1 := hlin (t := t) ht (fun _ ↦ 1) 0 0
      simpa only [linearFourierPsi_def, reduceIte, norm_zero, zero_mul, mul_zero, add_zero,
        norm_one, mul_one, Real.exp_zero] using hlin1
    calc ‖ψ0Hat 0‖ ≤ 1 * M₀ := by linarith
      _ ≤ (2 * K) * M₀ := mul_le_mul_of_nonneg_right (by linarith) hM₀
      _ ≤ (K * M₀ + C * L) * 2 := by linarith [mul_nonneg hC hL]
  · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hP01 : ‖eigenMatrix ρm ρbar ξ 0 1‖ ≤ A * ‖ξ‖ := by
      rw [show eigenMatrix ρm ρbar ξ 0 1 = -((saturation ρm ρbar : ℂ) / 2 *
          ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ))) by
        simp only [eigenMatrix_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec2_def,
          Matrix.cons_val_zero]; ring,
        norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).2
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
    have hP00 : ‖eigenMatrix ρm ρbar ξ 0 0‖ ≤ A * ‖ξ‖ := by
      simp only [eigenMatrix_apply, Fin.isValue, reduceIte, eigenVec1_def, Matrix.cons_val_zero]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).1
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
    have hinv_cancel (z : ℂ) : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * z‖ = ‖z‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
        ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
    have hS2_0 : (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖ ≤ 2 * L := by
      have h := pwb_le hS2 ⟨le_rfl, hT.le⟩ ξ
      have hw : fbDecayWeight c T ξ 0 ≤ 2 := fbDecayWeight_le_two hc.le ξ ⟨le_rfl, hT.le⟩
      exact h.trans (by nlinarith)
    have hS1_T : (1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ ≤ 2 * L := by
      have h := pwb_le hS1 ⟨hT.le, le_rfl⟩ ξ
      have hw : fbDecayWeight c T ξ T ≤ 2 := fbDecayWeight_le_two hc.le ξ ⟨hT.le, le_rfl⟩
      exact h.trans (by nlinarith)
    have hEψ : (1 + ‖ξ‖) ^ 3 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖ ≤
        M₀ + 2 * eigenMatrixBoundConst ρm ρbar * L := by
      rw [inhomogEffPsi0_def]; simp only [hξ, ↓reduceIte]
      have htri : ‖ψ0Hat ξ - eigenMatrix ρm ρbar ξ 0 1 *
          ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0)‖ ≤
          ‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar * ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖ := by
        refine (norm_sub_le (ψ0Hat ξ) _).trans (add_le_add (le_refl ‖ψ0Hat ξ‖) ?_)
        rw [norm_mul]
        have hm := mul_le_mul_of_nonneg_right hP01
          (norm_nonneg ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0))
        rw [mul_assoc, hinv_cancel] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ eigenMatrixBoundConst ρm ρbar)
          (norm_nonneg _))
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ (1 + ‖ξ‖) ^ 3 * (‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar *
              ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 3 * ‖ψ0Hat ξ‖ + eigenMatrixBoundConst ρm ρbar *
              ((1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ 0‖) := by ring
        _ ≤ M₀ + eigenMatrixBoundConst ρm ρbar * (2 * L) :=
            add_le_add (hψ0 ξ) (mul_le_mul_of_nonneg_left hS2_0 hPC)
        _ = M₀ + 2 * eigenMatrixBoundConst ρm ρbar * L := by ring
    have hEφ : (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖) ≤
        M₀ + 2 * L := by
      rw [inhomogEffPhiT_def]; simp only [hξ, ↓reduceIte]
      have htri : ‖ξ‖ * ‖φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖ ≤
          ‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by
        calc ‖ξ‖ * ‖φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖
            ≤ ‖ξ‖ * (‖φTHat ξ‖ + ‖(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) hξpos.le
          _ = ‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by
              rw [mul_add, hinv_cancel]
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖ + ‖duhamelS1 ρm ρbar F1 F2 ξ T‖) :=
            mul_le_mul_of_nonneg_left htri (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖φTHat ξ‖) +
              (1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ T‖ := by ring
        _ ≤ M₀ + 2 * L := add_le_add (hφT ξ) hS1_T
    let Svec := ![((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
      ((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]
    have hPS : (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
        ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) ≤
        eigenMatrixBoundConst ρm ρbar * (2 * L) * fbDecayWeight c T ξ t := by
      have hs0 : ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ ≤
          A * (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (eigenMatrix ρm ρbar ξ 0 0), norm_mul (eigenMatrix ρm ρbar ξ 0 1)]
        have h0 := mul_le_mul_of_nonneg_right hP00
          (norm_nonneg (((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t))
        have h1 := mul_le_mul_of_nonneg_right hP01
          (norm_nonneg (((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t))
        rw [mul_assoc, hinv_cancel] at h0 h1
        linarith
      have hs1 : ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖ ≤
          ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖ := by
        simp only [Svec, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          eigenMatrix_apply, one_ne_zero, ↓reduceIte, eigenVec1_def, eigenVec2_def,
          Matrix.cons_val_one, one_mul, Matrix.cons_val_zero]
        have htri := mul_le_mul_of_nonneg_left
          (norm_add_le (((‖ξ‖ : ℂ))⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t)
            (((‖ξ‖ : ℂ))⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t)) hξpos.le
        rw [mul_add, hinv_cancel, hinv_cancel] at htri
        exact htri
      have hs_sum : (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
          ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) ≤
          eigenMatrixBoundConst ρm ρbar * ((1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
            (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by
        calc (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
              ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖)
            ≤ (1 + ‖ξ‖) ^ 3 * ((A + 1) * (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
                ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (ppos ξ 3).le
              linarith
          _ ≤ (1 + ‖ξ‖) ^ 3 * (eigenMatrixBoundConst ρm ρbar *
                (‖duhamelS1 ρm ρbar F1 F2 ξ t‖ + ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 (by positivity))
                (ppos ξ 3).le
          _ = eigenMatrixBoundConst ρm ρbar * ((1 + ‖ξ‖) ^ 3 * ‖duhamelS1 ρm ρbar F1 F2 ξ t‖ +
                (1 + ‖ξ‖) ^ 3 * ‖duhamelS2 ρm ρbar T F1 F2 ξ t‖) := by ring
      exact hs_sum.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (pwb_le hS1 ht ξ) (pwb_le hS2 ht ξ)) hPC).trans_eq (by ring))
    let E1 := Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * t)
    let E2 := Real.exp (-linearDecayRate ρm ρbar * ‖ξ‖ * (T - t))
    have hLpart : (1 + ‖ξ‖) ^ 3 * (‖linearFourierPsi ρm ρbar T
          (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2) (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖ +
        ‖ξ‖ * ‖linearFourierPhi ρm ρbar T
          (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2) (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖) ≤
        K * (M₀ + 2 * P_const * L) * fbDecayWeight c T ξ t := by
      have hlin0 := hlin ht (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
        (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ
      have h13 := mul_le_mul_of_nonneg_left hlin0 (ppos ξ 3).le
      have hb1 : (1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) ≤
          E1 * (M₀ + 2 * P_const * L) := by
        rw [show (1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) =
          E1 * ((1 + ‖ξ‖) ^ 3 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) by ring]
        refine mul_le_mul_of_nonneg_left (hEψ.trans ?_) (Real.exp_nonneg _)
        have hP : eigenMatrixBoundConst ρm ρbar ≤ P_const := by dsimp [P_const]; linarith
        nlinarith [hP, hL]
      have hb2 : (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) ≤
          E2 * (M₀ + 2 * P_const * L) := by
        rw [show (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) =
          E2 * ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖)) by ring]
        refine mul_le_mul_of_nonneg_left (hEφ.trans ?_) (Real.exp_nonneg _)
        have hP1 : 1 ≤ P_const := by dsimp [P_const]; linarith
        nlinarith [hP1, hL]
      calc (1 + ‖ξ‖) ^ 3 * _
          ≤ (1 + ‖ξ‖) ^ 3 * (K * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖ +
              E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖))) := h13
        _ = K * ((1 + ‖ξ‖) ^ 3 * (E1 * ‖inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ‖) +
              (1 + ‖ξ‖) ^ 3 * (E2 * (‖ξ‖ * ‖inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ‖))) := by ring
        _ ≤ K * (E1 * (M₀ + 2 * P_const * L) + E2 * (M₀ + 2 * P_const * L)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hK.le
        _ = K * (M₀ + 2 * P_const * L) * (E1 + E2) := by ring
        _ ≤ K * (M₀ + 2 * P_const * L) * fbDecayWeight c T ξ t :=
            mul_le_mul_of_nonneg_left hexp_sum (by dsimp [P_const]; positivity)
    have hfull : (1 + ‖ξ‖) ^ 3 * (‖inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖ +
        ‖ξ‖ * ‖inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t‖) ≤
        (1 + ‖ξ‖) ^ 3 * (‖linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖ +
        ‖ξ‖ * ‖linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t‖) +
        (1 + ‖ξ‖) ^ 3 * (‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 0‖ +
          ‖ξ‖ * ‖(eigenMatrix ρm ρbar ξ *ᵥ Svec) 1‖) := by
      rw [inhomogFourierPsi_def, inhomogFourierPhi_def]
      simp only [hξ, ↓reduceIte]
      have h1 := norm_add_le (linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
        (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t) ((eigenMatrix ρm ρbar ξ *ᵥ Svec) 0)
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le
        (linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t) ((eigenMatrix ρm ρbar ξ *ᵥ Svec) 1))
        hξpos.le
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (ppos ξ 3).le).trans_eq (by ring)
    exact hfull.trans ((add_le_add hLpart hPS).trans_eq (by dsimp [C, P_const]; ring))

end Papers.arxiv_2310_06449
