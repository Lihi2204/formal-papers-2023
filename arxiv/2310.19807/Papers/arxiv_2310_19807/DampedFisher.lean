module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.FisherConcentration

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Damped Empirical Fisher Lemma A.2 Sample Complexity

Proves the `hFHat_low`-free federated instantiation of Lemma A.2
using vanishing ridge damping `dampedReg G N B = G^2 / √(N * B)` and fourth-moment Frobenius
concentration on general probability measure spaces `(Ω, μ)`.

## Main declarations

- **Damped empirical Fisher Lemma A.2**: `fedEmpirical_npg_direction_sample_complexity`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Appendix A
`\label{lemma:sample_complexity}`).

## Formalization Notes

Using vanishing ridge damping `dampedReg G N B = G^2 / √(N * B)` together with fourth-moment
Frobenius concentration (`federated_fisher_frob_fourth_moment_le`) yields the exact
`O(1 / (N * B * (1 - γ)^4))` rate with zero pointwise empirical curvature hypothesis.
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Damped empirical Fisher Lemma A.2 -/

section DampedSampleComplexity

variable {d : ℕ}

private theorem damped_npg_pt_bound {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hB : 0 < B) {G R μF γ : ℝ} (hG : 0 < G) (hμF : 0 < μF) (hγ1 : γ < 1)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} (hFTrue_herm : FTrue.IsHermitian)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    {gradTrue : EuclideanSpace ℝ (Fin d)}
    {advHat : Ω → ι → Fin B → ℝ} (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (hw_sq : ‖exactNpgDir FTrue gradTrue‖ ^ 2 ≤ G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))
    (ω : Ω) :
    let reg := dampedReg G (Fintype.card ι) B
    let M : ℝ := (Fintype.card ι : ℝ) * (B : ℝ)
    let wStar := exactNpgDir FTrue gradTrue
    let Bbad := 2 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) + 2 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)
    ‖exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω) - wStar‖ ^ 2 ≤
      (8 / μF ^ 2 * ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 +
        16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 +
        16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4)) +
      (16 / μF ^ 4 * Bbad) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 := by
  intro reg M wStar Bbad
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hB)
  have hreg_pos : 0 < reg := dampedReg_pos hG Fintype.card_pos hB
  have hreg_sq : reg ^ 2 = G ^ 4 / M := by
    dsimp only [reg, M]; rw [dampedReg_def, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hBbad_nn : 0 ≤ Bbad := by dsimp only [Bbad]; positivity
  by_cases hcond : frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue) ≤ μF ^ 2 / 4
  · have hlow : ∀ v : EuclideanSpace ℝ (Fin d),
        (μF / 2) * ‖v‖ ^ 2 ≤ ⟪v, matVec (fedEmpiricalFisher reg sVec ω) v⟫ := fun v ↦ by
      rw [fedEmpiricalFisher_reg_eq_add, add_matVec, smul_matVec, one_matVec, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [inner_matVec_ge_half_of_frobNormSq_le hμF hFTrue_low hcond v,
        mul_nonneg hreg_pos.le (sq_nonneg ‖v‖)]
    have hpert := norm_exactNpgDir_sub_sq_le hμF (half_pos hμF) hFTrue_herm hFTrue_low
      (fedEmpiricalFisher_isHermitian reg sVec ω) hlow gradTrue (fedEmpiricalGrad γ advHat sVec ω)
    rw [show 2 / (μF / 2) ^ 2 = 8 / μF ^ 2 by field_simp [hμF.ne']; ring] at hpert
    have hmat_sq : ‖matVec (fedEmpiricalFisher reg sVec ω - FTrue) wStar‖ ^ 2 ≤
        2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 +
          2 * reg ^ 2 * ‖wStar‖ ^ 2 := by
      rw [show matVec (fedEmpiricalFisher reg sVec ω - FTrue) wStar =
          matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar + reg • wStar from by
        rw [fedEmpiricalFisher_reg_eq_add, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
          add_matVec, smul_matVec, one_matVec]]
      have hy := norm_add_sq_le_young (matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar)
        (reg • wStar) zero_lt_one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hreg_pos, mul_pow, inv_one] at hy
      linarith only [hy]
    have hbias : 16 / μF ^ 2 * (reg ^ 2 * ‖wStar‖ ^ 2) ≤
        16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_sq (sq_nonneg reg))
        (by positivity)).trans_eq (by rw [hreg_sq]; field_simp [hμF.ne', hM_pos.ne', h1γ.ne'])
    have hcomb := (mul_le_mul_of_nonneg_left hmat_sq (by positivity : 0 ≤ 8 / μF ^ 2)).trans_eq
      (by ring : 8 / μF ^ 2 * (2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 +
          2 * reg ^ 2 * ‖wStar‖ ^ 2) =
        16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 +
          16 / μF ^ 2 * (reg ^ 2 * ‖wStar‖ ^ 2))
    linarith only [hpert, hcomb, hbias, (by positivity : 0 ≤ (16 / μF ^ 4 * Bbad) *
      (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2)]
  · have hmarkov : 1 ≤ (16 / μF ^ 4) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) (lt_of_not_ge hcond).le 2
      linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 / μF ^ 4),
        (by field_simp [hμF.ne']; ring : (16 / μF ^ 4) * (μF ^ 2 / 4) ^ 2 = 1)]
    have hwhat_sq : ‖exactNpgDir (fedEmpiricalFisher reg sVec ω)
        (fedEmpiricalGrad γ advHat sVec ω)‖ ^ 2 ≤ M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) :=
      (pow_le_pow_left₀ (norm_nonneg _) ((by
        rw [exactNpgDir_def]
        exact (norm_matVec_inv_le_of_quadratic_lower_bound
          (fedEmpiricalFisher_isHermitian reg sVec ω) hreg_pos
          (inner_fedEmpiricalFisher_ge reg sVec ω) _).trans (mul_le_mul_of_nonneg_left
            (norm_fedEmpiricalGrad_le hB hγ1 hadv hs ω) (inv_nonneg.mpr hreg_pos.le))) :
        ‖exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω)‖ ≤
          reg⁻¹ * (G * R / (1 - γ) ^ 2)) 2).trans_eq (by
        rw [mul_pow, inv_pow, div_pow, hreg_sq, inv_div]; field_simp [hG.ne', h1γ.ne'])
    have hy := norm_add_sq_le_young
      (exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω))
      (-wStar) zero_lt_one
    rw [← sub_eq_add_neg, norm_neg, inv_one] at hy
    have herr_le : ‖exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω) -
        wStar‖ ^ 2 ≤ Bbad := by
      dsimp only [Bbad]; linarith only [hy, hwhat_sq, hw_sq,
        (by ring : 2 * (M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) +
          2 * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) =
          2 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) + 2 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))]
    have hbad_bound : ‖exactNpgDir (fedEmpiricalFisher reg sVec ω)
          (fedEmpiricalGrad γ advHat sVec ω) - wStar‖ ^ 2 ≤
        (16 / μF ^ 4 * Bbad) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 :=
      (herr_le.trans (le_mul_of_one_le_left hBbad_nn hmarkov)).trans_eq (by ring)
    linarith only [hbad_bound, (by positivity : 0 ≤
      8 / μF ^ 2 * ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 +
        16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 +
        16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4))]

private theorem damped_npg_rate_algebra {G R μF γ M : ℝ} (hG : 0 < G) (hμF : 0 < μF)
    (hγ1 : γ < 1) (hμG : μF ≤ G ^ 2) (hM1 : 1 ≤ M) :
    let Bbad := 2 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) + 2 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)
    8 / μF ^ 2 * (G ^ 2 * R ^ 2 / (M * (1 - γ) ^ 4)) +
      16 / μF ^ 2 * (G ^ 6 * R ^ 2 / (μF ^ 2 * M * (1 - γ) ^ 4)) +
      16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4) +
      (16 / μF ^ 4 * Bbad) * (48 * G ^ 8 / M ^ 2) ≤
      npgDampedSampleConst G R μF / (M * (1 - γ) ^ 4) := by
  intro Bbad
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hμG2 : μF ^ 2 ≤ G ^ 4 := by nlinarith only [hμF, hμG]
  have hμG4 : μF ^ 4 ≤ G ^ 8 := by nlinarith only [sq_nonneg μF, hμG2]
  have hG2_le : G ^ 2 / μF ^ 2 ≤ G ^ 10 / μF ^ 6 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hμF) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμG4 (sq_nonneg G))
      (sq_nonneg μF)]
  have hG6_le : G ^ 6 / μF ^ 4 ≤ G ^ 10 / μF ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμG2 (by positivity : 0 ≤ G ^ 6)) (by positivity : 0 ≤ μF ^ 4)]
  have hM2_le : 1 / M ^ 2 ≤ 1 / M := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) hM_pos]; nlinarith only [hM_pos, hM1]
  have hbad_alg : (16 / μF ^ 4 * Bbad) * (48 * G ^ 8 / M ^ 2) ≤
      (1536 * (G ^ 6 / μF ^ 4) + 1536 * (G ^ 10 / μF ^ 6)) * (R ^ 2 / (M * (1 - γ) ^ 4)) := by
    rw [show (16 / μF ^ 4 * Bbad) * (48 * G ^ 8 / M ^ 2) =
        1536 * (G ^ 6 / μF ^ 4) * (R ^ 2 / (M * (1 - γ) ^ 4)) +
        1536 * (G ^ 10 / μF ^ 6) * (R ^ 2 / (1 - γ) ^ 4) * (1 / M ^ 2) from by
      dsimp only [Bbad]; field_simp [hμF.ne', hG.ne', hM_pos.ne', h1γ.ne']; ring]
    have h2 := mul_le_mul_of_nonneg_left hM2_le
      (by positivity : 0 ≤ 1536 * (G ^ 10 / μF ^ 6) * (R ^ 2 / (1 - γ) ^ 4))
    linarith only [h2, (by field_simp [hμF.ne', hM_pos.ne', h1γ.ne'] :
      1536 * (G ^ 6 / μF ^ 4) * (R ^ 2 / (M * (1 - γ) ^ 4)) +
        1536 * (G ^ 10 / μF ^ 6) * (R ^ 2 / (1 - γ) ^ 4) * (1 / M) =
      (1536 * (G ^ 6 / μF ^ 4) + 1536 * (G ^ 10 / μF ^ 6)) * (R ^ 2 / (M * (1 - γ) ^ 4)))]
  have hgood_alg : 8 / μF ^ 2 * (G ^ 2 * R ^ 2 / (M * (1 - γ) ^ 4)) +
      16 / μF ^ 2 * (G ^ 6 * R ^ 2 / (μF ^ 2 * M * (1 - γ) ^ 4)) +
      16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4) =
      (8 * (G ^ 2 / μF ^ 2) + 32 * (G ^ 6 / μF ^ 4)) * (R ^ 2 / (M * (1 - γ) ^ 4)) := by
    field_simp [hμF.ne', hM_pos.ne', h1γ.ne']; ring
  have hfinal := mul_le_mul_of_nonneg_right (by linarith only [hG2_le, hG6_le] :
    (8 * (G ^ 2 / μF ^ 2) + 32 * (G ^ 6 / μF ^ 4)) +
      (1536 * (G ^ 6 / μF ^ 4) + 1536 * (G ^ 10 / μF ^ 6)) ≤ 3112 * (G ^ 10 / μF ^ 6))
    (by positivity : 0 ≤ R ^ 2 / (M * (1 - γ) ^ 4))
  rw [npgDampedSampleConst_def]
  linarith only [hgood_alg, hbad_alg, hfinal, (by ring :
    3112 * (G ^ 10 / μF ^ 6) * (R ^ 2 / (M * (1 - γ) ^ 4)) =
      3112 * G ^ 10 * R ^ 2 / μF ^ 6 / (M * (1 - γ) ^ 4))]

/-- End-to-end federated empirical instantiation of Lemma A.2
using vanishing ridge damping `reg = dampedReg G (Fintype.card ι) B`, requiring **zero** pointwise
empirical Fisher lower bound (`hFHat_low`) and working on every genuine `d ≥ 1` probability measure
space `(Ω, μ)`. -/
theorem fedEmpirical_npg_direction_sample_complexity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hd : 1 ≤ d) (hB : 0 < B)
    {G R μF γ : ℝ} (hG : 0 < G) (hμF : 0 < μF) (hγ1 : γ < 1)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} (hFTrue_herm : FTrue.IsHermitian)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    {gradTrue : EuclideanSpace ℝ (Fin d)} (hgrad : ‖gradTrue‖ ≤ G * R / (1 - γ) ^ 2)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (hunbiased_g : ∀ i b,
      ∫ ω, samplePolicyGrad γ (advHat ω i b) (sVec ω i b) ∂μ = gradTrue)
    (horth_g : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪samplePolicyGrad γ (advHat ω p₁.1 p₁.2) (sVec ω p₁.1 p₁.2) - gradTrue,
        samplePolicyGrad γ (advHat ω p₂.1 p₂.2) (sVec ω p₂.1 p₂.2) - gradTrue⟫ ∂μ = 0)
    (hunbiased_F : ∀ i b r c, ∫ ω, sampleFisherMatrix (sVec ω i b) r c ∂μ = FTrue r c)
    (horth_F : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪matVec (sampleFisherMatrix (sVec ω p₁.1 p₁.2)) (exactNpgDir FTrue gradTrue) -
          matVec FTrue (exactNpgDir FTrue gradTrue),
        matVec (sampleFisherMatrix (sVec ω p₂.1 p₂.2)) (exactNpgDir FTrue gradTrue) -
          matVec FTrue (exactNpgDir FTrue gradTrue)⟫ ∂μ = 0)
    (h4th_F : ∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ →
      ∫ ω, frobInner (sampleFisherMatrix (sVec ω p₁.1 p₁.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₂.1 p₂.2) - FTrue) *
        frobInner (sampleFisherMatrix (sVec ω p₃.1 p₃.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₄.1 p₄.2) - FTrue) ∂μ = 0) :
    let reg := dampedReg G (Fintype.card ι) B
    (∫ ω, ‖exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω) -
          exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤
        npgDampedSampleConst G R μF / ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4)) ∧
      (∀ eps' : ℝ, 0 < eps' →
        npgDampedSampleConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps') ≤ (B : ℝ) →
        ∫ ω, ‖exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω) -
          exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤ eps') := by
  classical
  intro reg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set M : ℝ := (Fintype.card ι : ℝ) * (B : ℝ)
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hB)
  have hNB_ge1 : (1 : ℝ) ≤ M :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr hB)
  have hreg_pos : 0 < reg := dampedReg_pos hG Fintype.card_pos hB
  have hμG : μF ≤ G ^ 2 := muF_le_sq_of_quadratic_bounds hd hFTrue_low
    (inner_matVec_le_of_unbiased_sampleFisherMatrix μ (hs_meas (Classical.arbitrary ι) ⟨0, hB⟩)
      (fun ω ↦ hs ω _ _) (hunbiased_F (Classical.arbitrary ι) ⟨0, hB⟩))
  set wStar := exactNpgDir FTrue gradTrue
  have hw_sq : ‖wStar‖ ^ 2 ≤ G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_exactNpgDir_le hμF
      (norm_matVec_inv_le_of_quadratic_lower_bound hFTrue_herm hμF hFTrue_low gradTrue) hgrad)
      2).trans_eq (by rw [div_pow, mul_pow, mul_pow, ← pow_mul])
  have hint_g := integrable_fedEmpiricalGrad_sub_sq μ hB hγ1 hadv_meas hadv hs_meas hs gradTrue
  have hint_Fvec := integrable_matVec_fedEmpiricalFisher_sub_sq μ hB hs_meas hs FTrue wStar
  have hint_4th := integrable_frobNormSq_fedEmpiricalFisher_sub_sq μ hB hs_meas hs FTrue
  have hg_mse := federated_grad_mse_le μ hB hγ1 hadv_meas hadv hs_meas hs hunbiased_g horth_g
  have hF_mse : ∫ ω, ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2 ∂μ ≤
      G ^ 6 * R ^ 2 / (μF ^ 2 * M * (1 - γ) ^ 4) :=
    (federated_fisher_vec_mse_le μ hB hs_meas hs (fun i b ↦ unbiased_matVec_sampleFisherMatrix μ
      (hs_meas i b) (fun ω ↦ hs ω i b) (hunbiased_F i b) wStar) horth_F).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_sq (by positivity))
        hM_pos.le).trans_eq (by field_simp [hμF.ne', hM_pos.ne', h1γ.ne']))
  have h4th_mom := federated_fisher_frob_fourth_moment_le μ hB hs_meas hs hunbiased_F h4th_F
  have hint_err := integrable_norm_exactNpgDir_sub_sq μ hreg_pos
    (measurable_fedEmpiricalFisher reg hs_meas) (fedEmpiricalFisher_isHermitian reg sVec)
    (inner_fedEmpiricalFisher_ge reg sVec) (measurable_fedEmpiricalGrad γ hadv_meas hs_meas)
    (norm_fedEmpiricalGrad_le hB hγ1 hadv hs) wStar
  set Bbad : ℝ := 2 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) + 2 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)
  have ha : Integrable (fun ω ↦
      8 / μF ^ 2 * ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 +
      16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2) μ :=
    (hint_g.const_mul _).add (hint_Fvec.const_mul _)
  have hb : Integrable (fun ω ↦
      (8 / μF ^ 2 * ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 +
        16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2) +
      16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4)) μ := ha.add (integrable_const _)
  have hc : Integrable (fun ω ↦
      ((8 / μF ^ 2 * ‖fedEmpiricalGrad γ advHat sVec ω - gradTrue‖ ^ 2 +
        16 / μF ^ 2 * ‖matVec (fedEmpiricalFisher 0 sVec ω - FTrue) wStar‖ ^ 2) +
        16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4)) +
      (16 / μF ^ 4 * Bbad) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2) μ :=
    hb.add (hint_4th.const_mul _)
  have hmono := integral_mono hint_err hc fun ω ↦
    damped_npg_pt_bound hB hG hμF hγ1 hFTrue_herm hFTrue_low hadv hs hw_sq ω
  rw [integral_add hb (hint_4th.const_mul _), integral_add ha (integrable_const _),
    integral_add (hint_g.const_mul _) (hint_Fvec.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul,
    show (∫ _ : Ω, 16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4) ∂μ) =
      16 * G ^ 6 * R ^ 2 / (μF ^ 4 * M * (1 - γ) ^ 4) by simp] at hmono
  have hrate : ∫ ω, ‖exactNpgDir (fedEmpiricalFisher reg sVec ω)
        (fedEmpiricalGrad γ advHat sVec ω) - wStar‖ ^ 2 ∂μ ≤
      npgDampedSampleConst G R μF / (M * (1 - γ) ^ 4) :=
    (hmono.trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hg_mse (by positivity))
      (mul_le_mul_of_nonneg_left hF_mse (by positivity))) le_rfl)
      (mul_le_mul_of_nonneg_left h4th_mom (by positivity)))).trans
      (damped_npg_rate_algebra hG hμF hγ1 hμG hNB_ge1)
  refine ⟨hrate, fun eps' heps hB_ge ↦ hrate.trans ?_⟩
  rw [div_le_iff₀ (mul_pos hM_pos (pow_pos h1γ 4))]
  rw [div_le_iff₀ (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos h1γ 4)) heps)]
    at hB_ge
  dsimp only [M] at *; linarith only [hB_ge, (by ring :
    (B : ℝ) * ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps') =
      eps' * ((Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4))]

end DampedSampleComplexity

end Papers.arxiv_2310_19807
