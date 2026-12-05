module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.BoundedOutputs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lipschitz Continuity and Regularity of the ADMM-DAD Decoder

Formalization of the Lipschitz perturbation bounds and continuity properties of the intermediate
and clipped ADMM-DAD decoders with respect to `Φ ∈ frameClass N n α β` and measurement `y`
(`arXiv:2303.05582v3`).

## Main declarations

- `Papers.«arxiv-2303.05582».thm_lipschitz`: Lipschitz continuity of `admmIntermediateDecoder`
  with constant `lipschitzK` (`\label{lipschitz}`).
- `Papers.«arxiv-2303.05582».norm_clipOut_sub_le`, `Papers.«arxiv-2303.05582».continuous_clipOut`:
  `1`-Lipschitz nonexpansiveness and continuity of `clipOut`.
- `Papers.«arxiv-2303.05582».cor_lipdec`, `Papers.«arxiv-2303.05582».norm_admmDecoder_sub_le`:
  batch and single-sample Lipschitz continuity of the clipped decoder (`\label{lipdec}`).
- `Papers.«arxiv-2303.05582».continuous_admmDecoder_right`,
  `Papers.«arxiv-2303.05582».continuous_admmDecoder_phi_subtype`: continuity of `admmDecoder` in
  `y` and `Φ`.

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`), Section `lipsec` (`L454–512`): `thm_lipschitz` (`\label{lipschitz}`,
Eq. (45)), `norm_clipOut_sub_le` (`L482`), and `cor_lipdec` (`\label{lipdec}`, Eq. (47)).
Uses the repaired inverse-`R` bound `qConst α ρ = (ρ * α)⁻¹` from Proposition `\ref{boundedoutput}`
(see `README.md#formalization-notes`) and bounds the affine shift perturbation
`admmTau A ρ Φ₁ Y - admmTau A ρ Φ₂ Y` within the exact `lipschitzSigma` formula of Eq. (48).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2303_05582

/-! ### 1. Operator Perturbation Estimates and Theorem `lipschitz` -/

section LipschitzIntermediate

private lemma sqrt_two_le_three_halves : √(2 : ℝ) ≤ 3 / 2 :=
  (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp <| by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma opNorm_sub_comm {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (X - Y) = opNorm (Y - X) := by rw [← opNorm_neg (Y - X), neg_sub]

private lemma opNorm_mul3_le {p q r s : ℕ} (X : Matrix (Fin p) (Fin q) ℝ)
    (Y : Matrix (Fin q) (Fin r) ℝ) (Z : Matrix (Fin r) (Fin s) ℝ) :
    opNorm (X * Y * Z) ≤ opNorm X * opNorm Y * opNorm Z :=
  (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))

private lemma opNorm_add3_le {p q : ℕ} (X Y Z : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (X + Y + Z) ≤ opNorm X + opNorm Y + opNorm Z := by
  linarith [opNorm_add_le (X + Y) Z, opNorm_add_le X Y]

private lemma opNorm_add4_le {p q : ℕ} (W X Y Z : Matrix (Fin p) (Fin q) ℝ) :
    opNorm (W + X + Y + Z) ≤ opNorm W + opNorm X + opNorm Y + opNorm Z := by
  linarith [opNorm_add_le (W + X + Y) Z, opNorm_add3_le W X Y]

private lemma frobNorm_add3_le {ι κ : Type*} [Fintype ι] [Fintype κ] (X Y Z : Matrix ι κ ℝ) :
    frobNorm (X + Y + Z) ≤ frobNorm X + frobNorm Y + frobNorm Z := by
  linarith [frobNorm_add_le (X + Y) Z, frobNorm_add_le X Y]

private lemma frobNorm_matSoftThreshold_sub_le {p q : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (X₁ X₂ : Matrix (Fin p) (Fin q) ℝ) :
    frobNorm (matSoftThreshold τ X₁ - matSoftThreshold τ X₂) ≤ frobNorm (X₁ - X₂) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [Matrix.sub_apply, matSoftThreshold_apply] using
    sq_le_sq.mpr (Real.abs_softThreshold_sub_softThreshold_le hτ (X₁ i j) (X₂ i j))

private lemma frobNorm_admmLayer1_sub_le {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ρ lam : ℝ}
    (hρ : 0 < ρ) (hlam : 0 < lam) (Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmLayer1 A ρ lam Φ₁ Y - admmLayer1 A ρ lam Φ₂ Y) ≤
      frobNorm (admmB A ρ Φ₁ Y - admmB A ρ Φ₂ Y) := by
  have hτ : 0 ≤ lam / ρ := div_nonneg hlam.le hρ.le
  rw [admmLayer1_def, admmLayer1_def, admmIPrime_mul, admmIDoublePrime_mul,
    admmIPrime_mul, admmIDoublePrime_mul]
  set B₁ := admmB A ρ Φ₁ Y; set B₂ := admmB A ρ Φ₂ Y
  have hsub : (Matrix.fromRows B₁ (0 : Matrix (Fin N) (Fin s) ℝ) +
        Matrix.fromRows (-matSoftThreshold (lam / ρ) B₁) (matSoftThreshold (lam / ρ) B₁)) -
      (Matrix.fromRows B₂ (0 : Matrix (Fin N) (Fin s) ℝ) +
        Matrix.fromRows (-matSoftThreshold (lam / ρ) B₂) (matSoftThreshold (lam / ρ) B₂)) =
      Matrix.fromRows ((B₁ - matSoftThreshold (lam / ρ) B₁) - (B₂ - matSoftThreshold (lam / ρ) B₂))
        (matSoftThreshold (lam / ρ) B₁ - matSoftThreshold (lam / ρ) B₂) := by
    ext (i | i) j <;> simp [sub_eq_add_neg]
  rw [hsub]
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_fromRows_sq, frobNorm_sq, frobNorm_sq, frobNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_; simp only [Matrix.sub_apply, matSoftThreshold_apply]
  linarith [Real.firmly_nonexpansive_softThreshold hτ (B₁ i j) (B₂ i j)]

private lemma admmR_sub_eq {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ) :
    admmR A ρ Φ₂ - admmR A ρ Φ₁ = ρ • (Φ₂ᵀ * (Φ₂ - Φ₁) + (Φ₂ - Φ₁)ᵀ * Φ₁) := by
  rw [admmR_def, admmR_def, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_sub,
    Matrix.transpose_sub, Matrix.sub_mul]; congr 1; abel

private lemma admmR_inv_sub_eq' {m n N : ℕ} {α β ρ : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ) :
    (admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹ =
      ρ • ((admmR A ρ Φ₂)⁻¹ * (Φ₂ᵀ * (Φ₂ - Φ₁) + (Φ₂ - Φ₁)ᵀ * Φ₁) * (admmR A ρ Φ₁)⁻¹) := by
  have h1det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ₁ hρ)
  have h2det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ₂ hρ)
  have hdiff : (admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹ =
      (admmR A ρ Φ₂)⁻¹ * (admmR A ρ Φ₂ - admmR A ρ Φ₁) * (admmR A ρ Φ₁)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ h2det, Matrix.one_mul,
      Matrix.mul_assoc (admmR A ρ Φ₂)⁻¹ (admmR A ρ Φ₁) _, Matrix.mul_nonsing_inv _ h1det,
      Matrix.mul_one]
  rw [hdiff, admmR_sub_eq, Matrix.mul_smul, Matrix.smul_mul]

private lemma opNorm_admmR_inv_sub_le {m n N : ℕ} {α β ρ : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ) :
    opNorm ((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) ≤
      2 * √β * qConst α ρ ^ 2 * ρ * opNorm (Φ₁ - Φ₂) := by
  have hq1 := opNorm_admmR_inv_le A hΦ₁ hρ; have hq2 := opNorm_admmR_inv_le A hΦ₂ hρ
  have hq0 : 0 ≤ qConst α ρ := (opNorm_nonneg _).trans hq1
  rw [admmR_inv_sub_eq' A hΦ₁ hΦ₂ hρ, opNorm_smul, abs_of_pos hρ]
  have hmid : opNorm (Φ₂ᵀ * (Φ₂ - Φ₁) + (Φ₂ - Φ₁)ᵀ * Φ₁) ≤ 2 * √β * opNorm (Φ₁ - Φ₂) := by
    have hb : opNorm (Φ₂ᵀ * (Φ₂ - Φ₁)) ≤ √β * opNorm (Φ₁ - Φ₂) := by
      refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_transpose, opNorm_sub_comm Φ₂ Φ₁]
      exact mul_le_mul_of_nonneg_right (opNorm_le_sqrt_of_isFrameWithBounds hΦ₂) (opNorm_nonneg _)
    have hc : opNorm ((Φ₂ - Φ₁)ᵀ * Φ₁) ≤ opNorm (Φ₁ - Φ₂) * √β := by
      refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_transpose, opNorm_sub_comm Φ₂ Φ₁]
      exact mul_le_mul_of_nonneg_left (opNorm_le_sqrt_of_isFrameWithBounds hΦ₁) (opNorm_nonneg _)
    linarith [opNorm_add_le (Φ₂ᵀ * (Φ₂ - Φ₁)) ((Φ₂ - Φ₁)ᵀ * Φ₁)]
  have hprod : opNorm ((admmR A ρ Φ₂)⁻¹ *
      (Φ₂ᵀ * (Φ₂ - Φ₁) + (Φ₂ - Φ₁)ᵀ * Φ₁) * (admmR A ρ Φ₁)⁻¹) ≤
      qConst α ρ * (2 * √β * opNorm (Φ₁ - Φ₂)) * qConst α ρ :=
    (opNorm_mul3_le _ _ _).trans <|
      mul_le_mul (mul_le_mul hq2 hmid (opNorm_nonneg _) hq0) hq1 (opNorm_nonneg _)
        (mul_nonneg hq0 (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg β))
          (opNorm_nonneg _)))
  exact (mul_le_mul_of_nonneg_left hprod hρ.le).trans_eq (by ring)

private lemma opNorm_admmW_sub_le_tight {m n N : ℕ} {α β ρ : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ) :
    opNorm (admmW A ρ Φ₁ - admmW A ρ Φ₂) ≤ 4 * √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂) := by
  have hq0 : 0 ≤ qConst α ρ := (opNorm_nonneg _).trans (opNorm_admmR_inv_le A hΦ₁ hρ)
  have hdecomp : admmW A ρ Φ₁ - admmW A ρ Φ₂ =
      ρ • ((Φ₁ - Φ₂) * ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ)) + ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₁ - Φ₂)ᵀ) +
      admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ)) +
      (ρ • (Φ₂ * (admmR A ρ Φ₂)⁻¹)) * (Φ₂ - Φ₁)ᵀ * admmW A ρ Φ₁ := by
    have hstep1 : admmW A ρ Φ₁ - admmW A ρ Φ₂ =
        ρ • ((Φ₁ - Φ₂) * ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ)) +
        ρ • (Φ₂ * (((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * Φ₁ᵀ)) +
        ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₁ - Φ₂)ᵀ) := by
      rw [admmW_def, admmW_def, ← smul_sub, ← smul_add, ← smul_add]
      congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_assoc]
      abel
    rw [hstep1, admmR_inv_sub_eq' A hΦ₁ hΦ₂ hρ]
    have hmid : ρ • (Φ₂ * (ρ • ((admmR A ρ Φ₂)⁻¹ *
          (Φ₂ᵀ * (Φ₂ - Φ₁) + (Φ₂ - Φ₁)ᵀ * Φ₁) * (admmR A ρ Φ₁)⁻¹) * Φ₁ᵀ)) =
        admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ)) +
        (ρ • (Φ₂ * (admmR A ρ Φ₂)⁻¹)) * (Φ₂ - Φ₁)ᵀ * admmW A ρ Φ₁ := by
      rw [admmW_def, admmW_def]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        Matrix.mul_assoc]
    rw [hmid]; abel
  have hρ_sqrt : ρ * √(qConst α ρ / ρ) = √(ρ * qConst α ρ) := by
    refine (sq_eq_sq₀ (mul_nonneg hρ.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hq0 hρ.le), Real.sq_sqrt (mul_nonneg hρ.le hq0)]
    field_simp [hρ.ne']
  have hB1 : opNorm (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ)) ≤ √(ρ * qConst α ρ) := by
    rw [opNorm_smul, abs_of_pos hρ, ← hρ_sqrt]
    exact mul_le_mul_of_nonneg_left (opNorm_admmR_inv_mul_phi_transpose_le A hΦ₁ hρ) hρ.le
  have hB2 : opNorm (ρ • (Φ₂ * (admmR A ρ Φ₂)⁻¹)) ≤ √(ρ * qConst α ρ) := by
    rw [opNorm_smul, abs_of_pos hρ, ← hρ_sqrt]
    exact mul_le_mul_of_nonneg_left (opNorm_phi_mul_admmR_inv_le A hΦ₂ hρ) hρ.le
  have hT1 : opNorm (ρ • ((Φ₁ - Φ₂) * ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ))) ≤
      √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂) := by
    rw [← Matrix.mul_smul]
    exact (opNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hB1 (opNorm_nonneg _)).trans_eq (mul_comm _ _))
  have hT2 : opNorm (ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₁ - Φ₂)ᵀ)) ≤
      √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂) := by
    rw [← Matrix.smul_mul]
    refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_transpose]
    exact mul_le_mul_of_nonneg_right hB2 (opNorm_nonneg _)
  have hT3 : opNorm (admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ))) ≤
      √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂) := by
    refine (opNorm_mul3_le _ _ _).trans ?_; rw [opNorm_sub_comm Φ₂ Φ₁]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (opNorm_admmW_le_one A hΦ₂ hρ) (opNorm_nonneg _))
      hB1 (opNorm_nonneg _) (mul_nonneg zero_le_one (opNorm_nonneg _))).trans_eq (by ring)
  have hT4 : opNorm ((ρ • (Φ₂ * (admmR A ρ Φ₂)⁻¹)) * (Φ₂ - Φ₁)ᵀ * admmW A ρ Φ₁) ≤
      √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂) := by
    refine (opNorm_mul3_le _ _ _).trans ?_; rw [opNorm_transpose, opNorm_sub_comm Φ₂ Φ₁]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hB2 (opNorm_nonneg _))
      (opNorm_admmW_le_one A hΦ₁ hρ) (opNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _))).trans_eq (by ring)
  rw [hdecomp]; exact (opNorm_add4_le _ _ _ _).trans (by linarith)

private lemma frobNorm_admmB_sub_le_tight {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmB A ρ Φ₁ Y - admmB A ρ Φ₂ Y) ≤
      3 * qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) := by
  have hq1 := opNorm_admmR_inv_le A hΦ₁ hρ
  have hq0 : 0 ≤ qConst α ρ := (opNorm_nonneg _).trans hq1
  have hdecomp : admmB A ρ Φ₁ Y - admmB A ρ Φ₂ Y =
      ((Φ₁ - Φ₂) * (admmR A ρ Φ₁)⁻¹ + admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (admmR A ρ Φ₁)⁻¹ +
        ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₂ - Φ₁)ᵀ * (Φ₁ * (admmR A ρ Φ₁)⁻¹))) * (Aᵀ * Y) := by
    rw [admmB_def, admmB_def, admmTau_def, admmTau_def]
    have hfactor : Φ₁ * ((admmR A ρ Φ₁)⁻¹ * Aᵀ * Y) - Φ₂ * ((admmR A ρ Φ₂)⁻¹ * Aᵀ * Y) =
        ((Φ₁ - Φ₂) * (admmR A ρ Φ₁)⁻¹ + Φ₂ * ((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹)) * (Aᵀ * Y) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
    rw [hfactor, admmR_inv_sub_eq' A hΦ₁ hΦ₂ hρ]
    congr 1; rw [admmW_def]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      Matrix.mul_assoc]; abel
  have hT1 : opNorm ((Φ₁ - Φ₂) * (admmR A ρ Φ₁)⁻¹) ≤ qConst α ρ * opNorm (Φ₁ - Φ₂) :=
    (opNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hq1 (opNorm_nonneg _)).trans_eq (mul_comm _ _))
  have hT2 : opNorm (admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (admmR A ρ Φ₁)⁻¹) ≤
      qConst α ρ * opNorm (Φ₁ - Φ₂) := by
    refine (opNorm_mul3_le _ _ _).trans ?_; rw [opNorm_sub_comm Φ₂ Φ₁]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (opNorm_admmW_le_one A hΦ₂ hρ) (opNorm_nonneg _))
      hq1 (opNorm_nonneg _) (mul_nonneg zero_le_one (opNorm_nonneg _))).trans_eq (by ring)
  have hT3 : opNorm (ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₂ - Φ₁)ᵀ * (Φ₁ * (admmR A ρ Φ₁)⁻¹))) ≤
      qConst α ρ * opNorm (Φ₁ - Φ₂) := by
    rw [opNorm_smul, abs_of_pos hρ]
    have hP1 := opNorm_phi_mul_admmR_inv_le A hΦ₁ hρ
    have hP2 := opNorm_phi_mul_admmR_inv_le A hΦ₂ hρ
    have hsq : ρ * (√(qConst α ρ / ρ) * opNorm (Φ₁ - Φ₂) * √(qConst α ρ / ρ)) =
        qConst α ρ * opNorm (Φ₁ - Φ₂) := by
      calc ρ * (√(qConst α ρ / ρ) * opNorm (Φ₁ - Φ₂) * √(qConst α ρ / ρ))
          = ρ * (√(qConst α ρ / ρ) * √(qConst α ρ / ρ)) * opNorm (Φ₁ - Φ₂) := by ring
        _ = ρ * (qConst α ρ / ρ) * opNorm (Φ₁ - Φ₂) := by
            rw [Real.mul_self_sqrt (div_nonneg hq0 hρ.le)]
        _ = qConst α ρ * opNorm (Φ₁ - Φ₂) := by field_simp [hρ.ne']
    rw [← hsq]
    refine mul_le_mul_of_nonneg_left ((opNorm_mul3_le _ _ _).trans ?_) hρ.le
    rw [opNorm_transpose, opNorm_sub_comm Φ₂ Φ₁]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hP2 (opNorm_nonneg _)) hP1
      (opNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _))
  have hsum : opNorm ((Φ₁ - Φ₂) * (admmR A ρ Φ₁)⁻¹ + admmW A ρ Φ₂ * (Φ₂ - Φ₁) * (admmR A ρ Φ₁)⁻¹ +
      ρ • ((Φ₂ * (admmR A ρ Φ₂)⁻¹) * (Φ₂ - Φ₁)ᵀ * (Φ₁ * (admmR A ρ Φ₁)⁻¹))) ≤
      3 * qConst α ρ * opNorm (Φ₁ - Φ₂) := (opNorm_add3_le _ _ _).trans (by linarith)
  rw [hdecomp]
  have hAY : frobNorm (Aᵀ * Y) ≤ opNorm A * frobNorm Y := by
    simpa only [opNorm_transpose] using frobNorm_mul_le_opNorm_mul_frobNorm Aᵀ Y
  exact (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
    ((mul_le_mul hsum hAY (frobNorm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hq0) (opNorm_nonneg _))).trans_eq (by ring))

private lemma admmLambda_sub_eq {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ) :
    admmLambda A ρ Φ₁ - admmLambda A ρ Φ₂ =
      Matrix.fromCols (-(admmW A ρ Φ₁ - admmW A ρ Φ₂)) (admmW A ρ Φ₁ - admmW A ρ Φ₂) := by
  rw [admmLambda_def, admmLambda_def]; ext i (j | j) <;> simp

private lemma admmTheta_sub_eq {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ) :
    admmTheta A ρ Φ₁ - admmTheta A ρ Φ₂ =
      Matrix.fromCols (-(admmW A ρ Φ₁ - admmW A ρ Φ₂)) (admmW A ρ Φ₁ - admmW A ρ Φ₂) := by
  rw [admmTheta_def, admmTheta_def]; ext i (j | j) <;> simp

private lemma frobNorm_admmLayerStep_sub_le {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂)
    (hρ : 0 < ρ) (hlam : 0 < lam) (Y : Matrix (Fin m) (Fin s) ℝ)
    (V₁ V₂ : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (admmLayerStep A ρ lam Φ₁ Y V₁ - admmLayerStep A ρ lam Φ₂ Y V₂) ≤
      (19 / 4 : ℝ) * frobNorm (V₁ - V₂) +
        15 * √(ρ * qConst α ρ) * frobNorm V₂ * opNorm (Φ₁ - Φ₂) +
        (15 / 2 : ℝ) * qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) := by
  have hτ : 0 ≤ lam / ρ := div_nonneg hlam.le hρ.le
  set B₁ := admmB A ρ Φ₁ Y; set B₂ := admmB A ρ Φ₂ Y
  set S₁ := matSoftThreshold (lam / ρ) (admmTheta A ρ Φ₁ * V₁ + B₁)
  set S₂ := matSoftThreshold (lam / ρ) (admmTheta A ρ Φ₂ * V₂ + B₂)
  have hstep_sub : admmLayerStep A ρ lam Φ₁ Y V₁ - admmLayerStep A ρ lam Φ₂ Y V₂ =
      Matrix.fromRows (admmLambda A ρ Φ₁ * V₁ - admmLambda A ρ Φ₂ * V₂)
        (0 : Matrix (Fin N) (Fin s) ℝ) +
      Matrix.fromRows (B₁ - B₂) (0 : Matrix (Fin N) (Fin s) ℝ) +
      Matrix.fromRows (-(S₁ - S₂)) (S₁ - S₂) := by
    rw [admmLayerStep_def, admmLayerStep_def, admmThetaTilde_def, admmThetaTilde_def,
      Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.zero_mul,
      admmIPrime_mul, admmIPrime_mul, admmIDoublePrime_mul, admmIDoublePrime_mul]
    ext (i | i) j
    · simp [B₁, B₂, S₁, S₂]; ring
    · simp [B₁, B₂, S₁, S₂]
  rw [hstep_sub]
  have htri := frobNorm_add3_le
    (Matrix.fromRows (admmLambda A ρ Φ₁ * V₁ - admmLambda A ρ Φ₂ * V₂)
      (0 : Matrix (Fin N) (Fin s) ℝ))
    (Matrix.fromRows (B₁ - B₂) (0 : Matrix (Fin N) (Fin s) ℝ))
    (Matrix.fromRows (-(S₁ - S₂)) (S₁ - S₂))
  rw [frobNorm_fromRows_zero_right, frobNorm_fromRows_zero_right,
    frobNorm_fromRows_neg_self] at htri
  have hLam_split : admmLambda A ρ Φ₁ * V₁ - admmLambda A ρ Φ₂ * V₂ =
      admmLambda A ρ Φ₁ * (V₁ - V₂) + (admmLambda A ρ Φ₁ - admmLambda A ρ Φ₂) * V₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hTh_split : admmTheta A ρ Φ₁ * V₁ - admmTheta A ρ Φ₂ * V₂ =
      admmTheta A ρ Φ₁ * (V₁ - V₂) + (admmTheta A ρ Φ₁ - admmTheta A ρ Φ₂) * V₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hWdiff := opNorm_admmW_sub_le_tight A hΦ₁ hΦ₂ hρ
  have hBdiff := frobNorm_admmB_sub_le_tight A hΦ₁ hΦ₂ hρ Y
  have hW2 : √2 * opNorm (admmW A ρ Φ₁ - admmW A ρ Φ₂) * frobNorm V₂ ≤
      (3 / 2 : ℝ) * (4 * √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂)) * frobNorm V₂ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul sqrt_two_le_three_halves hWdiff (opNorm_nonneg _) (by norm_num))
      (frobNorm_nonneg V₂)
  have hLam_bd : frobNorm (admmLambda A ρ Φ₁ * V₁ - admmLambda A ρ Φ₂ * V₂) ≤
      frobNorm (V₁ - V₂) +
        (3 / 2 : ℝ) * (4 * √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂)) * frobNorm V₂ := by
    rw [hLam_split]
    have h1 := frobNorm_add_le (admmLambda A ρ Φ₁ * (V₁ - V₂))
      ((admmLambda A ρ Φ₁ - admmLambda A ρ Φ₂) * V₂)
    have h3 : frobNorm ((admmLambda A ρ Φ₁ - admmLambda A ρ Φ₂) * V₂) ≤
        √2 * opNorm (admmW A ρ Φ₁ - admmW A ρ Φ₂) * frobNorm V₂ := by
      rw [admmLambda_sub_eq]; exact frobNorm_fromCols_neg_self_mul_le _ V₂
    linarith [frobNorm_admmLambda_mul_le A hΦ₁ hρ (V₁ - V₂)]
  have hS_bd : frobNorm (S₁ - S₂) ≤ (5 / 2 : ℝ) * frobNorm (V₁ - V₂) +
      (3 / 2 : ℝ) * (4 * √(ρ * qConst α ρ) * opNorm (Φ₁ - Φ₂)) * frobNorm V₂ +
      frobNorm (B₁ - B₂) := by
    have h1 : frobNorm (S₁ - S₂) ≤
        frobNorm ((admmTheta A ρ Φ₁ * V₁ - admmTheta A ρ Φ₂ * V₂) + (B₁ - B₂)) := by
      have heq : (admmTheta A ρ Φ₁ * V₁ + B₁) - (admmTheta A ρ Φ₂ * V₂ + B₂) =
          (admmTheta A ρ Φ₁ * V₁ - admmTheta A ρ Φ₂ * V₂) + (B₁ - B₂) := by abel
      rw [← heq]; exact frobNorm_matSoftThreshold_sub_le hτ _ _
    have h2 := frobNorm_add_le (admmTheta A ρ Φ₁ * V₁ - admmTheta A ρ Φ₂ * V₂) (B₁ - B₂)
    rw [hTh_split] at h1 h2
    have hc : frobNorm ((admmTheta A ρ Φ₁ - admmTheta A ρ Φ₂) * V₂) ≤
        √2 * opNorm (admmW A ρ Φ₁ - admmW A ρ Φ₂) * frobNorm V₂ := by
      rw [admmTheta_sub_eq]; exact frobNorm_fromCols_neg_self_mul_le _ V₂
    linarith [frobNorm_add_le (admmTheta A ρ Φ₁ * (V₁ - V₂))
      ((admmTheta A ρ Φ₁ - admmTheta A ρ Φ₂) * V₂), frobNorm_admmTheta_mul_le A hΦ₁ hρ (V₁ - V₂)]
  nlinarith [sqrt_two_le_three_halves, frobNorm_nonneg (S₁ - S₂)]

private lemma sqrt_rho_q_mul_sqrt_q_div_rho {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    √(ρ * qConst α ρ) * √(qConst α ρ / ρ) = qConst α ρ := by
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  rw [← Real.sqrt_mul (mul_nonneg hρ.le hq0),
    show ρ * qConst α ρ * (qConst α ρ / ρ) = qConst α ρ ^ 2 by field_simp [hρ.ne'],
    Real.sqrt_sq hq0]

private lemma frobNorm_admmIntermediateDecoder_sub_le_core {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂)
    (hρ : 0 < ρ) (hlam : 0 < lam) (Y : Matrix (Fin m) (Fin s) ℝ) :
    ∀ L : ℕ, 2 ≤ L →
      frobNorm (admmIntermediateDecoder A ρ lam Φ₁ L Y -
          admmIntermediateDecoder A ρ lam Φ₂ L Y) ≤
        (∑ k ∈ Finset.Icc 2 L, gConst α β ρ ^ (L - k) *
          (72 * qConst α ρ * opNorm A * frobNorm Y *
            ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i)) * opNorm (Φ₁ - Φ₂) := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ₁ with ⟨hα, hαβ, _⟩
  have hG9 : 9 ≤ gConst α β ρ := gConst_ge_nine hα hαβ hρ
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  have hprod_sqrt := sqrt_rho_q_mul_sqrt_q_div_rho hα hρ
  set M := qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂)
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg hq0 (opNorm_nonneg A))
    (frobNorm_nonneg Y)) (opNorm_nonneg _)
  have hV2_term : ∀ k : ℕ, 1 ≤ k →
      15 * √(ρ * qConst α ρ) * frobNorm (admmIntermediateDecoder A ρ lam Φ₂ k Y) *
          opNorm (Φ₁ - Φ₂) ≤
        (75 / 2 : ℝ) * M * ∑ i ∈ Finset.range k, gConst α β ρ ^ i := fun k hk ↦ by
    have hV2 := frobNorm_admmIntermediateDecoder_le_tight A hΦ₂ hρ hlam Y k hk
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) (Real.sqrt_nonneg _)))
      (opNorm_nonneg _)).trans_eq ?_
    dsimp only [M]; set S := ∑ i ∈ Finset.range k, gConst α β ρ ^ i
    calc 15 * √(ρ * qConst α ρ) *
          ((5 / 2 : ℝ) * √(qConst α ρ / ρ) * opNorm A * frobNorm Y * S) * opNorm (Φ₁ - Φ₂)
        = (75 / 2 : ℝ) * (√(ρ * qConst α ρ) * √(qConst α ρ / ρ)) *
            opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) * S := by ring
      _ = (75 / 2 : ℝ) * (qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂)) * S := by
          rw [hprod_sqrt]; ring
  intro L hL; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hL
  induction r with
  | zero =>
    have hlhs : admmIntermediateDecoder A ρ lam Φ₁ (0 + 2) Y -
        admmIntermediateDecoder A ρ lam Φ₂ (0 + 2) Y =
        admmLayerStep A ρ lam Φ₁ Y (admmIntermediateDecoder A ρ lam Φ₁ 1 Y) -
          admmLayerStep A ρ lam Φ₂ Y (admmIntermediateDecoder A ρ lam Φ₂ 1 Y) :=
      congrArg₂ (· - ·) (admmIntermediateDecoder_succ_succ A ρ lam Φ₁ 0 Y)
        (admmIntermediateDecoder_succ_succ A ρ lam Φ₂ 0 Y)
    have hrhs : (∑ k ∈ Finset.Icc 2 (0 + 2), gConst α β ρ ^ (0 + 2 - k) *
        (72 * qConst α ρ * opNorm A * frobNorm Y *
          ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i)) * opNorm (Φ₁ - Φ₂) = 72 * M := by
      simp [M]; ring
    rw [hlhs, hrhs]
    have hL1 : frobNorm (admmIntermediateDecoder A ρ lam Φ₁ 1 Y -
        admmIntermediateDecoder A ρ lam Φ₂ 1 Y) ≤ 3 * M := by
      rw [admmIntermediateDecoder_one, admmIntermediateDecoder_one]
      exact (frobNorm_admmLayer1_sub_le A hρ hlam Φ₁ Φ₂ Y).trans
        (by simpa [M, mul_assoc] using frobNorm_admmB_sub_le_tight A hΦ₁ hΦ₂ hρ Y)
    have hstep := frobNorm_admmLayerStep_sub_le A hΦ₁ hΦ₂ hρ hlam Y
      (admmIntermediateDecoder A ρ lam Φ₁ 1 Y) (admmIntermediateDecoder A ρ lam Φ₂ 1 Y)
    have ht2 := hV2_term 1 le_rfl
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at ht2
    have ht3 : (15 / 2 : ℝ) * qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) =
        (15 / 2 : ℝ) * M := by dsimp only [M]; ring
    linarith
  | succ r ih =>
    set L' := r + 2
    have hstep := frobNorm_admmLayerStep_sub_le A hΦ₁ hΦ₂ hρ hlam Y
      (admmIntermediateDecoder A ρ lam Φ₁ L' Y) (admmIntermediateDecoder A ρ lam Φ₂ L' Y)
    set S := ∑ i ∈ Finset.range L', gConst α β ρ ^ i
    have hS1 : 1 ≤ S := by
      have h0 : 0 ∈ Finset.range L' := Finset.mem_range.mpr (by omega)
      simpa using Finset.single_le_sum (f := fun i ↦ gConst α β ρ ^ i)
        (fun _ _ ↦ pow_nonneg (by linarith) _) h0
    have hterm2 := hV2_term L' (by omega)
    have hterm3 : (15 / 2 : ℝ) * qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) ≤
        (15 / 2 : ℝ) * M * S := by
      have heq : (15 / 2 : ℝ) * qConst α ρ * opNorm A * frobNorm Y * opNorm (Φ₁ - Φ₂) =
          (15 / 2 : ℝ) * M * 1 := by dsimp only [M]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left hS1 (by linarith)
    have hdec_eq : admmIntermediateDecoder A ρ lam Φ₁ (r + 1 + 2) Y -
        admmIntermediateDecoder A ρ lam Φ₂ (r + 1 + 2) Y =
        admmLayerStep A ρ lam Φ₁ Y (admmIntermediateDecoder A ρ lam Φ₁ L' Y) -
          admmLayerStep A ρ lam Φ₂ Y (admmIntermediateDecoder A ρ lam Φ₂ L' Y) :=
      congrArg₂ (· - ·) (admmIntermediateDecoder_succ_succ A ρ lam Φ₁ (r + 1) Y)
        (admmIntermediateDecoder_succ_succ A ρ lam Φ₂ (r + 1) Y)
    rw [hdec_eq]
    have hIcc : Finset.Icc 2 (r + 1 + 2) = insert (L' + 1) (Finset.Icc 2 L') := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_split : (∑ k ∈ Finset.Icc 2 (r + 1 + 2), gConst α β ρ ^ (r + 1 + 2 - k) *
        (72 * qConst α ρ * opNorm A * frobNorm Y *
          ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i)) =
        72 * qConst α ρ * opNorm A * frobNorm Y * S +
          gConst α β ρ * ∑ k ∈ Finset.Icc 2 L', gConst α β ρ ^ (L' - k) *
            (72 * qConst α ρ * opNorm A * frobNorm Y *
              ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i) := by
      rw [hIcc, Finset.sum_insert (by simp : L' + 1 ∉ Finset.Icc 2 L')]
      have hhead : r + 1 + 2 - (L' + 1) = 0 := by omega
      rw [hhead, pow_zero, one_mul, show L' + 1 - 1 = L' by omega]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ L' := (Finset.mem_Icc.mp hk).2
      rw [show r + 1 + 2 - k = (L' - k) + 1 by omega, pow_succ']; ring
    rw [hsum_split, add_mul]
    have hih_prev := ih (Nat.le_add_left 2 r)
    have hV12_0 := frobNorm_nonneg
      (admmIntermediateDecoder A ρ lam Φ₁ L' Y - admmIntermediateDecoder A ρ lam Φ₂ L' Y)
    rw [show 72 * qConst α ρ * opNorm A * frobNorm Y * S * opNorm (Φ₁ - Φ₂) = 72 * M * S by
      dsimp only [M]; ring]
    have hG_mul := (mul_le_mul_of_nonneg_right (by linarith : (19 / 4 : ℝ) ≤ gConst α β ρ)
      hV12_0).trans (mul_le_mul_of_nonneg_left hih_prev (by linarith))
    linarith [mul_nonneg hM0 (by linarith : 0 ≤ S)]

/-- Nonnegativity of `lipschitzK A ρ α β L Y` for valid frame bounds `0 < α ≤ β` and `0 < ρ`. -/
theorem lipschitzK_nonneg {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ρ α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (L : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    0 ≤ lipschitzK A ρ α β L Y := by
  rw [lipschitzK_def]
  have hβ0 : 0 ≤ β := hα.le.trans hαβ
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  have hG0 : 0 ≤ gConst α β ρ := by linarith [gConst_ge_nine hα hαβ hρ]
  refine add_nonneg (mul_nonneg hq0 (pow_nonneg hG0 L)) (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (pow_nonneg hG0 _) (add_nonneg (mul_nonneg hq0 hG0) ?_)
  have h1 : 0 ≤ 1 + β * qConst α ρ * ρ := by positivity
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hG0 _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) hβ0) (sq_nonneg _)) hρ.le) h1) (opNorm_nonneg A)) (frobNorm_nonneg Y)) hS0

/-- Nonnegativity of `lipschitzSigma A ρ α β L Y` for valid frame bounds `0 < α ≤ β` and `0 < ρ`. -/
theorem lipschitzSigma_nonneg {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ρ α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) (L : ℕ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    0 ≤ lipschitzSigma A ρ α β L Y := by
  rw [lipschitzSigma_def]
  have hβ0 : 0 ≤ β := hα.le.trans hαβ
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  have h1 : 0 ≤ 1 + 2 * β * qConst α ρ * ρ := by positivity
  have hS0 : 0 ≤ ∑ k ∈ Finset.range L, 3 ^ k * (1 + 2 * β * qConst α ρ * ρ) ^ k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg h1 k)
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0) hρ.le)
    (Real.sqrt_nonneg β)) (add_nonneg (lipschitzK_nonneg A hα hαβ hρ L Y) ?_)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (opNorm_nonneg A)) (frobNorm_nonneg Y)) hq0) h1) hS0

/-- Lipschitz continuity of the `L`-layer intermediate decoder `admmIntermediateDecoder` with
respect to the analysis operator `Φ ∈ frameClass N n α β` (Theorem `\ref{lipschitz}`, Eq. (45)). -/
theorem thm_lipschitz {m n N s : ℕ} {α β ρ lam : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂)
    (hρ : 0 < ρ) (hlam : 0 < lam) (L : ℕ) (hL : 2 ≤ L) (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmIntermediateDecoder A ρ lam Φ₁ L Y -
        admmIntermediateDecoder A ρ lam Φ₂ L Y) ≤
      lipschitzK A ρ α β L Y * opNorm (Φ₁ - Φ₂) := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ₁ with ⟨hα, hαβ, _⟩
  have hG9 : 9 ≤ gConst α β ρ := gConst_ge_nine hα hαβ hρ
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  have hr1 : 1 ≤ β * qConst α ρ * ρ := by
    rw [qConst_def, show β * (ρ * α)⁻¹ * ρ = β / α by field_simp [hρ.ne', hα.ne'], one_le_div hα]
    exact hαβ
  have h72 : 72 * qConst α ρ ≤ 36 * β * qConst α ρ ^ 2 * ρ * (1 + β * qConst α ρ * ρ) := by
    have h1 : 36 * β * qConst α ρ ^ 2 * ρ * (1 + β * qConst α ρ * ρ) =
        36 * qConst α ρ * ((β * qConst α ρ * ρ) * (1 + β * qConst α ρ * ρ)) := by ring
    have h2 : 2 ≤ (β * qConst α ρ * ρ) * (1 + β * qConst α ρ * ρ) := by nlinarith
    rw [h1]; nlinarith
  refine (frobNorm_admmIntermediateDecoder_sub_le_core A hΦ₁ hΦ₂ hρ hlam Y L hL).trans <|
    mul_le_mul_of_nonneg_right ?_ (opNorm_nonneg _)
  rw [lipschitzK_def]
  have hlead : 0 ≤ qConst α ρ * gConst α β ρ ^ L := mul_nonneg hq0 (pow_nonneg (by linarith) _)
  have hsum : (∑ k ∈ Finset.Icc 2 L, gConst α β ρ ^ (L - k) *
      (72 * qConst α ρ * opNorm A * frobNorm Y *
        ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i)) ≤
      ∑ k ∈ Finset.Icc 2 L, gConst α β ρ ^ (L - k) *
        (qConst α ρ * gConst α β ρ +
          36 * β * qConst α ρ ^ 2 * ρ * (1 + β * qConst α ρ * ρ) * opNorm A * frobNorm Y *
            ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
    have hqG0 : 0 ≤ qConst α ρ * gConst α β ρ := mul_nonneg hq0 (by linarith)
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (k - 1), gConst α β ρ ^ i :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
    have hAY0 : 0 ≤ opNorm A * frobNorm Y := mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg Y)
    linarith [mul_le_mul_of_nonneg_right h72 (mul_nonneg hAY0 hS0)]
  linarith

end LipschitzIntermediate

/-! ### 2. Clipping Nonexpansiveness, Corollary `lipdec`, and Decoder Continuity -/

section ClippedDecoder

/-- Nonexpansiveness (`1`-Lipschitz property) of the Euclidean ball clipping operator
`clipOut B_out` for `0 < B_out` (Eq. (24), `L482`). -/
theorem norm_clipOut_sub_le {n : ℕ} {B_out : ℝ} (hB : 0 < B_out)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖clipOut B_out x - clipOut B_out y‖ ≤ ‖x - y‖ := by
  have haux : ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ B_out → B_out < ‖v‖ →
      ‖u - (B_out / ‖v‖) • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := fun u v hu hv ↦ by
    have hv0 : 0 < ‖v‖ := hB.trans hv; set t := B_out / ‖v‖
    have ht0 : 0 < t := div_pos hB hv0; have ht1 : t < 1 := (div_lt_one hv0).mpr hv
    have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have htv : t * ‖v‖ = B_out := div_mul_cancel₀ B_out hv0.ne'
    have hdiff : ‖u - v‖ ^ 2 - ‖u - t • v‖ ^ 2 =
        (1 - t) * ((1 + t) * ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        inner_smul_right]; ring
    have hpos : 0 ≤ (1 + t) * ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ := by
      have h1 : (1 + t) * ‖v‖ ^ 2 = ‖v‖ * (‖v‖ + B_out) := by
        calc (1 + t) * ‖v‖ ^ 2 = ‖v‖ * (‖v‖ + t * ‖v‖) := by ring
          _ = ‖v‖ * (‖v‖ + B_out) := by rw [htv]
      rw [h1]; nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hpos]
  rw [clipOut_def, clipOut_def]; split_ifs with hx hy hy
  · exact le_rfl
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (haux x y hx (not_le.mp hy))
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (haux y x hy (not_le.mp hx))
  · have hxgt : B_out < ‖x‖ := not_le.mp hx; have hygt : B_out < ‖y‖ := not_le.mp hy
    have hx0 : 0 < ‖x‖ := hB.trans hxgt; have hy0 : 0 < ‖y‖ := hB.trans hygt
    set tx := B_out / ‖x‖; set ty := B_out / ‖y‖
    have htx0 : 0 < tx := div_pos hB hx0; have hty0 : 0 < ty := div_pos hB hy0
    have htxv : tx * ‖x‖ = B_out := div_mul_cancel₀ B_out hx0.ne'
    have htyv : ty * ‖y‖ = B_out := div_mul_cancel₀ B_out hy0.ne'
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos htx0, abs_of_pos hty0, htxv, htyv, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have htxty : 0 < 1 - tx * ty := by
      nlinarith [(div_lt_one hx0).mpr hxgt, (div_lt_one hy0).mpr hygt]
    have hmul : tx * ty * (‖x‖ * ‖y‖) = B_out ^ 2 := by
      calc tx * ty * (‖x‖ * ‖y‖) = (tx * ‖x‖) * (ty * ‖y‖) := by ring
        _ = B_out ^ 2 := by rw [htxv, htyv]; ring
    have hinner : 2 * (1 - tx * ty) * ⟪x, y⟫_ℝ ≤ 2 * (‖x‖ * ‖y‖ - B_out ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 2 * (1 - tx * ty))]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Continuity of the Euclidean ball clipping operator `clipOut B_out` for `0 < B_out`. -/
theorem continuous_clipOut {n : ℕ} {B_out : ℝ} (hB : 0 < B_out) :
    Continuous (clipOut B_out : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_clipOut_sub_le hB x y

private lemma frobNorm_clipOutMat_sub_le {n s : ℕ} {B_out : ℝ} (hB : 0 < B_out)
    (X Y : Matrix (Fin n) (Fin s) ℝ) :
    frobNorm (clipOutMat B_out X - clipOutMat B_out Y) ≤ frobNorm (X - Y) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq, frobNorm_sq_eq_sum_col_norm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hl : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (clipOutMat B_out X -
      clipOutMat B_out Y) i j) =
      clipOut B_out ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i j)) -
        clipOut B_out ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ Y i j)) := by
    rw [← clipOutMat_col, ← clipOutMat_col]; ext i; simp [Matrix.sub_apply]
  have hr : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (X - Y) i j) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i j) -
        (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ Y i j) := by ext i; simp [Matrix.sub_apply]
  rw [hl, hr]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipOut_sub_le hB _ _) 2

private lemma frobNorm_admmCPhi_mul_le {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (admmCPhi A ρ Φ * V) ≤ 2 * qConst α ρ * ρ * √β * frobNorm V := by
  rw [admmCPhi_def]
  have h1 := frobNorm_fromCols_neg_self_mul_le (ρ • ((admmR A ρ Φ)⁻¹ * Φᵀ)) V
  have hM : opNorm (ρ • ((admmR A ρ Φ)⁻¹ * Φᵀ)) ≤ qConst α ρ * ρ * √β := by
    rw [opNorm_smul, abs_of_pos hρ]
    have hq := opNorm_admmR_inv_le A hΦ hρ; have hφ := opNorm_le_sqrt_of_isFrameWithBounds hΦ
    have hmul : opNorm ((admmR A ρ Φ)⁻¹ * Φᵀ) ≤ qConst α ρ * √β :=
      (opNorm_mul_le _ _).trans <| by
        rw [opNorm_transpose]; exact mul_le_mul hq hφ (opNorm_nonneg _) ((opNorm_nonneg _).trans hq)
    exact (mul_le_mul_of_nonneg_left hmul hρ.le).trans_eq (by ring)
  have hsqrt2 : √(2 : ℝ) ≤ 2 := by linarith [sqrt_two_le_three_halves]
  have h2 := mul_le_mul hsqrt2 hM (opNorm_nonneg _) (by norm_num)
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg V)).trans_eq (by ring))

private lemma frobNorm_admmCPhi_sub_mul_le {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm ((admmCPhi A ρ Φ₁ - admmCPhi A ρ Φ₂) * V) ≤
      (3 / 2 : ℝ) * qConst α ρ * ρ * (1 + 2 * β * qConst α ρ * ρ) *
        opNorm (Φ₂ - Φ₁) * frobNorm V := by
  have hCsub : admmCPhi A ρ Φ₁ - admmCPhi A ρ Φ₂ =
      Matrix.fromCols (-(ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ - (admmR A ρ Φ₂)⁻¹ * Φ₂ᵀ)))
        (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ - (admmR A ρ Φ₂)⁻¹ * Φ₂ᵀ)) := by
    rw [admmCPhi_def, admmCPhi_def]; ext i (j | j) <;> simp <;> ring
  rw [hCsub]
  have h1 := frobNorm_fromCols_neg_self_mul_le
    (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ - (admmR A ρ Φ₂)⁻¹ * Φ₂ᵀ)) V
  have hsplit : (admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ - (admmR A ρ Φ₂)⁻¹ * Φ₂ᵀ =
      (admmR A ρ Φ₁)⁻¹ * (Φ₁ - Φ₂)ᵀ + ((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * Φ₂ᵀ := by
    rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hq1 := opNorm_admmR_inv_le A hΦ₁ hρ; have hφ2 := opNorm_le_sqrt_of_isFrameWithBounds hΦ₂
  have hβ0 : 0 ≤ β := by
    rcases isFrameWithBounds_iff_mulVec.mp hΦ₁ with ⟨hα, hαβ, _⟩; exact hα.le.trans hαβ
  have hM : opNorm (ρ • ((admmR A ρ Φ₁)⁻¹ * Φ₁ᵀ - (admmR A ρ Φ₂)⁻¹ * Φ₂ᵀ)) ≤
      qConst α ρ * ρ * (1 + 2 * β * qConst α ρ * ρ) * opNorm (Φ₂ - Φ₁) := by
    rw [opNorm_smul, abs_of_pos hρ, hsplit]
    have ha := opNorm_add_le
      ((admmR A ρ Φ₁)⁻¹ * (Φ₁ - Φ₂)ᵀ) (((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * Φ₂ᵀ)
    have hb : opNorm ((admmR A ρ Φ₁)⁻¹ * (Φ₁ - Φ₂)ᵀ) ≤ qConst α ρ * opNorm (Φ₂ - Φ₁) := by
      refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_transpose, opNorm_sub_comm Φ₁ Φ₂]
      exact mul_le_mul_of_nonneg_right hq1 (opNorm_nonneg _)
    have hc : opNorm (((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * Φ₂ᵀ) ≤
        2 * β * qConst α ρ ^ 2 * ρ * opNorm (Φ₂ - Φ₁) := by
      have hR := opNorm_admmR_inv_sub_le A hΦ₁ hΦ₂ hρ; rw [opNorm_sub_comm Φ₁ Φ₂] at hR
      refine (opNorm_mul_le _ _).trans ?_; rw [opNorm_transpose]
      refine (mul_le_mul hR hφ2 (opNorm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg β))
          (sq_nonneg _)) hρ.le) (opNorm_nonneg _))).trans_eq ?_
      calc (2 * √β * qConst α ρ ^ 2 * ρ * opNorm (Φ₂ - Φ₁)) * √β
          = 2 * (√β * √β) * qConst α ρ ^ 2 * ρ * opNorm (Φ₂ - Φ₁) := by ring
        _ = 2 * β * qConst α ρ ^ 2 * ρ * opNorm (Φ₂ - Φ₁) := by rw [Real.mul_self_sqrt hβ0]
    have hsum : opNorm ((admmR A ρ Φ₁)⁻¹ * (Φ₁ - Φ₂)ᵀ +
        ((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * Φ₂ᵀ) ≤
        qConst α ρ * (1 + 2 * β * qConst α ρ * ρ) * opNorm (Φ₂ - Φ₁) := by linarith
    exact (mul_le_mul_of_nonneg_left hsum hρ.le).trans_eq (by ring)
  have h2 := mul_le_mul sqrt_two_le_three_halves hM (opNorm_nonneg _) (by norm_num)
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg V)).trans_eq (by ring))

private lemma frobNorm_admmTau_sub_le {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂) (hρ : 0 < ρ)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmTau A ρ Φ₁ Y - admmTau A ρ Φ₂ Y) ≤
      2 * √β * qConst α ρ ^ 2 * ρ * opNorm A * frobNorm Y * opNorm (Φ₂ - Φ₁) := by
  rw [admmTau_def, admmTau_def]
  have heq : (admmR A ρ Φ₁)⁻¹ * Aᵀ * Y - (admmR A ρ Φ₂)⁻¹ * Aᵀ * Y =
      ((admmR A ρ Φ₁)⁻¹ - (admmR A ρ Φ₂)⁻¹) * (Aᵀ * Y) := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  rw [heq]
  have hR := opNorm_admmR_inv_sub_le A hΦ₁ hΦ₂ hρ; rw [opNorm_sub_comm Φ₁ Φ₂] at hR
  have hAY : frobNorm (Aᵀ * Y) ≤ opNorm A * frobNorm Y := by
    simpa only [opNorm_transpose] using frobNorm_mul_le_opNorm_mul_frobNorm Aᵀ Y
  exact (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans <|
    (mul_le_mul hR hAY (frobNorm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg β))
        (sq_nonneg _)) hρ.le) (opNorm_nonneg _))).trans_eq (by ring)

/-- Lipschitz continuity of the clipped ADMM-DAD batch decoder
`Φ ↦ clipOutMat B_out (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y))` with
respect to `Φ ∈ frameClass N n α β` (Corollary `\ref{lipdec}`, Eq. (47)). -/
theorem cor_lipdec {m n N s : ℕ} {α β ρ lam B_out : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hB : 0 < B_out) (L : ℕ) (hL : 2 ≤ L)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (clipOutMat B_out (admmAffineMap A ρ Φ₁ Y (admmIntermediateDecoder A ρ lam Φ₁ L Y)) -
      clipOutMat B_out (admmAffineMap A ρ Φ₂ Y (admmIntermediateDecoder A ρ lam Φ₂ L Y))) ≤
      lipschitzSigma A ρ α β L Y * opNorm (Φ₂ - Φ₁) := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ₁ with ⟨hα, hαβ, _⟩
  have hG9 : 9 ≤ gConst α β ρ := gConst_ge_nine hα hαβ hρ
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  set V₁ := admmIntermediateDecoder A ρ lam Φ₁ L Y
  set V₂ := admmIntermediateDecoder A ρ lam Φ₂ L Y
  have hclip := frobNorm_clipOutMat_sub_le hB
    (admmAffineMap A ρ Φ₁ Y V₁) (admmAffineMap A ρ Φ₂ Y V₂)
  have hsplit : admmAffineMap A ρ Φ₁ Y V₁ - admmAffineMap A ρ Φ₂ Y V₂ =
      admmCPhi A ρ Φ₁ * (V₁ - V₂) + (admmCPhi A ρ Φ₁ - admmCPhi A ρ Φ₂) * V₂ +
        (admmTau A ρ Φ₁ Y - admmTau A ρ Φ₂ Y) := by
    rw [admmAffineMap_def, admmAffineMap_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  have htri := frobNorm_add3_le (admmCPhi A ρ Φ₁ * (V₁ - V₂))
    ((admmCPhi A ρ Φ₁ - admmCPhi A ρ Φ₂) * V₂) (admmTau A ρ Φ₁ Y - admmTau A ρ Φ₂ Y)
  have hLip : frobNorm (V₁ - V₂) ≤ lipschitzK A ρ α β L Y * opNorm (Φ₂ - Φ₁) := by
    have h := thm_lipschitz A hΦ₁ hΦ₂ hρ hlam L hL Y; rwa [opNorm_sub_comm Φ₁ Φ₂] at h
  have hTerm1 : frobNorm (admmCPhi A ρ Φ₁ * (V₁ - V₂)) ≤
      2 * qConst α ρ * ρ * √β * lipschitzK A ρ α β L Y * opNorm (Φ₂ - Φ₁) :=
    (frobNorm_admmCPhi_mul_le A hΦ₁ hρ (V₁ - V₂)).trans <|
      (mul_le_mul_of_nonneg_left hLip (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0) hρ.le)
        (Real.sqrt_nonneg β))).trans_eq (by ring)
  set S := ∑ k ∈ Finset.range L, 3 ^ k * (1 + 2 * β * qConst α ρ * ρ) ^ k
  have hS_eq : (∑ i ∈ Finset.range L, gConst α β ρ ^ i) = S :=
    Finset.sum_congr rfl fun i _ ↦ by rw [gConst_def, mul_pow]
  have hS1 : 1 ≤ S := by
    rw [← hS_eq]
    have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    simpa using Finset.single_le_sum (f := fun i ↦ gConst α β ρ ^ i)
      (fun _ _ ↦ pow_nonneg (by linarith) _) h0
  have hV2 : frobNorm V₂ ≤ (5 / 2 : ℝ) * qConst α ρ * √β * opNorm A * frobNorm Y * S := by
    have ht := frobNorm_admmIntermediateDecoder_le_tight A hΦ₂ hρ hlam Y L (by omega)
    rw [hS_eq] at ht
    have hsq := sqrt_q_div_rho_le_q_sqrt_beta hα hαβ hρ
    have hAY0 : 0 ≤ opNorm A * frobNorm Y * S :=
      mul_nonneg (mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg Y)) (by linarith)
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 / 2)) hAY0]
  have hβ0 : 0 ≤ β := hα.le.trans hαβ; have h1p0 : 0 ≤ 1 + 2 * β * qConst α ρ * ρ := by positivity
  set Q := qConst α ρ ^ 2 * ρ * √β * (1 + 2 * β * qConst α ρ * ρ) *
    opNorm A * frobNorm Y * S * opNorm (Φ₂ - Φ₁)
  have hTerm2 : frobNorm ((admmCPhi A ρ Φ₁ - admmCPhi A ρ Φ₂) * V₂) ≤ (15 / 4 : ℝ) * Q := by
    dsimp only [Q]; have hC := frobNorm_admmCPhi_sub_mul_le A hΦ₁ hΦ₂ hρ V₂
    have hfac0 : 0 ≤ (3 / 2 : ℝ) * qConst α ρ * ρ * (1 + 2 * β * qConst α ρ * ρ) *
        opNorm (Φ₂ - Φ₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0) hρ.le) h1p0)
        (opNorm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hV2 hfac0]
  have hTerm3 : frobNorm (admmTau A ρ Φ₁ Y - admmTau A ρ Φ₂ Y) ≤ 2 * Q := by
    dsimp only [Q]; have ht := frobNorm_admmTau_sub_le A hΦ₁ hΦ₂ hρ Y
    have hbase0 : 0 ≤ qConst α ρ ^ 2 * ρ * √β * opNorm A * frobNorm Y * opNorm (Φ₂ - Φ₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hρ.le)
        (Real.sqrt_nonneg β)) (opNorm_nonneg A)) (frobNorm_nonneg Y)) (opNorm_nonneg _)
    have : 0 ≤ 2 * β * qConst α ρ * ρ := by positivity
    have h1le : 1 ≤ (1 + 2 * β * qConst α ρ * ρ) * S := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h1le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbase0)]
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg _) hρ.le) (Real.sqrt_nonneg β)) h1p0) (opNorm_nonneg A))
    (frobNorm_nonneg Y)) (by linarith)) (opNorm_nonneg _)
  rw [lipschitzSigma_def]
  have hrhs : 2 * qConst α ρ * ρ * √β *
      (lipschitzK A ρ α β L Y +
        3 * opNorm A * frobNorm Y * qConst α ρ * (1 + 2 * β * qConst α ρ * ρ) * S) *
      opNorm (Φ₂ - Φ₁) =
      2 * qConst α ρ * ρ * √β * lipschitzK A ρ α β L Y * opNorm (Φ₂ - Φ₁) + 6 * Q := by
    dsimp only [Q]; ring
  rw [hsplit] at hclip; rw [hrhs]; linarith

/-! ### 3. Single-Sample Lipschitz and Continuity Lemmas for `admmDecoder` -/

private lemma colMatToVec_eq_symm {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℝ) :
    colMatToVec X = (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i 0) := by
  ext i; exact colMatToVec_apply X i

/-- Single-sample Lipschitz continuity of `admmDecoder` with respect to `Φ ∈ frameClass N n α β`
for `L ≥ 2` (single-column specialization of Corollary `\ref{lipdec}`). -/
theorem norm_admmDecoder_sub_le {m n N : ℕ} {α β ρ lam B_out : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ₁ Φ₂ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ₁ : IsFrameWithBounds α β Φ₁) (hΦ₂ : IsFrameWithBounds α β Φ₂)
    (hρ : 0 < ρ) (hlam : 0 < lam) (hB : 0 < B_out) (L : ℕ) (hL : 2 ≤ L)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖admmDecoder A ρ lam B_out Φ₁ L y - admmDecoder A ρ lam B_out Φ₂ L y‖ ≤
      lipschitzSigma A ρ α β L (vecToColMat y) * opNorm (Φ₂ - Φ₁) := by
  set Y := vecToColMat y
  have hdec (Φ : Matrix (Fin N) (Fin n) ℝ) : admmDecoder A ρ lam B_out Φ L y = colMatToVec
      (clipOutMat B_out (admmAffineMap A ρ Φ Y (admmIntermediateDecoder A ρ lam Φ L Y))) := by
    rw [admmDecoder_def, colMatToVec_eq_symm, colMatToVec_eq_symm]
    exact (clipOutMat_col B_out _ 0).symm
  have hcol (M₁ M₂ : Matrix (Fin n) (Fin 1) ℝ) :
      ‖colMatToVec M₁ - colMatToVec M₂‖ = frobNorm (M₁ - M₂) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg _)).mp ?_
    rw [frobNorm_sq_eq_sum_col_norm_sq, Fin.sum_univ_one]; congr 2; ext i; simp
  rw [hdec Φ₁, hdec Φ₂, hcol]; exact cor_lipdec A hΦ₁ hΦ₂ hρ hlam hB L hL Y

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

private lemma continuous_matrix_mul_const_left {X ι κ μ : Type*} [TopologicalSpace X] [Fintype κ]
    (M : Matrix ι κ ℝ) {f : X → Matrix κ μ ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ M * f x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; simp only [Matrix.mul_apply]
  exact continuous_sum_univ fun k ↦
    continuous_const.mul ((continuous_apply j).comp ((continuous_apply k).comp hf))

private lemma continuous_matSoftThreshold {X : Type*} [TopologicalSpace X] {p q : ℕ} (τ : ℝ)
    {f : X → Matrix (Fin p) (Fin q) ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ matSoftThreshold τ (f x)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; simp only [matSoftThreshold_apply]
  exact (Real.continuous_softThreshold τ).comp
    ((continuous_apply j).comp ((continuous_apply i).comp hf))

/-- Continuity of the single-sample ADMM-DAD decoder `y ↦ admmDecoder A ρ lam B_out Φ L y` for
`0 < B_out`. -/
theorem continuous_admmDecoder_right {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ lam B_out : ℝ} (hB : 0 < B_out) (Φ : Matrix (Fin N) (Fin n) ℝ) (L : ℕ) :
    Continuous (admmDecoder A ρ lam B_out Φ L) := by
  have hY : Continuous (vecToColMat : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin 1) ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; simp only [vecToColMat_apply]
    exact (continuous_apply i).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
  have hTau : Continuous (fun y ↦ admmTau A ρ Φ (vecToColMat y)) := by
    simp only [admmTau_def]; exact continuous_matrix_mul_const_left ((admmR A ρ Φ)⁻¹ * Aᵀ) hY
  have hB_map : Continuous (fun y ↦ admmB A ρ Φ (vecToColMat y)) := by
    simp only [admmB_def]; exact continuous_matrix_mul_const_left Φ hTau
  have hInter : ∀ k : ℕ,
      Continuous (fun y ↦ admmIntermediateDecoder A ρ lam Φ k (vecToColMat y)) := fun k ↦ by
    induction k with
    | zero =>
      have h0 : (fun y ↦ admmIntermediateDecoder A ρ lam Φ 0 (vecToColMat y)) = fun _ ↦ 0 :=
        funext fun y ↦ admmIntermediateDecoder_zero A ρ lam Φ (vecToColMat y)
      rw [h0]; exact continuous_const
    | succ k ih =>
      cases k with
      | zero =>
        simp only [Nat.zero_add, admmIntermediateDecoder_one, admmLayer1_def]
        exact (continuous_matrix_mul_const_left (admmIPrime N) hB_map).add
          (continuous_matrix_mul_const_left (admmIDoublePrime N)
            (continuous_matSoftThreshold (lam / ρ) hB_map))
      | succ k' =>
        simp only [admmIntermediateDecoder_succ_succ, admmLayerStep_def]
        exact ((continuous_matrix_mul_const_left (admmThetaTilde A ρ Φ) ih).add
          (continuous_matrix_mul_const_left (admmIPrime N) hB_map)).add
          (continuous_matrix_mul_const_left (admmIDoublePrime N)
            (continuous_matSoftThreshold (lam / ρ)
              ((continuous_matrix_mul_const_left (admmTheta A ρ Φ) ih).add hB_map)))
  have hAff : Continuous (fun y ↦ admmAffineMap A ρ Φ (vecToColMat y)
      (admmIntermediateDecoder A ρ lam Φ L (vecToColMat y))) := by
    simp only [admmAffineMap_def]
    exact (continuous_matrix_mul_const_left (admmCPhi A ρ Φ) (hInter L)).add hTau
  have hCol : Continuous (colMatToVec : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n)) := by
    have h0 : Continuous (fun X : Matrix (Fin n) (Fin 1) ℝ ↦ fun i : Fin n ↦ X i 0) :=
      continuous_pi fun i ↦ (continuous_apply (0 : Fin 1)).comp (continuous_apply i)
    have heq : (colMatToVec : Matrix (Fin n) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n)) =
        fun X ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ X i 0) :=
      funext colMatToVec_eq_symm
    rw [heq]; exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp h0
  have hdec : admmDecoder A ρ lam B_out Φ L = fun y ↦ clipOut B_out (colMatToVec
      (admmAffineMap A ρ Φ (vecToColMat y)
        (admmIntermediateDecoder A ρ lam Φ L (vecToColMat y)))) :=
    funext (admmDecoder_def A ρ lam B_out Φ L)
  rw [hdec]; exact (continuous_clipOut hB).comp (hCol.comp hAff)

/-- Continuity of the map `Φ ↦ admmDecoder A ρ lam B_out Φ.1 L y` on `frameClass N n α β`
equipped with the subtype topology induced by the entrywise product topology on matrices, for
`0 < ρ`, `0 < lam`, `0 < B_out`, and `2 ≤ L`. -/
theorem continuous_admmDecoder_phi_subtype {m n N : ℕ} {α β ρ lam B_out : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hρ : 0 < ρ) (hlam : 0 < lam) (hB : 0 < B_out)
    (L : ℕ) (hL : 2 ≤ L) (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun Φ : frameClass N n α β ↦ admmDecoder A ρ lam B_out Φ.1 L y) := by
  rw [continuous_iff_continuousAt]; intro Φ₀; rw [Metric.continuousAt_iff']; intro ε hε
  set C := |lipschitzSigma A ρ α β L (vecToColMat y)|
  let g : frameClass N n α β → ℝ := fun Φ ↦ C * frobNorm (Φ.1 - Φ₀.1)
  have hg_cont : Continuous g := by
    have hfn : (fun Φ : frameClass N n α β ↦ frobNorm (Φ.1 - Φ₀.1)) =
        fun Φ ↦ √(∑ i : Fin N, ∑ j : Fin n, (Φ.1 i j - Φ₀.1 i j) ^ 2) :=
      funext fun Φ ↦ by rw [frobNorm_def]; rfl
    refine continuous_const.mul (hfn ▸ Real.continuous_sqrt.comp
      (continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦ ?_))
    have hij : Continuous (fun Φ : frameClass N n α β ↦ Φ.1 i j) := (continuous_apply j).comp
      ((continuous_apply i).comp (continuous_subtype_val :
        Continuous fun Φ : frameClass N n α β ↦ (Φ.1 : Fin N → Fin n → ℝ)))
    exact (hij.sub continuous_const).pow 2
  have hmem : g ⁻¹' Set.Iio ε ∈ nhds Φ₀ :=
    hg_cont.continuousAt.preimage_mem_nhds (by simpa [g] using Iio_mem_nhds hε)
  refine Filter.mem_of_superset hmem fun Φ hΦ_lt ↦ ?_
  simp only [Set.mem_ofPred, dist_eq_norm]
  have hlip := norm_admmDecoder_sub_le A (mem_frameClass_iff.mp Φ.2) (mem_frameClass_iff.mp Φ₀.2)
    hρ hlam hB L hL y
  have hop : opNorm (Φ₀.1 - Φ.1) ≤ frobNorm (Φ.1 - Φ₀.1) :=
    (opNorm_sub_comm Φ₀.1 Φ.1) ▸ opNorm_le_frobNorm _
  exact lt_of_le_of_lt (hlip.trans <|
    (mul_le_mul_of_nonneg_right (le_abs_self _) (opNorm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hop (abs_nonneg _))) hΦ_lt

end ClippedDecoder

end Papers.arxiv_2303_05582
