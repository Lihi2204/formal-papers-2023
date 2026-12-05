module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Semantic Communications", arXiv:2309.08895 (v1), https://arxiv.org/abs/2309.08895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Channel System Model and MMSE Gaussian Laws

This module formalizes the wireless communication system model, minimum mean square error (MMSE)
equalization, conditional Gaussian channel transition laws, noise reparameterization, and
cumulative diffusion schedule for channel denoising diffusion models.

## Main declarations

* `Papers.«arxiv-2309.08895».realBlockEquiv`, `Papers.«arxiv-2309.08895».realToComplexSymbols`,
  and `Papers.«arxiv-2309.08895».HasTransmitPowerBound`: the isometric block-splitting and
  real-to-complex symbol mapping between real `2 * k`-vectors and complex `k`-vectors, together
  with the average transmit power constraint.
* `Papers.«arxiv-2309.08895».channelModulusVec`, `Papers.«arxiv-2309.08895».channelModulusDiag`,
  `Papers.«arxiv-2309.08895».mmseSignalMatrix`, and `Papers.«arxiv-2309.08895».mmseNoiseMatrix`:
  the duplicated channel modulus vector and diagonal MMSE signal and noise gain matrices.
* `Papers.«arxiv-2309.08895».rayleighChannelOutput`, `Papers.«arxiv-2309.08895».mmseEqualize`,
  `Papers.«arxiv-2309.08895».normalizeReshape`, and
  `Papers.«arxiv-2309.08895».rayleighNormalizedOutput`: the Rayleigh fading channel transmission,
  MMSE equalizer, and post-equalization normalization and reshaping pipeline.
* `Papers.«arxiv-2309.08895».complexNoiseLaw`, `Papers.«arxiv-2309.08895».rayleighFadingLaw`,
  `Papers.«arxiv-2309.08895».equalizedNoiseLaw_eq`,
  `Papers.«arxiv-2309.08895».rayleigh_conditional_distribution`,
  `Papers.«arxiv-2309.08895».awgn_conditional_distribution`, and
  `Papers.«arxiv-2309.08895».rayleigh_reparameterization_eq`: the circularly symmetric complex
  Gaussian channel laws, the conditional real multivariate Gaussian distributions after
  equalization and normalization for both Rayleigh fading and AWGN channels, and the standard
  Gaussian reparameterization identity.
* `Papers.«arxiv-2309.08895».cumAlpha`: the cumulative product diffusion noise schedule and its
  positivity and strict monotonicity properties.

## Source correspondence

Formalized from `CDDM.tex` (`arXiv:2309.08895v1`), Section I
(cumulative diffusion schedule) and Section II (system model, Rayleigh and AWGN conditional
Gaussian laws, and noise reparameterization). All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2309_08895

/-! ### Real-to-complex symbol isomorphism and power constraint -/

/-- Block-splitting linear isometry between real `2 * k`-dimensional Euclidean vectors and pairs
of real `k`-dimensional blocks representing real and imaginary symbol components. -/
def realBlockEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 * k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin k) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i : Fin k ↦ x ⟨i.val, by omega⟩)
    (fun i : Fin k ↦ x ⟨i.val + k, by omega⟩))
  invFun y := WithLp.toLp 2 fun j : Fin (2 * k) ↦
    if hj : j.val < k then y (Sum.inl ⟨j.val, hj⟩)
    else y (Sum.inr ⟨j.val - k, by omega⟩)
  left_inv x := by
    ext j
    have hjlt : j.val < 2 * k := j.isLt
    dsimp only [WithLp.ofLp_toLp]
    split_ifs
    · exact congrArg x (Fin.ext rfl)
    · have hval : j.val - k + k = j.val := Nat.sub_add_cancel (by omega)
      exact congrArg x (Fin.ext hval)
  right_inv y := by
    ext s
    rcases s with i | i
    · dsimp only [WithLp.ofLp_toLp, Sum.elim_inl]
      split_ifs with h
      · rfl
      · exact False.elim (h i.isLt)
    · dsimp only [WithLp.ofLp_toLp, Sum.elim_inr]
      split_ifs
      · omega
      · have hinr : (⟨i.val + k - k, by omega⟩ : Fin k) = i :=
          Fin.ext (Nat.add_sub_cancel i.val k)
        rw [hinr]
  map_add' x₁ x₂ := by ext s; rcases s with i | i <;> simp
  map_smul' r x := by ext s; rcases s with i | i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    let e : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
    have hsplit : (∑ j : Fin (2 * k), ‖x j‖ ^ 2) =
        (∑ i : Fin k, ‖x ⟨i.val, by omega⟩‖ ^ 2) +
          (∑ i : Fin k, ‖x ⟨i.val + k, by omega⟩‖ ^ 2) := by
      rw [← Equiv.sum_comp e (fun j : Fin (2 * k) ↦ ‖x j‖ ^ 2), Fin.sum_univ_add]
      have h1 : (∑ i : Fin k, ‖x (e (Fin.castAdd k i))‖ ^ 2) =
          ∑ i : Fin k, ‖x ⟨i.val, by omega⟩‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he : e (Fin.castAdd k i) = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [he]
      have h2 : (∑ i : Fin k, ‖x (e (Fin.natAdd k i))‖ ^ 2) =
          ∑ i : Fin k, ‖x ⟨i.val + k, by omega⟩‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have he : e (Fin.natAdd k i) = ⟨i.val + k, by omega⟩ :=
          Fin.ext (by simp [e, Nat.add_comm])
        rw [he]
      rw [h1, h2]
    rw [hsplit]
    simp

/-- Unfolding formula for `realBlockEquiv`. -/
theorem realBlockEquiv_def (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    realBlockEquiv k x = WithLp.toLp 2 (Sum.elim (fun i : Fin k ↦ x ⟨i.val, by omega⟩)
      (fun i : Fin k ↦ x ⟨i.val + k, by omega⟩)) :=
  rfl

/-- Evaluation of `realBlockEquiv` on the left block (first `k` real coordinates). -/
@[simp]
theorem realBlockEquiv_apply_inl (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    realBlockEquiv k x (Sum.inl i) = x ⟨i.val, by omega⟩ :=
  rfl

/-- Evaluation of `realBlockEquiv` on the right block (last `k` real coordinates). -/
@[simp]
theorem realBlockEquiv_apply_inr (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    realBlockEquiv k x (Sum.inr i) = x ⟨i.val + k, by omega⟩ :=
  rfl

/-- Evaluation of `(realBlockEquiv k).symm` on an index in the lower half `j < k`. -/
@[simp]
theorem realBlockEquiv_symm_apply_lt (k : ℕ) (y : EuclideanSpace ℝ (Fin k ⊕ Fin k))
    (j : Fin (2 * k)) (hj : j.val < k) :
    (realBlockEquiv k).symm y j = y (Sum.inl ⟨j.val, hj⟩) := by
  change (if h : j.val < k then y (Sum.inl ⟨j.val, h⟩) else
    y (Sum.inr ⟨j.val - k, by omega⟩)) = y (Sum.inl ⟨j.val, hj⟩)
  split_ifs
  rfl

/-- Evaluation of `(realBlockEquiv k).symm` on an index in the upper half `k ≤ j`. -/
@[simp]
theorem realBlockEquiv_symm_apply_ge (k : ℕ) (y : EuclideanSpace ℝ (Fin k ⊕ Fin k))
    (j : Fin (2 * k)) (hj : k ≤ j.val) :
    (realBlockEquiv k).symm y j = y (Sum.inr ⟨j.val - k, by omega⟩) := by
  change (if h : j.val < k then y (Sum.inl ⟨j.val, h⟩) else
    y (Sum.inr ⟨j.val - k, by omega⟩)) = y (Sum.inr ⟨j.val - k, by omega⟩)
  split_ifs
  · omega
  · rfl

/-- Measurable equivalence corresponding to `realBlockEquiv`. -/
def realBlockMeasurableEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 * k)) ≃ᵐ EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  (realBlockEquiv k).toHomeomorph.toMeasurableEquiv

/-- Underlying function of `realBlockMeasurableEquiv`. -/
@[simp]
theorem coe_realBlockMeasurableEquiv (k : ℕ) :
    (realBlockMeasurableEquiv k :
      EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin k ⊕ Fin k)) =
      realBlockEquiv k :=
  rfl

/-- Underlying inverse function of `realBlockMeasurableEquiv`. -/
@[simp]
theorem coe_realBlockMeasurableEquiv_symm (k : ℕ) :
    ((realBlockMeasurableEquiv k).symm :
      EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin (2 * k))) =
      (realBlockEquiv k).symm :=
  rfl

/-- Real continuous linear equivalence mapping `2 * k` real symbols to `k` complex symbols
via `x_{c, i} = x_i + \mathrm{i} x_{i + k}`. -/
def realToComplexSymbols (k : ℕ) : EuclideanSpace ℝ (Fin (2 * k)) ≃L[ℝ] (Fin k → ℂ) :=
  (realBlockEquiv k).toContinuousLinearEquiv.trans (TauCeti.complexToRealEuclidean (Fin k)).symm

/-- Unfolding formula for `realToComplexSymbols`. -/
theorem realToComplexSymbols_def (k : ℕ) :
    realToComplexSymbols k =
      (realBlockEquiv k).toContinuousLinearEquiv.trans
        (TauCeti.complexToRealEuclidean (Fin k)).symm :=
  rfl

/-- Coordinate formula for `realToComplexSymbols`. -/
@[simp]
theorem realToComplexSymbols_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    realToComplexSymbols k x i =
      (x ⟨i.val, by omega⟩ : ℂ) + (x ⟨i.val + k, by omega⟩ : ℂ) * Complex.I := by
  simp [realToComplexSymbols, TauCeti.complexToRealEuclidean_symm_apply]

/-- Real part of `realToComplexSymbols k x i`. -/
theorem realToComplexSymbols_apply_re (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    (realToComplexSymbols k x i).re = x ⟨i.val, by omega⟩ := by
  simp [realToComplexSymbols_apply]

/-- Imaginary part of `realToComplexSymbols k x i`. -/
theorem realToComplexSymbols_apply_im (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin k) :
    (realToComplexSymbols k x i).im = x ⟨i.val + k, by omega⟩ := by
  simp [realToComplexSymbols_apply]

/-- Lower-half coordinate of `(realToComplexSymbols k).symm x_c`. -/
@[simp]
theorem realToComplexSymbols_symm_apply_lt (k : ℕ) (x_c : Fin k → ℂ)
    (j : Fin (2 * k)) (hj : j.val < k) :
    (realToComplexSymbols k).symm x_c j = (x_c ⟨j.val, hj⟩).re := by
  simp [realToComplexSymbols, hj]

/-- Upper-half coordinate of `(realToComplexSymbols k).symm x_c`. -/
@[simp]
theorem realToComplexSymbols_symm_apply_ge (k : ℕ) (x_c : Fin k → ℂ)
    (j : Fin (2 * k)) (hj : k ≤ j.val) :
    (realToComplexSymbols k).symm x_c j = (x_c ⟨j.val - k, by omega⟩).im := by
  simp [realToComplexSymbols, hj]

/-- Mapping `2 * k` real symbols to `k` complex symbols preserves the squared Euclidean norm. -/
theorem sum_normSq_realToComplexSymbols (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    ∑ i : Fin k, ‖realToComplexSymbols k x i‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← (realBlockEquiv k).norm_map x, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [realToComplexSymbols_apply, Complex.sq_norm, Complex.normSq_add_mul_I]
  simp [Real.norm_eq_abs, sq_abs]

/-- Average total transmit power constraint `E[‖x_c‖_2^2] ≤ 1` for a complex symbol vector. -/
def HasTransmitPowerBound {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x_c : Ω → Fin k → ℂ) : Prop :=
  (∫ ω, ∑ i : Fin k, ‖x_c ω i‖ ^ 2 ∂P) ≤ 1

/-- Definitional equality for `HasTransmitPowerBound`. -/
theorem hasTransmitPowerBound_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x_c : Ω → Fin k → ℂ) :
    HasTransmitPowerBound P x_c = ((∫ ω, ∑ i : Fin k, ‖x_c ω i‖ ^ 2 ∂P) ≤ 1) :=
  rfl

/-- Characterization of `HasTransmitPowerBound`. -/
theorem hasTransmitPowerBound_iff {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x_c : Ω → Fin k → ℂ) :
    HasTransmitPowerBound P x_c ↔ (∫ ω, ∑ i : Fin k, ‖x_c ω i‖ ^ 2 ∂P) ≤ 1 :=
  Iff.rfl

/-- For real symbols mapped by `realToComplexSymbols`, the transmit power bound is equivalent
to `E[‖x‖_2^2] ≤ 1`. -/
theorem hasTransmitPowerBound_realToComplexSymbols {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω → EuclideanSpace ℝ (Fin (2 * k))) :
    HasTransmitPowerBound P (fun ω ↦ realToComplexSymbols k (x ω)) ↔
      (∫ ω, ‖x ω‖ ^ 2 ∂P) ≤ 1 := by
  simp only [hasTransmitPowerBound_iff, sum_normSq_realToComplexSymbols]

/-! ### Channel modulus matrix and MMSE equalizer matrices -/

/-- Duplicated channel modulus vector `[|h_c|; |h_c|]` in `ℝ^(2 * k)`. -/
def channelModulusVec {k : ℕ} (h_c : Fin k → ℂ) : EuclideanSpace ℝ (Fin (2 * k)) :=
  (realBlockEquiv k).symm
    (WithLp.toLp 2 (Sum.elim (fun i : Fin k ↦ ‖h_c i‖) (fun i : Fin k ↦ ‖h_c i‖)))

/-- Unfolding formula for `channelModulusVec`. -/
theorem channelModulusVec_def {k : ℕ} (h_c : Fin k → ℂ) :
    channelModulusVec h_c =
      (realBlockEquiv k).symm
        (WithLp.toLp 2 (Sum.elim (fun i : Fin k ↦ ‖h_c i‖) (fun i : Fin k ↦ ‖h_c i‖))) :=
  rfl

/-- Lower-half entry of `channelModulusVec`. -/
@[simp]
theorem channelModulusVec_apply_lt {k : ℕ} (h_c : Fin k → ℂ)
    (j : Fin (2 * k)) (hj : j.val < k) :
    channelModulusVec h_c j = ‖h_c ⟨j.val, hj⟩‖ := by
  simp [channelModulusVec, hj]

/-- Upper-half entry of `channelModulusVec`. -/
@[simp]
theorem channelModulusVec_apply_ge {k : ℕ} (h_c : Fin k → ℂ)
    (j : Fin (2 * k)) (hj : k ≤ j.val) :
    channelModulusVec h_c j = ‖h_c ⟨j.val - k, by omega⟩‖ := by
  simp [channelModulusVec, hj]

/-- Diagonal real channel gain matrix `H_r = \mathrm{diag}(h_r)` of size `(2 * k) × (2 * k)`. -/
def channelModulusDiag {k : ℕ} (h_c : Fin k → ℂ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.diagonal (channelModulusVec h_c)

/-- Unfolding formula for `channelModulusDiag`. -/
theorem channelModulusDiag_def {k : ℕ} (h_c : Fin k → ℂ) :
    channelModulusDiag h_c = Matrix.diagonal (channelModulusVec h_c) :=
  rfl

/-- Entry formula for `channelModulusDiag`. -/
@[simp]
theorem channelModulusDiag_apply {k : ℕ} (h_c : Fin k → ℂ) (i j : Fin (2 * k)) :
    channelModulusDiag h_c i j = if i = j then channelModulusVec h_c i else 0 := by
  simp [channelModulusDiag, Matrix.diagonal_apply]

/-- Diagonal MMSE signal attenuation matrix `W_s = H_r^2 (H_r^2 + 2 σ^2 I)^{-1}`. -/
def mmseSignalMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.diagonal fun j : Fin (2 * k) ↦
    (channelModulusVec h_c j) ^ 2 / ((channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2)

/-- Unfolding formula for `mmseSignalMatrix`. -/
theorem mmseSignalMatrix_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    mmseSignalMatrix h_c σ = Matrix.diagonal fun j : Fin (2 * k) ↦
      (channelModulusVec h_c j) ^ 2 / ((channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2) :=
  rfl

/-- Lower-half diagonal entry of `mmseSignalMatrix`. -/
@[simp]
theorem mmseSignalMatrix_apply_lt {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (j : Fin (2 * k)) (hj : j.val < k) :
    mmseSignalMatrix h_c σ j j =
      ‖h_c ⟨j.val, hj⟩‖ ^ 2 / (‖h_c ⟨j.val, hj⟩‖ ^ 2 + 2 * σ ^ 2) := by
  simp [mmseSignalMatrix, hj]

/-- Upper-half diagonal entry of `mmseSignalMatrix`. -/
@[simp]
theorem mmseSignalMatrix_apply_ge {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (j : Fin (2 * k)) (hj : k ≤ j.val) :
    mmseSignalMatrix h_c σ j j =
      ‖h_c ⟨j.val - k, by omega⟩‖ ^ 2 / (‖h_c ⟨j.val - k, by omega⟩‖ ^ 2 + 2 * σ ^ 2) := by
  simp [mmseSignalMatrix, hj]

/-- Off-diagonal entries of `mmseSignalMatrix` vanish. -/
@[simp]
theorem mmseSignalMatrix_apply_of_ne {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    {i j : Fin (2 * k)} (hij : i ≠ j) :
    mmseSignalMatrix h_c σ i j = 0 := by
  simp [mmseSignalMatrix, Matrix.diagonal_apply_ne _ hij]

/-- Diagonal MMSE noise gain matrix `W_n = H_r (H_r^2 + 2 σ^2 I)^{-1}`. -/
def mmseNoiseMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.diagonal fun j : Fin (2 * k) ↦
    channelModulusVec h_c j / ((channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2)

/-- Unfolding formula for `mmseNoiseMatrix`. -/
theorem mmseNoiseMatrix_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    mmseNoiseMatrix h_c σ = Matrix.diagonal fun j : Fin (2 * k) ↦
      channelModulusVec h_c j / ((channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2) :=
  rfl

/-- Lower-half diagonal entry of `mmseNoiseMatrix`. -/
@[simp]
theorem mmseNoiseMatrix_apply_lt {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (j : Fin (2 * k)) (hj : j.val < k) :
    mmseNoiseMatrix h_c σ j j =
      ‖h_c ⟨j.val, hj⟩‖ / (‖h_c ⟨j.val, hj⟩‖ ^ 2 + 2 * σ ^ 2) := by
  simp [mmseNoiseMatrix, hj]

/-- Upper-half diagonal entry of `mmseNoiseMatrix`. -/
@[simp]
theorem mmseNoiseMatrix_apply_ge {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (j : Fin (2 * k)) (hj : k ≤ j.val) :
    mmseNoiseMatrix h_c σ j j =
      ‖h_c ⟨j.val - k, by omega⟩‖ / (‖h_c ⟨j.val - k, by omega⟩‖ ^ 2 + 2 * σ ^ 2) := by
  simp [mmseNoiseMatrix, hj]

/-- Off-diagonal entries of `mmseNoiseMatrix` vanish. -/
@[simp]
theorem mmseNoiseMatrix_apply_of_ne {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    {i j : Fin (2 * k)} (hij : i ≠ j) :
    mmseNoiseMatrix h_c σ i j = 0 := by
  simp [mmseNoiseMatrix, Matrix.diagonal_apply_ne _ hij]

private theorem channelModulusVec_sq_add_pos {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ}
    (hreg : σ ≠ 0 ∨ ∀ i, h_c i ≠ 0) (j : Fin (2 * k)) :
    0 < (channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2 := by
  rcases hreg with hσ | hh
  · have h1 : 0 ≤ (channelModulusVec h_c j) ^ 2 := sq_nonneg _
    have h2 : 0 < 2 * σ ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hσ)
    linarith
  · have h1 : 0 < (channelModulusVec h_c j) ^ 2 := by
      by_cases hj : j.val < k
      · rw [channelModulusVec_apply_lt h_c j hj]
        exact sq_pos_of_pos (norm_pos_iff.mpr (hh ⟨j.val, hj⟩))
      · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
        rw [channelModulusVec_apply_ge h_c j hjge]
        exact sq_pos_of_pos (norm_pos_iff.mpr (hh ⟨j.val - k, by omega⟩))
    have h2 : 0 ≤ 2 * σ ^ 2 := mul_nonneg zero_le_two (sq_nonneg σ)
    linarith

private theorem inv_channelModulusDiag_sq_add {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ}
    (hreg : σ ≠ 0 ∨ ∀ i, h_c i ≠ 0) :
    (channelModulusDiag h_c ^ 2 +
        (2 * σ ^ 2) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))⁻¹ =
      Matrix.diagonal fun j : Fin (2 * k) ↦
        ((channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2)⁻¹ := by
  have hdiag : channelModulusDiag h_c ^ 2 +
      (2 * σ ^ 2) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) =
      Matrix.diagonal fun j : Fin (2 * k) ↦
        (channelModulusVec h_c j) ^ 2 + 2 * σ ^ 2 := by
    rw [channelModulusDiag, Matrix.diagonal_pow]
    ext j₁ j₂
    by_cases hij : j₁ = j₂
    · subst hij; simp
    · simp [hij]
  rw [hdiag]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun j ↦
    mul_inv_cancel₀ (ne_of_gt (channelModulusVec_sq_add_pos h_c hreg j)))

/-- Matrix inverse formula `W_s = H_r^2 (H_r^2 + 2 σ^2 I)^{-1}`. -/
theorem mmseSignalMatrix_eq_mul_inv {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ}
    (hreg : σ ≠ 0 ∨ ∀ i, h_c i ≠ 0) :
    mmseSignalMatrix h_c σ =
      channelModulusDiag h_c ^ 2 *
        (channelModulusDiag h_c ^ 2 +
          (2 * σ ^ 2) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))⁻¹ := by
  rw [inv_channelModulusDiag_sq_add h_c hreg, channelModulusDiag, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal, mmseSignalMatrix]
  simp_rw [div_eq_mul_inv]
  rfl

/-- Matrix inverse formula `W_n = H_r (H_r^2 + 2 σ^2 I)^{-1}`. -/
theorem mmseNoiseMatrix_eq_mul_inv {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ}
    (hreg : σ ≠ 0 ∨ ∀ i, h_c i ≠ 0) :
    mmseNoiseMatrix h_c σ =
      channelModulusDiag h_c *
        (channelModulusDiag h_c ^ 2 +
          (2 * σ ^ 2) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))⁻¹ := by
  rw [inv_channelModulusDiag_sq_add h_c hreg, channelModulusDiag,
    Matrix.diagonal_mul_diagonal, mmseNoiseMatrix]
  simp_rw [div_eq_mul_inv]

/-- `channelModulusDiag h_c` is Hermitian (symmetric). -/
theorem isHermitian_channelModulusDiag {k : ℕ} (h_c : Fin k → ℂ) :
    (channelModulusDiag h_c).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- `mmseSignalMatrix h_c σ` is Hermitian (symmetric). -/
theorem isHermitian_mmseSignalMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    (mmseSignalMatrix h_c σ).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- `mmseNoiseMatrix h_c σ` is Hermitian (symmetric). -/
theorem isHermitian_mmseNoiseMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    (mmseNoiseMatrix h_c σ).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- `channelModulusDiag h_c` is positive semidefinite. -/
theorem posSemidef_channelModulusDiag {k : ℕ} (h_c : Fin k → ℂ) :
    (channelModulusDiag h_c).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  by_cases hj : j.val < k <;> simp [hj, Nat.le_of_not_lt]

/-- `mmseSignalMatrix h_c σ` is positive semidefinite. -/
theorem posSemidef_mmseSignalMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    (mmseSignalMatrix h_c σ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ by positivity

/-- `mmseNoiseMatrix h_c σ` is positive semidefinite. -/
theorem posSemidef_mmseNoiseMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    (mmseNoiseMatrix h_c σ).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  by_cases hj : j.val < k
  · simp only [channelModulusVec_apply_lt h_c j hj]; positivity
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
    simp only [channelModulusVec_apply_ge h_c j hjge]; positivity

/-- The squared MMSE noise matrix `W_n^2` is positive semidefinite. -/
theorem posSemidef_sq_mmseNoiseMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    ((mmseNoiseMatrix h_c σ) ^ 2).PosSemidef := by
  rw [mmseNoiseMatrix, Matrix.diagonal_pow]
  exact Matrix.PosSemidef.diagonal fun _ ↦ sq_nonneg _

/-- Every diagonal entry of `mmseNoiseMatrix h_c σ` is nonzero when all channel gains
`h_c i` are nonzero. -/
theorem mmseNoiseMatrix_diag_ne_zero {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (hh : ∀ i, h_c i ≠ 0) (j : Fin (2 * k)) :
    mmseNoiseMatrix h_c σ j j ≠ 0 := by
  by_cases hj : j.val < k
  · rw [mmseNoiseMatrix_apply_lt h_c σ j hj]
    have hnorm : 0 < ‖h_c ⟨j.val, hj⟩‖ := norm_pos_iff.mpr (hh ⟨j.val, hj⟩)
    positivity
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
    rw [mmseNoiseMatrix_apply_ge h_c σ j hjge]
    have hnorm : 0 < ‖h_c ⟨j.val - k, by omega⟩‖ :=
      norm_pos_iff.mpr (hh ⟨j.val - k, by omega⟩)
    positivity

/-- The squared MMSE noise matrix `W_n^2` is positive definite when all channel gains
`h_c i` are nonzero. -/
theorem posDef_sq_mmseNoiseMatrix {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (hh : ∀ i, h_c i ≠ 0) :
    ((mmseNoiseMatrix h_c σ) ^ 2).PosDef := by
  rw [mmseNoiseMatrix, Matrix.diagonal_pow]
  refine Matrix.PosDef.diagonal fun j ↦ ?_
  have hne : mmseNoiseMatrix h_c σ j j ≠ 0 := mmseNoiseMatrix_diag_ne_zero h_c σ hh j
  simp only [mmseNoiseMatrix, Matrix.diagonal_apply_eq] at hne
  exact sq_pos_of_ne_zero hne

/-! ### Channel transmission, MMSE equalization, and normalization-reshape -/

/-- Complex baseband Rayleigh fading channel output `y_{c, i} = h_{c, i} x_{c, i} + n_{c, i}`. -/
def rayleighChannelOutput {k : ℕ} (h_c x_c n_c : Fin k → ℂ) : Fin k → ℂ :=
  fun i ↦ h_c i * x_c i + n_c i

/-- Unfolding formula for `rayleighChannelOutput`. -/
theorem rayleighChannelOutput_def {k : ℕ} (h_c x_c n_c : Fin k → ℂ) :
    rayleighChannelOutput h_c x_c n_c = fun i ↦ h_c i * x_c i + n_c i :=
  rfl

/-- Coordinate evaluation of `rayleighChannelOutput`. -/
@[simp]
theorem rayleighChannelOutput_apply {k : ℕ} (h_c x_c n_c : Fin k → ℂ) (i : Fin k) :
    rayleighChannelOutput h_c x_c n_c i = h_c i * x_c i + n_c i :=
  rfl

/-- Per-subchannel complex MMSE equalizer
`y_{eq, i} = h_{c, i}^* y_{c, i} / (|h_{c, i}|^2 + 2 σ^2)`. -/
def mmseEqualize {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (y_c : Fin k → ℂ) : Fin k → ℂ :=
  fun i ↦ (star (h_c i) * y_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)

/-- Unfolding formula for `mmseEqualize`. -/
theorem mmseEqualize_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (y_c : Fin k → ℂ) :
    mmseEqualize h_c σ y_c =
      fun i ↦ (star (h_c i) * y_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Coordinate evaluation of `mmseEqualize`. -/
@[simp]
theorem mmseEqualize_apply {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (y_c : Fin k → ℂ) (i : Fin k) :
    mmseEqualize h_c σ y_c i =
      (star (h_c i) * y_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Continuity of `mmseEqualize h_c σ`. -/
@[fun_prop]
theorem continuous_mmseEqualize {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    Continuous (mmseEqualize h_c σ) :=
  continuous_pi fun i ↦ by simp only [mmseEqualize_apply]; fun_prop

/-- Measurability of `mmseEqualize h_c σ`. -/
@[fun_prop]
theorem measurable_mmseEqualize {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) :
    Measurable (mmseEqualize h_c σ) :=
  (continuous_mmseEqualize h_c σ).measurable

/-- Explicit coordinate form of the MMSE equalizer output on a Rayleigh fading channel output. -/
theorem mmseEqualize_rayleighChannelOutput {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x_c n_c : Fin k → ℂ) (i : Fin k) :
    mmseEqualize h_c σ (rayleighChannelOutput h_c x_c n_c) i =
      (((‖h_c i‖ ^ 2 : ℝ) : ℂ) * x_c i + star (h_c i) * n_c i) /
        ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ) := by
  simp only [mmseEqualize_apply, rayleighChannelOutput_apply]
  have hmul : star (h_c i) * (h_c i * x_c i + n_c i) =
      ((‖h_c i‖ ^ 2 : ℝ) : ℂ) * x_c i + star (h_c i) * n_c i := by
    rw [mul_add, ← mul_assoc, Complex.star_def, Complex.conj_mul']; norm_cast
  rw [hmul]

/-- Post-equalization normalization by `(1 + σ^2)^{-1/2}` and reshaping from `ℂ^k` to
`ℝ^(2 * k)`. -/
def normalizeReshape (k : ℕ) (σ : ℝ) (y_eq : Fin k → ℂ) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  (1 / Real.sqrt (1 + σ ^ 2)) • (realToComplexSymbols k).symm y_eq

/-- Unfolding formula for `normalizeReshape`. -/
theorem normalizeReshape_def (k : ℕ) (σ : ℝ) (y_eq : Fin k → ℂ) :
    normalizeReshape k σ y_eq =
      (1 / Real.sqrt (1 + σ ^ 2)) • (realToComplexSymbols k).symm y_eq :=
  rfl

/-- Evaluation of `normalizeReshape`. -/
@[simp]
theorem normalizeReshape_apply (k : ℕ) (σ : ℝ) (y_eq : Fin k → ℂ) :
    normalizeReshape k σ y_eq =
      (1 / Real.sqrt (1 + σ ^ 2)) • (realToComplexSymbols k).symm y_eq :=
  rfl

/-- End-to-end normalized real received vector `y_r` under Rayleigh fading with MMSE
equalization. -/
def rayleighNormalizedOutput {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) (n_c : Fin k → ℂ) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  normalizeReshape k σ
    (mmseEqualize h_c σ (rayleighChannelOutput h_c (realToComplexSymbols k x) n_c))

/-- Unfolding formula for `rayleighNormalizedOutput`. -/
theorem rayleighNormalizedOutput_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) (n_c : Fin k → ℂ) :
    rayleighNormalizedOutput h_c σ x n_c =
      normalizeReshape k σ
        (mmseEqualize h_c σ (rayleighChannelOutput h_c (realToComplexSymbols k x) n_c)) :=
  rfl

private theorem realToComplexSymbols_symm_mmseSignal {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (realToComplexSymbols k).symm
        (fun i ↦ (((‖h_c i‖ ^ 2 : ℝ) : ℂ) * realToComplexSymbols k x i) /
          ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) =
      (mmseSignalMatrix h_c σ).toEuclideanLin x := by
  have hscale : ∀ (a b : ℝ) (z : ℂ), ((a : ℂ) * z) / (b : ℂ) = ((a / b : ℝ) : ℂ) * z := by
    intro a b z
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_right_comm, ← Complex.ofReal_mul,
      ← div_eq_mul_inv]
  ext j
  change _ = ((mmseSignalMatrix h_c σ) *ᵥ x.ofLp) j
  rw [mmseSignalMatrix, Matrix.mulVec_diagonal]
  by_cases hj : j.val < k
  · simp only [realToComplexSymbols_symm_apply_lt _ _ j hj,
      channelModulusVec_apply_lt h_c j hj, hscale, Complex.re_ofReal_mul,
      realToComplexSymbols_apply_re]
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
    have hjlt : j.val < 2 * k := j.isLt
    have hfin : (⟨(j.val - k) + k, by omega⟩ : Fin (2 * k)) = j :=
      Fin.ext (Nat.sub_add_cancel hjge)
    simp only [realToComplexSymbols_symm_apply_ge _ _ j hjge,
      channelModulusVec_apply_ge h_c j hjge, hscale, Complex.im_ofReal_mul,
      realToComplexSymbols_apply_im, hfin]

/-- Decomposition of the normalized MMSE-equalized Rayleigh output into attenuated signal
plus equalized noise: `y_r = (1 + σ^2)^{-1/2} (W_s x + n_r)`. -/
theorem rayleighNormalizedOutput_eq {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) (n_c : Fin k → ℂ) :
    rayleighNormalizedOutput h_c σ x n_c =
      (1 / Real.sqrt (1 + σ ^ 2)) •
        ((mmseSignalMatrix h_c σ).toEuclideanLin x +
          (realToComplexSymbols k).symm (mmseEqualize h_c σ n_c)) := by
  rw [rayleighNormalizedOutput_def, normalizeReshape_def]
  congr 1
  have hsplit : mmseEqualize h_c σ (rayleighChannelOutput h_c (realToComplexSymbols k x) n_c) =
      (fun i ↦ (((‖h_c i‖ ^ 2 : ℝ) : ℂ) * realToComplexSymbols k x i) /
        ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)) +
      mmseEqualize h_c σ n_c := by
    ext i
    rw [mmseEqualize_rayleighChannelOutput, Pi.add_apply, mmseEqualize_apply, add_div]
  rw [hsplit, map_add, realToComplexSymbols_symm_mmseSignal]

/-! ### Gaussian channel laws and conditional distributions -/

/-- Complex additive white Gaussian noise law `CN(0, 2 σ^2 I_k)`. -/
def complexNoiseLaw (k : ℕ) (σ : ℝ) : Measure (Fin k → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ))

/-- Unfolding formula for `complexNoiseLaw`. -/
theorem complexNoiseLaw_def (k : ℕ) (σ : ℝ) :
    complexNoiseLaw k σ =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  rfl

/-- Complex Rayleigh fading channel gain law `CN(0, I_k)`. -/
def rayleighFadingLaw (k : ℕ) : Measure (Fin k → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin k) (Fin k) ℂ)

/-- Unfolding formula for `rayleighFadingLaw`. -/
theorem rayleighFadingLaw_def (k : ℕ) :
    rayleighFadingLaw k =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin k) (Fin k) ℂ) :=
  rfl

private def realBlockIdx (k : ℕ) (j : Fin (2 * k)) : Fin k ⊕ Fin k :=
  if hj : j.val < k then Sum.inl ⟨j.val, hj⟩
  else Sum.inr ⟨j.val - k, by omega⟩

private theorem realBlockIdx_injective (k : ℕ) : Function.Injective (realBlockIdx k) := by
  intro j₁ j₂ h
  have hj₁lt : j₁.val < 2 * k := j₁.isLt
  have hj₂lt : j₂.val < 2 * k := j₂.isLt
  unfold realBlockIdx at h
  split_ifs at h <;> first
    | exact Fin.ext (Fin.mk.inj (Sum.inl.inj h))
    | exact Fin.ext (by
        have hval : j₁.val - k = j₂.val - k := Fin.mk.inj (Sum.inr.inj h)
        omega)

private def realBlockSymmMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun j s ↦ if s = realBlockIdx k j then 1 else 0

private theorem toEuclideanLin_realBlockSymmMatrix (k : ℕ)
    (y : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    (realBlockSymmMatrix k).toEuclideanLin y = (realBlockEquiv k).symm y := by
  ext j
  change (∑ s : Fin k ⊕ Fin k, (if s = realBlockIdx k j then (1 : ℝ) else 0) * y s) =
    (realBlockEquiv k).symm y j
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hj : j.val < k
  · simp [realBlockIdx, hj]
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
    simp [realBlockIdx, hj, hjge]

private theorem realBlockSymmMatrix_mul_fromBlocks_diagonal (k : ℕ) (d : Fin k → ℝ) :
    realBlockSymmMatrix k *
        Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) *
        (realBlockSymmMatrix k)ᵀ =
      Matrix.diagonal fun j : Fin (2 * k) ↦
        if hj : j.val < k then d ⟨j.val, hj⟩ else d ⟨j.val - k, by omega⟩ := by
  let M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)
  ext j₁ j₂
  rw [Matrix.mul_apply]
  have hcol : (∑ s : Fin k ⊕ Fin k,
        (realBlockSymmMatrix k * M) j₁ s * (realBlockSymmMatrix k)ᵀ s j₂) =
      (realBlockSymmMatrix k * M) j₁ (realBlockIdx k j₂) := by
    simp [realBlockSymmMatrix]
  have hrow : (∑ s : Fin k ⊕ Fin k, realBlockSymmMatrix k j₁ s * M s (realBlockIdx k j₂)) =
      M (realBlockIdx k j₁) (realBlockIdx k j₂) := by
    simp [realBlockSymmMatrix]
  rw [hcol]
  change (∑ s : Fin k ⊕ Fin k, realBlockSymmMatrix k j₁ s * M s (realBlockIdx k j₂)) = _
  rw [hrow]
  by_cases hij : j₁ = j₂
  · subst hij; simp only [Matrix.diagonal_apply_eq, M, realBlockIdx]; split_ifs <;> simp
  · have hne : realBlockIdx k j₁ ≠ realBlockIdx k j₂ := fun h ↦ hij (realBlockIdx_injective k h)
    rw [Matrix.diagonal_apply_ne _ hij]
    rcases h₁ : realBlockIdx k j₁ with i₁ | i₁ <;>
      rcases h₂ : realBlockIdx k j₂ with i₂ | i₂ <;>
      simp_all [M, Matrix.diagonal_apply_ne]

private theorem map_realToComplexSymbols_symm_properComplexGaussianMeasure
    (k : ℕ) (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.diagonal fun i : Fin k ↦ (d i : ℂ))).map
      (realToComplexSymbols k).symm =
      ProbabilityTheory.multivariateGaussian 0
        (Matrix.diagonal fun j : Fin (2 * k) ↦
          if hj : j.val < k then d ⟨j.val, hj⟩ / 2 else d ⟨j.val - k, by omega⟩ / 2) := by
  let C : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i : Fin k ↦ (d i : ℂ)
  have hC : C.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hd i)
  have hrealCov : TauCeti.Probability.complexGaussianRealCovariance C =
      (2⁻¹ : ℝ) • Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
    have hCmap : C = (Matrix.diagonal d).map (algebraMap ℝ ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [C, hij]
    rw [TauCeti.Probability.complexGaussianRealCovariance_def, hCmap, Matrix.realify_map_ofReal]
  have hsymm : ((realToComplexSymbols k).symm : (Fin k → ℂ) → EuclideanSpace ℝ (Fin (2 * k))) =
      (fun y : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
        (realBlockSymmMatrix k).toEuclideanLin y + 0) ∘
        TauCeti.complexToRealEuclidean (Fin k) :=
    funext fun z ↦ by simp [realToComplexSymbols, toEuclideanLin_realBlockSymmMatrix]
  have hpos : (TauCeti.Probability.complexGaussianRealCovariance C).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hmeasReal : Measurable (TauCeti.complexToRealEuclidean (Fin k)) :=
    (TauCeti.complexToRealEuclidean (Fin k)).continuous.measurable
  rw [hsymm, ← Measure.map_map (by fun_prop) hmeasReal,
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure,
    TauCeti.Probability.map_affine_multivariateGaussian _ hpos (realBlockSymmMatrix k) 0]
  simp only [map_zero, add_zero]
  rw [hrealCov, Matrix.mul_smul, Matrix.smul_mul, realBlockSymmMatrix_mul_fromBlocks_diagonal,
    ← Matrix.diagonal_smul]
  congr 2
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  split_ifs <;> rfl

/-- The post-equalization noise vector `n_r` under `complexNoiseLaw k σ` follows the centered
real multivariate Gaussian distribution `N(0, σ^2 W_n^2)`. -/
theorem equalizedNoiseLaw_eq {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (hσ : 0 ≤ σ) :
    (complexNoiseLaw k σ).map (fun n_c ↦ (realToComplexSymbols k).symm (mmseEqualize h_c σ n_c)) =
      ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • (mmseNoiseMatrix h_c σ) ^ 2) := by
  let L : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal fun i : Fin k ↦ star (h_c i) / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ)
  have hL : (fun n_c : Fin k → ℂ ↦ mmseEqualize h_c σ n_c) = fun n_c ↦ L *ᵥ n_c + 0 :=
    funext fun n_c ↦ funext fun i ↦ by
      simp [L, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hCn : ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
    have hre : ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) =
        (2 * σ ^ 2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [hre]
    exact Matrix.PosSemidef.one.smul (mul_nonneg zero_le_two (pow_nonneg hσ 2))
  let d : Fin k → ℝ := fun i ↦ 2 * σ ^ 2 * (‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2)) ^ 2
  have hcov : L * ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) * Lᴴ =
      Matrix.diagonal fun i : Fin k ↦ (d i : ℂ) := by
    have hLconj : Lᴴ = Matrix.diagonal fun i : Fin k ↦
        h_c i / ((‖h_c i‖ ^ 2 + 2 * σ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
    rw [hLconj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, d]
      have hmul : star (h_c i) * h_c i = ((‖h_c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      have hreal : (2 * σ ^ 2 * ‖h_c i‖ ^ 2) / (‖h_c i‖ ^ 2 + 2 * σ ^ 2) ^ 2 =
          2 * σ ^ 2 * (‖h_c i‖ / (‖h_c i‖ ^ 2 + 2 * σ ^ 2)) ^ 2 := by
        rw [div_pow]; ring
      rw [div_mul_div_comm, hmul, ← sq, ← hreal]
      push_cast; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hd : ∀ i, 0 ≤ d i := fun i ↦
    mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hσ 2)) (sq_nonneg _)
  have hcomp : (fun n_c : Fin k → ℂ ↦
        (realToComplexSymbols k).symm (mmseEqualize h_c σ n_c)) =
      (realToComplexSymbols k).symm ∘ (fun n_c ↦ L *ᵥ n_c + 0) :=
    funext fun n_c ↦ by rw [Function.comp_apply, congr_fun hL n_c, add_zero]
  have hmeasSymm : Measurable ((realToComplexSymbols k).symm :
      (Fin k → ℂ) → EuclideanSpace ℝ (Fin (2 * k))) :=
    (realToComplexSymbols k).symm.continuous.measurable
  rw [hcomp, ← Measure.map_map hmeasSymm (by fun_prop), complexNoiseLaw_def,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hCn L 0,
    Matrix.mulVec_zero, add_zero, hcov,
    map_realToComplexSymbols_symm_properComplexGaussianMeasure k d hd]
  congr 1
  rw [mmseNoiseMatrix, Matrix.diagonal_pow, ← Matrix.diagonal_smul]
  ext j₁ j₂
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hlt : j₁.val < k
    · simp only [Matrix.diagonal_apply_eq, hlt, dite_true, Pi.smul_apply, Pi.pow_apply,
        channelModulusVec_apply_lt h_c j₁ hlt, smul_eq_mul, d]
      ring
    · have hjge : k ≤ j₁.val := Nat.le_of_not_lt hlt
      simp only [Matrix.diagonal_apply_eq, hlt, dite_false, Pi.smul_apply, Pi.pow_apply,
        channelModulusVec_apply_ge h_c j₁ hjge, smul_eq_mul, d]
      ring
  · simp [Matrix.diagonal_apply_ne _ hj]

private theorem inv_sqrt_one_add_sq_mul_sq (σ : ℝ) :
    (1 / Real.sqrt (1 + σ ^ 2)) ^ 2 * σ ^ 2 = σ ^ 2 / (1 + σ ^ 2) := by
  have hpos : 0 < 1 + σ ^ 2 := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos), one_div_mul_eq_div]

/-- Conditional distribution of the normalized MMSE-equalized Rayleigh fading output `y_r` given
real symbol vector `x` and channel realization `h_c`:
`p(y_r | x, h_c) ~ N((1 + σ^2)^{-1/2} W_s x, (σ^2 / (1 + σ^2)) W_n^2)`. -/
theorem rayleigh_conditional_distribution {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (complexNoiseLaw k σ).map (rayleighNormalizedOutput h_c σ x) =
      ProbabilityTheory.multivariateGaussian
        ((1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x)
        ((σ ^ 2 / (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ) ^ 2) := by
  let c : ℝ := 1 / Real.sqrt (1 + σ ^ 2)
  let m : EuclideanSpace ℝ (Fin (2 * k)) := c • (mmseSignalMatrix h_c σ).toEuclideanLin x
  have hmap : rayleighNormalizedOutput h_c σ x =
      (fun z : EuclideanSpace ℝ (Fin (2 * k)) ↦ m + c • z) ∘
        (fun n_c ↦ (realToComplexSymbols k).symm (mmseEqualize h_c σ n_c)) :=
    funext fun n_c ↦ by simp only [Function.comp_apply, rayleighNormalizedOutput_eq, smul_add, m, c]
  have hS : (σ ^ 2 • (mmseNoiseMatrix h_c σ) ^ 2).PosSemidef :=
    (posSemidef_sq_mmseNoiseMatrix h_c σ).smul (pow_nonneg hσ 2)
  have hmeasNoise : Measurable (fun n_c : Fin k → ℂ ↦
      (realToComplexSymbols k).symm (mmseEqualize h_c σ n_c)) :=
    ((realToComplexSymbols k).symm.continuous.comp (continuous_mmseEqualize h_c σ)).measurable
  rw [hmap, ← Measure.map_map (by fun_prop) hmeasNoise, equalizedNoiseLaw_eq h_c σ hσ,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS m c, smul_zero, add_zero, smul_smul,
    inv_sqrt_one_add_sq_mul_sq]

/-- End-to-end normalized real received vector `y_r` under the AWGN channel without equalization:
`y_r = (1 + σ^2)^{-1/2} \mathrm{real}(x_c + n_c)`. -/
def awgnNormalizedOutput {k : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin (2 * k)))
    (n_c : Fin k → ℂ) : EuclideanSpace ℝ (Fin (2 * k)) :=
  normalizeReshape k σ (realToComplexSymbols k x + n_c)

/-- Unfolding formula for `awgnNormalizedOutput`. -/
theorem awgnNormalizedOutput_def {k : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin (2 * k)))
    (n_c : Fin k → ℂ) :
    awgnNormalizedOutput σ x n_c = normalizeReshape k σ (realToComplexSymbols k x + n_c) :=
  rfl

/-- Conditional distribution of the normalized AWGN channel output `y_r` given real symbol
vector `x`: `p(y_r | x) ~ N((1 + σ^2)^{-1/2} x, (σ^2 / (1 + σ^2)) I_{2k})`. -/
theorem awgn_conditional_distribution {k : ℕ} (σ : ℝ) (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (complexNoiseLaw k σ).map (awgnNormalizedOutput σ x) =
      ProbabilityTheory.multivariateGaussian
        ((1 / Real.sqrt (1 + σ ^ 2)) • x)
        ((σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) := by
  let c : ℝ := 1 / Real.sqrt (1 + σ ^ 2)
  let m : EuclideanSpace ℝ (Fin (2 * k)) := c • x
  have hmap : awgnNormalizedOutput σ x =
      (fun z : EuclideanSpace ℝ (Fin (2 * k)) ↦ m + c • z) ∘
        (realToComplexSymbols k).symm :=
    funext fun n_c ↦ by
      simp only [Function.comp_apply, awgnNormalizedOutput_def, normalizeReshape_def, map_add,
        ContinuousLinearEquiv.symm_apply_apply, smul_add, m, c]
  have hnoise : (complexNoiseLaw k σ).map (realToComplexSymbols k).symm =
      ProbabilityTheory.multivariateGaussian 0
        (σ ^ 2 • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) := by
    have hCeq : ((2 * (σ : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) =
        Matrix.diagonal fun _ : Fin k ↦ ((2 * σ ^ 2 : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [complexNoiseLaw_def, hCeq,
      map_realToComplexSymbols_symm_properComplexGaussianMeasure k (fun _ ↦ 2 * σ ^ 2)
        (fun _ ↦ mul_nonneg zero_le_two (pow_nonneg hσ 2))]
    congr 1
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    ext j₁ j₂
    by_cases hij : j₁ = j₂
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hS : (σ ^ 2 • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (pow_nonneg hσ 2)
  have hmeasSymm : Measurable ((realToComplexSymbols k).symm :
      (Fin k → ℂ) → EuclideanSpace ℝ (Fin (2 * k))) :=
    (realToComplexSymbols k).symm.continuous.measurable
  rw [hmap, ← Measure.map_map (by fun_prop) hmeasSymm, hnoise,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hS m c, smul_zero, add_zero, smul_smul,
    inv_sqrt_one_add_sq_mul_sq]

/-- Reparameterization of the normalized MMSE-equalized Rayleigh output in terms of a standard
Gaussian vector `ε ~ N(0, I_{2k})`:
`y_r = (1 + σ^2)^{-1/2} W_s x + (σ / (1 + σ^2)^{1/2}) W_n ε`. -/
theorem rayleigh_reparameterization_eq {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))).map
        (fun ε ↦ (1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x +
          (σ / Real.sqrt (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) =
      ProbabilityTheory.multivariateGaussian
        ((1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x)
        ((σ ^ 2 / (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ) ^ 2) := by
  let L : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
    (σ / Real.sqrt (1 + σ ^ 2)) • mmseNoiseMatrix h_c σ
  let c : EuclideanSpace ℝ (Fin (2 * k)) :=
    (1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k))) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]; simp
  have hmap : (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        (1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x +
          (σ / Real.sqrt (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) =
      fun ε ↦ L.toEuclideanLin ε + c :=
    funext fun ε ↦ by simp [L, c, add_comm]
  have hcov : L * (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) * Lᵀ =
      (σ ^ 2 / (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ) ^ 2 := by
    have hsymm : (mmseNoiseMatrix h_c σ)ᵀ = mmseNoiseMatrix h_c σ :=
      (isHermitian_mmseNoiseMatrix h_c σ).eq
    have hpos : 0 < 1 + σ ^ 2 := by positivity
    have hcoeff : (σ / Real.sqrt (1 + σ ^ 2)) * (σ / Real.sqrt (1 + σ ^ 2)) =
        σ ^ 2 / (1 + σ ^ 2) := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (le_of_lt hpos)]
    rw [Matrix.mul_one]
    simp only [L, Matrix.transpose_smul, hsymm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hcoeff, ← sq]
  rw [hstd, hmap,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L c,
    LinearMap.map_zero, zero_add, hcov]

/-! ### Cumulative diffusion noise schedule -/

/-- Cumulative diffusion schedule product `\bar{α}_t = \prod_{i=1}^t α_i`. -/
def cumAlpha (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 t, α i

/-- Unfolding formula for `cumAlpha`. -/
theorem cumAlpha_def (α : ℕ → ℝ) (t : ℕ) :
    cumAlpha α t = ∏ i ∈ Finset.Icc 1 t, α i :=
  rfl

/-- At `t = 0`, the empty cumulative product `cumAlpha α 0` equals `1`. -/
@[simp]
theorem cumAlpha_zero (α : ℕ → ℝ) : cumAlpha α 0 = 1 := by simp [cumAlpha]

/-- At `t = 1`, `cumAlpha α 1` equals `α 1`. -/
@[simp]
theorem cumAlpha_one (α : ℕ → ℝ) : cumAlpha α 1 = α 1 := by simp [cumAlpha]

/-- Recurrence relation `cumAlpha α (t + 1) = cumAlpha α t * α (t + 1)`. -/
theorem cumAlpha_succ (α : ℕ → ℝ) (t : ℕ) :
    cumAlpha α (t + 1) = cumAlpha α t * α (t + 1) := by
  rw [cumAlpha, Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1), cumAlpha]

/-- Positivity of `cumAlpha α t` when all schedule factors are positive. -/
theorem cumAlpha_pos (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (t : ℕ) :
    0 < cumAlpha α t :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- Strict antitonicity of `t ↦ cumAlpha α t` when `α_i ∈ (0, 1)`. -/
theorem cumAlpha_strictAnti (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1) :
    StrictAnti (cumAlpha α) := by
  refine strictAnti_nat_of_succ_lt fun t ↦ ?_
  rw [cumAlpha_succ]
  exact mul_lt_of_lt_one_right (cumAlpha_pos α hpos t) (hlt (t + 1))

/-- Strict upper bound `cumAlpha α t < 1` for `t ≥ 1` when `α_i ∈ (0, 1)`. -/
theorem cumAlpha_lt_one (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    cumAlpha α t < 1 := by
  simpa using cumAlpha_strictAnti α hpos hlt ht

/-- Positivity of `1 - cumAlpha α t` for `t ≥ 1` when `α_i ∈ (0, 1)`. -/
theorem one_sub_cumAlpha_pos (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    0 < 1 - cumAlpha α t :=
  sub_pos.mpr (cumAlpha_lt_one α hpos hlt ht)

end Papers.arxiv_2309_08895
