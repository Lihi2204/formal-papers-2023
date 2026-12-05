module

public import Papers.arxiv_2311_03109.RitzAugmentation

/-!
# Einstein-Product Principal Component Analysis and Approximation Metrics

Formalization of Section 4 (`\label{sec PCA}`, lines 620–672) and the mathematical
residual, compression, and facial-recognition metrics of Section 5 (`\label{sec 5}`, lines 678–690,
894–901, 944–948) of *Tensor Golub Kahan based on Einstein product* (`arXiv:2311.03109`,
`Tsvds-Einstein_V4.tex`):

1. **Einstein-product PCA and Facial Recognition (Section 4, Algorithm 3 `\label{alg 3}`)**:
   - Column-major spatial reshaping `Matrix.reshapeImage` mapping a third-order color image
     `MultiIdx ![ℓ, p, n] → ℝ` to `MultiIdx ![ℓ * p, n] → ℝ` (`reshape(I_i, [ℓ p, n])`), proving
     Frobenius inner-product and norm isometry (`Matrix.frobeniusInner_reshapeImage`,
     `Matrix.frobeniusNorm_reshapeImage`).
   - Mean image `Matrix.pcaMeanImage` (`M = (1 / N) ∑_{i=1}^N X_i`, guarded for `0 < N`),
     centered training tensor `Matrix.pcaCenteredTraining` (`\widebar{\mathcal{X}}(:,:,i) = X_i - M`
     viewed in `EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ N) ℝ`), and zero-sum centering identity
     `Matrix.sum_pcaCenteredSlice_eq_zero`.
   - Left singular projector tensor `Matrix.pcaProjector` (`\mathcal{U}_k = [U_1, ..., U_k]` in
     `EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ k) ℝ`), training-set projection
     `Matrix.pcaProjectTraining` (`\mathcal{U}_k^T *_2 \widebar{\mathcal{X}}`), test-image
     projection `Matrix.pcaProjectTest` (`\mathcal{U}_k^T *_2 (reshape(I_0, [ℓ p, n]) - M)`),
     slice-action theorem `Matrix.pcaProjectTraining_col_eq_pcaProjectTest`, Bessel contraction
     bound `Matrix.frobeniusNorm_pcaProjectTest_le`, and exact minimum projected distance
     `Matrix.pcaMinDist` (`d = min_{i=1,...,N} ‖P(:,:,i) - P_0‖_F`) + nearest-neighbor classifier
     `Matrix.pcaClosestIndex` (`Algorithm 3`).
2. **Triplet Residual, Global Residual, Relative Compression Error, and Identification Rate
   (Section 5)**:
   - Triplet residual norm `Matrix.tripletResNorm` (`‖A *_N V_i - s_i U_i‖_F`, line 682) and
     global residual norm `Matrix.globalResNorm` (`‖A *_N V - U *_1 S‖_F`, line 686), proving the
     exact Pythagorean identity `globalResNorm^2 = ∑_{i=1}^k tripletResNorm_i^2` and its vanishing
     on AELB/LBR triplets (`Matrix.tripletResNorm_approx_eq_zero`,
     `Matrix.globalResNorm_approx_eq_zero`).
   - Low-rank dyadic approximation `Matrix.approxTruncTensor` and relative compression error
     `Matrix.relativeCompressionError` (`‖A - A_k‖_F / ‖A‖_F`, line 898), together with the exact
     Eckart–Young–Mirsky lower bound `‖A - D.trunc k‖_F / ‖A‖_F ≤ relativeCompressionError A ...`
     for nonzero `A`.
   - Identification rate `Matrix.identificationRate` (`(recognized / total) * 100`, line 946) with
     `0 ≤ IR ≤ 100` bounds under `0 < total` and `recognized ≤ total`.

## Main declarations

* `Matrix.reshapeImageIdxEquiv`, `Matrix.reshapeImage`, `Matrix.frobeniusInner_reshapeImage`,
  `Matrix.frobeniusNorm_reshapeImage`.
* `Matrix.pcaMeanImage`, `Matrix.pcaCenteredTraining`, `Matrix.sum_pcaCenteredSlice_eq_zero`,
  `Matrix.pcaProjector`, `Matrix.pcaProjectTraining`, `Matrix.pcaProjectTest`,
  `Matrix.pcaProjectTraining_col_eq`, `Matrix.frobeniusNorm_pcaProjectTest_le`,
  `Matrix.pcaMinDist`, `Matrix.pcaClosestIndex`, `Matrix.pcaClosestIndex_attains_minDist`.
* `Matrix.tripletResNorm`, `Matrix.globalResNorm`, `Matrix.sq_globalResNorm_eq_sum_sq`,
  `Matrix.tripletResNorm_approx_eq_zero`, `Matrix.globalResNorm_approx_eq_zero`.
* `Matrix.approxTruncTensor`, `Matrix.relativeCompressionError`,
  `Matrix.einsteinRank_approxTruncTensor_le`, `Matrix.relativeCompressionError_ge_exact_trunc`.
* `Matrix.identificationRate`, `Matrix.identificationRate_bounds`.

## Source correspondence

Corresponds to `Tsvds-Einstein_V4.tex`:
* Section 4 (`\label{sec PCA}`, Algorithm 3 `\label{alg 3}`, lines 620–672):
  `Matrix.reshapeImage`, `Matrix.pcaMeanImage`, `Matrix.pcaCenteredTraining`,
  `Matrix.pcaProjector`, `Matrix.pcaProjectTraining`, `Matrix.pcaProjectTest`,
  `Matrix.pcaMinDist`, `Matrix.pcaClosestIndex`, `Matrix.pcaClosestIndex_attains_minDist`.
* Section 5.1 residual norms (`Res.norm` and `GRes.norm`, lines 680–688):
  `Matrix.tripletResNorm`, `Matrix.globalResNorm`, `Matrix.sq_globalResNorm_eq_sum_sq`,
  `Matrix.tripletResNorm_approx_eq_zero`, `Matrix.globalResNorm_approx_eq_zero`.
* Section 5.2 relative compression error (lines 897–900):
  `Matrix.approxTruncTensor`, `Matrix.relativeCompressionError`,
  `Matrix.einsteinRank_approxTruncTensor_le`, `Matrix.relativeCompressionError_ge_exact_trunc`.
* Section 5.3 identification rate (`IR`, lines 944–947):
  `Matrix.identificationRate`, `Matrix.identificationRate_bounds`.

## Formalization Notes

None on mathematical formulas (lines 642 and 644 contain a minor typographical slip writing
`ℝ^{ℓ × p}` and `ℝ^{ℓ × p × k}` for the reshaped spatial dimensions `ℝ^{(ℓ p) × n}` and
`ℝ^{(ℓ p) × n × k}` already established on lines 636, 646, 647, and 941).
-/

@[expose] public section

namespace Papers.arxiv_2311_03109

open Matrix PaperLib.Matrix

/-! ### 1. Spatial Image Reshaping and Einstein-Product PCA (Section 4, Algorithm 3) -/

section EinsteinPCA

/-- Canonical index bijection `MultiIdx ![ℓ, p, n] ≃ MultiIdx ![ℓ * p, n]` folding the three
image modes `(i₀, i₁, i₂)` into `(colMajor(i₀, i₁), i₂)` via column-major linear indexing. -/
def reshapeImageIdxEquiv (ℓ p n : ℕ) : MultiIdx ![ℓ, p, n] ≃ MultiIdx ![ℓ * p, n] :=
  (colMajorEquiv ![ℓ, p, n]).trans <|
    (finCongr (by simp [Fin.prod_univ_three, Fin.prod_univ_two])).trans
      (colMajorEquiv ![ℓ * p, n]).symm

/-- Definitional expansion of `Matrix.reshapeImageIdxEquiv`. -/
theorem reshapeImageIdxEquiv_def (ℓ p n : ℕ) :
    reshapeImageIdxEquiv ℓ p n =
      (colMajorEquiv ![ℓ, p, n]).trans
        ((finCongr (by simp [Fin.prod_univ_three, Fin.prod_univ_two])).trans
          (colMajorEquiv ![ℓ * p, n]).symm) := rfl

/-- Spatial image reshaping `X_i = reshape(I_i, [ℓ p, n])` (Section 4, line 636). -/
def reshapeImage {ℓ p n : ℕ} (img : MultiIdx ![ℓ, p, n] → ℝ) : MultiIdx ![ℓ * p, n] → ℝ :=
  fun idx ↦ img ((reshapeImageIdxEquiv ℓ p n).symm idx)

/-- Definitional expansion of `Matrix.reshapeImage`. -/
theorem reshapeImage_def {ℓ p n : ℕ} (img : MultiIdx ![ℓ, p, n] → ℝ) :
    reshapeImage img = fun idx ↦ img ((reshapeImageIdxEquiv ℓ p n).symm idx) := rfl

@[simp, grind =] theorem reshapeImage_apply {ℓ p n : ℕ} (img : MultiIdx ![ℓ, p, n] → ℝ)
    (idx : MultiIdx ![ℓ * p, n]) :
    reshapeImage img idx = img ((reshapeImageIdxEquiv ℓ p n).symm idx) := rfl

/-- `Matrix.reshapeImage` preserves the Frobenius inner product. -/
@[simp, grind =] theorem frobeniusInner_reshapeImage {ℓ p n : ℕ}
    (img₁ img₂ : MultiIdx ![ℓ, p, n] → ℝ) :
    frobeniusInner (reshapeImage img₁) (reshapeImage img₂) = frobeniusInner img₁ img₂ := by
  rw [frobeniusInner_def, frobeniusInner_def]
  exact (reshapeImageIdxEquiv ℓ p n).symm.sum_comp (fun x ↦ img₁ x * img₂ x)

/-- `Matrix.reshapeImage` preserves the Frobenius norm. -/
@[simp, grind =] theorem frobeniusNorm_reshapeImage {ℓ p n : ℕ}
    (img : MultiIdx ![ℓ, p, n] → ℝ) :
    frobeniusNorm (reshapeImage img) = frobeniusNorm img := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_reshapeImage]

/-- Empirical mean image `M = (1 / N) • ∑ i, reshapeImage (imgs i)` (line 639). -/
noncomputable def pcaMeanImage {ℓ p n s : ℕ} (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    MultiIdx ![ℓ * p, n] → ℝ :=
  (s : ℝ)⁻¹ • ∑ i : Fin s, reshapeImage (imgs i)

/-- Definitional expansion of `Matrix.pcaMeanImage`. -/
theorem pcaMeanImage_def {ℓ p n s : ℕ} (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    pcaMeanImage imgs = (s : ℝ)⁻¹ • ∑ i : Fin s, reshapeImage (imgs i) := rfl

/-- Centered training tensor `\widebar{\mathcal{X}}` of shape `(ℓ * p) × n × s`, represented as an
order-`(2, 1)` Einstein tensor `EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ s) ℝ` with slice `i`
equal to `reshapeImage (imgs i) - pcaMeanImage imgs` (line 641). -/
noncomputable def pcaCenteredTraining {ℓ p n s : ℕ} (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ s) ℝ :=
  einsteinStackTensor (Matrix.of fun idx i ↦ reshapeImage (imgs i) idx - pcaMeanImage imgs idx)

/-- Definitional expansion of `Matrix.pcaCenteredTraining`. -/
theorem pcaCenteredTraining_def {ℓ p n s : ℕ} (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    pcaCenteredTraining imgs =
      einsteinStackTensor
        (Matrix.of fun idx i ↦ reshapeImage (imgs i) idx - pcaMeanImage imgs idx) := rfl

/-- Zero-mean centering identity: when `0 < s`, the slices of `Matrix.pcaCenteredTraining imgs`
sum to zero. -/
theorem sum_pcaCenteredSlice_eq_zero {ℓ p n s : ℕ} (hs : 0 < s)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    (∑ i : Fin s, fun idx ↦ pcaCenteredTraining imgs idx (fun _ ↦ i)) = 0 := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  ext idx
  simp only [Finset.sum_apply, Pi.zero_apply, pcaCenteredTraining_def, einsteinStackTensor_apply,
    Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, pcaMeanImage_def, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, sub_self]

/-- Left singular projector tensor `\mathcal{U}_k = [U_1, ..., U_k]` in
`EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ k) ℝ` (line 644). -/
def pcaProjector {ℓ p n k : ℕ} (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ) :
    EinsteinTensor ![ℓ * p, n] (fun _ : Fin 1 ↦ k) ℝ :=
  einsteinStackTensor (Matrix.of fun idx j ↦ U j idx)

/-- Definitional expansion of `Matrix.pcaProjector`. -/
theorem pcaProjector_def {ℓ p n k : ℕ} (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ) :
    pcaProjector U = einsteinStackTensor (Matrix.of fun idx j ↦ U j idx) := rfl

/-- Projected training tensor `\mathcal{P} = \mathcal{U}_k^T *_2 \widebar{\mathcal{X}}` of shape
`k × s` (lines 646, 666). -/
noncomputable def pcaProjectTraining {ℓ p n s k : ℕ}
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    EinsteinTensor (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ s) ℝ :=
  einsteinMul (einsteinTranspose (pcaProjector U)) (pcaCenteredTraining imgs)

/-- Definitional expansion of `Matrix.pcaProjectTraining`. -/
theorem pcaProjectTraining_def {ℓ p n s k : ℕ}
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) :
    pcaProjectTraining U imgs =
      einsteinMul (einsteinTranspose (pcaProjector U)) (pcaCenteredTraining imgs) := rfl

/-- Projected test image `\mathcal{P}_0 = \mathcal{U}_k^T *_2 (reshape(I_0, [ℓ p, n]) - M)`
in `MultiIdx (fun _ : Fin 1 ↦ k) → ℝ` (line 647). -/
noncomputable def pcaProjectTest {ℓ p n s k : ℕ}
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) :
    MultiIdx (fun _ : Fin 1 ↦ k) → ℝ :=
  einsteinMulVec (einsteinTranspose (pcaProjector U))
    (reshapeImage testImg - pcaMeanImage imgs)

/-- Definitional expansion of `Matrix.pcaProjectTest`. -/
theorem pcaProjectTest_def {ℓ p n s k : ℕ}
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) :
    pcaProjectTest U imgs testImg =
      einsteinMulVec (einsteinTranspose (pcaProjector U))
        (reshapeImage testImg - pcaMeanImage imgs) := rfl

/-- Coordinate formula: entry `r` of `Matrix.pcaProjectTest` equals the Frobenius inner product
`⟨U (r 0), reshapeImage testImg - pcaMeanImage imgs⟩_F`, and column `i` of
`Matrix.pcaProjectTraining` coincides with `pcaProjectTest U imgs (imgs i)`. -/
theorem pcaProjectTraining_col_eq {ℓ p n s k : ℕ}
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) (i : Fin s) (r : MultiIdx (fun _ : Fin 1 ↦ k)) :
    pcaProjectTest U imgs testImg r =
        frobeniusInner (U (r 0)) (reshapeImage testImg - pcaMeanImage imgs) ∧
      pcaProjectTraining U imgs r (fun _ ↦ i) = pcaProjectTest U imgs (imgs i) r := by
  constructor
  · rw [pcaProjectTest_def, einsteinMulVec_apply, frobeniusInner_def]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [pcaProjector_def, einsteinTranspose_apply, einsteinStackTensor_apply]
  · rw [pcaProjectTraining_def, pcaProjectTest_def, einsteinMul_apply, einsteinMulVec_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [pcaProjector_def, pcaCenteredTraining_def, einsteinTranspose_apply,
      einsteinStackTensor_apply]

/-- **Bessel Contraction Inequality for Orthonormal PCA Projectors**: whenever `U_1, ..., U_k`
are mutually orthonormal in Frobenius inner product, projecting any centered image onto
`span {U_1, ..., U_k}` does not increase its Frobenius norm:
`‖\mathcal{U}_k^T *_2 Y‖_F ≤ ‖Y‖_F`. -/
theorem frobeniusNorm_pcaProjector_transpose_mulVec_le {ℓ p n k : ℕ}
    {U : Fin k → MultiIdx ![ℓ * p, n] → ℝ}
    (hU : ∀ a b : Fin k, frobeniusInner (U a) (U b) = if a = b then 1 else 0)
    (Y : MultiIdx ![ℓ * p, n] → ℝ) :
    frobeniusNorm (einsteinMulVec (einsteinTranspose (pcaProjector U)) Y) ≤ frobeniusNorm Y := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  let proj : MultiIdx ![ℓ * p, n] → ℝ :=
    ∑ j : Fin k, frobeniusInner (U j) Y • U j
  have hcoord : ∀ r : MultiIdx (fun _ : Fin 1 ↦ k),
      einsteinMulVec (einsteinTranspose (pcaProjector U)) Y r = frobeniusInner (U (r 0)) Y := by
    intro r
    rw [einsteinMulVec_apply, frobeniusInner_def]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      simp [pcaProjector_def, einsteinTranspose_apply, einsteinStackTensor_apply]
  have hnorm_lhs : frobeniusNorm (einsteinMulVec (einsteinTranspose (pcaProjector U)) Y) ^ 2 =
      ∑ j : Fin k, frobeniusInner (U j) Y ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_def]
    let e : MultiIdx (fun _ : Fin 1 ↦ k) ≃ Fin k :=
      { toFun := fun r ↦ r 0
        invFun := fun j _ ↦ j
        left_inv := fun r ↦ funext fun x ↦ by fin_cases x; rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change einsteinMulVec (einsteinTranspose (pcaProjector U)) Y (fun _ ↦ j) *
      einsteinMulVec (einsteinTranspose (pcaProjector U)) Y (fun _ ↦ j) = _
    rw [hcoord, sq]
  have hproj_Y : frobeniusInner (Y - proj) proj = 0 := by
    rw [frobeniusInner_sub_left, frobeniusInner_sum_right, frobeniusInner_sum_left]
    have hs1 : (∑ j : Fin k, frobeniusInner Y (frobeniusInner (U j) Y • U j)) =
        ∑ j : Fin k, frobeniusInner (U j) Y ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobeniusInner_smul_right, frobeniusInner_comm Y (U j), sq]
    have hs2 : (∑ i : Fin k, frobeniusInner (frobeniusInner (U i) Y • U i) proj) =
        ∑ i : Fin k, frobeniusInner (U i) Y ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [frobeniusInner_smul_left, frobeniusInner_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [frobeniusInner_smul_right, hU i i, ite_eq_left rfl, mul_one, sq]
      · intro j _ hj
        rw [frobeniusInner_smul_right, hU i j, ite_eq_right (Ne.symm hj), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hs1, hs2, sub_self]
  have hproj_norm : frobeniusInner proj proj = ∑ j : Fin k, frobeniusInner (U j) Y ^ 2 := by
    rw [frobeniusInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [frobeniusInner_smul_left, frobeniusInner_sum_right, Finset.sum_eq_single i]
    · rw [frobeniusInner_smul_right, hU i i, ite_eq_left rfl, mul_one, sq]
    · intro j _ hj
      rw [frobeniusInner_smul_right, hU i j, ite_eq_right (Ne.symm hj), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpyth : frobeniusNorm Y ^ 2 = frobeniusNorm (Y - proj) ^ 2 + frobeniusInner proj proj := by
    have hsplit : Y = (Y - proj) + proj := (sub_add_cancel Y proj).symm
    conv_lhs => rw [hsplit]
    rw [sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_add_right, hproj_Y, frobeniusInner_comm proj (Y - proj), hproj_Y]
    ring
  rw [hnorm_lhs, ← hproj_norm, hpyth]
  linarith [sq_nonneg (frobeniusNorm (Y - proj))]

/-- Specialization of Bessel's inequality to `Matrix.pcaProjectTest`. -/
theorem frobeniusNorm_pcaProjectTest_le {ℓ p n s k : ℕ}
    {U : Fin k → MultiIdx ![ℓ * p, n] → ℝ}
    (hU : ∀ a b : Fin k, frobeniusInner (U a) (U b) = if a = b then 1 else 0)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ) (testImg : MultiIdx ![ℓ, p, n] → ℝ) :
    frobeniusNorm (pcaProjectTest U imgs testImg) ≤
      frobeniusNorm (reshapeImage testImg - pcaMeanImage imgs) :=
  frobeniusNorm_pcaProjector_transpose_mulVec_le hU _

/-- Minimum projected Frobenius distance `d = min_{i=1,...,N} ‖P(:,:,i) - P_0‖_F` in
**Algorithm 3 (`\label{alg 3}`, line 667)** for a nonempty database (`0 < s`). -/
noncomputable def pcaMinDist {ℓ p n s k : ℕ} (hs : 0 < s)
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) : ℝ :=
  have _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin s ↦
    frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ i)) -
      pcaProjectTest U imgs testImg)

/-- Definitional expansion of `Matrix.pcaMinDist`. -/
theorem pcaMinDist_def {ℓ p n s k : ℕ} (hs : 0 < s)
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) :
    let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    pcaMinDist hs U imgs testImg =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin s ↦
        frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ i)) -
          pcaProjectTest U imgs testImg) := rfl

/-- Nearest-neighbor index classifier in **Algorithm 3 (`\label{alg 3}`, lines 662–668)** returning
a training index `i* ∈ Fin s` attaining `Matrix.pcaMinDist`. -/
noncomputable def pcaClosestIndex {ℓ p n s k : ℕ} (hs : 0 < s)
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) : Fin s :=
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin s)),
      pcaMinDist hs U imgs testImg =
        frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ i)) -
          pcaProjectTest U imgs testImg) := by
    let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    exact Finset.exists_mem_eq_inf' Finset.univ_nonempty _
  hex.choose

/-- `Matrix.pcaClosestIndex` attains `Matrix.pcaMinDist` and minimizes projected Frobenius distance
over all `i : Fin s`. -/
theorem pcaClosestIndex_attains_minDist {ℓ p n s k : ℕ} (hs : 0 < s)
    (U : Fin k → MultiIdx ![ℓ * p, n] → ℝ)
    (imgs : Fin s → MultiIdx ![ℓ, p, n] → ℝ)
    (testImg : MultiIdx ![ℓ, p, n] → ℝ) :
    let iStar := pcaClosestIndex hs U imgs testImg
    frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ iStar)) -
        pcaProjectTest U imgs testImg) = pcaMinDist hs U imgs testImg ∧
      ∀ j : Fin s,
        pcaMinDist hs U imgs testImg ≤
          frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ j)) -
            pcaProjectTest U imgs testImg) := by
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hspec := (Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin s)))
    Finset.univ_nonempty fun i : Fin s ↦
      frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ i)) -
        pcaProjectTest U imgs testImg)).choose_spec
  refine ⟨hspec.2.symm, fun j ↦ ?_⟩
  exact Finset.inf'_le _ (Finset.mem_univ j)

end EinsteinPCA

/-! ### 2. Residual Norms, Relative Compression Error, and Identification Rate (Section 5) -/

section QualityMetrics

/-- Individual singular-triplet residual norm
`Res.norm = ‖A *_M V_i - s_i U_i‖_F` (Section 5.1, line 682). -/
noncomputable def tripletResNorm {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (s : ℝ) (u : MultiIdx I → ℝ) (v : MultiIdx J → ℝ) : ℝ :=
  frobeniusNorm (einsteinMulVec A v - s • u)

/-- Definitional expansion of `Matrix.tripletResNorm`. -/
theorem tripletResNorm_def {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (s : ℝ) (u : MultiIdx I → ℝ) (v : MultiIdx J → ℝ) :
    tripletResNorm A s u v = frobeniusNorm (einsteinMulVec A v - s • u) := rfl

/-- Global residual norm `GRes.norm = ‖A *_M V - U *_1 S‖_F` (Section 5.1, line 686) for `k`
triplets `(s_i, U_i, V_i)` assembled into order-`(N, 1)` / `(M, 1)` stacked Einstein tensors and
the diagonal tensor `S` on `MultiIdx (fun _ : Fin 1 ↦ k)`. -/
noncomputable def globalResNorm {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (s : Fin k → ℝ)
    (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) : ℝ :=
  let Uten : EinsteinTensor I (fun _ : Fin 1 ↦ k) ℝ :=
    einsteinStackTensor (Matrix.of fun y r ↦ U r y)
  let Vten : EinsteinTensor J (fun _ : Fin 1 ↦ k) ℝ :=
    einsteinStackTensor (Matrix.of fun x r ↦ V r x)
  let Sten : EinsteinTensor (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ k) ℝ :=
    Matrix.of fun a b ↦ if a = b then s (a 0) else 0
  einsteinFrobNorm (einsteinMul A Vten - einsteinMul Uten Sten)

/-- Definitional expansion of `Matrix.globalResNorm`. -/
theorem globalResNorm_def {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (s : Fin k → ℝ)
    (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    globalResNorm A s U V =
      einsteinFrobNorm
        (einsteinMul A (einsteinStackTensor (Matrix.of fun x r ↦ V r x)) -
          einsteinMul (einsteinStackTensor (Matrix.of fun y r ↦ U r y))
            (Matrix.of fun a b ↦ if a = b then s (a 0) else 0)) := rfl

/-- **Pythagorean Identity for `GRes.norm` and `Res.norm`**:
`globalResNorm A s U V ^ 2 = ∑ i : Fin k, tripletResNorm A (s i) (U i) (V i) ^ 2`. -/
theorem sq_globalResNorm_eq_sum_sq {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (s : Fin k → ℝ)
    (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    globalResNorm A s U V ^ 2 = ∑ i : Fin k, tripletResNorm A (s i) (U i) (V i) ^ 2 := by
  dsimp only [globalResNorm]
  rw [sq_einsteinFrobNorm, einsteinInner_eq_sum, Finset.sum_comm]
  let e : MultiIdx (fun _ : Fin 1 ↦ k) ≃ Fin k :=
    { toFun := fun c ↦ c 0
      invFun := fun i _ ↦ i
      left_inv := fun c ↦ funext fun x ↦ by fin_cases x; rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tripletResNorm_def, sq_frobeniusNorm, frobeniusInner_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ((einsteinMul A (einsteinStackTensor (Matrix.of fun x r ↦ V r x)) -
        einsteinMul (einsteinStackTensor (Matrix.of fun z r ↦ U r z))
          (Matrix.of fun a b : MultiIdx (fun _ : Fin 1 ↦ k) ↦ if a = b then s (a 0) else 0))
        y (fun _ ↦ i)) *
      ((einsteinMul A (einsteinStackTensor (Matrix.of fun x r ↦ V r x)) -
        einsteinMul (einsteinStackTensor (Matrix.of fun z r ↦ U r z))
          (Matrix.of fun a b : MultiIdx (fun _ : Fin 1 ↦ k) ↦ if a = b then s (a 0) else 0))
        y (fun _ ↦ i)) =
    (einsteinMulVec A (V i) - s i • U i) y * (einsteinMulVec A (V i) - s i • U i) y
  have hentry :
      (einsteinMul A (einsteinStackTensor (Matrix.of fun x r ↦ V r x)) -
        einsteinMul (einsteinStackTensor (Matrix.of fun z r ↦ U r z))
          (Matrix.of fun a b : MultiIdx (fun _ : Fin 1 ↦ k) ↦ if a = b then s (a 0) else 0))
        y (fun _ ↦ i) =
      (einsteinMulVec A (V i) - s i • U i) y := by
    rw [Matrix.sub_apply, einsteinMul_apply, einsteinMul_apply, Pi.sub_apply, einsteinMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ i)]
    · simp [einsteinStackTensor_apply, mul_comm]
    · intro c _ hc
      have hne : c ≠ (fun _ : Fin 1 ↦ i) := hc
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hentry]

/-- In exact arithmetic, every approximated singular triplet produced by `AELB` or `LBR` from a
`LanczosFactorization` satisfies `tripletResNorm = 0` (`A *_M Ṽ_{m,i} = s̃_{m,i} Ũ_{m,i}`). -/
theorem tripletResNorm_approx_eq_zero {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B) (i : Fin m) :
    tripletResNorm A (approxSingularVal D i)
      (approxLeftSingular F.Q D i) (approxRightSingular F.P D i) = 0 := by
  rw [tripletResNorm_def, einsteinMulVec_approxRightSingular_eq hF.eq_lb1 hD i, sub_self,
    frobeniusNorm_zero]

/-- In exact arithmetic, `globalResNorm = 0` on the first `k` approximated singular triplets of any
valid `LanczosFactorization`. -/
theorem globalResNorm_approx_eq_zero {N M m k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B) (hk : k ≤ m) :
    globalResNorm A
      (fun i : Fin k ↦ approxSingularVal D (Fin.castLE hk i))
      (fun i : Fin k ↦ approxLeftSingular F.Q D (Fin.castLE hk i))
      (fun i : Fin k ↦ approxRightSingular F.P D (Fin.castLE hk i)) = 0 := by
  have hsq := sq_globalResNorm_eq_sum_sq A
    (fun i : Fin k ↦ approxSingularVal D (Fin.castLE hk i))
    (fun i : Fin k ↦ approxLeftSingular F.Q D (Fin.castLE hk i))
    (fun i : Fin k ↦ approxRightSingular F.P D (Fin.castLE hk i))
  have h0 : (∑ i : Fin k,
      tripletResNorm A (approxSingularVal D (Fin.castLE hk i))
        (approxLeftSingular F.Q D (Fin.castLE hk i))
        (approxRightSingular F.P D (Fin.castLE hk i)) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [tripletResNorm_approx_eq_zero hF hD (Fin.castLE hk i), zero_pow two_ne_zero]
  rw [h0] at hsq
  exact sq_eq_zero_iff.mp hsq

/-- Low-rank dyadic approximation
`A_k = ∑_{i=1}^k \widetilde{s}_i (\widetilde{U}_i ⊗ \widetilde{V}_i)` built from `k` approximated
singular triplets (Section 5.2, line 900). -/
def approxTruncTensor {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (s : Fin k → ℝ) (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    EinsteinTensor I J ℝ :=
  ∑ i : Fin k, s i • einsteinOuter (U i) (V i)

/-- Definitional expansion of `Matrix.approxTruncTensor`. -/
theorem approxTruncTensor_def {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (s : Fin k → ℝ) (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    approxTruncTensor s U V = ∑ i : Fin k, s i • einsteinOuter (U i) (V i) := rfl

/-- `Matrix.approxTruncTensor s U V` has Einstein rank at most `k`. -/
theorem einsteinRank_approxTruncTensor_le {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (s : Fin k → ℝ) (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    einsteinRank (approxTruncTensor s U V) ≤ k := by
  rw [approxTruncTensor_def]
  exact einsteinRank_sum_smul_einsteinOuter_le s U V

/-- Relative Frobenius compression error `‖A - A_k‖_F / ‖A‖_F` (Section 5.2, line 898). -/
noncomputable def relativeCompressionError {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A Ak : EinsteinTensor I J ℝ) : ℝ :=
  einsteinFrobNorm (A - Ak) / einsteinFrobNorm A

/-- Definitional expansion of `Matrix.relativeCompressionError`. -/
theorem relativeCompressionError_def {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A Ak : EinsteinTensor I J ℝ) :
    relativeCompressionError A Ak = einsteinFrobNorm (A - Ak) / einsteinFrobNorm A := rfl

/-- **Eckart–Young–Mirsky Optimality for Relative Compression Error**: for any nonzero tensor
`A ≠ 0` with exact Einstein SVD `D`, the relative compression error of any `k`-triplet dyadic
approximation `approxTruncTensor s U V` is bounded below by the exact rank-`k` SVD relative error
`relativeCompressionError A (D.trunc k)`. -/
theorem relativeCompressionError_ge_exact_trunc {N M k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} (hA : A ≠ 0) {D : EinsteinSVD I J} (hD : D.IsEinsteinSVD A)
    (s : Fin k → ℝ) (U : Fin k → MultiIdx I → ℝ) (V : Fin k → MultiIdx J → ℝ) :
    relativeCompressionError A (D.trunc k) ≤
      relativeCompressionError A (approxTruncTensor s U V) ∧
    0 < einsteinFrobNorm A := by
  have hpos : 0 < einsteinFrobNorm A :=
    lt_of_le_of_ne (einsteinFrobNorm_nonneg A)
      (fun h0 ↦ hA ((einsteinFrobNorm_eq_zero_iff A).mp h0.symm))
  refine ⟨?_, hpos⟩
  rw [relativeCompressionError_def, relativeCompressionError_def]
  exact div_le_div_of_nonneg_right
    (hD.einsteinFrobNorm_sub_trunc_le_of_einsteinRank_le
      (einsteinRank_approxTruncTensor_le s U V))
    hpos.le

/-- Facial recognition identification rate `IR = (recognized / total) * 100` (Section 5.3,
line 946). -/
noncomputable def identificationRate (recognized total : ℕ) : ℝ :=
  ((recognized : ℝ) / (total : ℝ)) * 100

/-- Definitional expansion of `Matrix.identificationRate`. -/
theorem identificationRate_def (recognized total : ℕ) :
    identificationRate recognized total = ((recognized : ℝ) / (total : ℝ)) * 100 := rfl

/-- Guarded percentage bounds `0 ≤ IR ≤ 100` when `0 < total` and `recognized ≤ total`. -/
theorem identificationRate_bounds {recognized total : ℕ} (htot : 0 < total)
    (hle : recognized ≤ total) :
    0 ≤ identificationRate recognized total ∧ identificationRate recognized total ≤ 100 := by
  have htot_pos : (0 : ℝ) < total := Nat.cast_pos.mpr htot
  have hrec_le : (recognized : ℝ) ≤ total := Nat.cast_le.mpr hle
  rw [identificationRate_def]
  constructor
  · positivity
  · have hdiv : (recognized : ℝ) / (total : ℝ) ≤ 1 := (div_le_one htot_pos).mpr hrec_le
    linarith

end QualityMetrics

end Papers.arxiv_2311_03109
