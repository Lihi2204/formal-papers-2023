module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Leblanc, Mathias Hofer, Siddharth
   Sivankutty, Hervé Rigneault, Laurent Jacques, "Interferometric lensless imaging: rank-one
   projections of image frequencies with speckle illuminations", arXiv:2306.12698 (v3),
   https://arxiv.org/abs/2306.12698v3, DOI: https://doi.org/10.1109/TCI.2024.3359178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# MCF Lensless Imaging Sensing Model, Debiasing, Calibration, and Nyquist Recovery

This module formalizes the continuous and matrix-level sensing model of multicore-fiber lensless
imaging (MCF-LI) under standard Lean axioms, including:
1. **Far-field MCF-LI sensing model**: 2-D continuous Fourier transform, vignetting window,
   speckle illumination intensity, visibility difference vectors and multisets, the Hermitian
   interferometric matrix, Frobenius inner product, rank-one projections, symmetric rank-one
   projection (SROP) operator and its adjoint, and the fundamental identity linking integrated
   speckle projections to SROPs of the interferometric matrix.
2. **Connection to known MCF-LI modes**: Raster scanning (RS) mode via beamformed and tilted
   sketching vectors, array-factor point-spread function, 2-D convolution representation, and
   speckle illumination (SI) mode with vector centering and debiasing matrix.
3. **Generalized MCF-LI sensing and 8-step phase-shifting calibration**: Generalized wavefield
   speckle intensity and interferometric matrix beyond the far-field regime, 8-step phase-shifting
   interferometry (PSI) fringe expansion, 7th DFT coefficient inversion formula, and invariance of
   generalized speckle intensity and interferometric matrix under a spatially varying reference
   phase.
4. **Debiased SROP sensing operators**: Diagonal and hollow matrix parts, centered sketching
   matrices, equivalence of measurement centering and centered SROP projections, and elimination of
   the diagonal part under unit-modulus sketching vectors.
5. **Interferometric matrix PSD structure, Dirac-spike rank-$K$ model, and Nyquist recovery**:
   Positive semi-definiteness of the interferometric matrix for non-negative images, the rank-$K$
   Dirac-spike interferometric matrix, and deterministic reconstruction of any constant-diagonal
   Hermitian matrix from $Q(Q - 1) + 1$ pairwise and beamformed SROP sketches.

## Main declarations

- `Papers.arxiv_2306_12698.Plane2D`, `Papers.arxiv_2306_12698.realFourierTransform2D`,
  `Papers.arxiv_2306_12698.speckleIntensity`, `Papers.arxiv_2306_12698.visibility`,
  `Papers.arxiv_2306_12698.interferometricMatrix`, `Papers.arxiv_2306_12698.frobInner`,
  `Papers.arxiv_2306_12698.rankOneSketch`, `Papers.arxiv_2306_12698.sropOp`,
  `Papers.arxiv_2306_12698.sropAdjoint`,
  `Papers.arxiv_2306_12698.integral_speckleIntensity_mul_eq_sropOp`.
- `Papers.arxiv_2306_12698.beamformedVec`, `Papers.arxiv_2306_12698.arrayFactorPSF`,
  `Papers.arxiv_2306_12698.tiltedSketchVec`, `Papers.arxiv_2306_12698.conv2D`,
  `Papers.arxiv_2306_12698.integral_speckleIntensity_tiltedSketchVec_eq_conv2D`,
  `Papers.arxiv_2306_12698.centerVec`, `Papers.arxiv_2306_12698.debiasingMatrix`,
  `Papers.arxiv_2306_12698.si_debiased_model`.
- `Papers.arxiv_2306_12698.genSpeckleIntensity`,
  `Papers.arxiv_2306_12698.genInterferometricMatrix`,
  `Papers.arxiv_2306_12698.psiFringeIntensity`, `Papers.arxiv_2306_12698.psiDft7`,
  `Papers.arxiv_2306_12698.psiDft7_div_eight_r₀`,
  `Papers.arxiv_2306_12698.phaseCalibratedField`.
- `Papers.arxiv_2306_12698.diagPart`, `Papers.arxiv_2306_12698.hollowPart`,
  `Papers.arxiv_2306_12698.IsHollow`, `Papers.arxiv_2306_12698.avgSketchMatrix`,
  `Papers.arxiv_2306_12698.centeredSketchMatrix`, `Papers.arxiv_2306_12698.centeredSropOp`,
  `Papers.arxiv_2306_12698.centeredSropOp_eq_hollowPart`.
- `Papers.arxiv_2306_12698.posSemidef_interferometricMatrix`,
  `Papers.arxiv_2306_12698.diracSpikeInterferometricMatrix`,
  `Papers.arxiv_2306_12698.rank_diracSpikeInterferometricMatrix_le`,
  `Papers.arxiv_2306_12698.nyquistSketchFamily`, `Papers.arxiv_2306_12698.nyquistReconstruct`,
  `Papers.arxiv_2306_12698.nyquistReconstruct_sropOp`,
  `Papers.arxiv_2306_12698.exists_nyquist_sketch_reconstruction`.

## Source correspondence
- Section II-A: Eq. (1), Lemma 4.
- Section II-B: Eq. (8), Eq. (11).
- Section II-C and Section V-B: Eq. (12), Eq. (35).
- Section III: Eq. (15), Eq. (16).
- Section IV-C: Assumption A.6, Eq. (25).
- Appendix A: Proposition 3, Eq. (38).

## Formalization Notes
- At `paper.tex:835-837`, $|r_0 e^{\mathrm{i}(\varphi_0 + \phi_k)} +
  r_q e^{\mathrm{i}\varphi_q}|^2$ expands to $I_q^{\mathrm{s}} + I_q^{\mathrm{i}}
  \cos(\varphi_{q0} - \phi_k)$ rather than $\cos(\varphi_{q0} + \phi_k)$
  (`psiFringeIntensity_eq_cos`, `exists_psiFringeIntensity_ne_plus_cos`), which is why the 7th
  8-point DFT coefficient recovers $e^{+\mathrm{i}\varphi_{q0}}$ (`psiDft7_psiFringeIntensity`).
- At `paper.tex:927-929` (Proposition 3 proof), the trace formula divides
  $\Re\{H\} - \boldsymbol{1}^\top \boldsymbol{\mathcal{I}} \boldsymbol{1} =
  (Q - 2)\mathrm{tr}\,\boldsymbol{\mathcal{I}}$ by $Q - 2$; at $Q = 2$, $\boldsymbol{\alpha}_1(1, 2)
  = \boldsymbol{1}$ fails to separate the diagonal from off-diagonal entries
  (`exists_nyquist_beamformed_collision_fin2`), whereas using $\boldsymbol{e}_0$ as the additional
  sketch at $Q = 2$ makes Proposition 3 hold for all $Q \ge 1$ (`nyquistReconstruct_sropOp`).
-/

public section

namespace Papers.arxiv_2306_12698

open MeasureTheory Complex Matrix
open scoped InnerProductSpace ComplexOrder

/-! ### Section II-A: Continuous 2-D Fourier Transform and Far-Field MCF-LI Sensing Model -/
/-- The 2-D spatial and frequency plane $\mathbb{R}^2$, modeled on `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)
/-- The 2-D continuous Fourier transform. -/
noncomputable def fourierTransform2D (g : Plane2D → ℂ) (χ : Plane2D) : ℂ :=
  ∫ s : Plane2D, g s * Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ))
@[simp, grind =] theorem fourierTransform2D_apply (g : Plane2D → ℂ) (χ : Plane2D) :
    fourierTransform2D g χ =
      ∫ s : Plane2D, g s * Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ)) := by rfl
/-- The 2-D inverse continuous Fourier transform. -/
noncomputable def invFourierTransform2D (gHat : Plane2D → ℂ) (s : Plane2D) : ℂ :=
  ∫ χ : Plane2D, gHat χ * Complex.exp (Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ))
@[simp, grind =] theorem invFourierTransform2D_apply (gHat : Plane2D → ℂ) (s : Plane2D) :
    invFourierTransform2D gHat s =
      ∫ χ : Plane2D, gHat χ * Complex.exp (Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ)) := by rfl
/-- The 2-D continuous Fourier transform of a real-valued planar function. -/
noncomputable def realFourierTransform2D (g : Plane2D → ℝ) (χ : Plane2D) : ℂ :=
  fourierTransform2D (fun s ↦ (g s : ℂ)) χ
@[simp, grind =] theorem realFourierTransform2D_apply (g : Plane2D → ℝ) (χ : Plane2D) :
    realFourierTransform2D g χ =
      ∫ s : Plane2D, (g s : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ)) := by rfl
/-- At zero frequency, the 2-D Fourier transform of a real function equals its integral. -/
theorem realFourierTransform2D_zero (g : Plane2D → ℝ) :
    realFourierTransform2D g 0 = ∫ s : Plane2D, (g s : ℂ) := by simp [realFourierTransform2D]
/-- Conjugate symmetry of the 2-D Fourier transform of a real-valued function. -/
theorem star_realFourierTransform2D (g : Plane2D → ℝ) (χ : Plane2D) :
    star (realFourierTransform2D g χ) = realFourierTransform2D g (-χ) := by
  change (starRingEnd ℂ) (realFourierTransform2D g χ) = realFourierTransform2D g (-χ)
  rw [realFourierTransform2D_apply, realFourierTransform2D_apply, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  rw [inner_neg_left, Complex.ofReal_neg]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
private lemma norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma integrable_cexp_inner_mul_ofReal {g : Plane2D → ℝ}
    (hg : Integrable g) (c : ℝ) (v : Plane2D) : Integrable (fun x : Plane2D ↦
      Complex.exp (Complex.I * (c : ℂ) * (⟪v, x⟫_ℝ : ℂ)) * (g x : ℂ)) := by
  refine hg.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h_eq : Complex.I * (c : ℂ) * (⟪v, x⟫_ℝ : ℂ) = Complex.I * ((c * ⟪v, x⟫_ℝ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h_eq, norm_cexp_I_mul_ofReal]
/-- The far-field vignetting window $w(\boldsymbol{x})$. -/
noncomputable def vignettingWindow (E₀Hat : Plane2D → ℂ) (lam z : ℝ) (x : Plane2D) : ℝ :=
  ‖E₀Hat ((lam * z)⁻¹ • x)‖ / (lam * z) ^ 2
@[simp, grind =] theorem vignettingWindow_apply (E₀Hat : Plane2D → ℂ) (lam z : ℝ) (x : Plane2D) :
    vignettingWindow E₀Hat lam z x = ‖E₀Hat ((lam * z)⁻¹ • x)‖ / (lam * z) ^ 2 := by rfl
/-- The vignetted image $f^\circ(\boldsymbol{x}) := w(\boldsymbol{x}) f(\boldsymbol{x})$. -/
def vignettedImage (w f : Plane2D → ℝ) (x : Plane2D) : ℝ := w x * f x
@[simp, grind =] theorem vignettedImage_apply (w f : Plane2D → ℝ) (x : Plane2D) :
    vignettedImage w f x = w x * f x := by rfl
/-- The far-field speckle illumination intensity $S(\boldsymbol{x}; \boldsymbol{\alpha})$. -/
noncomputable def speckleIntensity {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w : Plane2D → ℝ) (α : Fin Q → ℂ) (x : Plane2D) : ℝ :=
  w x * ‖∑ q : Fin Q,
    α q * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2
@[simp, grind =] theorem speckleIntensity_apply {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w : Plane2D → ℝ) (α : Fin Q → ℂ) (x : Plane2D) : speckleIntensity p lam z w α x =
      w x * ‖∑ q : Fin Q,
        α q * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2 := by rfl
/-- The visibility frequency vector $\boldsymbol{\nu}_{jk}$. -/
noncomputable def visibility {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (j k : Fin Q) : Plane2D :=
  (lam * z)⁻¹ • (p j - p k)
@[simp, grind =] theorem visibility_apply {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (j k : Fin Q) :
    visibility p lam z j k = (lam * z)⁻¹ • (p j - p k) := by rfl
theorem visibility_self {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (j : Fin Q) :
    visibility p lam z j j = 0 := by simp [visibility]
/-- Swapping the core indices negates the visibility vector. -/
theorem visibility_swap {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (j k : Fin Q) :
    visibility p lam z k j = -visibility p lam z j k := by simp [visibility, ← smul_neg, neg_sub]
/-- The full visibility multiset $\mathcal{V}$. -/
noncomputable def visibilityMultiset {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) : Multiset Plane2D :=
  ((Finset.univ : Finset (Fin Q × Fin Q)).val).map (fun jk ↦ visibility p lam z jk.1 jk.2)
theorem visibilityMultiset_def {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    visibilityMultiset p lam z =
      ((Finset.univ : Finset (Fin Q × Fin Q)).val).map (fun jk ↦ visibility p lam z jk.1 jk.2) := by
  rfl
@[simp] theorem card_visibilityMultiset {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    (visibilityMultiset p lam z).card = Q * Q := by simp [visibilityMultiset]
/-- The off-diagonal visibility multiset $\mathcal{V}_0$. -/
noncomputable def offDiagVisibilityMultiset {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    Multiset Plane2D :=
  ((Finset.univ : Finset (Fin Q)).offDiag.val).map (fun jk ↦ visibility p lam z jk.1 jk.2)
theorem offDiagVisibilityMultiset_def {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    offDiagVisibilityMultiset p lam z =
      ((Finset.univ : Finset (Fin Q)).offDiag.val).map (fun jk ↦ visibility p lam z jk.1 jk.2) := by
  rfl
@[simp] theorem card_offDiagVisibilityMultiset {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    (offDiagVisibilityMultiset p lam z).card = Q * (Q - 1) := by
  simp [offDiagVisibilityMultiset, Finset.offDiag_card, Nat.mul_sub_one]
/-- The $Q \times Q$ interferometric matrix $\boldsymbol{\mathcal{I}}_\Omega[g]$. -/
noncomputable def interferometricMatrix {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (g : Plane2D → ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun j k ↦ realFourierTransform2D g (visibility p lam z j k)
@[simp, grind =] theorem interferometricMatrix_apply {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (g : Plane2D → ℝ) (j k : Fin Q) : interferometricMatrix p lam z g j k =
      realFourierTransform2D g (visibility p lam z j k) := by rfl
/-- Explicit spatial-integral representation of the interferometric matrix entries. -/
theorem interferometricMatrix_apply_eq_integral {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (g : Plane2D → ℝ) (j k : Fin Q) : interferometricMatrix p lam z g j k = ∫ x : Plane2D,
        Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
          (g x : ℂ) := by
  rw [interferometricMatrix_apply, realFourierTransform2D_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [mul_comm (g x : ℂ)]; congr 2
  have h_inner : ⟪visibility p lam z j k, x⟫_ℝ = -(lam * z)⁻¹ * ⟪p k - p j, x⟫_ℝ := by
    rw [visibility_apply, real_inner_smul_left, ← neg_sub (p k) (p j), inner_neg_left]; ring
  rw [h_inner]; push_cast; ring
/-- The interferometric matrix of any real image is Hermitian. -/
theorem isHermitian_interferometricMatrix {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (g : Plane2D → ℝ) : (interferometricMatrix p lam z g).IsHermitian := by
  ext j k; rw [Matrix.conjTranspose_apply, interferometricMatrix_apply, interferometricMatrix_apply,
    star_realFourierTransform2D, visibility_swap, neg_neg]
/-- Every diagonal entry of the interferometric matrix equals $\hat{g}(\boldsymbol{0})$. -/
theorem interferometricMatrix_diag {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (g : Plane2D → ℝ) (j : Fin Q) :
    interferometricMatrix p lam z g j j = realFourierTransform2D g 0 := by
  simp [interferometricMatrix]
/-- The matrix Frobenius inner product $\mathrm{tr}(\boldsymbol{A}^* \boldsymbol{B})$. -/
def frobInner {Q : ℕ} (A B : Matrix (Fin Q) (Fin Q) ℂ) : ℂ := (A.conjTranspose * B).trace
@[simp, grind =] theorem frobInner_apply {Q : ℕ} (A B : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner A B = (A.conjTranspose * B).trace := by rfl
theorem frobInner_conj_symm {Q : ℕ} (A B : Matrix (Fin Q) (Fin Q) ℂ) :
    star (frobInner A B) = frobInner B A := by
  simp [frobInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
theorem re_frobInner_comm {Q : ℕ} (A B : Matrix (Fin Q) (Fin Q) ℂ) :
    (frobInner A B).re = (frobInner B A).re := by
  rw [← frobInner_conj_symm B A, Complex.star_def, Complex.conj_re]
theorem frobInner_add_left {Q : ℕ} (A₁ A₂ B : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner, add_mul, Matrix.trace_add]
theorem frobInner_sub_left {Q : ℕ} (A₁ A₂ B : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp [frobInner, sub_mul, Matrix.trace_sub]
theorem frobInner_add_right {Q : ℕ} (A B₁ B₂ : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner, mul_add, Matrix.trace_add]
theorem frobInner_sub_right {Q : ℕ} (A B₁ B₂ : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp [frobInner, mul_sub, Matrix.trace_sub]
theorem frobInner_smul_left {Q : ℕ} (c : ℂ) (A B : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner (c • A) B = star c * frobInner A B := by
  simp [frobInner, Matrix.conjTranspose_smul, Matrix.trace_smul]
theorem frobInner_smul_right {Q : ℕ} (c : ℂ) (A B : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner A (c • B) = c * frobInner A B := by simp [frobInner, Matrix.trace_smul]
/-- The rank-one sketching matrix $\boldsymbol{\alpha} \boldsymbol{\alpha}^*$. -/
def rankOneSketch {Q : ℕ} (α : Fin Q → ℂ) : Matrix (Fin Q) (Fin Q) ℂ := Matrix.vecMulVec α (star α)
@[simp, grind =] theorem rankOneSketch_apply {Q : ℕ} (α : Fin Q → ℂ) (j k : Fin Q) :
    rankOneSketch α j k = α j * star (α k) := by rfl
/-- Every rank-one sketching matrix $\boldsymbol{\alpha} \boldsymbol{\alpha}^*$ is Hermitian. -/
theorem isHermitian_rankOneSketch {Q : ℕ} (α : Fin Q → ℂ) : (rankOneSketch α).IsHermitian := by
  ext j k; simp [rankOneSketch, Matrix.vecMulVec_apply, mul_comm]
/-- The Frobenius inner product with a rank-one sketching matrix equals the quadratic form. -/
theorem frobInner_rankOneSketch {Q : ℕ} (α : Fin Q → ℂ) (H : Matrix (Fin Q) (Fin Q) ℂ) :
    frobInner (rankOneSketch α) H = dotProduct (star α) (H.mulVec α) := by
  rw [frobInner_apply, isHermitian_rankOneSketch α, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, rankOneSketch_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma im_dotProduct_star_mulVec_of_isHermitian {Q : ℕ} {H : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : H.IsHermitian) (α : Fin Q → ℂ) : (dotProduct (star α) (H.mulVec α)).im = 0 :=
  Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm α α)
/-- The Frobenius inner product with a Hermitian matrix has zero imaginary part. -/
theorem im_frobInner_rankOneSketch_of_isHermitian {Q : ℕ} {H : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : H.IsHermitian) (α : Fin Q → ℂ) : (frobInner (rankOneSketch α) H).im = 0 := by
  rw [frobInner_rankOneSketch]; exact im_dotProduct_star_mulVec_of_isHermitian hH α
/-- The symmetric rank-one projection (SROP) sketching operator. -/
def sropOp {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (H : Matrix (Fin Q) (Fin Q) ℂ) : Fin M → ℝ :=
  fun m ↦ (frobInner (rankOneSketch (α m)) H).re
@[simp, grind =] theorem sropOp_apply {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (H : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    sropOp α H m = (frobInner (rankOneSketch (α m)) H).re := by rfl
theorem sropOp_apply_eq_re_dotProduct {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (H : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    sropOp α H m = (dotProduct (star (α m)) (H.mulVec (α m))).re := by
  rw [sropOp_apply, frobInner_rankOneSketch]
/-- The noisy SROP measurement vector. -/
def sropNoisyObs {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (H : Matrix (Fin Q) (Fin Q) ℂ)
    (n : Fin M → ℝ) : Fin M → ℝ := sropOp α H + n
@[simp, grind =] theorem sropNoisyObs_apply {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (H : Matrix (Fin Q) (Fin Q) ℂ) (n : Fin M → ℝ) (m : Fin M) :
    sropNoisyObs α H n m = sropOp α H m + n m := by rfl
/-- The adjoint SROP operator $\boldsymbol{\mathcal{A}}^*(\boldsymbol{z})$. -/
def sropAdjoint {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (z : Fin M → ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  ∑ m : Fin M, (z m : ℂ) • rankOneSketch (α m)
@[simp, grind =] theorem sropAdjoint_apply {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (z : Fin M → ℝ) (j k : Fin Q) :
    sropAdjoint α z j k = ∑ m : Fin M, (z m : ℂ) * (α m j * star (α m k)) := by
  simp [sropAdjoint, Matrix.sum_apply]
/-- For any real vector, the adjoint SROP operator is Hermitian. -/
theorem isHermitian_sropAdjoint {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (z : Fin M → ℝ) :
    (sropAdjoint α z).IsHermitian := by
  ext j k; rw [Matrix.conjTranspose_apply, sropAdjoint_apply, sropAdjoint_apply]
  change (starRingEnd ℂ) (∑ m : Fin M, (z m : ℂ) * (α m k * star (α m j))) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, map_mul]
  change (z m : ℂ) * (star (α m k) * star (star (α m j))) = _; rw [star_star]; ring
/-- Adjoint duality between $\boldsymbol{\mathcal{A}}$ and $\boldsymbol{\mathcal{A}}^*$. -/
theorem dotProduct_sropOp_eq_re_frobInner_sropAdjoint {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (H : Matrix (Fin Q) (Fin Q) ℂ) (z : Fin M → ℝ) :
    dotProduct (sropOp α H) z = (frobInner H (sropAdjoint α z)).re := by
  simp only [dotProduct, sropOp_apply, sropAdjoint, frobInner_apply, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h_comm : ((H.conjTranspose * (z m : ℂ) • rankOneSketch (α m)).trace).re =
        z m * ((rankOneSketch (α m)).conjTranspose * H).trace.re := by
    rw [← frobInner_apply, frobInner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_frobInner_comm H (rankOneSketch (α m)),
      frobInner_apply]
  rw [h_comm, mul_comm]
private lemma ofReal_norm_sq_eq_star_mul (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, mul_comm]
private lemma norm_sq_sum_mul_cexp_eq {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (α : Fin Q → ℂ) (x : Plane2D) : ((‖∑ q : Fin Q,
      α q * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin Q, ∑ k : Fin Q, star (α j) * α k *
          Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) := by
  rw [ofReal_norm_sq_eq_star_mul, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul']
  change star (α j) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p j, x⟫_ℝ : ℂ))) *
      (α k * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k, x⟫_ℝ : ℂ))) = _
  rw [← Complex.exp_conj]
  have h_mul : star (α j) * Complex.exp
            ((starRingEnd ℂ) (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p j, x⟫_ℝ : ℂ))) *
          (α k * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k, x⟫_ℝ : ℂ))) =
        star (α j) * α k * (Complex.exp
            ((starRingEnd ℂ) (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p j, x⟫_ℝ : ℂ))) *
          Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k, x⟫_ℝ : ℂ))) := by ring
  rw [h_mul, ← Complex.exp_add]; congr 2; rw [inner_sub_left]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat, Complex.ofReal_sub]
  ring
/-- Pointwise expansion of the speckle-illuminated sample intensity into pairwise terms. -/
theorem ofReal_speckleIntensity_mul_eq_sum {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w f : Plane2D → ℝ) (α : Fin Q → ℂ) (x : Plane2D) :
    ((speckleIntensity p lam z w α x * f x : ℝ) : ℂ) = ∑ j : Fin Q, ∑ k : Fin Q, star (α j) * α k *
          (Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
            (vignettedImage w f x : ℂ)) := by
  have h_re : speckleIntensity p lam z w α x * f x = ‖∑ q : Fin Q,
          α q * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2 *
          vignettedImage w f x := by simp [speckleIntensity, vignettedImage]; ring
  rw [h_re, Complex.ofReal_mul, norm_sq_sum_mul_cexp_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Expected photon count identity expanding into pairwise Fourier integrals against $f^\circ$. -/
theorem expectedPhotonCount_eq_sum_integrals {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w f : Plane2D → ℝ) (hInt : Integrable (vignettedImage w f))
    (α : Fin Q → ℂ) (c : ℝ) : c * ∫ x : Plane2D, speckleIntensity p lam z w α x * f x =
      c * (∑ j : Fin Q, ∑ k : Fin Q, star (α j) * α k * ∫ x : Plane2D,
            Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
              (vignettedImage w f x : ℂ)).re := by
  congr 1
  have h_int_term : ∀ j k : Fin Q, Integrable (fun x : Plane2D ↦ star (α j) * α k *
          (Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
            (vignettedImage w f x : ℂ))) := fun j k ↦ by
    have h1 := integrable_cexp_inner_mul_ofReal hInt (2 * Real.pi / (lam * z)) (p k - p j)
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      h1.const_mul (star (α j) * α k)
  have h_sum_int : (∫ x : Plane2D, ((speckleIntensity p lam z w α x * f x : ℝ) : ℂ)) =
        ∑ j : Fin Q, ∑ k : Fin Q, star (α j) * α k * ∫ x : Plane2D,
              Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
                (vignettedImage w f x : ℂ) := by
    simp_rw [ofReal_speckleIntensity_mul_eq_sum]; rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      · exact fun k _ ↦ h_int_term j k
    · exact fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h_int_term j k
  rw [integral_complex_ofReal] at h_sum_int; simpa using congrArg Complex.re h_sum_int
/-- Fundamental single-SROP MCF-LI measurement identity. -/
theorem integral_speckleIntensity_mul_eq_quadratic {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (w f : Plane2D → ℝ) (hInt : Integrable (vignettedImage w f)) (α : Fin Q → ℂ) :
    ∫ x : Plane2D, speckleIntensity p lam z w α x * f x = (dotProduct (star α)
        ((interferometricMatrix p lam z (vignettedImage w f)).mulVec α)).re := by
  have h1 := expectedPhotonCount_eq_sum_integrals p lam z w f hInt α 1
  simp only [one_mul] at h1; rw [h1]; congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [interferometricMatrix_apply_eq_integral]; ring
/-- For $M$ sketching vectors, the $m$-th noiseless MCF-LI measurement is an SROP of
$\boldsymbol{\mathcal{I}}_\Omega[f^\circ]$. -/
theorem integral_speckleIntensity_mul_eq_sropOp {Q M : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (w f : Plane2D → ℝ) (hInt : Integrable (vignettedImage w f))
    (α : Fin M → Fin Q → ℂ) (m : Fin M) : ∫ x : Plane2D, speckleIntensity p lam z w (α m) x * f x =
      sropOp α (interferometricMatrix p lam z (vignettedImage w f)) m := by
  rw [integral_speckleIntensity_mul_eq_quadratic p lam z w f hInt (α m),
    sropOp_apply_eq_re_dotProduct]
/-! ### Section II-B: Connection to Known MCF-LI Modes (Raster Scanning and Speckle Illumination) -/
/-- The beamformed all-ones sketching vector. -/
def beamformedVec {Q : ℕ} : Fin Q → ℂ := fun _ ↦ 1
@[simp, grind =] theorem beamformedVec_apply {Q : ℕ} (q : Fin Q) :
    (beamformedVec : Fin Q → ℂ) q = 1 := by rfl
@[simp] theorem star_beamformedVec {Q : ℕ} : star (beamformedVec : Fin Q → ℂ) = beamformedVec := by
  ext q; simp [beamformedVec]
/-- The array-factor Fourier point-spread function (PSF) $\varphi(\boldsymbol{x})$. -/
noncomputable def arrayFactorPSF {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (x : Plane2D) : ℝ :=
  ‖∑ q : Fin Q, Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2
@[simp, grind =] theorem arrayFactorPSF_apply {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ)
    (x : Plane2D) : arrayFactorPSF p lam z x = ‖∑ q : Fin Q,
        Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))‖ ^ 2 := by rfl
/-- Under beamformed illumination,
$S(\boldsymbol{x}; \boldsymbol{1}) = w(\boldsymbol{x})\varphi(\boldsymbol{x})$. -/
theorem speckleIntensity_beamformedVec {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w : Plane2D → ℝ) (x : Plane2D) :
    speckleIntensity p lam z w beamformedVec x = w x * arrayFactorPSF p lam z x := by
  simp [speckleIntensity, arrayFactorPSF, beamformedVec]
/-- Expansion of the array-factor PSF into the sum over all visibility pairs. -/
theorem arrayFactorPSF_eq_double_sum {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (x : Plane2D) :
    ((arrayFactorPSF p lam z x : ℝ) : ℂ) = ∑ j : Fin Q, ∑ k : Fin Q,
        Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) := by
  simpa [arrayFactorPSF, beamformedVec] using norm_sq_sum_mul_cexp_eq p lam z beamformedVec x
/-- Even spatial symmetry of the array-factor PSF. -/
theorem arrayFactorPSF_neg {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (x : Plane2D) :
    arrayFactorPSF p lam z (-x) = arrayFactorPSF p lam z x := by
  rw [arrayFactorPSF_apply, arrayFactorPSF_apply]
  have h_conj : (∑ q : Fin Q,
        Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, -x⟫_ℝ : ℂ))) = (starRingEnd ℂ)
          (∑ q : Fin Q,
            Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1; rw [inner_neg_right]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat,
      Complex.ofReal_neg]; ring
  rw [h_conj, Complex.norm_conj]
/-- The tilted sketching vector $\boldsymbol{\gamma}_{\boldsymbol{\theta}}$. -/
noncomputable def tiltedSketchVec {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (θ : Plane2D) : Fin Q → ℂ :=
  fun q ↦ Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪θ, p q⟫_ℝ : ℂ))
@[simp, grind =] theorem tiltedSketchVec_apply {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (θ : Plane2D) (q : Fin Q) : tiltedSketchVec p lam z θ q =
      Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪θ, p q⟫_ℝ : ℂ)) := by rfl
@[simp] theorem tiltedSketchVec_zero {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) :
    tiltedSketchVec p lam z 0 = beamformedVec := by ext q; simp [tiltedSketchVec, beamformedVec]
/-- The 2-D spatial translation operator $(\mathcal{T}_{\boldsymbol{\theta}} g)(\boldsymbol{x})$. -/
def translate2D (θ : Plane2D) (g : Plane2D → ℝ) (x : Plane2D) : ℝ := g (x - θ)
@[simp, grind =] theorem translate2D_apply (θ : Plane2D) (g : Plane2D → ℝ) (x : Plane2D) :
    translate2D θ g x = g (x - θ) := by rfl
/-- Under a tilted sketching vector, the speckle illumination intensity translates the PSF. -/
theorem speckleIntensity_tiltedSketchVec {Q : ℕ} (p : Fin Q → Plane2D)
    (lam z : ℝ) (w : Plane2D → ℝ) (θ x : Plane2D) :
    speckleIntensity p lam z w (tiltedSketchVec p lam z θ) x =
      w x * translate2D θ (arrayFactorPSF p lam z) x := by
  simp only [speckleIntensity_apply, tiltedSketchVec_apply, translate2D_apply, arrayFactorPSF_apply]
  congr 3; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Complex.exp_add]; congr 1
  rw [inner_sub_right, real_inner_comm (p q) θ, Complex.ofReal_sub]; ring
/-- The 2-D continuous convolution $(\varphi \ast g)(\boldsymbol{\theta})$. -/
noncomputable def conv2D (φ g : Plane2D → ℝ) (θ : Plane2D) : ℝ := ∫ x : Plane2D, φ (θ - x) * g x
@[simp, grind =] theorem conv2D_apply (φ g : Plane2D → ℝ) (θ : Plane2D) :
    conv2D φ g θ = ∫ x : Plane2D, φ (θ - x) * g x := by rfl
/-- Raster scanning observation identity. -/
theorem integral_speckleIntensity_tiltedSketchVec_eq_integral_translate2D {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (w f : Plane2D → ℝ) (θ : Plane2D) :
    ∫ x : Plane2D, speckleIntensity p lam z w (tiltedSketchVec p lam z θ) x * f x =
      ∫ x : Plane2D, translate2D θ (arrayFactorPSF p lam z) x * vignettedImage w f x := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [speckleIntensity_tiltedSketchVec, vignettedImage_apply]; ring
/-- By even symmetry of $\varphi$, integrating the translated PSF against $g$ equals
$\varphi \ast g$. -/
theorem integral_translate2D_arrayFactorPSF_eq_conv2D {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (θ : Plane2D) :
    ∫ x : Plane2D, translate2D θ (arrayFactorPSF p lam z) x * g x =
      conv2D (arrayFactorPSF p lam z) g θ := by
  rw [conv2D_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [translate2D_apply, ← neg_sub θ x, arrayFactorPSF_neg]
/-- Convolution model of raster scanning mode. -/
theorem integral_speckleIntensity_tiltedSketchVec_eq_conv2D {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (w f : Plane2D → ℝ) (θ : Plane2D) :
    ∫ x : Plane2D, speckleIntensity p lam z w (tiltedSketchVec p lam z θ) x * f x =
      conv2D (arrayFactorPSF p lam z) (vignettedImage w f) θ := by
  rw [integral_speckleIntensity_tiltedSketchVec_eq_integral_translate2D,
    integral_translate2D_arrayFactorPSF_eq_conv2D]
/-- The beamformed quadratic form decomposes into the trace plus the sum of off-diagonal entries. -/
theorem dotProduct_beamformedVec_eq_trace_add_offDiag {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) :
    dotProduct (star beamformedVec) (I.mulVec beamformedVec) =
      I.trace + ∑ qr ∈ (Finset.univ : Finset (Fin Q)).offDiag, I qr.1 qr.2 := by
  rw [star_beamformedVec]
  simp only [dotProduct, Matrix.mulVec, beamformedVec_apply, one_mul, mul_one]
  have h_prod : (∑ i : Fin Q, ∑ j : Fin Q, I i j) =
        ∑ qr ∈ (Finset.univ : Finset (Fin Q)) ×ˢ (Finset.univ : Finset (Fin Q)), I qr.1 qr.2 :=
    (Finset.sum_product' _ _ fun i j ↦ I i j).symm
  rw [h_prod, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ)]
  congr 1; rw [Finset.sum_diag, Matrix.trace]; rfl
/-- Zero-tilt visibility decomposition in raster scanning mode. -/
theorem dotProduct_beamformedVec_interferometricMatrix {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) : dotProduct (star beamformedVec)
      ((interferometricMatrix p lam z g).mulVec beamformedVec) =
      (Q : ℂ) * realFourierTransform2D g 0 + ∑ jk ∈ (Finset.univ : Finset (Fin Q)).offDiag,
          realFourierTransform2D g (visibility p lam z jk.1 jk.2) := by
  rw [dotProduct_beamformedVec_eq_trace_add_offDiag]; simp [Matrix.trace]
/-- Fourier shift identity for a real planar image translated by $-\boldsymbol{\theta}$. -/
theorem realFourierTransform2D_translate2D_neg (θ : Plane2D) (g : Plane2D → ℝ) (χ : Plane2D) :
    realFourierTransform2D (translate2D (-θ) g) χ =
      Complex.exp (Complex.I * (2 * Real.pi) * (⟪χ, θ⟫_ℝ : ℂ)) * realFourierTransform2D g χ := by
  rw [realFourierTransform2D_apply, realFourierTransform2D_apply, ← integral_const_mul]
  let H : Plane2D → ℂ := fun s ↦
    (g s : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s - θ⟫_ℝ : ℂ))
  have h_shift : (∫ s : Plane2D, H (s + θ)) = ∫ s, H s := integral_add_right_eq_self H θ
  have h_lhs : (∫ s : Plane2D, (translate2D (-θ) g s : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ))) =
        ∫ s : Plane2D, H (s + θ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [H]; rw [translate2D_apply, sub_neg_eq_add, add_sub_cancel_right]
  have h_rhs : (∫ s : Plane2D, H s) = ∫ s : Plane2D,
          Complex.exp (Complex.I * (2 * Real.pi) * (⟪χ, θ⟫_ℝ : ℂ)) *
            ((g s : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi) * (⟪χ, s⟫_ℝ : ℂ))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [H]; rw [mul_left_comm _ (g s : ℂ), ← Complex.exp_add]
    congr 2; rw [inner_sub_right, Complex.ofReal_sub]; ring
  rw [h_lhs, h_shift, h_rhs]
/-- Tilted interferometric shift identity in raster scanning mode. -/
theorem dotProduct_tiltedSketchVec_interferometricMatrix {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (θ : Plane2D) :
    dotProduct (star (tiltedSketchVec p lam z θ))
      ((interferometricMatrix p lam z g).mulVec (tiltedSketchVec p lam z θ)) =
      dotProduct (star beamformedVec)
        ((interferometricMatrix p lam z (translate2D (-θ) g)).mulVec beamformedVec) := by
  rw [star_beamformedVec]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, beamformedVec_apply, one_mul, mul_one,
    interferometricMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realFourierTransform2D_translate2D_neg]
  have h_phase : star (tiltedSketchVec p lam z θ j) * tiltedSketchVec p lam z θ k =
        Complex.exp (Complex.I * (2 * Real.pi) * (⟪visibility p lam z j k, θ⟫_ℝ : ℂ)) := by
    rw [tiltedSketchVec_apply, tiltedSketchVec_apply]
    change (starRingEnd ℂ)
        (Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪θ, p j⟫_ℝ : ℂ))) *
        Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪θ, p k⟫_ℝ : ℂ)) = _
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    have h_in : ⟪visibility p lam z j k, θ⟫_ℝ = (lam * z)⁻¹ * (⟪θ, p j⟫_ℝ - ⟪θ, p k⟫_ℝ) := by
      rw [visibility_apply, real_inner_smul_left, inner_sub_left, real_inner_comm (p j) θ,
        real_inner_comm (p k) θ]
    rw [h_in]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
    push_cast; ring
  rw [← h_phase]; ring
/-- Discretized raw speckle illumination (SI) forward operator. -/
def siRawSensing {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) (f : Fin N → ℝ) : Fin M → ℝ := Sᵀ.mulVec f
@[simp, grind =] theorem siRawSensing_apply {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) (f : Fin N → ℝ)
    (m : Fin M) : siRawSensing S f m = (Sᵀ.mulVec f) m := by rfl
/-- Measurement vector centering operator $\boldsymbol{y}^{\mathrm{c}}$. -/
noncomputable def centerVec {M : ℕ} (y : Fin M → ℝ) : Fin M → ℝ :=
  fun m ↦ y m - (M : ℝ)⁻¹ * ∑ j : Fin M, y j
@[simp, grind =] theorem centerVec_apply {M : ℕ} (y : Fin M → ℝ) (m : Fin M) :
    centerVec y m = y m - (M : ℝ)⁻¹ * ∑ j : Fin M, y j := by rfl
/-- Vector centering is linear with respect to vector addition. -/
theorem centerVec_add {M : ℕ} (y n : Fin M → ℝ) :
    centerVec (y + n) = centerVec y + centerVec n := by
  ext m; simp only [centerVec_apply, Pi.add_apply, Finset.sum_add_distrib]; ring
/-- The entries of any centered vector $\boldsymbol{y}^{\mathrm{c}}$ sum to zero when $M > 0$. -/
theorem sum_centerVec {M : ℕ} (hM : 0 < M) (y : Fin M → ℝ) : ∑ m : Fin M, centerVec y m = 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [centerVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul, sub_self]
/-- The $M \times M$ debiasing (centering) matrix $\boldsymbol{D}$. -/
noncomputable def debiasingMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - (M : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))
theorem debiasingMatrix_def (M : ℕ) :
    debiasingMatrix M = 1 - (M : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl
/-- Multiplying by $\boldsymbol{D}$ performs vector centering. -/
@[simp] theorem debiasingMatrix_mulVec {M : ℕ} (y : Fin M → ℝ) :
    (debiasingMatrix M).mulVec y = centerVec y := by
  rw [debiasingMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext m; simp [centerVec, Matrix.mulVec, dotProduct]
/-- The normalized debiased SI sensing matrix $\boldsymbol{\Phi}$. -/
noncomputable def siNormalizedMatrix {N M : ℕ} [DecidableEq (Fin N)]
    (S : Matrix (Fin N) (Fin M) ℝ) (sBar : Fin N → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  (Real.sqrt M)⁻¹ • (debiasingMatrix M * Sᵀ * Matrix.diagonal (fun i ↦ (sBar i)⁻¹))
theorem siNormalizedMatrix_def {N M : ℕ} [DecidableEq (Fin N)]
    (S : Matrix (Fin N) (Fin M) ℝ) (sBar : Fin N → ℝ) : siNormalizedMatrix S sBar =
      (Real.sqrt M)⁻¹ • (debiasingMatrix M * Sᵀ * Matrix.diagonal (fun i ↦ (sBar i)⁻¹)) := by rfl
/-- Debiased speckle illumination measurement identity. -/
theorem si_debiased_model {N M : ℕ} [DecidableEq (Fin N)] (hM : 0 < M)
    (S : Matrix (Fin N) (Fin M) ℝ) (sBar : Fin N → ℝ) (hsBar : ∀ i : Fin N, sBar i ≠ 0)
    (f : Fin N → ℝ) (n : Fin M → ℝ) : centerVec (siRawSensing S f + n) =
      Real.sqrt M • (siNormalizedMatrix S sBar * Matrix.diagonal sBar).mulVec f + centerVec n := by
  have hsqrt : Real.sqrt (M : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hM)
  have hdiag : Matrix.diagonal (fun i : Fin N ↦ (sBar i)⁻¹) * Matrix.diagonal sBar = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h_inv : (fun i : Fin N ↦ (sBar i)⁻¹ * sBar i) = fun _ ↦ 1 := by
      ext i; exact inv_mul_cancel₀ (hsBar i)
    rw [h_inv, Matrix.diagonal_one]
  rw [centerVec_add, ← debiasingMatrix_mulVec (siRawSensing S f)]; congr 1
  simp only [siNormalizedMatrix, siRawSensing, Matrix.smul_mul, Matrix.mul_assoc, hdiag,
    Matrix.mul_one, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hsqrt, one_smul,
    Matrix.mulVec_mulVec]
/-! ### Section II-C & V-B: Generalized MCF-LI Sensing and 8-Step Phase-Shifting Calibration -/
/-- Generalized speckle illumination intensity $S(\boldsymbol{x}; \boldsymbol{\alpha})$. -/
noncomputable def genSpeckleIntensity {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (α : Fin Q → ℂ) (x : Plane2D) : ℝ :=
  ‖∑ q : Fin Q, α q * E q x‖ ^ 2
@[simp, grind =] theorem genSpeckleIntensity_apply {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (α : Fin Q → ℂ) (x : Plane2D) :
    genSpeckleIntensity E α x = ‖∑ q : Fin Q, α q * E q x‖ ^ 2 := by rfl
/-- Generalized $Q \times Q$ interferometric matrix $\boldsymbol{G}[h]$. -/
noncomputable def genInterferometricMatrix {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (h : Plane2D → ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun j k ↦ ∫ x : Plane2D, star (E j x) * E k x * (h x : ℂ)
@[simp, grind =] theorem genInterferometricMatrix_apply {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (h : Plane2D → ℝ) (j k : Fin Q) : genInterferometricMatrix E h j k =
      ∫ x : Plane2D, star (E j x) * E k x * (h x : ℂ) := by rfl
/-- The generalized interferometric matrix is Hermitian for any real-valued image. -/
theorem isHermitian_genInterferometricMatrix {Q : ℕ} (E : Fin Q → Plane2D → ℂ) (h : Plane2D → ℝ) :
    (genInterferometricMatrix E h).IsHermitian := by
  ext j k
  rw [Matrix.conjTranspose_apply, genInterferometricMatrix_apply, genInterferometricMatrix_apply]
  change (starRingEnd ℂ) (∫ x, star (E k x) * E j x * (h x : ℂ)) = _
  rw [← integral_conj]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [map_mul, map_mul, Complex.conj_ofReal]
  change (star (star (E k x)) * star (E j x)) * (h x : ℂ) = _; rw [star_star]; ring
/-- Generalized single-SROP measurement identity beyond the far-field approximation. -/
theorem integral_genSpeckleIntensity_mul_eq_quadratic {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (f : Plane2D → ℝ)
    (hInt : ∀ j k : Fin Q, Integrable (fun x : Plane2D ↦ star (E j x) * E k x * (f x : ℂ)))
    (α : Fin Q → ℂ) : ∫ x : Plane2D, genSpeckleIntensity E α x * f x =
      (dotProduct (star α) ((genInterferometricMatrix E f).mulVec α)).re := by
  have h_pt : ∀ x : Plane2D, ((genSpeckleIntensity E α x * f x : ℝ) : ℂ) = ∑ j : Fin Q, ∑ k : Fin Q,
          star (α j) * α k * (star (E j x) * E k x * (f x : ℂ)) := fun x ↦ by
    rw [genSpeckleIntensity_apply, Complex.ofReal_mul, ofReal_norm_sq_eq_star_mul, star_sum,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul']; ring
  have h_sum_int : (∫ x : Plane2D, ((genSpeckleIntensity E α x * f x : ℝ) : ℂ)) =
        dotProduct (star α) ((genInterferometricMatrix E f).mulVec α) := by
    simp_rw [h_pt]; rw [integral_finsetSum]
    · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, genInterferometricMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul]; ring
      · exact fun k _ ↦ (hInt j k).const_mul (star (α j) * α k)
    · exact fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hInt j k).const_mul (star (α j) * α k)
  rw [integral_complex_ofReal] at h_sum_int; simpa using congrArg Complex.re h_sum_int
/-- For $M$ sketching vectors, the $m$-th generalized MCF-LI measurement is an SROP of
$\boldsymbol{G}[f]$. -/
theorem integral_genSpeckleIntensity_mul_eq_sropOp {Q M : ℕ}
    (E : Fin Q → Plane2D → ℂ) (f : Plane2D → ℝ)
    (hInt : ∀ j k : Fin Q, Integrable (fun x : Plane2D ↦ star (E j x) * E k x * (f x : ℂ)))
    (α : Fin M → Fin Q → ℂ) (m : Fin M) : ∫ x : Plane2D, genSpeckleIntensity E (α m) x * f x =
      sropOp α (genInterferometricMatrix E f) m := by
  rw [integral_genSpeckleIntensity_mul_eq_quadratic E f hInt (α m), sropOp_apply_eq_re_dotProduct]
/-- The 8-step phase-shifting interferometry (PSI) phase step $\phi_k := 2\pi k / 8$. -/
noncomputable def psiPhaseStep (k : Fin 8) : ℝ := 2 * Real.pi * (k.1 : ℝ) / 8
@[simp, grind =] theorem psiPhaseStep_apply (k : Fin 8) :
    psiPhaseStep k = 2 * Real.pi * (k.1 : ℝ) / 8 := by rfl
/-- Two-beam interference fringe intensity $I_{q0}(\boldsymbol{x}; \phi)$. -/
noncomputable def psiFringeIntensity (r₀ φ₀ r_q φ_q ϕ : ℝ) : ℝ :=
  ‖(r₀ : ℂ) * Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) +
    (r_q : ℂ) * Complex.exp (Complex.I * (φ_q : ℂ))‖ ^ 2
theorem psiFringeIntensity_def (r₀ φ₀ r_q φ_q ϕ : ℝ) : psiFringeIntensity r₀ φ₀ r_q φ_q ϕ =
    ‖(r₀ : ℂ) * Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) +
      (r_q : ℂ) * Complex.exp (Complex.I * (φ_q : ℂ))‖ ^ 2 := by rfl
private lemma ofReal_psiFringeIntensity_eq (r₀ φ₀ r_q φ_q ϕ : ℝ) :
    ((psiFringeIntensity r₀ φ₀ r_q φ_q ϕ : ℝ) : ℂ) = ((r₀ ^ 2 + r_q ^ 2 : ℝ) : ℂ) +
        (r₀ : ℂ) * (r_q : ℂ) * Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (ϕ : ℂ)) +
        (r₀ : ℂ) * (r_q : ℂ) * Complex.exp (-Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (ϕ : ℂ)) := by
  rw [psiFringeIntensity, ofReal_norm_sq_eq_star_mul]
  change (starRingEnd ℂ) ((r₀ : ℂ) * Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) +
        (r_q : ℂ) * Complex.exp (Complex.I * (φ_q : ℂ))) *
      ((r₀ : ℂ) * Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) +
        (r_q : ℂ) * Complex.exp (Complex.I * (φ_q : ℂ))) = _
  simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  have h1 : Complex.exp (-Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) *
        Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : Complex.exp (-Complex.I * (φ_q : ℂ)) * Complex.exp (Complex.I * (φ_q : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h3 : Complex.exp (-Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) * Complex.exp (Complex.I * (φ_q : ℂ)) =
        Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (ϕ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : Complex.exp (-Complex.I * (φ_q : ℂ)) * Complex.exp (Complex.I * ((φ₀ : ℂ) + (ϕ : ℂ))) =
        Complex.exp (-Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h_alg : ∀ a b c d e f : ℂ, (a * c + b * e) * (a * d + b * f) =
      a ^ 2 * (c * d) + b ^ 2 * (e * f) + a * b * (c * f) + a * b * (e * d) := by intros; ring
  rw [h_alg, h1, h2, h3, h4]; push_cast; ring
/-- Trigonometric expansion of the two-beam PSI fringe intensity. -/
theorem psiFringeIntensity_eq_cos (r₀ φ₀ r_q φ_q ϕ : ℝ) : psiFringeIntensity r₀ φ₀ r_q φ_q ϕ =
      (r₀ ^ 2 + r_q ^ 2) + 2 * r₀ * r_q * Real.cos (φ_q - φ₀ - ϕ) := by
  have h := congrArg Complex.re (ofReal_psiFringeIntensity_eq r₀ φ₀ r_q φ_q ϕ)
  rw [Complex.ofReal_re] at h
  have h_exp1 :
      Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (ϕ : ℂ)) =
        Complex.exp (((φ_q - φ₀ - ϕ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h_exp2 :
      Complex.exp (-Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (ϕ : ℂ)) =
        Complex.exp (((-(φ_q - φ₀ - ϕ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc ((r₀ : ℂ) * (r_q : ℂ)), mul_assoc ((r₀ : ℂ) * (r_q : ℂ)), h_exp1, h_exp2] at h
  rw [h]
  have h_re : ∀ θ : ℝ, (((r₀ : ℂ) * (r_q : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).re =
        r₀ * r_q * Real.cos θ := fun θ ↦ by
    rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.add_re, Complex.ofReal_re, h_re, Real.cos_neg]; ring
/-- Trigonometric expansion of the PSI fringe intensity with opposite reference phase shift. -/
theorem psiFringeIntensity_neg_eq_cos (r₀ φ₀ r_q φ_q ϕ : ℝ) :
    psiFringeIntensity r₀ φ₀ r_q φ_q (-ϕ) =
      (r₀ ^ 2 + r_q ^ 2) + 2 * r₀ * r_q * Real.cos (φ_q - φ₀ + ϕ) := by
  rw [psiFringeIntensity_eq_cos, sub_neg_eq_add]
/-- The 7th coefficient of the 8-point discrete Fourier transform along the 8 phase steps. -/
noncomputable def psiDft7 (I : Fin 8 → ℝ) : ℂ :=
  ∑ k : Fin 8, (I k : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8))
theorem psiDft7_def (I : Fin 8 → ℝ) : psiDft7 I =
    ∑ k : Fin 8, (I k : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8)) := by rfl
/-- Exact 8-step PSI demodulation identity. -/
theorem psiDft7_psiFringeIntensity (r₀ φ₀ r_q φ_q : ℝ) :
    psiDft7 (fun k ↦ psiFringeIntensity r₀ φ₀ r_q φ_q (psiPhaseStep k)) =
      4 * (2 * (r₀ : ℂ) * (r_q : ℂ)) * Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) := by
  let ζ : ℂ := Complex.exp (-Complex.I * (Real.pi / 4))
  have hζ4 : ζ ^ 4 = -1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    have h_arg : ((4 : ℕ) : ℂ) * (-Complex.I * (Real.pi / 4)) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [h_arg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h_pow : ∀ n : ℕ, Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) / 8)) = ζ ^ n := by
    intro n; dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h_term : ∀ k : Fin 8, (psiFringeIntensity r₀ φ₀ r_q φ_q (psiPhaseStep k) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8)) =
        ((r₀ ^ 2 + r_q ^ 2 : ℝ) : ℂ) * ζ ^ (7 * k.1) +
          (r₀ : ℂ) * (r_q : ℂ) * Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) * ζ ^ (8 * k.1) +
          (r₀ : ℂ) * (r_q : ℂ) * Complex.exp (-Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) *
            ζ ^ (6 * k.1) := fun k ↦ by
    rw [ofReal_psiFringeIntensity_eq, psiPhaseStep_apply]
    have hk7 : Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8)) = ζ ^ (7 * k.1) := by
      rw [← h_pow (7 * k.1)]; push_cast; ring_nf
    have hk8 : Complex.exp (-Complex.I * ((2 * Real.pi * (k.1 : ℝ) / 8 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8)) = ζ ^ (8 * k.1) := by
      rw [← Complex.exp_add, ← h_pow (8 * k.1)]; congr 1; push_cast; ring
    have hk6 : Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) / 8 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * 7 * (k.1 : ℝ) / 8)) = ζ ^ (6 * k.1) := by
      rw [← Complex.exp_add, ← h_pow (6 * k.1)]; congr 1; push_cast; ring
    have h_alg : ∀ a b c d e f : ℂ,
        (a + b * c + d * e) * f = a * f + b * (c * f) + d * (e * f) := by intros; ring
    rw [h_alg, hk8, hk6, hk7]
  have h_sum7 : ∑ k : Fin 8, ζ ^ (7 * k.1) = 0 := by
    rw [Fin.sum_univ_eight]
    change ζ ^ 0 + ζ ^ 7 + ζ ^ 14 + ζ ^ 21 + ζ ^ 28 + ζ ^ 35 + ζ ^ 42 + ζ ^ 49 = 0
    linear_combination
      ((ζ ^ 4) ^ 6 - (ζ ^ 4) ^ 5 + (ζ ^ 4) ^ 4 - (ζ ^ 4) ^ 3 + (ζ ^ 4) ^ 2 - ζ ^ 4 + 1) *
        (1 + ζ ^ 7 + ζ ^ 14 + ζ ^ 21) * hζ4
  have h_sum8 : ∑ k : Fin 8, ζ ^ (8 * k.1) = 8 := by
    have h1 : ∀ k : Fin 8, ζ ^ (8 * k.1) = 1 := fun k ↦ by
      rw [show 8 * k.1 = 4 * (2 * k.1) by ring, pow_mul, hζ4, pow_mul, neg_one_sq, one_pow]
    simp [h1]
  have h_sum6 : ∑ k : Fin 8, ζ ^ (6 * k.1) = 0 := by
    rw [Fin.sum_univ_eight]
    change ζ ^ 0 + ζ ^ 6 + ζ ^ 12 + ζ ^ 18 + ζ ^ 24 + ζ ^ 30 + ζ ^ 36 + ζ ^ 42 = 0
    linear_combination ((ζ ^ 4) ^ 2 - ζ ^ 4 + 1) * (1 + ζ ^ 6 + ζ ^ 24 + ζ ^ 30) * hζ4
  rw [psiDft7, Finset.sum_congr rfl fun k _ ↦ h_term k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h_sum7, h_sum8, h_sum6]; ring
/-- Dividing the 7th DFT coefficient by $8 r_0$ recovers the relative complex wavefield. -/
theorem psiDft7_div_eight_r₀ (r₀ φ₀ r_q φ_q : ℝ) (hr₀ : r₀ ≠ 0) :
    psiDft7 (fun k ↦ psiFringeIntensity r₀ φ₀ r_q φ_q (psiPhaseStep k)) / (8 * (r₀ : ℂ)) =
      (r_q : ℂ) * Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) ∧
      (r_q : ℂ) * Complex.exp (Complex.I * ((φ_q - φ₀ : ℝ) : ℂ)) =
        ((r_q : ℂ) * Complex.exp (Complex.I * (φ_q : ℂ))) *
          Complex.exp (-Complex.I * (φ₀ : ℂ)) := by
  have hr₀' : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  refine ⟨?_, ?_⟩
  · rw [psiDft7_psiFringeIntensity]; field_simp [hr₀']; ring
  · rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
/-- The phase-calibrated core wavefields $\tilde{E}_q(\boldsymbol{x})$. -/
noncomputable def phaseCalibratedField {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ) (q : Fin Q) (x : Plane2D) : ℂ :=
  E q x * Complex.exp (-Complex.I * (φ₀ x : ℂ))
theorem phaseCalibratedField_apply {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ) (q : Fin Q) (x : Plane2D) :
    phaseCalibratedField E φ₀ q x = E q x * Complex.exp (-Complex.I * (φ₀ x : ℂ)) := by rfl
/-- Invariance of the generalized speckle intensity under the reference phase. -/
theorem genSpeckleIntensity_phaseCalibratedField {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ) (α : Fin Q → ℂ) (x : Plane2D) :
    genSpeckleIntensity (phaseCalibratedField E φ₀) α x = genSpeckleIntensity E α x := by
  simp only [genSpeckleIntensity_apply, phaseCalibratedField, ← mul_assoc, ← Finset.sum_mul,
    norm_mul]
  have h_norm : ‖Complex.exp (-Complex.I * (φ₀ x : ℂ))‖ = 1 := by
    have h_eq : -Complex.I * (φ₀ x : ℂ) = Complex.I * ((-φ₀ x : ℝ) : ℂ) := by push_cast; ring
    rw [h_eq, norm_cexp_I_mul_ofReal]
  rw [h_norm, mul_one]
/-- Invariance of the generalized interferometric matrix under the reference phase. -/
@[simp] theorem genInterferometricMatrix_phaseCalibratedField {Q : ℕ}
    (E : Fin Q → Plane2D → ℂ) (φ₀ : Plane2D → ℝ) (h : Plane2D → ℝ) :
    genInterferometricMatrix (phaseCalibratedField E φ₀) h = genInterferometricMatrix E h := by
  ext j k; simp only [genInterferometricMatrix_apply, phaseCalibratedField]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [star_mul']
  change (star (E j x) * (starRingEnd ℂ) (Complex.exp (-Complex.I * (φ₀ x : ℂ)))) *
      (E k x * Complex.exp (-Complex.I * (φ₀ x : ℂ))) * (h x : ℂ) = _
  rw [← Complex.exp_conj]
  have h_cancel : Complex.exp ((starRingEnd ℂ) (-Complex.I * (φ₀ x : ℂ))) *
        Complex.exp (-Complex.I * (φ₀ x : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring_nf; exact Complex.exp_zero
  rw [show (star (E j x) * Complex.exp ((starRingEnd ℂ) (-Complex.I * (φ₀ x : ℂ)))) *
      (E k x * Complex.exp (-Complex.I * (φ₀ x : ℂ))) * (h x : ℂ) =
      star (E j x) * E k x * (Complex.exp ((starRingEnd ℂ) (-Complex.I * (φ₀ x : ℂ))) *
        Complex.exp (-Complex.I * (φ₀ x : ℂ))) * (h x : ℂ) by ring, h_cancel, mul_one]
/-! ### Section IV-C: Debiased SROP Sensing Operators -/
/-- The diagonal matrix part $\boldsymbol{J}_{\mathrm{d}}$. -/
def diagPart {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.diagonal (Matrix.diag J)
theorem diagPart_def {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) :
    diagPart J = Matrix.diagonal (Matrix.diag J) := by rfl
/-- The hollow matrix part
$\boldsymbol{J}_{\mathrm{h}} := \boldsymbol{J} - \boldsymbol{J}_{\mathrm{d}}$. -/
def hollowPart {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) : Matrix (Fin Q) (Fin Q) ℂ := J - diagPart J
theorem hollowPart_def {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) :
    hollowPart J = J - diagPart J := by rfl
/-- A matrix is hollow if all its diagonal entries vanish. -/
def IsHollow {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) : Prop := ∀ q : Fin Q, J q q = 0
theorem isHollow_iff {Q : ℕ} {J : Matrix (Fin Q) (Fin Q) ℂ} :
    IsHollow J ↔ ∀ q : Fin Q, J q q = 0 := by rfl
@[simp, grind =] theorem diagPart_apply_self {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) (q : Fin Q) :
    diagPart J q q = J q q := by simp [diagPart]
@[simp, grind =] theorem diagPart_apply_of_ne {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ)
    {j k : Fin Q} (h : j ≠ k) : diagPart J j k = 0 := by simp [diagPart, h]
@[simp, grind =] theorem hollowPart_apply_self {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) (q : Fin Q) :
    hollowPart J q q = 0 := by simp [hollowPart]
@[simp, grind =] theorem hollowPart_apply_of_ne {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ)
    {j k : Fin Q} (h : j ≠ k) : hollowPart J j k = J j k := by simp [hollowPart, h]
@[simp] theorem isHollow_hollowPart {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) :
    IsHollow (hollowPart J) := fun q ↦ hollowPart_apply_self J q
@[simp] theorem trace_hollowPart {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) :
    (hollowPart J).trace = 0 := by simp [Matrix.trace]
@[simp] theorem isHermitian_diagPart {Q : ℕ} {J : Matrix (Fin Q) (Fin Q) ℂ} (hJ : J.IsHermitian) :
    (diagPart J).IsHermitian := by
  ext j k; by_cases h : j = k
  · subst h; simpa [diagPart] using hJ.apply j j
  · simp [diagPart, h, Ne.symm h]
@[simp] theorem isHermitian_hollowPart {Q : ℕ} {J : Matrix (Fin Q) (Fin Q) ℂ} (hJ : J.IsHermitian) :
    (hollowPart J).IsHermitian := hJ.sub (isHermitian_diagPart hJ)
@[simp] theorem hollowPart_eq_self_iff_isHollow {Q : ℕ} (J : Matrix (Fin Q) (Fin Q) ℂ) :
    hollowPart J = J ↔ IsHollow J := by
  refine ⟨fun h q ↦ by rw [← h, hollowPart_apply_self], fun h ↦ ?_⟩
  ext j k; by_cases hjk : j = k
  · subst hjk; simp [h j]
  · simp [hjk]
/-- The empirical average sketching matrix $\boldsymbol{A}^{\mathrm{a}}$. -/
noncomputable def avgSketchMatrix {Q M : ℕ} (α : Fin M → Fin Q → ℂ) : Matrix (Fin Q) (Fin Q) ℂ :=
  (M : ℂ)⁻¹ • ∑ j : Fin M, rankOneSketch (α j)
theorem avgSketchMatrix_def {Q M : ℕ} (α : Fin M → Fin Q → ℂ) :
    avgSketchMatrix α = (M : ℂ)⁻¹ • ∑ j : Fin M, rankOneSketch (α j) := by rfl
/-- The $m$-th centered sketching matrix $\boldsymbol{A}_m^{\mathrm{c}}$. -/
noncomputable def centeredSketchMatrix {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (m : Fin M) :
    Matrix (Fin Q) (Fin Q) ℂ :=
  rankOneSketch (α m) - avgSketchMatrix α
theorem centeredSketchMatrix_def {Q M : ℕ} (α : Fin M → Fin Q → ℂ) (m : Fin M) :
    centeredSketchMatrix α m = rankOneSketch (α m) - avgSketchMatrix α := by rfl
/-- The centered (debiased) SROP operator. -/
noncomputable def centeredSropOp {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (J : Matrix (Fin Q) (Fin Q) ℂ) : Fin M → ℝ :=
  fun m ↦ (frobInner (centeredSketchMatrix α m) J).re
@[simp, grind =] theorem centeredSropOp_apply {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (J : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) :
    centeredSropOp α J m = (frobInner (centeredSketchMatrix α m) J).re := by rfl
private lemma frobInner_avgSketchMatrix {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (J : Matrix (Fin Q) (Fin Q) ℂ) :
    (frobInner (avgSketchMatrix α) J).re = (M : ℝ)⁻¹ * ∑ j : Fin M, sropOp α J j := by
  have h_sum : frobInner (∑ j : Fin M, rankOneSketch (α j)) J =
        ∑ j : Fin M, frobInner (rankOneSketch (α j)) J := by
    simp [frobInner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [avgSketchMatrix, frobInner_smul_left, h_sum]
  have hM : star ((M : ℂ)⁻¹) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    change (starRingEnd ℂ) ((M : ℂ)⁻¹) = _
    rw [map_inv₀, Complex.conj_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hM, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rfl
/-- Applying the centered SROP operator equals centering the output vector of SROP. -/
theorem centeredSropOp_eq_centerVec_sropOp {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (J : Matrix (Fin Q) (Fin Q) ℂ) : centeredSropOp α J = centerVec (sropOp α J) := by
  ext m; rw [centeredSropOp_apply, centeredSketchMatrix, frobInner_sub_left, Complex.sub_re,
    frobInner_avgSketchMatrix, centerVec_apply, sropOp_apply]
/-- Centering the noisy SROP observation vector yields centered SROP plus centered noise. -/
theorem centerVec_sropNoisyObs {Q M : ℕ} (α : Fin M → Fin Q → ℂ)
    (I : Matrix (Fin Q) (Fin Q) ℂ) (n : Fin M → ℝ) :
    centerVec (sropOp α I + n) = centeredSropOp α I + centerVec n := by
  rw [centerVec_add, ← centeredSropOp_eq_centerVec_sropOp]
/-- Under unit-modulus sketching, every diagonal entry of the rank-one sketch equals $1$. -/
theorem rankOneSketch_diag_of_norm_eq_one {Q : ℕ} {α : Fin Q → ℂ}
    (hα : ∀ q : Fin Q, ‖α q‖ = 1) (q : Fin Q) : rankOneSketch α q q = 1 := by
  rw [rankOneSketch_apply, mul_comm, ← ofReal_norm_sq_eq_star_mul, hα q, one_pow,
    Complex.ofReal_one]
/-- Under unit-modulus sketching and $M > 0$, every diagonal entry of the average sketch equals
$1$. -/
theorem avgSketchMatrix_diag_of_norm_eq_one {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1) (q : Fin Q) :
    avgSketchMatrix α q q = 1 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [avgSketchMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have h_sum : ∑ j : Fin M, rankOneSketch (α j) q q = (M : ℂ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ rankOneSketch_diag_of_norm_eq_one (hUnit j) q]; simp
  rw [h_sum, inv_mul_cancel₀ hM_ne]
/-- Under unit-modulus sketching and $M > 0$, every centered sketching matrix is hollow. -/
theorem isHollow_centeredSketchMatrix {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1) (m : Fin M) :
    IsHollow (centeredSketchMatrix α m) := fun q ↦ by
  rw [centeredSketchMatrix, Matrix.sub_apply, rankOneSketch_diag_of_norm_eq_one (hUnit m) q,
    avgSketchMatrix_diag_of_norm_eq_one hM hUnit q, sub_self]
/-- Any hollow matrix is Frobenius-orthogonal to the diagonal part of any matrix. -/
theorem frobInner_diagPart_of_isHollow {Q : ℕ} {A : Matrix (Fin Q) (Fin Q) ℂ}
    (hA : IsHollow A) (J : Matrix (Fin Q) (Fin Q) ℂ) : frobInner A (diagPart J) = 0 := by
  rw [frobInner_apply, Matrix.trace]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, diagPart,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single q]
  · simp [hA q]
  · intro k _ hkq; simp [hkq]
  · intro hq; exact (hq (Finset.mem_univ q)).elim
/-- Under unit-modulus sketching and $M > 0$, centered SROP depends only on the hollow part. -/
theorem centeredSropOp_eq_hollowPart {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1) (J : Matrix (Fin Q) (Fin Q) ℂ) :
    centeredSropOp α J = centeredSropOp α (hollowPart J) := by
  ext m; rw [centeredSropOp_apply, centeredSropOp_apply, hollowPart, frobInner_sub_right,
    frobInner_diagPart_of_isHollow (isHollow_centeredSketchMatrix hM hUnit m) J, sub_zero]
/-- Decomposition of the centered SROP operator on the hollow part. -/
theorem centeredSropOp_apply_eq_sropOp_sub {Q M : ℕ} (hM : 0 < M)
    {α : Fin M → Fin Q → ℂ} (hUnit : ∀ m q, ‖α m q‖ = 1)
    (J : Matrix (Fin Q) (Fin Q) ℂ) (m : Fin M) : centeredSropOp α J m =
      sropOp α (hollowPart J) m - (frobInner (avgSketchMatrix α) (hollowPart J)).re := by
  rw [congrFun (centeredSropOp_eq_hollowPart hM hUnit J) m, centeredSropOp_apply,
    centeredSketchMatrix, frobInner_sub_left, Complex.sub_re, sropOp_apply]
/-! ### Section III & Appendix A: Interferometric Matrix PSD, Dirac-Spike & Nyquist Recovery -/
/-- The spatial phase vector $\boldsymbol{\rho}(\boldsymbol{x})$. -/
noncomputable def phaseVec {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (x : Plane2D) : Fin Q → ℂ :=
  fun j ↦ Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪p j, x⟫_ℝ : ℂ))
@[simp, grind =] theorem phaseVec_apply {Q : ℕ} (p : Fin Q → Plane2D) (lam z : ℝ) (x : Plane2D)
    (j : Fin Q) : phaseVec p lam z x j =
      Complex.exp (-Complex.I * (2 * Real.pi / (lam * z)) * (⟪p j, x⟫_ℝ : ℂ)) := by rfl
private lemma ofReal_norm_sq_dotProduct_phaseVec {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (v : Fin Q → ℂ) (x : Plane2D) :
    ((‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin Q, ∑ k : Fin Q,
        star (v j) * v k *
          Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) := by
  have h_conj : dotProduct (star v) (phaseVec p lam z x) = (starRingEnd ℂ) (∑ q : Fin Q,
            v q * Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p q, x⟫_ℝ : ℂ))) := by
    simp only [dotProduct, Pi.star_apply, phaseVec_apply, map_sum, map_mul, ← Complex.exp_conj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_ofNat]
  rw [h_conj, Complex.norm_conj, norm_sq_sum_mul_cexp_eq]
/-- Quadratic form representation of the interferometric matrix. -/
theorem dotProduct_interferometricMatrix_eq_integral {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (hg : Integrable g) (v : Fin Q → ℂ) :
    dotProduct (star v) ((interferometricMatrix p lam z g).mulVec v) =
      ∫ x : Plane2D, (g x : ℂ) * ((‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 : ℝ) : ℂ) := by
  have h_pt : ∀ x : Plane2D,
      (g x : ℂ) * ((‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin Q, ∑ k : Fin Q, star (v j) * v k *
            (Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
              (g x : ℂ)) := fun x ↦ by
    rw [ofReal_norm_sq_dotProduct_phaseVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h_int_term : ∀ j k : Fin Q, Integrable (fun x : Plane2D ↦ star (v j) * v k *
          (Complex.exp (Complex.I * (2 * Real.pi / (lam * z)) * (⟪p k - p j, x⟫_ℝ : ℂ)) *
            (g x : ℂ))) := fun j k ↦ by
    have h1 := integrable_cexp_inner_mul_ofReal hg (2 * Real.pi / (lam * z)) (p k - p j)
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      h1.const_mul (star (v j) * v k)
  simp_rw [h_pt]; rw [integral_finsetSum]
  · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, interferometricMatrix_apply_eq_integral]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]; ring
    · exact fun k _ ↦ h_int_term j k
  · exact fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h_int_term j k
/-- Real-valued quadratic form representation of the interferometric matrix. -/
theorem re_dotProduct_interferometricMatrix_eq_integral {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (hg : Integrable g) (v : Fin Q → ℂ) :
    (dotProduct (star v) ((interferometricMatrix p lam z g).mulVec v)).re =
      ∫ x : Plane2D, g x * ‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 := by
  rw [dotProduct_interferometricMatrix_eq_integral p lam z g hg v]
  have h_eq :
      (∫ x : Plane2D, (g x : ℂ) * ((‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ x : Plane2D, g x * ‖dotProduct (star v) (phaseVec p lam z x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Complex.ofReal_mul]
  rw [h_eq, Complex.ofReal_re]
/-- For a non-negative integrable image, the quadratic form is non-negative. -/
theorem re_dotProduct_interferometricMatrix_nonneg {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (hg : Integrable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (v : Fin Q → ℂ) :
    0 ≤ (dotProduct (star v) ((interferometricMatrix p lam z g).mulVec v)).re := by
  rw [re_dotProduct_interferometricMatrix_eq_integral p lam z g hg v]
  exact integral_nonneg fun x ↦ mul_nonneg (hg_nonneg x) (sq_nonneg _)
/-- For a non-negative integrable image, the interferometric matrix is positive semi-definite. -/
theorem posSemidef_interferometricMatrix {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) (hg : Integrable g)
    (hg_nonneg : ∀ x, 0 ≤ g x) : (interferometricMatrix p lam z g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_interferometricMatrix p lam z g) fun v ↦ ?_
  rw [Complex.nonneg_iff]
  exact ⟨re_dotProduct_interferometricMatrix_nonneg p lam z g hg hg_nonneg v,
    (im_dotProduct_star_mulVec_of_isHermitian (isHermitian_interferometricMatrix p lam z g) v).symm⟩
private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]; exact ⟨by simpa only [Complex.ofReal_re] using hr, by simp⟩
/-- Every rank-one sketching matrix is positive semi-definite. -/
theorem posSemidef_rankOneSketch {Q : ℕ} (α : Fin Q → ℂ) : (rankOneSketch α).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rankOneSketch α) fun v ↦ ?_
  have h_quad : dotProduct (star v) ((rankOneSketch α).mulVec v) =
        ((‖dotProduct (star v) α‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_norm_sq_eq_star_mul, mul_comm]
    simp only [dotProduct, Matrix.mulVec, rankOneSketch_apply, Pi.star_apply, star_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', star_star]; ring
  rw [h_quad]; exact ofReal_nonneg_complex (sq_nonneg _)
/-- The interferometric matrix of a $K$-Dirac-spike image. -/
noncomputable def diracSpikeInterferometricMatrix {Q K : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (u : Fin K → ℝ) (x : Fin K → Plane2D) :
    Matrix (Fin Q) (Fin Q) ℂ :=
  ∑ i : Fin K, (u i : ℂ) • rankOneSketch (phaseVec p lam z (x i))
theorem diracSpikeInterferometricMatrix_def {Q K : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (u : Fin K → ℝ) (x : Fin K → Plane2D) :
    diracSpikeInterferometricMatrix p lam z u x =
      ∑ i : Fin K, (u i : ℂ) • rankOneSketch (phaseVec p lam z (x i)) := by rfl
/-- The Dirac-spike interferometric matrix is Hermitian. -/
theorem isHermitian_diracSpikeInterferometricMatrix {Q K : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (u : Fin K → ℝ) (x : Fin K → Plane2D) :
    (diracSpikeInterferometricMatrix p lam z u x).IsHermitian :=
  isHermitian_sropAdjoint (fun i ↦ phaseVec p lam z (x i)) u
/-- When all spike amplitudes satisfy $u_i \ge 0$, the Dirac-spike interferometric matrix is PSD. -/
theorem posSemidef_diracSpikeInterferometricMatrix {Q K : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (u : Fin K → ℝ) (hu : ∀ i : Fin K, 0 ≤ u i)
    (x : Fin K → Plane2D) : (diracSpikeInterferometricMatrix p lam z u x).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (posSemidef_rankOneSketch (phaseVec p lam z (x i))).smul (ofReal_nonneg_complex (hu i))
/-- The interferometric matrix of a $K$-Dirac-spike image has rank at most $K$. -/
theorem rank_diracSpikeInterferometricMatrix_le {Q K : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (u : Fin K → ℝ) (x : Fin K → Plane2D) :
    (diracSpikeInterferometricMatrix p lam z u x).rank ≤ K := by
  let A : Matrix (Fin Q) (Fin K) ℂ := Matrix.of fun j i ↦ (u i : ℂ) * phaseVec p lam z (x i) j
  let B : Matrix (Fin K) (Fin Q) ℂ := Matrix.of fun i k ↦ star (phaseVec p lam z (x i) k)
  have h_fac : diracSpikeInterferometricMatrix p lam z u x = A * B := by
    ext j k; simp only [diracSpikeInterferometricMatrix, Matrix.sum_apply, Matrix.smul_apply,
      rankOneSketch_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, A, B, mul_assoc]
  rw [h_fac]; exact (A.rank_mul_le_left B).trans A.rank_le_width
/-- The pairwise 2-sparse sketching vector $\boldsymbol{\alpha}_\gamma(q, r)$. -/
def pairSketchVec {Q : ℕ} (γ : ℂ) (q r : Fin Q) : Fin Q → ℂ := Pi.single q 1 + γ • Pi.single r 1
theorem pairSketchVec_def {Q : ℕ} (γ : ℂ) (q r : Fin Q) :
    pairSketchVec γ q r = Pi.single q 1 + γ • Pi.single r 1 := by rfl
/-- The pairwise SROP measurement $h_\gamma[q, r]$. -/
def pairSketchMeas {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) (γ : ℂ) (q r : Fin Q) : ℝ :=
  (dotProduct (star (pairSketchVec γ q r)) (I.mulVec (pairSketchVec γ q r))).re
theorem pairSketchMeas_def {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) (γ : ℂ) (q r : Fin Q) :
    pairSketchMeas I γ q r =
      (dotProduct (star (pairSketchVec γ q r)) (I.mulVec (pairSketchVec γ q r))).re := by rfl
theorem pairSketchMeas_eq_re_frobInner {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ)
    (γ : ℂ) (q r : Fin Q) :
    pairSketchMeas I γ q r = (frobInner (rankOneSketch (pairSketchVec γ q r)) I).re := by
  rw [pairSketchMeas, frobInner_rankOneSketch]
/-- Expansion of the quadratic form for a pairwise 2-sparse sketching vector. -/
theorem dotProduct_pairSketchVec {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) (γ : ℂ) (q r : Fin Q) :
    dotProduct (star (pairSketchVec γ q r)) (I.mulVec (pairSketchVec γ q r)) =
      I q q + (star γ * γ) * I r r + γ * I q r + star γ * I r q := by
  simp only [pairSketchVec, star_add, star_smul, Pi.star_single, star_one, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_single, MulOpposite.op_one, one_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul,
    Matrix.col_apply, smul_eq_mul]
  ring
/-- Predicate asserting that a matrix has constant diagonal entries. -/
def HasConstantDiag {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) : Prop := ∀ q r : Fin Q, I q q = I r r
theorem hasConstantDiag_iff {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ} :
    HasConstantDiag I ↔ ∀ q r : Fin Q, I q q = I r r := by rfl
/-- Every interferometric matrix has constant diagonal entries. -/
theorem hasConstantDiag_interferometricMatrix {Q : ℕ}
    (p : Fin Q → Plane2D) (lam z : ℝ) (g : Plane2D → ℝ) :
    HasConstantDiag (interferometricMatrix p lam z g) := fun q r ↦ by
  rw [interferometricMatrix_diag, interferometricMatrix_diag]
/-- Every diagonal entry of a constant-diagonal matrix ($Q > 0$) equals the normalized trace. -/
theorem HasConstantDiag.diag_eq_inv_mul_trace {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hDiag : HasConstantDiag I) (hQ : 0 < Q) (q : Fin Q) : I q q = (Q : ℂ)⁻¹ * I.trace := by
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have h_tr : I.trace = (Q : ℂ) * I q q := by
    rw [Matrix.trace, Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.diag_apply, hDiag r q]]; simp
  rw [h_tr, ← mul_assoc, inv_mul_cancel₀ hQ_ne, one_mul]
private lemma isHermitian_im_trace_eq_zero {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) : I.trace.im = 0 := by
  rw [Matrix.trace, Complex.im_sum]; refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hq : star (I q q) = I q q := by simpa using hH.apply q q
  exact Complex.conj_eq_iff_im.mp hq
private lemma isHermitian_ofReal_trace_re {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) : ((I.trace.re : ℝ) : ℂ) = I.trace := by
  apply Complex.ext <;> simp [isHermitian_im_trace_eq_zero hH]
/-- Formula for $h_\gamma[q, r]$ on a constant-diagonal Hermitian matrix when $|\gamma| = 1$. -/
theorem pairSketchMeas_eq {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (hDiag : HasConstantDiag I) (hQ : 0 < Q)
    {γ : ℂ} (hγ : ‖γ‖ = 1) (q r : Fin Q) :
    pairSketchMeas I γ q r = (2 / (Q : ℝ)) * I.trace.re + 2 * (γ * I q r).re := by
  have hγ_sq : star γ * γ = 1 := by
    rw [← ofReal_norm_sq_eq_star_mul, hγ, one_pow, Complex.ofReal_one]
  have h_rq : I r q = star (I q r) := (hH.apply r q).symm
  rw [pairSketchMeas, dotProduct_pairSketchVec, hγ_sq, one_mul,
    hDiag.diag_eq_inv_mul_trace hQ q, hDiag.diag_eq_inv_mul_trace hQ r, h_rq]
  have h_star : star γ * star (I q r) = star (γ * I q r) := by rw [star_mul']
  rw [h_star]
  have h_re_inv : (((Q : ℂ)⁻¹ * I.trace).re) = (Q : ℝ)⁻¹ * I.trace.re := by
    have h1 : (Q : ℂ)⁻¹ = (((Q : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.add_re, h_re_inv, Complex.star_def, Complex.conj_re]; ring
/-- Complex off-diagonal combination identity for $h_1[q, r] + \mathrm{i} h_{-\mathrm{i}}[q, r]$. -/
theorem pairSketchMeas_one_add_I_mul_neg_I {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (hDiag : HasConstantDiag I) (hQ : 0 < Q) (q r : Fin Q) :
    (pairSketchMeas I 1 q r : ℂ) + Complex.I * (pairSketchMeas I (-Complex.I) q r : ℂ) =
      2 * I q r + (2 / (Q : ℂ)) * (1 + Complex.I) * I.trace := by
  have h1 : pairSketchMeas I 1 q r = (2 / (Q : ℝ)) * I.trace.re + 2 * (I q r).re := by
    simpa using pairSketchMeas_eq hH hDiag hQ norm_one q r
  have hI : pairSketchMeas I (-Complex.I) q r = (2 / (Q : ℝ)) * I.trace.re + 2 * (I q r).im := by
    have h_norm : ‖-Complex.I‖ = 1 := by simp
    have h_re : (-Complex.I * I q r).re = (I q r).im := by simp
    rw [pairSketchMeas_eq hH hDiag hQ h_norm q r, h_re]
  rw [h1, hI, ← isHermitian_ofReal_trace_re hH]
  have h_qr : ((I q r).re : ℂ) + Complex.I * ((I q r).im : ℂ) = I q r := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  calc (((2 / (Q : ℝ)) * I.trace.re + 2 * (I q r).re : ℝ) : ℂ) +
        Complex.I * (((2 / (Q : ℝ)) * I.trace.re + 2 * (I q r).im : ℝ) : ℂ)
      = 2 * (((I q r).re : ℂ) + Complex.I * ((I q r).im : ℂ)) +
          (2 / (Q : ℂ)) * (1 + Complex.I) * (I.trace.re : ℂ) := by push_cast; ring
    _ = 2 * I q r + (2 / (Q : ℂ)) * (1 + Complex.I) * (I.trace.re : ℂ) := by rw [h_qr]
/-- The strictly upper-triangular pairwise sum $H$. -/
def nyquistPairSum {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) : ℂ :=
  ∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
    ((pairSketchMeas I 1 qr.1 qr.2 : ℂ) + Complex.I * (pairSketchMeas I (-Complex.I) qr.1 qr.2 : ℂ))
theorem nyquistPairSum_def {Q : ℕ} (I : Matrix (Fin Q) (Fin Q) ℂ) : nyquistPairSum I =
    ∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
      ((pairSketchMeas I 1 qr.1 qr.2 : ℂ) +
        Complex.I * (pairSketchMeas I (-Complex.I) qr.1 qr.2 : ℂ)) := by rfl
/-- Off-diagonal sum identity for $H$. -/
theorem re_nyquistPairSum_eq {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (hDiag : HasConstantDiag I) (hQ : 0 < Q) : (nyquistPairSum I).re =
      (∑ qr ∈ (Finset.univ : Finset (Fin Q)).offDiag, I qr.1 qr.2).re + ((Q : ℝ) - 1) * I.trace.re ∧
    (nyquistPairSum I).re = (dotProduct (star beamformedVec) (I.mulVec beamformedVec)).re +
        ((Q : ℝ) - 2) * I.trace.re := by
  let u : Finset (Fin Q × Fin Q) :=
    (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2)
  let v : Finset (Fin Q × Fin Q) :=
    (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.2 < qr.1)
  have h_disj : Disjoint u v := by
    rw [Finset.disjoint_left]
    intro qr hu hv; simp only [u, v, Finset.mem_filter] at hu hv; exact lt_asymm hu.2 hv.2
  have h_union : u ∪ v = (Finset.univ : Finset (Fin Q)).offDiag := by
    ext ⟨q, r⟩; simp only [u, v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact lt_or_lt_iff_ne
  have h_swap_sum : ∀ f : Fin Q × Fin Q → ℝ, ∑ qr ∈ v, f qr = ∑ qr ∈ u, f (qr.2, qr.1) := fun f ↦ by
    refine (Finset.sum_equiv (Equiv.prodComm (Fin Q) (Fin Q)) ?_ ?_).symm
    · intro ⟨q, r⟩; simp [u, v]
    · intro ⟨q, r⟩ _; rfl
  have h_card_u : 2 * (u.card : ℝ) = (Q : ℝ) * ((Q : ℝ) - 1) := by
    have h_uv : u.card + v.card = Q * (Q - 1) := by
      rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.offDiag_card,
        Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]
    have h_eq_card : (v.card : ℝ) = (u.card : ℝ) := by simpa using h_swap_sum (fun _ ↦ (1 : ℝ))
    have h_cast : (u.card : ℝ) + (v.card : ℝ) = (Q : ℝ) * ((Q : ℝ) - 1) := by
      have h1 : ((u.card + v.card : ℕ) : ℝ) = ((Q * (Q - 1) : ℕ) : ℝ) := by exact_mod_cast h_uv
      have hQ1 : (1 : ℕ) ≤ Q := hQ
      push_cast [Nat.cast_sub hQ1] at h1; exact h1
    linarith
  have h_off : (∑ qr ∈ (Finset.univ : Finset (Fin Q)).offDiag, I qr.1 qr.2).re =
        ∑ qr ∈ u, 2 * (I qr.1 qr.2).re := by
    rw [Complex.re_sum, ← h_union, Finset.sum_union h_disj,
      h_swap_sum (fun qr ↦ (I qr.1 qr.2).re), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨q, r⟩ _ ↦ ?_
    have hrq : I r q = star (I q r) := (hH.apply r q).symm
    rw [hrq, Complex.star_def, Complex.conj_re]; ring
  have h_re_H : (nyquistPairSum I).re =
        (∑ qr ∈ u, 2 * (I qr.1 qr.2).re) + (u.card : ℝ) * ((2 / (Q : ℝ)) * I.trace.re) := by
    rw [nyquistPairSum, Complex.re_sum]
    change (∑ qr ∈ u, ((pairSketchMeas I 1 qr.1 qr.2 : ℂ) +
          Complex.I * (pairSketchMeas I (-Complex.I) qr.1 qr.2 : ℂ)).re) = _
    have h_term : ∀ qr ∈ u, ((pairSketchMeas I 1 qr.1 qr.2 : ℂ) +
          Complex.I * (pairSketchMeas I (-Complex.I) qr.1 qr.2 : ℂ)).re =
          2 * (I qr.1 qr.2).re + (2 / (Q : ℝ)) * I.trace.re := fun qr _ ↦ by
      rw [pairSketchMeas_one_add_I_mul_neg_I hH hDiag hQ qr.1 qr.2,
        ← isHermitian_ofReal_trace_re hH]
      have h1 : (2 / (Q : ℂ)) * (1 + Complex.I) * (I.trace.re : ℂ) =
            (((2 / (Q : ℝ)) * I.trace.re : ℝ) : ℂ) +
              (((2 / (Q : ℝ)) * I.trace.re : ℝ) : ℂ) * Complex.I := by push_cast; ring
      simp [h1]
    rw [Finset.sum_congr rfl h_term, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h_tr_term : (u.card : ℝ) * ((2 / (Q : ℝ)) * I.trace.re) = ((Q : ℝ) - 1) * I.trace.re := by
    rw [show (u.card : ℝ) * ((2 / (Q : ℝ)) * I.trace.re) =
      ((2 * (u.card : ℝ)) / (Q : ℝ)) * I.trace.re by ring, h_card_u,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hQ.ne')]
  have h_first : (nyquistPairSum I).re =
        (∑ qr ∈ (Finset.univ : Finset (Fin Q)).offDiag, I qr.1 qr.2).re +
          ((Q : ℝ) - 1) * I.trace.re := by rw [h_re_H, h_off, h_tr_term]
  refine ⟨h_first, ?_⟩
  have h_beam := congrArg Complex.re (dotProduct_beamformedVec_eq_trace_add_offDiag I)
  rw [Complex.add_re] at h_beam; linarith
/-- Explicit trace recovery formula from $\Re\{H\}$ and beamformed measurement ($Q \neq 2$). -/
theorem trace_re_eq_of_nyquistPairSum {Q : ℕ} {I : Matrix (Fin Q) (Fin Q) ℂ}
    (hH : I.IsHermitian) (hDiag : HasConstantDiag I) (hQ : 0 < Q) (hQ2 : Q ≠ 2) : I.trace.re =
      ((nyquistPairSum I).re - (dotProduct (star beamformedVec) (I.mulVec beamformedVec)).re) /
        ((Q : ℝ) - 2) := by
  have hQ2' : (Q : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hQ2)
  have h2 := (re_nyquistPairSum_eq hH hDiag hQ).2
  rw [eq_div_iff hQ2']; linarith
theorem card_option_offDiag (Q : ℕ) :
    Fintype.card (Option (Finset.univ : Finset (Fin Q)).offDiag) = Q * (Q - 1) + 1 := by
  rw [Fintype.card_option, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, Nat.mul_sub_one]
/-- Equivalence indexing the $Q(Q - 1)$ off-diagonal pair sketches and $1$ reference sketch. -/
noncomputable def nyquistIndexEquiv (Q : ℕ) :
    Option (Finset.univ : Finset (Fin Q)).offDiag ≃ Fin (Q * (Q - 1) + 1) :=
  Fintype.equivFinOfCardEq (card_option_offDiag Q)
theorem nyquistIndexEquiv_def (Q : ℕ) :
    nyquistIndexEquiv Q = Fintype.equivFinOfCardEq (card_option_offDiag Q) := by rfl
/-- Off-diagonal index in the Nyquist sketch family corresponding to `(q, r)`. -/
noncomputable def nyquistOffIdx {Q : ℕ} (q r : Fin Q) (hqr : q ≠ r) :
    Fin (Q * (Q - 1) + 1) :=
  nyquistIndexEquiv Q
    (some ⟨(q, r), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hqr⟩⟩)
theorem nyquistOffIdx_def {Q : ℕ} (q r : Fin Q) (hqr : q ≠ r) : nyquistOffIdx q r hqr =
    nyquistIndexEquiv Q
      (some ⟨(q, r), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hqr⟩⟩) := by rfl
/-- The deterministic Nyquist family of $M = Q(Q - 1) + 1$ sketching vectors. -/
noncomputable def nyquistSketchFamily (Q : ℕ) : Fin (Q * (Q - 1) + 1) → Fin Q → ℂ := fun m ↦
  match (nyquistIndexEquiv Q).symm m with
  | none => if hQ2 : Q = 2 then Pi.single ⟨0, by omega⟩ 1 else beamformedVec
  | some ⟨(q, r), _⟩ => if q < r then pairSketchVec 1 q r else pairSketchVec (-Complex.I) r q
theorem nyquistSketchFamily_def (Q : ℕ) : nyquistSketchFamily Q = fun m ↦
    match (nyquistIndexEquiv Q).symm m with
    | none => if hQ2 : Q = 2 then Pi.single ⟨0, by omega⟩ 1 else beamformedVec
    | some ⟨(q, r), _⟩ =>
      if q < r then pairSketchVec 1 q r else pairSketchVec (-Complex.I) r q := by rfl
/-- Explicit deterministic reconstruction operator for constant-diagonal Hermitian matrices. -/
noncomputable def nyquistReconstruct (Q : ℕ)
    (y : Fin (Q * (Q - 1) + 1) → ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  let y0 : ℝ := y (nyquistIndexEquiv Q none)
  let H_re : ℝ := ∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
      if hlt : qr.1 < qr.2 then y (nyquistOffIdx qr.1 qr.2 (ne_of_lt hlt)) else 0
  let tr_re : ℝ := if Q = 2 then 2 * y0 else (H_re - y0) / ((Q : ℝ) - 2)
  let offEntry (q r : Fin Q) (hqr : q ≠ r) : ℂ := (2 : ℂ)⁻¹ *
      (((y (nyquistOffIdx q r hqr) : ℂ) +
        Complex.I * (y (nyquistOffIdx r q (Ne.symm hqr)) : ℂ)) -
        (2 / (Q : ℂ)) * (1 + Complex.I) * (tr_re : ℂ))
  Matrix.of fun q r ↦ if hqr : q = r then (Q : ℂ)⁻¹ * (tr_re : ℂ)
    else if q < r then offEntry q r hqr else star (offEntry r q (Ne.symm hqr))
theorem nyquistReconstruct_def (Q : ℕ) (y : Fin (Q * (Q - 1) + 1) → ℝ) : nyquistReconstruct Q y =
    let y0 : ℝ := y (nyquistIndexEquiv Q none)
    let H_re : ℝ := ∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
        if hlt : qr.1 < qr.2 then y (nyquistOffIdx qr.1 qr.2 (ne_of_lt hlt)) else 0
    let tr_re : ℝ := if Q = 2 then 2 * y0 else (H_re - y0) / ((Q : ℝ) - 2)
    let offEntry (q r : Fin Q) (hqr : q ≠ r) : ℂ := (2 : ℂ)⁻¹ *
        (((y (nyquistOffIdx q r hqr) : ℂ) +
          Complex.I * (y (nyquistOffIdx r q (Ne.symm hqr)) : ℂ)) -
          (2 / (Q : ℂ)) * (1 + Complex.I) * (tr_re : ℂ))
    Matrix.of fun q r ↦ if hqr : q = r then (Q : ℂ)⁻¹ * (tr_re : ℂ)
      else if q < r then offEntry q r hqr else star (offEntry r q (Ne.symm hqr)) := by rfl
/-- Exact deterministic Nyquist reconstruction of any constant-diagonal Hermitian matrix. -/
theorem nyquistReconstruct_sropOp {Q : ℕ} (hQ : 0 < Q)
    {I : Matrix (Fin Q) (Fin Q) ℂ} (hH : I.IsHermitian) (hDiag : HasConstantDiag I) :
    nyquistReconstruct Q (sropOp (nyquistSketchFamily Q) I) = I := by
  let y := sropOp (nyquistSketchFamily Q) I
  have hy_some : ∀ (q r : Fin Q) (hqr : q ≠ r), y (nyquistOffIdx q r hqr) =
        if q < r then pairSketchMeas I 1 q r else pairSketchMeas I (-Complex.I) r q := by
    intro q r hqr
    simp only [y, nyquistOffIdx, sropOp_apply_eq_re_dotProduct, nyquistSketchFamily,
      Equiv.symm_apply_apply]
    split_ifs <;> rfl
  have h1_eq : ∀ (q r : Fin Q) (hlt : q < r),
      y (nyquistOffIdx q r (ne_of_lt hlt)) = pairSketchMeas I 1 q r := by
    intro q r hlt; rw [hy_some q r (ne_of_lt hlt)]; simp [hlt]
  have hI_eq : ∀ (q r : Fin Q) (hlt : q < r),
      y (nyquistOffIdx r q (Ne.symm (ne_of_lt hlt))) = pairSketchMeas I (-Complex.I) q r := by
    intro q r hlt; rw [hy_some r q (Ne.symm (ne_of_lt hlt))]; simp [lt_asymm hlt]
  have hH_re : (∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
        if hlt : qr.1 < qr.2 then y (nyquistOffIdx qr.1 qr.2 (ne_of_lt hlt)) else 0) =
        (nyquistPairSum I).re := by
    rw [nyquistPairSum, Complex.re_sum]; refine Finset.sum_congr rfl fun ⟨q, r⟩ hqr ↦ ?_
    have hlt : q < r := (Finset.mem_filter.mp hqr).2
    simp [hlt, h1_eq q r hlt]
  have htr_re : (if Q = 2 then 2 * y (nyquistIndexEquiv Q none) else
        ((∑ qr ∈ (Finset.univ : Finset (Fin Q × Fin Q)).filter (fun qr ↦ qr.1 < qr.2),
          if hlt : qr.1 < qr.2 then y (nyquistOffIdx qr.1 qr.2 (ne_of_lt hlt)) else 0) -
          y (nyquistIndexEquiv Q none)) / ((Q : ℝ) - 2)) = I.trace.re := by
    by_cases hQ2 : Q = 2
    · simp only [hQ2, ↓reduceIte]
      have hy0 : y (nyquistIndexEquiv Q none) = (I ⟨0, hQ⟩ ⟨0, hQ⟩).re := by
        simp only [y, sropOp_apply_eq_re_dotProduct, nyquistSketchFamily, Equiv.symm_apply_apply,
          hQ2, ↓reduceDIte, Pi.star_single, star_one, Matrix.mulVec_single, MulOpposite.op_one,
          one_smul, single_dotProduct, one_mul, Matrix.col_apply]
      rw [hy0]
      have h_tr := congrArg Complex.re (hDiag.diag_eq_inv_mul_trace hQ ⟨0, hQ⟩)
      have h_inv : (((Q : ℂ)⁻¹ * I.trace).re) = (2 : ℝ)⁻¹ * I.trace.re := by
        subst hQ2; have h2 : ((2 : ℕ) : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h_inv] at h_tr; linarith
    · simp only [hQ2, ↓reduceIte, hH_re]
      have hy0 : y (nyquistIndexEquiv Q none) =
            (dotProduct (star beamformedVec) (I.mulVec beamformedVec)).re := by
        simp only [y, sropOp_apply_eq_re_dotProduct, nyquistSketchFamily, Equiv.symm_apply_apply,
          hQ2, ↓reduceDIte]
      rw [hy0, ← trace_re_eq_of_nyquistPairSum hH hDiag hQ hQ2]
  have h_off : ∀ (q r : Fin Q) (hlt : q < r), (2 : ℂ)⁻¹ *
        (((y (nyquistOffIdx q r (ne_of_lt hlt)) : ℂ) +
          Complex.I * (y (nyquistOffIdx r q (Ne.symm (ne_of_lt hlt))) : ℂ)) -
          (2 / (Q : ℂ)) * (1 + Complex.I) * (I.trace.re : ℂ)) = I q r := by
    intro q r hlt; rw [h1_eq q r hlt, hI_eq q r hlt, isHermitian_ofReal_trace_re hH,
      pairSketchMeas_one_add_I_mul_neg_I hH hDiag hQ q r]; ring
  ext q r; change (if hqr : q = r then _ else if q < r then _ else _) = I q r
  dsimp only; rw [htr_re]; split_ifs with hqr hlt
  · subst hqr; rw [isHermitian_ofReal_trace_re hH, ← hDiag.diag_eq_inv_mul_trace hQ q]
  · exact h_off q r hlt
  · have hgt : r < q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hqr)
    rw [h_off r q hgt]; exact hH.apply q r
/-- Existence of $M = Q(Q - 1) + 1$ sketching vectors reconstructing any constant-diagonal
Hermitian matrix. -/
theorem exists_nyquist_sketch_reconstruction (Q : ℕ) (hQ : 0 < Q) :
    ∃ (α : Fin (Q * (Q - 1) + 1) → Fin Q → ℂ)
      (reconstruct : (Fin (Q * (Q - 1) + 1) → ℝ) → Matrix (Fin Q) (Fin Q) ℂ),
      ∀ I : Matrix (Fin Q) (Fin Q) ℂ,
        I.IsHermitian → HasConstantDiag I → reconstruct (sropOp α I) = I :=
  ⟨nyquistSketchFamily Q, nyquistReconstruct Q,
    fun _ hH hDiag ↦ nyquistReconstruct_sropOp hQ hH hDiag⟩
/-- Injectivity of the Nyquist SROP sketching operator on constant-diagonal Hermitian matrices. -/
theorem sropOp_nyquistSketchFamily_injOn {Q : ℕ} (hQ : 0 < Q) {I₁ I₂ : Matrix (Fin Q) (Fin Q) ℂ}
    (hH₁ : I₁.IsHermitian) (hD₁ : HasConstantDiag I₁)
    (hH₂ : I₂.IsHermitian) (hD₂ : HasConstantDiag I₂)
    (hEq : sropOp (nyquistSketchFamily Q) I₁ = sropOp (nyquistSketchFamily Q) I₂) : I₁ = I₂ := by
  rw [← nyquistReconstruct_sropOp hQ hH₁ hD₁, ← nyquistReconstruct_sropOp hQ hH₂ hD₂, hEq]

/-- Counterexample showing that two-beam PSI fringe intensity uses $\cos(\varphi_q - \varphi_0 -
\phi)$ rather than $\cos(\varphi_q - \varphi_0 + \phi)$ at $r_0 = r_q = 1$, $\varphi_0 = 0$,
$\varphi_q = \phi = \pi / 2$. -/
theorem exists_psiFringeIntensity_ne_plus_cos :
    ∃ r₀ φ₀ r_q φ_q ϕ : ℝ, 0 < r₀ ∧ 0 < r_q ∧
      psiFringeIntensity r₀ φ₀ r_q φ_q ϕ ≠
        (r₀ ^ 2 + r_q ^ 2) + 2 * r₀ * r_q * Real.cos (φ_q - φ₀ + ϕ) := by
  refine ⟨1, 0, 1, Real.pi / 2, Real.pi / 2, zero_lt_one, zero_lt_one, ?_⟩
  rw [psiFringeIntensity_eq_cos]
  have h0 : Real.pi / 2 - 0 - Real.pi / 2 = 0 := by ring
  have hpi : Real.pi / 2 - 0 + Real.pi / 2 = Real.pi := by ring
  rw [h0, hpi, Real.cos_zero, Real.cos_pi]; norm_num

/-- Counterexample at $Q = 2$ showing that two distinct $2 \times 2$ constant-diagonal Hermitian
matrices yield identical SROP measurements on $\boldsymbol{\alpha}_1(0, 1)$,
$\boldsymbol{\alpha}_{-\mathrm{i}}(0, 1)$, and the beamformed vector $\boldsymbol{1}$. -/
theorem exists_nyquist_beamformed_collision_fin2 :
    ∃ I₁ I₂ : Matrix (Fin 2) (Fin 2) ℂ,
      I₁.IsHermitian ∧ HasConstantDiag I₁ ∧ I₂.IsHermitian ∧ HasConstantDiag I₂ ∧ I₁ ≠ I₂ ∧
      pairSketchMeas I₁ 1 0 1 = pairSketchMeas I₂ 1 0 1 ∧
      pairSketchMeas I₁ (-Complex.I) 0 1 = pairSketchMeas I₂ (-Complex.I) 0 1 ∧
      (dotProduct (star (beamformedVec : Fin 2 → ℂ)) (I₁.mulVec beamformedVec)).re =
        (dotProduct (star (beamformedVec : Fin 2 → ℂ)) (I₂.mulVec beamformedVec)).re := by
  let I₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let I₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun q r ↦
    if q = r then 0 else if q < r then 1 + Complex.I else 1 - Complex.I
  have hH₁ : I₁.IsHermitian := Matrix.isHermitian_one
  have hD₁ : HasConstantDiag I₁ := fun q r ↦ by fin_cases q <;> fin_cases r <;> simp [I₁]
  have hH₂ : I₂.IsHermitian := by
    ext q r; fin_cases q <;> fin_cases r <;> simp [I₂]; ring
  have hD₂ : HasConstantDiag I₂ := fun q r ↦ by fin_cases q <;> fin_cases r <;> simp [I₂]
  have hne : I₁ ≠ I₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [I₁, I₂] at h00
  have htr₁ : I₁.trace.re = 2 := by
    simp [I₁, Matrix.trace]
  have htr₂ : I₂.trace.re = 0 := by
    simp [I₂, Matrix.trace]
  have h1 : pairSketchMeas I₁ 1 0 1 = pairSketchMeas I₂ 1 0 1 := by
    rw [pairSketchMeas_eq hH₁ hD₁ zero_lt_two norm_one 0 1,
      pairSketchMeas_eq hH₂ hD₂ zero_lt_two norm_one 0 1, htr₁, htr₂]
    simp [I₁, I₂]
  have hI : pairSketchMeas I₁ (-Complex.I) 0 1 = pairSketchMeas I₂ (-Complex.I) 0 1 := by
    have hn : ‖(-Complex.I : ℂ)‖ = 1 := by simp
    rw [pairSketchMeas_eq hH₁ hD₁ zero_lt_two hn 0 1,
      pairSketchMeas_eq hH₂ hD₂ zero_lt_two hn 0 1, htr₁, htr₂]
    simp [I₁, I₂]
  have hbeam : (dotProduct (star (beamformedVec : Fin 2 → ℂ)) (I₁.mulVec beamformedVec)).re =
      (dotProduct (star (beamformedVec : Fin 2 → ℂ)) (I₂.mulVec beamformedVec)).re := by
    simp [I₁, I₂, dotProduct, Matrix.mulVec, beamformedVec, Fin.sum_univ_two]
  exact ⟨I₁, I₂, hH₁, hD₁, hH₂, hD₂, hne, h1, hI, hbeam⟩

end Papers.arxiv_2306_12698
