module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Davide Evangelista, Stefano
   Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li, "A Data-Dependent Regularization
   Method Based on the Graph Laplacian", arXiv:2312.16936v2 (arXiv:2312.16936),
   https://arxiv.org/abs/2312.16936, DOI: https://doi.org/10.1137/23m162750x, SIAM Journal on
   Scientific Computing. Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2312_16936.Convergence
public import Papers.arxiv_2312_16936.Reconstructors
public import Papers.arxiv_2312_16936.WellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sparse-View Tomography Setup, Frobenius Graph Laplacians, and Dimension-Free Stability

This module formalizes the sparse-view 2D computed tomography setup, discrete Radon ray-integral
operators, relative sinogram noise, the $\ell^\infty$-Gaussian image edge weight and Frobenius
adjacency-norm node measure, validation of the standing null-space and Lipschitz hypotheses, the
dimension-independent Laplacian stability constant, quantitative reconstruction error metrics
(`RRE` and `PSNR`), and an end-to-end non-injective 2D tomography + `graphLa+Net` instantiation
for Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini,
and Wenbin Li, *A Data-Dependent Regularization Method Based on the Graph Laplacian*,
`arXiv:2312.16936v2` (`arXiv:2312.16936`), under standard Lean axioms.

## Main declarations

- **Pixel vectorization, discrete Radon operators, and relative sinogram noise**:
  `pixelLexEquiv`, `pixelVecIso`, `card_pixelGrid`, `detectorPixels`, `detectorPixels_coule_mayo`,
  `noisySinogram`, `norm_noisySinogram_sub_eq`, `norm_noisySinogram_sub_le`, `allOnesVec`,
  `matrixForwardOp`, `IsDiscreteRadonMatrix`, `matrixForwardOp_ones_pos`.
- **$\ell^\infty$-Gaussian edge weights, Frobenius node measure, and standing-hypothesis validity**:
  `imageGridLInfWeight`, `isGraphWeight_imageGridLInfWeight`, `imageGridLInfWeight_pos_iff`,
  `imageGridLInfWeight_le_one`, `imageGridLInfWeight_eq_one_iff`, `frobeniusWeightNorm`,
  `frobeniusNodeMeasure`, `isInducedNodeMeasure_frobeniusNodeMeasure_gridLInf`,
  `prop_validity1_nullStability`, `invariantNullSpace_gridLInf_eq_span_ones`, `prop_validity1`,
  `prop_validity1_gridL1`, `lipschitzWith_gaussianIntensity`, `abs_frobeniusNodeMeasure_sub_le`,
  `abs_inducedWeight_sub_le`, `lipschitzWith_frobeniusNodeMeasure`,
  `lipschitzWith_frobeniusNodeMeasure_gridLInf`, `prop_validity2`.
- **Dimension-independent stability constant and Frobenius scaling**:
  `sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf`, `frobeniusNodeMeasure_gridLInf_le`,
  `frobeniusNodeMeasure_gridLInf_le_card`, `counterexample_frobeniusNodeMeasure_linear_lower_bound`,
  `gridStabilityConst`, `gridStabilityRadius`, `cor_constant_c_independent_of_n_two_point`,
  `cor_constant_c_independent_of_n`.
- **Quantitative error metrics and end-to-end 2D sparse-view CT + `graphLa+Net` instantiation**:
  `rre`, `rre_nonneg`, `rre_eq_zero_iff`, `tendsto_rre_zero_of_tendsto`, `psnr`, `psnr_strictAnti`,
  `ct3x3RadonMatrix`, `isDiscreteRadonMatrix_ct3x3RadonMatrix`, `not_injective_ct3x3ForwardOp`,
  `ct3x3GraphLaNet_end_to_end`.

## Source correspondence

From `arXiv:2312.16936` (`revised2_graphLa+.tex`, `arXiv:2312.16936v2`):
- `\label{ssec:CT}` and datasets/noise setup (`SECTION_experimental_setup.tex:3-37`):
  `pixelLexEquiv`, `pixelVecIso`, `detectorPixels`, `noisySinogram`, `matrixForwardOp`,
  `IsDiscreteRadonMatrix`, `matrixForwardOp_ones_pos`.
- `\label{eq:edge-weight-function:applications}` (`SECTION_experimental_setup.tex:53-55`) and
  maximum-weight remark (`SECTION_regularization.tex:53`): `imageGridLInfWeight`,
  `imageGridLInfWeight_eq_one_iff`, `frobeniusWeightNorm`, `frobeniusNodeMeasure`.
- `\label{prop:validity1}` (`SECTION_experimental_setup.tex:58-67`):
  `prop_validity1_nullStability`, `invariantNullSpace_gridLInf_eq_span_ones`, `prop_validity1`,
  `prop_validity1_gridL1`.
- `\label{prop:validity2}`, `\label{eq:prop:validity2-1}` (`SECTION_experimental_setup.tex:69-97`):
  `lipschitzWith_gaussianIntensity`, `abs_frobeniusNodeMeasure_sub_le`, `abs_inducedWeight_sub_le`,
  `lipschitzWith_frobeniusNodeMeasure`, `lipschitzWith_frobeniusNodeMeasure_gridLInf`,
  `prop_validity2`.
- Unlabelled corollary on dimension-independent $c$ (`SECTION_experimental_setup.tex:106-119`):
  `sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf`, `frobeniusNodeMeasure_gridLInf_le`,
  `counterexample_frobeniusNodeMeasure_linear_lower_bound`,
  `cor_constant_c_independent_of_n_two_point`, `cor_constant_c_independent_of_n`.
- Reconstruction metrics and COULE/Mayo geometry (`SECTION_numerical_experiments.tex:18-29`):
  `detectorPixels_coule_mayo`, `rre`, `psnr`.

## Formalization Notes

In `SECTION_experimental_setup.tex:114` (inside the proof of the corollary at lines 106–119 of
`arXiv:2312.16936v2`), the intermediate lower bound on the Frobenius node measure is printed as
$\inf_p \{\mu_x(p)\} \ge n e^{-\sigma^{-2}}$ instead of $\sqrt{n}\,e^{-\sigma^{-2}}$ (the square
root from $\mu_x = \sqrt{\sum_{p, q} w_x(p, q)^2}$ over at most $(2 R + 1)^2 n$ nonzero entries
was omitted; see `counterexample_frobeniusNodeMeasure_linear_lower_bound`). Because both
$\sup_p \{\mu_{x_0}(p)\} \le (2 R + 1)\sqrt{n}$ and $L'' \le 2 L' (2 R + 1)\sqrt{n}$ also scale as
$O(\sqrt{n})$, the numerator $O(\sqrt{n})$ and denominator $\underline{\mu}_z \underline{\mu}_0 =
\Omega(n)$ still yield an $O(n^{-1/2}) \le O(1)$ ratio, so the corollary statement itself holds
unconditionally (`cor_constant_c_independent_of_n`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_16936

open Filter Set Topology WeightedGraph
open scoped ENNReal NNReal

/-! ### 1. Pixel Grid Vectorization, Discrete Radon Operators, and Sinogram Noise -/

section TomographyModel

/-- Lexicographic bijection `(Fin H × Fin W) ≃ Fin (H * W)` vectorizing a 2D $H \times W$ pixel
grid into $n = H \cdot W$ one-dimensional indices. -/
def pixelLexEquiv (H W : ℕ) : (Fin H × Fin W) ≃ Fin (H * W) :=
  finProdFinEquiv

theorem pixelLexEquiv_def (H W : ℕ) : pixelLexEquiv H W = finProdFinEquiv := by rfl

@[simp, grind =]
theorem pixelLexEquiv_apply (H W : ℕ) (p : Fin H × Fin W) :
    (pixelLexEquiv H W p : ℕ) = p.1.val * W + p.2.val := by
  simp [pixelLexEquiv_def]
  ring

/-- Isometric $\ell^2$ vectorization equivalence identifying 2D pixel images in
`EuclideanSpace ℝ (Fin H × Fin W)` with column vectors in `EuclideanSpace ℝ (Fin (H * W))`. -/
noncomputable def pixelVecIso (H W : ℕ) :
    EuclideanSpace ℝ (Fin H × Fin W) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (H * W)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (pixelLexEquiv H W)

theorem pixelVecIso_def (H W : ℕ) :
    pixelVecIso H W = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (pixelLexEquiv H W) := by rfl

@[simp, grind =]
theorem pixelVecIso_symm_apply (H W : ℕ) (v : EuclideanSpace ℝ (Fin (H * W)))
    (p : Fin H × Fin W) :
    (pixelVecIso H W).symm v p = v (pixelLexEquiv H W p) := by
  simp [pixelVecIso_def]

/-- Cardinality of the $H \times W$ pixel grid equals $n = H \cdot W$. -/
theorem card_pixelGrid (H W : ℕ) : Fintype.card (Fin H × Fin W) = H * W := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Detector pixel count $n_d = \lfloor \sqrt{2 n} \rfloor$ for a discretized 2D image of $n$
pixels. -/
noncomputable def detectorPixels (n : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (2 * (n : ℝ)))

theorem detectorPixels_def (n : ℕ) :
    detectorPixels n = Nat.floor (Real.sqrt (2 * (n : ℝ))) := by rfl

@[simp, grind =]
theorem detectorPixels_zero : detectorPixels 0 = 0 := by
  simp [detectorPixels_def]

/-- Verification of the COULE/Mayo detector geometry: for $n = 256^2 = 65536$ pixels,
$n_d = \lfloor \sqrt{2 n} \rfloor = 362$ and $m = n_d \cdot 60 = 21720 < 65536 = n$. -/
theorem detectorPixels_coule_mayo :
    detectorPixels (256 ^ 2) = 362 ∧ detectorPixels (256 ^ 2) * 60 = 21720 ∧
      detectorPixels (256 ^ 2) * 60 < 256 ^ 2 := by
  have hd : detectorPixels (256 ^ 2) = 362 := by
    rw [detectorPixels_def, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    refine ⟨Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hd, by omega, by omega⟩

/-- Relative-intensity additive sinogram noise model
$y^\delta = y + \delta \|y\| (\xi / \|\xi\|)$ for unperturbed sinogram $y$, noise direction $\xi$,
and relative noise level $\delta$. -/
noncomputable def noisySinogram {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y ξ : Y) (δ : ℝ) : Y :=
  y + (δ * ‖y‖ / ‖ξ‖) • ξ

theorem noisySinogram_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y ξ : Y) (δ : ℝ) :
    noisySinogram y ξ δ = y + (δ * ‖y‖ / ‖ξ‖) • ξ := by rfl

@[simp, grind =]
theorem noisySinogram_zero_noise {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y ξ : Y) : noisySinogram y ξ 0 = y := by
  simp [noisySinogram_def]

/-- For any nonzero noise realization $\xi \ne 0$ and $\delta \ge 0$, the perturbation
$y^\delta - y$ has exact norm $\delta \|y\|$. -/
theorem norm_noisySinogram_sub_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Y) {ξ : Y} (hξ : ξ ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖noisySinogram y ξ δ - y‖ = δ * ‖y‖ := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hnonneg : 0 ≤ δ * ‖y‖ / ‖ξ‖ := div_nonneg (mul_nonneg hδ (norm_nonneg y)) hξ_pos.le
  rw [noisySinogram_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    div_mul_cancel₀ _ hξ_pos.ne']

/-- Unconditional upper bound $\|y^\delta - y\| \le \delta \|y\|$ for $\delta \ge 0$ (holding even
when $\xi = 0$). -/
theorem norm_noisySinogram_sub_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y ξ : Y) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖noisySinogram y ξ δ - y‖ ≤ δ * ‖y‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [noisySinogram_def, norm_zero, div_zero, zero_smul, add_zero, sub_self]
    exact mul_nonneg hδ (norm_nonneg y)
  · exact (norm_noisySinogram_sub_eq y hξ hδ).le

/-- Constant all-ones vector $\mathbf{1} \in \ell^2(P)$ with $\mathbf{1}(p) = 1$ for all $p \in P$.
-/
noncomputable def allOnesVec (P : Type*) : EuclideanSpace ℝ P :=
  WithLp.toLp 2 (fun _ : P ↦ (1 : ℝ))

theorem allOnesVec_def (P : Type*) :
    allOnesVec P = WithLp.toLp 2 (fun _ : P ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem allOnesVec_apply {P : Type*} (p : P) :
    allOnesVec P p = 1 := by rfl

/-- Bounded linear forward operator $K_A : \ell^2(P) \to \ell^2(M)$ induced by a finite matrix
$A \in \mathbb{R}^{M \times P}$. -/
noncomputable def matrixForwardOp {M P : Type*} [Fintype M] [Fintype P] (A : Matrix M P ℝ) :
    EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ M :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))
      map_add' x y := by ext i; simp [Matrix.mulVec_add]
      map_smul' c x := by ext i; simp [Matrix.mulVec_smul] }

theorem matrixForwardOp_def {M P : Type*} [Fintype M] [Fintype P] (A : Matrix M P ℝ)
    (x : EuclideanSpace ℝ P) :
    matrixForwardOp A x = WithLp.toLp 2 (A.mulVec (WithLp.ofLp x)) := by rfl

@[simp, grind =]
theorem matrixForwardOp_apply {M P : Type*} [Fintype M] [Fintype P] (A : Matrix M P ℝ)
    (x : EuclideanSpace ℝ P) (i : M) :
    matrixForwardOp A x i = ∑ p : P, A i p * x p := by
  simp [matrixForwardOp_def, Matrix.mulVec, dotProduct]

/-- Structural line-integral positivity of a discretized Radon transform matrix
$A \in \mathbb{R}^{M \times P}$: all ray-pixel intersection weights are nonnegative, and every
detector ray intersects at least one pixel with positive weight. -/
def IsDiscreteRadonMatrix {M P : Type*} (A : Matrix M P ℝ) : Prop :=
  (∀ i p, 0 ≤ A i p) ∧ (∀ i, ∃ p, 0 < A i p)

theorem isDiscreteRadonMatrix_def {M P : Type*} (A : Matrix M P ℝ) :
    IsDiscreteRadonMatrix A ↔ (∀ i p, 0 ≤ A i p) ∧ (∀ i, ∃ p, 0 < A i p) := by rfl

@[simp, grind =]
theorem isDiscreteRadonMatrix_iff {M P : Type*} (A : Matrix M P ℝ) :
    IsDiscreteRadonMatrix A ↔ (∀ i p, 0 ≤ A i p) ∧ (∀ i, ∃ p, 0 < A i p) := by rfl

/-- Every discrete Radon operator maps the constant all-ones image $\mathbf{1}$ to a strictly
componentwise positive sinogram: $(K \mathbf{1})(i) > 0$ for every detector ray $i \in M$. -/
theorem matrixForwardOp_ones_pos {M P : Type*} [Fintype M] [Fintype P] {A : Matrix M P ℝ}
    (hA : IsDiscreteRadonMatrix A) (i : M) :
    0 < matrixForwardOp A (allOnesVec P) i := by
  obtain ⟨hnonneg, hex⟩ := (isDiscreteRadonMatrix_iff A).mp hA
  obtain ⟨p₀, hp₀⟩ := hex i
  rw [matrixForwardOp_apply]
  simp only [allOnesVec_apply, mul_one]
  exact lt_of_lt_of_le hp₀ (Finset.single_le_sum (fun p _ ↦ hnonneg i p) (Finset.mem_univ p₀))

end TomographyModel

/-! ### 2. $\ell^\infty$-Gaussian Weights, Frobenius Node Measure, and Propositions 5.1 & 5.2 -/

section HypothesisValidity

/-- Experimental 2D image-grid edge-weight function
$w_x(p, q) = \mathbf{1}_{(0, R]}(\|p - q\|_\infty)\,\exp(-|x(p) - x(q)|^2 / \sigma^2)$ on
`Fin H × Fin W`. -/
noncomputable def imageGridLInfWeight (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) : (Fin H × Fin W) → (Fin H × Fin W) → ℝ :=
  inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x

theorem imageGridLInfWeight_def (H W : ℕ) (R σ : ℝ) (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    imageGridLInfWeight H W R σ x =
      inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x := by rfl

@[simp, grind =]
theorem imageGridLInfWeight_apply (H W : ℕ) (R σ : ℝ) (x : EuclideanSpace ℝ (Fin H × Fin W))
    (p q : Fin H × Fin W) :
    imageGridLInfWeight H W R σ x p q =
      indicatorIocWeight gridLInfDist R p q * gaussianIntensity σ |x p - x q| := by
  rw [imageGridLInfWeight_def, inducedWeight_apply]

/-- `imageGridLInfWeight` is a valid symmetric loop-free graph weight on `Fin H × Fin W`. -/
theorem isGraphWeight_imageGridLInfWeight (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    IsGraphWeight (imageGridLInfWeight H W R σ x) := by
  rw [imageGridLInfWeight_def]
  exact isGraphWeight_inducedWeight (isGraphWeight_indicatorIocWeight_gridLInf H W R)
    (gaussianIntensity_nonneg σ) x

/-- Positivity of `imageGridLInfWeight` depends solely on the $\ell^\infty$ grid threshold
$0 < \|p - q\|_\infty \le R$ and is independent of the signal $x$. -/
theorem imageGridLInfWeight_pos_iff (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) (p q : Fin H × Fin W) :
    0 < imageGridLInfWeight H W R σ x p q ↔ 0 < gridLInfDist p q ∧ gridLInfDist p q ≤ R := by
  rw [imageGridLInfWeight_def, inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ),
    indicatorIocWeight_pos_iff]

/-- Every edge weight of `imageGridLInfWeight` lies in $[0, 1]$. -/
theorem imageGridLInfWeight_le_one (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) (p q : Fin H × Fin W) :
    imageGridLInfWeight H W R σ x p q ≤ 1 := by
  rw [imageGridLInfWeight_apply]
  by_cases hmem : 0 < gridLInfDist p q ∧ gridLInfDist p q ≤ R
  · rw [indicatorIocWeight_eq_one_of_mem hmem.1 hmem.2, one_mul]
    exact gaussianIntensity_le_one σ _
  · rw [indicatorIocWeight_eq_zero_of_not_mem hmem, zero_mul]
    exact zero_le_one

/-- For $\sigma \ne 0$, `imageGridLInfWeight` attains its maximum value $1$ if and only if $p$ and
$q$ are within the $\ell^\infty$ threshold $(0, R]$ and $x(p) = x(q)$. -/
theorem imageGridLInfWeight_eq_one_iff {H W : ℕ} {R σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) (p q : Fin H × Fin W) :
    imageGridLInfWeight H W R σ x p q = 1 ↔
      (0 < gridLInfDist p q ∧ gridLInfDist p q ≤ R) ∧ x p = x q := by
  constructor
  · intro h1
    have hpos : 0 < imageGridLInfWeight H W R σ x p q := by linarith
    have hadj := (imageGridLInfWeight_pos_iff H W R σ x p q).mp hpos
    refine ⟨hadj, ?_⟩
    rw [imageGridLInfWeight_apply, indicatorIocWeight_eq_one_of_mem hadj.1 hadj.2, one_mul,
      gaussianIntensity_eq_one_iff hσ, abs_eq_zero, sub_eq_zero] at h1
    exact h1
  · rintro ⟨hadj, hxeq⟩
    rw [imageGridLInfWeight_apply, indicatorIocWeight_eq_one_of_mem hadj.1 hadj.2, one_mul, hxeq,
      sub_self, abs_zero, gaussianIntensity_zero]

/-- Frobenius norm $\|W_x\|_F = \sqrt{\sum_{p, q \in P} w_x(p, q)^2}$ of the signal-induced
adjacency matrix $W_x$. -/
noncomputable def frobeniusWeightNorm {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (x : EuclideanSpace ℝ P) : ℝ :=
  Real.sqrt (∑ p : P, ∑ q : P, (inducedWeight wd hi x p q) ^ 2)

theorem frobeniusWeightNorm_def {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (x : EuclideanSpace ℝ P) :
    frobeniusWeightNorm wd hi x =
      Real.sqrt (∑ p : P, ∑ q : P, (inducedWeight wd hi x p q) ^ 2) := by rfl

/-- Constant-over-nodes Frobenius vertex measure $\mu_x(p) = \|W_x\|_F =
\sqrt{\sum_{u, v \in P} w_x(u, v)^2}$. -/
noncomputable def frobeniusNodeMeasure {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (_ : P) : ℝ :=
  frobeniusWeightNorm wd hi x

theorem frobeniusNodeMeasure_def {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ) :
    frobeniusNodeMeasure wd hi = fun x _ ↦ frobeniusWeightNorm wd hi x := by rfl

@[simp, grind =]
theorem frobeniusNodeMeasure_apply {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (x : EuclideanSpace ℝ P) (p : P) :
    frobeniusNodeMeasure wd hi x p = frobeniusWeightNorm wd hi x := by rfl

/-- Whenever the base weight $w_{\mathrm{d}}$ has at least one positive entry and $h_{\mathrm{i}}$
is strictly positive everywhere, `frobeniusNodeMeasure wd hi` is a strictly positive induced node
measure. -/
theorem isInducedNodeMeasure_frobeniusNodeMeasure_of_exists_pos {P : Type*} [Fintype P]
    {wd : P → P → ℝ} (hex : ∃ p q : P, 0 < wd p q) {hi : ℝ → ℝ} (hhi : ∀ t, 0 < hi t) :
    IsInducedNodeMeasure (frobeniusNodeMeasure wd hi) := by
  rw [isInducedNodeMeasure_iff]
  obtain ⟨p₀, q₀, hpq₀⟩ := hex
  intro x _
  rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def]
  apply Real.sqrt_pos.mpr
  have hw_pos : 0 < inducedWeight wd hi x p₀ q₀ :=
    (inducedWeight_pos_iff_of_pos hhi x p₀ q₀).mpr hpq₀
  have hsq_pos : 0 < (inducedWeight wd hi x p₀ q₀) ^ 2 := sq_pos_of_pos hw_pos
  have hrow : (inducedWeight wd hi x p₀ q₀) ^ 2 ≤ ∑ q : P, (inducedWeight wd hi x p₀ q) ^ 2 :=
    Finset.single_le_sum (fun q _ ↦ sq_nonneg _) (Finset.mem_univ q₀)
  have htot : ∑ q : P, (inducedWeight wd hi x p₀ q) ^ 2 ≤
      ∑ p : P, ∑ q : P, (inducedWeight wd hi x p q) ^ 2 :=
    Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _) (Finset.mem_univ p₀)
  exact hsq_pos.trans_le (hrow.trans htot)

private lemma pos_and_pos_of_two_le_mul {H W : ℕ} (hHW : 2 ≤ H * W) : 0 < H ∧ 0 < W := by
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
  · subst h0; simp at hHW
  · subst h0; simp at hHW

/-- On any $H \times W$ pixel grid with at least two pixels ($2 \le H \cdot W$) and neighborhood
radius $R \ge 1$, the Frobenius node measure for `imageGridLInfWeight` is strictly positive for all
signals and pixels. -/
theorem isInducedNodeMeasure_frobeniusNodeMeasure_gridLInf {H W : ℕ} {R : ℝ} (σ : ℝ)
    (hHW : 2 ≤ H * W) (hR : 1 ≤ R) :
    IsInducedNodeMeasure
      (frobeniusNodeMeasure (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R)
        (gaussianIntensity σ)) := by
  obtain ⟨hH, hW⟩ := pos_and_pos_of_two_le_mul hHW
  obtain ⟨q₀, hq₀⟩ := exists_gridLInf_neighbor hHW hR (⟨0, hH⟩, ⟨0, hW⟩)
  exact isInducedNodeMeasure_frobeniusNodeMeasure_of_exists_pos
    ⟨(⟨0, hH⟩, ⟨0, hW⟩), q₀, by rw [hq₀]; exact zero_lt_one⟩ (gaussianIntensity_pos σ)

/-- The $\ell^\infty$-Gaussian edge weight guarantees `UniformNullStability` unconditionally for
every preliminary reconstructor family $(\Psi_\Theta, \Theta)$ and reference signal $x_0$. -/
theorem prop_validity1_nullStability {Θ_space Y : Type*} (H W : ℕ) (R σ : ℝ)
    (Ψ : Θ_space → Y → EuclideanSpace ℝ (Fin H × Fin W)) (Θ_rule : ℝ → Y → Θ_space)
    (x₀ : EuclideanSpace ℝ (Fin H × Fin W)) :
    UniformNullStability (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R)
      (gaussianIntensity σ) Ψ Θ_rule x₀ := by
  rw [uniformNullStability_iff]
  intro _ _ _
  rw [nullStability_iff]
  intro p q
  rw [inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ),
    inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ)]

/-- On any nonempty $H \times W$ pixel grid with $R \ge 1$ and positive induced node measure $\mu$,
the invariant null space $V = \ker(\Delta_{x_0})$ of the $\ell^\infty$-Gaussian graph Laplacian is
the one-dimensional span of the all-ones image $\mathbf{1}$. -/
theorem invariantNullSpace_gridLInf_eq_span_ones {H W : ℕ} {R : ℝ} (σ : ℝ)
    (hH : 0 < H) (hW : 0 < W) (hR : 1 ≤ R)
    {μ : EuclideanSpace ℝ (Fin H × Fin W) → (Fin H × Fin W) → ℝ}
    (hμ : IsInducedNodeMeasure μ) (x₀ : EuclideanSpace ℝ (Fin H × Fin W)) :
    invariantNullSpace (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R)
      (gaussianIntensity σ) μ x₀ =
      Submodule.span ℝ {allOnesVec (Fin H × Fin W)} := by
  let wd := indicatorIocWeight (gridLInfDist (H := H) (W := W)) R
  have hwd : IsGraphWeight wd := isGraphWeight_indicatorIocWeight_gridLInf H W R
  have hw₀ : IsGraphWeight (inducedWeight wd (gaussianIntensity σ) x₀) :=
    isGraphWeight_inducedWeight hwd (gaussianIntensity_nonneg σ) x₀
  have hconn : (supportGraph (inducedWeight wd (gaussianIntensity σ) x₀) hw₀).Connected := by
    revert hw₀
    rw [inducedWeight_def]
    intro hw₀
    rw [supportGraph_intensityWeight_eq_of_pos hwd (gaussianIntensity_pos σ) (WithLp.ofLp x₀)]
    exact connected_supportGraph_gridLInf hH hW hR
  rw [invariantNullSpace_def, inducedLaplacianL1_def, graphLaplacianL1_def, allOnesVec_def]
  exact ker_measureLaplacianToL1_eq_span_ones_of_connected hw₀
    ((isInducedNodeMeasure_iff μ).mp hμ x₀) hconn

/-- **Validity of `UniformNullStability` and `NullIntersection` for discrete Radon tomography**:
with the $\ell^\infty$-Gaussian edge weight and Frobenius node measure on an $H \times W$ grid
($2 \le H \cdot W$, $R \ge 1$) and any nonempty discrete Radon operator
$K = \mathrm{matrixForwardOp}(A)$, both `UniformNullStability` and `NullIntersection` hold. -/
theorem prop_validity1 {Θ_space M : Type*} [Fintype M] [Nonempty M]
    {H W : ℕ} {R : ℝ} (σ : ℝ) (hHW : 2 ≤ H * W) (hR : 1 ≤ R)
    {A : Matrix M (Fin H × Fin W) ℝ} (hA : IsDiscreteRadonMatrix A)
    (Ψ : Θ_space → EuclideanSpace ℝ M → EuclideanSpace ℝ (Fin H × Fin W))
    (Θ_rule : ℝ → EuclideanSpace ℝ M → Θ_space)
    (x₀ : EuclideanSpace ℝ (Fin H × Fin W)) :
    let wd := indicatorIocWeight (gridLInfDist (H := H) (W := W)) R
    let hi := gaussianIntensity σ
    let μ := frobeniusNodeMeasure wd hi
    IsInducedNodeMeasure μ ∧
      UniformNullStability wd hi Ψ Θ_rule x₀ ∧
      NullIntersection (matrixForwardOp A) wd hi μ x₀ := by
  intro wd hi μ
  obtain ⟨hH, hW⟩ := pos_and_pos_of_two_le_mul hHW
  have hμ : IsInducedNodeMeasure μ :=
    isInducedNodeMeasure_frobeniusNodeMeasure_gridLInf σ hHW hR
  refine ⟨hμ, prop_validity1_nullStability H W R σ Ψ Θ_rule x₀, ?_⟩
  rw [nullIntersection_iff, invariantNullSpace_gridLInf_eq_span_ones σ hH hW hR hμ x₀,
    Submodule.eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨huK, huV⟩
  rw [Submodule.mem_span_singleton] at huV
  obtain ⟨t, rfl⟩ := huV
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul] at huK
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hi₀ : t * matrixForwardOp A (allOnesVec (Fin H × Fin W)) i₀ = 0 := by
    simpa [PiLp.smul_apply] using congrArg (fun v : EuclideanSpace ℝ M ↦ v i₀) huK
  have hpos := matrixForwardOp_ones_pos hA i₀
  have ht : t = 0 := (mul_eq_zero.mp hi₀).resolve_right hpos.ne'
  rw [ht, zero_smul]

/-- Companion validity statement for the $\ell^1$-threshold Gaussian image grid weight
`imageGridL1Weight`: for $2 \le H \cdot W$, $R \ge 1$, and any nonempty discrete Radon matrix $A$,
both `UniformNullStability` and `NullIntersection` likewise hold. -/
theorem prop_validity1_gridL1 {Θ_space M : Type*} [Fintype M] [Nonempty M]
    {H W : ℕ} {R : ℝ} (σ : ℝ) (hHW : 2 ≤ H * W) (hR : 1 ≤ R)
    {A : Matrix M (Fin H × Fin W) ℝ} (hA : IsDiscreteRadonMatrix A)
    (Ψ : Θ_space → EuclideanSpace ℝ M → EuclideanSpace ℝ (Fin H × Fin W))
    (Θ_rule : ℝ → EuclideanSpace ℝ M → Θ_space)
    (x₀ : EuclideanSpace ℝ (Fin H × Fin W)) :
    let wd := indicatorIocWeight (gridL1Dist (H := H) (W := W)) R
    let hi := gaussianIntensity σ
    let μ := frobeniusNodeMeasure wd hi
    IsInducedNodeMeasure μ ∧
      UniformNullStability wd hi Ψ Θ_rule x₀ ∧
      NullIntersection (matrixForwardOp A) wd hi μ x₀ := by
  intro wd hi μ
  obtain ⟨hH, hW⟩ := pos_and_pos_of_two_le_mul hHW
  obtain ⟨q₀, hq₀⟩ := exists_gridL1_neighbor hHW hR (⟨0, hH⟩, ⟨0, hW⟩)
  have hμ : IsInducedNodeMeasure μ :=
    isInducedNodeMeasure_frobeniusNodeMeasure_of_exists_pos
      ⟨(⟨0, hH⟩, ⟨0, hW⟩), q₀, by dsimp only [wd]; rw [hq₀]; exact zero_lt_one⟩
      (gaussianIntensity_pos σ)
  have hnull : UniformNullStability wd hi Ψ Θ_rule x₀ := by
    rw [uniformNullStability_iff]; intro _ _ _; rw [nullStability_iff]; intro p q
    rw [inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ),
      inducedWeight_pos_iff_of_pos (gaussianIntensity_pos σ)]
  refine ⟨hμ, hnull, ?_⟩
  have hwd : IsGraphWeight wd := isGraphWeight_indicatorIocWeight_gridL1 H W R
  have hw₀ : IsGraphWeight (inducedWeight wd hi x₀) :=
    isGraphWeight_inducedWeight hwd (gaussianIntensity_nonneg σ) x₀
  have hconn : (supportGraph (inducedWeight wd hi x₀) hw₀).Connected := by
    revert hw₀
    rw [inducedWeight_def]
    intro hw₀
    rw [supportGraph_intensityWeight_eq_of_pos hwd (gaussianIntensity_pos σ) (WithLp.ofLp x₀)]
    exact connected_supportGraph_gridL1 hH hW hR
  have hV : invariantNullSpace wd hi μ x₀ = Submodule.span ℝ {allOnesVec (Fin H × Fin W)} := by
    rw [invariantNullSpace_def, inducedLaplacianL1_def, graphLaplacianL1_def, allOnesVec_def]
    exact ker_measureLaplacianToL1_eq_span_ones_of_connected hw₀
      ((isInducedNodeMeasure_iff μ).mp hμ x₀) hconn
  rw [nullIntersection_iff, hV, Submodule.eq_bot_iff]
  intro u hu
  rcases Submodule.mem_inf.mp hu with ⟨huK, huV⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp huV
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul] at huK
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hi₀ : t * matrixForwardOp A (allOnesVec (Fin H × Fin W)) i₀ = 0 := by
    simpa [PiLp.smul_apply] using congrArg (fun v : EuclideanSpace ℝ M ↦ v i₀) huK
  have ht : t = 0 := (mul_eq_zero.mp hi₀).resolve_right (matrixForwardOp_ones_pos hA i₀).ne'
  rw [ht, zero_smul]

/-- For every $\sigma > 0$, the Gaussian photometric intensity kernel
$h_{\mathrm{i}}(t) = \exp(-t^2 / \sigma^2)$ is globally $\sigma^{-1}$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_gaussianIntensity {σ : ℝ} (hσ : 0 < σ) :
    LipschitzWith (NNReal.mk σ⁻¹ (inv_nonneg.mpr hσ.le)) (gaussianIntensity σ) := by
  have hfun : gaussianIntensity σ = fun s : ℝ ↦ Real.exp (-((s * σ⁻¹) * (s * σ⁻¹))) := by
    ext s; simp only [gaussianIntensity_apply]; congr 1; field_simp [hσ.ne']
  refine lipschitzWith_of_nnNorm_deriv_le (f := gaussianIntensity σ)
    (fun t ↦ by
      rw [hfun]
      have hu : HasDerivAt (fun s : ℝ ↦ s * σ⁻¹) (1 * σ⁻¹) t := (hasDerivAt_id t).mul_const σ⁻¹
      exact ((hu.mul hu).neg.exp).differentiableAt)
    fun t ↦ ?_
  have hu : HasDerivAt (fun s : ℝ ↦ s * σ⁻¹) (1 * σ⁻¹) t := (hasDerivAt_id t).mul_const σ⁻¹
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-((s * σ⁻¹) * (s * σ⁻¹))))
      (Real.exp (-((t * σ⁻¹) * (t * σ⁻¹))) *
        -((1 * σ⁻¹) * (t * σ⁻¹) + (t * σ⁻¹) * (1 * σ⁻¹))) t :=
    ((hu.mul hu).neg).exp
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk, hfun, hd.deriv]
  set u : ℝ := t * σ⁻¹
  have h2u : 2 * |u| ≤ u * u + 1 := by
    have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg (|u| - 1)
    have habs2 : |u| ^ 2 = u * u := by rw [sq_abs, sq]
    linarith
  have hexp_ge : u * u + 1 ≤ Real.exp (u * u) := Real.add_one_le_exp (u * u)
  have hexp_pos : 0 < Real.exp (-(u * u)) := Real.exp_pos _
  have hrw : Real.exp (-(u * u)) * -((1 * σ⁻¹) * u + u * (1 * σ⁻¹)) =
      σ⁻¹ * ((-2 * u) * Real.exp (-(u * u))) := by ring
  rw [hrw, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
  have hbound : |(-2 * u) * Real.exp (-(u * u))| ≤ 1 := by
    calc |(-2 * u) * Real.exp (-(u * u))|
        = (2 * |u|) * Real.exp (-(u * u)) := by
          rw [abs_mul, abs_mul, abs_of_pos hexp_pos]; norm_num
      _ ≤ Real.exp (u * u) * Real.exp (-(u * u)) :=
          mul_le_mul_of_nonneg_right (h2u.trans hexp_ge) hexp_pos.le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hσ.le)).trans_eq (mul_one _)

/-- Reverse triangle inequality for the Frobenius node measure:
$|\mu_x(p) - \mu_y(p)| = |\|W_x\|_F - \|W_y\|_F| \le \|W_x - W_y\|_F$. -/
theorem abs_frobeniusNodeMeasure_sub_le {P : Type*} [Fintype P] (wd : P → P → ℝ) (hi : ℝ → ℝ)
    (x y : EuclideanSpace ℝ P) (p : P) :
    |frobeniusNodeMeasure wd hi x p - frobeniusNodeMeasure wd hi y p| ≤
      Real.sqrt
        (∑ u : P, ∑ v : P, (inducedWeight wd hi x u v - inducedWeight wd hi y u v) ^ 2) := by
  let wx : EuclideanSpace ℝ (P × P) := WithLp.toLp 2 fun uv ↦ inducedWeight wd hi x uv.1 uv.2
  let wy : EuclideanSpace ℝ (P × P) := WithLp.toLp 2 fun uv ↦ inducedWeight wd hi y uv.1 uv.2
  have hnx : frobeniusNodeMeasure wd hi x p = ‖wx‖ := by
    rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def, ← Real.sqrt_sq (norm_nonneg wx),
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  have hny : frobeniusNodeMeasure wd hi y p = ‖wy‖ := by
    rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def, ← Real.sqrt_sq (norm_nonneg wy),
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]
  have hnd : ‖wx - wy‖ =
      Real.sqrt
        (∑ u : P, ∑ v : P, (inducedWeight wd hi x u v - inducedWeight wd hi y u v) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (wx - wy)), PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [hnx, hny, ← hnd]
  exact abs_norm_sub_norm_le wx wy

private lemma abs_coord_le_l2_norm {P : Type*} [Fintype P] (v : EuclideanSpace ℝ P) (p : P) :
    |v p| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v p

/-- Entrywise Lipschitz bound on signal-induced edge weights: for an $L'$-Lipschitz intensity
kernel $h_{\mathrm{i}}$ and nonnegative base weight $w_{\mathrm{d}}$,
$|w_x(p, q) - w_y(p, q)| \le 2\,w_{\mathrm{d}}(p, q)\,L'\,\|x - y\|_2$. -/
theorem abs_inducedWeight_sub_le {P : Type*} [Fintype P] {wd : P → P → ℝ}
    (hwd_nonneg : ∀ p q, 0 ≤ wd p q) {hi : ℝ → ℝ} {L' : ℝ≥0} (hLip : LipschitzWith L' hi)
    (x y : EuclideanSpace ℝ P) (p q : P) :
    |inducedWeight wd hi x p q - inducedWeight wd hi y p q| ≤
      2 * wd p q * (L' : ℝ) * ‖x - y‖ := by
  have hsub : inducedWeight wd hi x p q - inducedWeight wd hi y p q =
      wd p q * (hi |x p - x q| - hi |y p - y q|) := by
    rw [inducedWeight_apply, inducedWeight_apply, mul_sub]
  have hhi : |(hi |x p - x q| - hi |y p - y q|)| ≤ (L' : ℝ) * |(|x p - x q| - |y p - y q|)| := by
    simpa [Real.dist_eq] using hLip.dist_le_mul |x p - x q| |y p - y q|
  have hjump : |(|x p - x q| - |y p - y q|)| ≤ 2 * ‖x - y‖ := by
    have h1 := abs_abs_sub_abs_le_abs_sub (x p - x q) (y p - y q)
    have h2 : (x p - x q) - (y p - y q) = (x - y) p - (x - y) q := by simp [PiLp.sub_apply]; ring
    rw [h2] at h1
    linarith [abs_sub ((x - y) p) ((x - y) q),
      abs_coord_le_l2_norm (x - y) p, abs_coord_le_l2_norm (x - y) q]
  rw [hsub, abs_mul, abs_of_nonneg (hwd_nonneg p q)]
  calc wd p q * |(hi |x p - x q| - hi |y p - y q|)|
      ≤ wd p q * ((L' : ℝ) * (2 * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left
          (hhi.trans (mul_le_mul_of_nonneg_left hjump (NNReal.coe_nonneg L')))
          (hwd_nonneg p q)
    _ = 2 * wd p q * (L' : ℝ) * ‖x - y‖ := by ring

/-- Quantitative global Lipschitz bound for `frobeniusNodeMeasure` on an arbitrary finite graph:
when $w_{\mathrm{d}} \le \overline{d}$ has column support degree at most $\overline{\kappa}$ and
$h_{\mathrm{i}}$ is $L'$-Lipschitz, $x \mapsto \mu_x(p)$ is Lipschitz with constant
$2 L' \overline{d} \sqrt{\overline{\kappa}} \sqrt{|P|}$. -/
theorem lipschitzWith_frobeniusNodeMeasure {P : Type*} [Fintype P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {d_bar κ_bar : ℝ} (hd_nonneg : 0 ≤ d_bar) (hκ_nonneg : 0 ≤ κ_bar)
    (hd : ∀ p q : P, wd p q ≤ d_bar)
    (hκ : ∀ q : P, (Set.ncard {p : P | wd p q ≠ 0} : ℝ) ≤ κ_bar)
    {hi : ℝ → ℝ} {L' : ℝ≥0} (hLip : LipschitzWith L' hi) (p : P) :
    LipschitzWith
      (NNReal.mk (2 * (L' : ℝ) * d_bar * Real.sqrt κ_bar * Real.sqrt (Fintype.card P))
        (by positivity))
      (fun x : EuclideanSpace ℝ P ↦ frobeniusNodeMeasure wd hi x p) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk]
  refine (abs_frobeniusNodeMeasure_sub_le wd hi x y p).trans ?_
  have hcol_sq : ∀ q : P, ∑ u : P, (wd u q) ^ 2 ≤ d_bar ^ 2 * κ_bar := fun q ↦ by
    have hfilt : ∑ u : P, (wd u q) ^ 2 =
        ∑ u ∈ Finset.univ.filter (fun u : P ↦ wd u q ≠ 0), (wd u q) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : wd u q ≠ 0
      · simp [hu]
      · push Not at hu; simp [hu]
    have hcard : ((Finset.univ.filter (fun u : P ↦ wd u q ≠ 0)).card : ℝ) ≤ κ_bar := by
      rw [← ncard_support_eq_card_filter wd q]; exact hκ q
    rw [hfilt]
    calc ∑ u ∈ Finset.univ.filter (fun u : P ↦ wd u q ≠ 0), (wd u q) ^ 2
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : P ↦ wd u q ≠ 0), d_bar ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (hwd.nonneg u q) (hd u q) 2
      _ = ((Finset.univ.filter (fun u : P ↦ wd u q ≠ 0)).card : ℝ) * d_bar ^ 2 := by simp
      _ ≤ κ_bar * d_bar ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg d_bar)
      _ = d_bar ^ 2 * κ_bar := mul_comm _ _
  have htot : ∑ u : P, ∑ v : P, (inducedWeight wd hi x u v - inducedWeight wd hi y u v) ^ 2 ≤
      (2 * (L' : ℝ) * d_bar * Real.sqrt κ_bar * Real.sqrt (Fintype.card P) * ‖x - y‖) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ v : P, ∑ u : P, (inducedWeight wd hi x u v - inducedWeight wd hi y u v) ^ 2
        ≤ ∑ v : P, ∑ u : P, (2 * wd u v * (L' : ℝ) * ‖x - y‖) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_inducedWeight_sub_le hwd.nonneg hLip x y u v) 2
      _ = ∑ v : P, (4 * (L' : ℝ) ^ 2 * ‖x - y‖ ^ 2) * ∑ u : P, (wd u v) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ ≤ ∑ _v : P, (4 * (L' : ℝ) ^ 2 * ‖x - y‖ ^ 2) * (d_bar ^ 2 * κ_bar) :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (hcol_sq v) (by positivity)
      _ = (Fintype.card P : ℝ) * ((4 * (L' : ℝ) ^ 2 * ‖x - y‖ ^ 2) * (d_bar ^ 2 * κ_bar)) := by
          simp
      _ = (2 * (L' : ℝ) * d_bar * Real.sqrt κ_bar * Real.sqrt (Fintype.card P) * ‖x - y‖) ^ 2 := by
          have h1 : (Real.sqrt κ_bar) ^ 2 = κ_bar := Real.sq_sqrt hκ_nonneg
          have h2 : (Real.sqrt (Fintype.card P)) ^ 2 = (Fintype.card P : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          calc (Fintype.card P : ℝ) * ((4 * (L' : ℝ) ^ 2 * ‖x - y‖ ^ 2) * (d_bar ^ 2 * κ_bar))
              = 4 * (L' : ℝ) ^ 2 * d_bar ^ 2 * (Real.sqrt κ_bar) ^ 2 *
                  (Real.sqrt (Fintype.card P)) ^ 2 * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
            _ = (2 * (L' : ℝ) * d_bar * Real.sqrt κ_bar * Real.sqrt (Fintype.card P) *
                  ‖x - y‖) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (by positivity))

private lemma indicatorIocWeight_le_one {P : Type*} (d : P → P → ℝ) (R : ℝ) (p q : P) :
    indicatorIocWeight d R p q ≤ 1 := by
  by_cases h : 0 < d p q ∧ d p q ≤ R
  · rw [indicatorIocWeight_eq_one_of_mem h.1 h.2]
  · rw [indicatorIocWeight_eq_zero_of_not_mem h]; exact zero_le_one

private lemma ncard_support_gridLInf_le {H W : ℕ} {R : ℝ} (hR : 0 ≤ R) (q : Fin H × Fin W) :
    (Set.ncard {p : Fin H × Fin W | indicatorIocWeight gridLInfDist R p q ≠ 0} : ℝ) ≤
      (2 * R + 1) ^ 2 := by
  classical
  rw [ncard_support_eq_card_filter]
  exact card_support_gridLInf_le hR q

/-- Explicit Lipschitz constants for `frobeniusNodeMeasure` on `Fin H × Fin W` with the
$\ell^\infty$ threshold weight ($R \ge 0$): for any $L'$-Lipschitz intensity kernel
$h_{\mathrm{i}}$, $x \mapsto \mu_x(p)$ is Lipschitz both with the sharp constant
$2 L' (2 R + 1) \sqrt{H \cdot W}$ and with $L'' = 2 L' (2 R + 1)^2 \sqrt{H \cdot W}$. -/
theorem lipschitzWith_frobeniusNodeMeasure_gridLInf {H W : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {hi : ℝ → ℝ} {L' : ℝ≥0} (hLip : LipschitzWith L' hi) (p : Fin H × Fin W) :
    LipschitzWith (NNReal.mk (2 * (L' : ℝ) * (2 * R + 1) * Real.sqrt (H * W : ℕ)) (by positivity))
        (fun x : EuclideanSpace ℝ (Fin H × Fin W) ↦
          frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) hi x p) ∧
      LipschitzWith
        (NNReal.mk (2 * (L' : ℝ) * (2 * R + 1) ^ 2 * Real.sqrt (H * W : ℕ)) (by positivity))
        (fun x : EuclideanSpace ℝ (Fin H × Fin W) ↦
          frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) hi x p) := by
  have h2R1_pos : 0 ≤ 2 * R + 1 := by linarith
  have hraw := lipschitzWith_frobeniusNodeMeasure
    (isGraphWeight_indicatorIocWeight_gridLInf H W R) zero_le_one (sq_nonneg (2 * R + 1))
    (indicatorIocWeight_le_one gridLInfDist R) (ncard_support_gridLInf_le hR) hLip p
  have hsharp : LipschitzWith
      (NNReal.mk (2 * (L' : ℝ) * (2 * R + 1) * Real.sqrt (H * W : ℕ)) (by positivity))
      (fun x : EuclideanSpace ℝ (Fin H × Fin W) ↦
        frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) hi x p) := by
    refine hraw.weaken ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_mk, card_pixelGrid,
      Real.sqrt_sq h2R1_pos]
    exact le_of_eq (by ring)
  refine ⟨hsharp, hsharp.weaken ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_mk]
  have h1le : 2 * R + 1 ≤ (2 * R + 1) ^ 2 := by nlinarith
  have hfac : 0 ≤ 2 * (L' : ℝ) * Real.sqrt (H * W : ℕ) := by positivity
  nlinarith

/-- **Validity of `KernelMeasureLipschitz` for the $\ell^\infty$-Gaussian weight and Frobenius node
measure**: for $R \ge 0$ and $\sigma > 0$, `gaussianIntensity σ` and `frobeniusNodeMeasure`
satisfy `KernelMeasureLipschitz`. -/
theorem prop_validity2 (H W : ℕ) {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    KernelMeasureLipschitz (gaussianIntensity σ)
      (frobeniusNodeMeasure (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R)
        (gaussianIntensity σ)) := by
  rw [kernelMeasureLipschitz_iff]
  have hL' := lipschitzWith_gaussianIntensity hσ
  exact ⟨⟨_, hL'⟩, fun p ↦ ⟨_, (lipschitzWith_frobeniusNodeMeasure_gridLInf hR hL' p).2⟩⟩

end HypothesisValidity

/-! ### 3. Dimension-Independent Stability Constant and Frobenius Node-Measure Scaling -/

section DimensionFreeConstant

/-- Sharp $\Omega(\sqrt{n})$ lower bound on the Frobenius node measure for gray-scale images
$x : \mathrm{Fin}\,H \times \mathrm{Fin}\,W \to [0, 1]$ when $2 \le H \cdot W$ and $R \ge 1$:
$$\sqrt{H \cdot W}\,\exp(-1 / \sigma^2) \le \mu_x(p).$$ -/
theorem sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf {H W : ℕ} {R : ℝ} (σ : ℝ)
    (hHW : 2 ≤ H * W) (hR : 1 ≤ R)
    {x : EuclideanSpace ℝ (Fin H × Fin W)} (hx : ∀ p, x p ∈ Set.Icc 0 1)
    (p₀ : Fin H × Fin W) :
    Real.sqrt (H * W : ℕ) * Real.exp (-(1 / σ ^ 2)) ≤
      frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p₀ := by
  rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def]
  have hrow : ∀ p : Fin H × Fin W,
      (Real.exp (-(1 / σ ^ 2))) ^ 2 ≤
        ∑ q : Fin H × Fin W,
          (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 := by
    intro p
    obtain ⟨q, hq⟩ := exists_gridLInf_neighbor hHW hR p
    have hxp := hx p
    have hxq := hx q
    have habs_le : |x p - x q| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hxp.1, hxq.2], by linarith [hxp.2, hxq.1]⟩
    have hsq_le : |x p - x q| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (x p - x q)]
    have hexp_le : Real.exp (-(1 / σ ^ 2)) ≤ gaussianIntensity σ |x p - x q| := by
      rw [gaussianIntensity_apply, Real.exp_le_exp, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq_le (sq_nonneg σ)
    have hw_ge : Real.exp (-(1 / σ ^ 2)) ≤
        inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q := by
      rw [inducedWeight_apply, hq, one_mul]; exact hexp_le
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hw_ge 2).trans
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg _) (Finset.mem_univ q))
  have hsum : (Real.sqrt (H * W : ℕ) * Real.exp (-(1 / σ ^ 2))) ^ 2 ≤
      ∑ p : Fin H × Fin W, ∑ q : Fin H × Fin W,
        (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 := by
    calc (Real.sqrt (H * W : ℕ) * Real.exp (-(1 / σ ^ 2))) ^ 2
        = (H * W : ℕ) * (Real.exp (-(1 / σ ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ = ∑ _p : Fin H × Fin W, (Real.exp (-(1 / σ ^ 2))) ^ 2 := by
          simp
      _ ≤ ∑ p : Fin H × Fin W, ∑ q : Fin H × Fin W,
            (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hrow p
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsum)

/-- Sharp $O(\sqrt{n})$ upper bound on the Frobenius node measure on `Fin H × Fin W` for $R \ge 0$
and all signals $x$:
$$\mu_x(p) \le (2 R + 1) \sqrt{H \cdot W}.$$ -/
theorem frobeniusNodeMeasure_gridLInf_le {H W : ℕ} {R : ℝ} (hR : 0 ≤ R) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) (p₀ : Fin H × Fin W) :
    frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p₀ ≤
      (2 * R + 1) * Real.sqrt (H * W : ℕ) := by
  classical
  rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def]
  have hcol : ∀ q : Fin H × Fin W,
      ∑ p : Fin H × Fin W,
        (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 ≤
        (2 * R + 1) ^ 2 := fun q ↦ by
    have hle_ind : ∀ p : Fin H × Fin W,
        (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 ≤
          indicatorIocWeight gridLInfDist R p q := fun p ↦ by
      by_cases h : 0 < gridLInfDist p q ∧ gridLInfDist p q ≤ R
      · rw [inducedWeight_apply, indicatorIocWeight_eq_one_of_mem h.1 h.2, one_mul]
        exact (pow_le_pow_left₀ (gaussianIntensity_nonneg σ _)
          (gaussianIntensity_le_one σ _) 2).trans_eq (one_pow 2)
      · rw [inducedWeight_apply, indicatorIocWeight_eq_zero_of_not_mem h, zero_mul,
          zero_pow two_ne_zero]
    have hfilt : ∑ p : Fin H × Fin W, indicatorIocWeight gridLInfDist R p q =
        ((Finset.univ.filter fun p : Fin H × Fin W ↦
          indicatorIocWeight gridLInfDist R p q ≠ 0).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · have hmem := (indicatorIocWeight_ne_zero_iff _ _ _ _).mp hp
        rw [indicatorIocWeight_eq_one_of_mem hmem.1 hmem.2, Nat.cast_one]
      · push Not at hp
        exact hp
    exact (Finset.sum_le_sum fun p _ ↦ hle_ind p).trans
      (hfilt.le.trans (card_support_gridLInf_le hR q))
  have htot : ∑ p : Fin H × Fin W, ∑ q : Fin H × Fin W,
      (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 ≤
      ((2 * R + 1) * Real.sqrt (H * W : ℕ)) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ q : Fin H × Fin W, ∑ p : Fin H × Fin W,
          (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2
        ≤ ∑ _q : Fin H × Fin W, (2 * R + 1) ^ 2 := Finset.sum_le_sum fun q _ ↦ hcol q
      _ = (H * W : ℕ) * (2 * R + 1) ^ 2 := by simp
      _ = ((2 * R + 1) * Real.sqrt (H * W : ℕ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hpos : 0 ≤ (2 * R + 1) * Real.sqrt (H * W : ℕ) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq hpos)

/-- Universal upper bound $\mu_x(p) \le H \cdot W$ valid for all $R, \sigma \in \mathbb{R}$ and all
signals $x \in \ell^2(\mathrm{Fin}\,H \times \mathrm{Fin}\,W)$. -/
theorem frobeniusNodeMeasure_gridLInf_le_card (H W : ℕ) (R σ : ℝ)
    (x : EuclideanSpace ℝ (Fin H × Fin W)) (p₀ : Fin H × Fin W) :
    frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p₀ ≤
      (H * W : ℕ) := by
  rw [frobeniusNodeMeasure_apply, frobeniusWeightNorm_def]
  have htot : ∑ p : Fin H × Fin W, ∑ q : Fin H × Fin W,
      (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2 ≤
      ((H * W : ℕ) : ℝ) ^ 2 := by
    calc ∑ p : Fin H × Fin W, ∑ q : Fin H × Fin W,
          (inducedWeight (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p q) ^ 2
        ≤ ∑ _p : Fin H × Fin W, ∑ _q : Fin H × Fin W, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
            have h0 : 0 ≤ imageGridLInfWeight H W R σ x p q :=
              (isGraphWeight_imageGridLInfWeight H W R σ x).nonneg p q
            have h1 : imageGridLInfWeight H W R σ x p q ≤ 1 :=
              imageGridLInfWeight_le_one H W R σ x p q
            rw [← imageGridLInfWeight_def]
            exact (pow_le_pow_left₀ h0 h1 2).trans_eq (one_pow 2)
      _ = ((H * W : ℕ) : ℝ) ^ 2 := by simp [sq]
  exact (Real.sqrt_le_sqrt htot).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

/-- Genuine-carrier counterexample on the $4 \times 4$ image grid ($n = 16$) showing that the
un-square-rooted intermediate proof bound $\inf_p \{\mu_x(p)\} \ge n e^{-\sigma^{-2}}$ fails for
$R = 1 \ge 1$, $\sigma = 10 > 0$, and $x = 0 \in [0, 1]^{4 \times 4}$:
$\mu_0(p) \le 12 < 16 \exp(-1 / \sigma^2)$. -/
theorem counterexample_frobeniusNodeMeasure_linear_lower_bound :
    let H : ℕ := 4
    let W : ℕ := 4
    let R : ℝ := 1
    let σ : ℝ := 10
    let x : EuclideanSpace ℝ (Fin H × Fin W) := 0
    2 ≤ H * W ∧ 1 ≤ R ∧ 0 < σ ∧ (∀ p, x p ∈ Set.Icc 0 1) ∧
      ∀ p : Fin H × Fin W,
        frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R) (gaussianIntensity σ) x p <
          (H * W : ℕ) * Real.exp (-(1 / σ ^ 2)) := by
  intro H W R σ x
  refine ⟨by decide, le_rfl, by norm_num, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun p ↦ ?_⟩
  have hupper : frobeniusNodeMeasure (indicatorIocWeight gridLInfDist R)
      (gaussianIntensity σ) x p ≤ 12 := by
    have h := frobeniusNodeMeasure_gridLInf_le (H := 4) (W := 4) (R := 1) zero_le_one σ x p
    have hsqrt16 : Real.sqrt ((4 * 4 : ℕ) : ℝ) = 4 := by
      rw [show ((4 * 4 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hexp : (99 / 100 : ℝ) ≤ Real.exp (-(1 / σ ^ 2)) := by
    have h := Real.add_one_le_exp (-(1 / (10 : ℝ) ^ 2))
    dsimp [σ]; linarith
  have hcast : ((H * W : ℕ) : ℝ) = 16 := by norm_num [H, W]
  rw [hcast]
  linarith

/-- Explicit dimension-independent Laplacian $\ell^1$ stability constant
$c(R, \sigma) = 16 (2 R + 1)^3 \exp(2 / \sigma^2) / \sigma$ depending solely on $R$ and $\sigma$.
-/
noncomputable def gridStabilityConst (R σ : ℝ) : ℝ :=
  16 * (2 * R + 1) ^ 3 * Real.exp (2 / σ ^ 2) / σ

theorem gridStabilityConst_def (R σ : ℝ) :
    gridStabilityConst R σ = 16 * (2 * R + 1) ^ 3 * Real.exp (2 / σ ^ 2) / σ := by rfl

theorem gridStabilityConst_pos {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    0 < gridStabilityConst R σ := by
  rw [gridStabilityConst_def]
  have h2R1 : 0 < 2 * R + 1 := by linarith
  positivity

/-- Explicit dimension-independent ball radius
$r(R, \sigma) = \sigma \exp(-1 / \sigma^2) / (4 (2 R + 1))$ within which
$\mu_z(p) \ge \frac{1}{2} \sqrt{n} \exp(-1 / \sigma^2)$ holds uniformly across all grid dimensions
$H, W$. -/
noncomputable def gridStabilityRadius (R σ : ℝ) : ℝ :=
  σ * Real.exp (-(1 / σ ^ 2)) / (4 * (2 * R + 1))

theorem gridStabilityRadius_def (R σ : ℝ) :
    gridStabilityRadius R σ = σ * Real.exp (-(1 / σ ^ 2)) / (4 * (2 * R + 1)) := by rfl

theorem gridStabilityRadius_pos {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    0 < gridStabilityRadius R σ := by
  rw [gridStabilityRadius_def]
  have h2R1 : 0 < 2 * R + 1 := by linarith
  positivity

/-- Quantitative two-point dimension-independent $\ell^1$ perturbation bound on `Fin H × Fin W`:
for any $2 \le H \cdot W$, $R \ge 1$, $\sigma > 0$, reference gray-scale image
$x_0 \in [0, 1]^{H \times W}$, and reconstruction $z$ with
$\|z - x_0\|_2 \le \mathrm{gridStabilityRadius}(R, \sigma)$, one has
$\|\Delta_z x - \Delta_{x_0} x\|_1 \le c(R, \sigma)\,\|x\|_1\,\|z - x_0\|_2$ with
$c(R, \sigma) = \mathrm{gridStabilityConst}(R, \sigma)$, where both constants depend only on
$(R, \sigma)$ and are completely independent of $H$, $W$, and $n = H \cdot W$. -/
theorem cor_constant_c_independent_of_n_two_point {H W : ℕ} {R σ : ℝ}
    (hHW : 2 ≤ H * W) (hR : 1 ≤ R) (hσ : 0 < σ)
    {x₀ z : EuclideanSpace ℝ (Fin H × Fin W)} (hx₀ : ∀ p, x₀ p ∈ Set.Icc 0 1)
    (hz : ‖z - x₀‖ ≤ gridStabilityRadius R σ) (x : EuclideanSpace ℝ (Fin H × Fin W)) :
    let wd := indicatorIocWeight (gridLInfDist (H := H) (W := W)) R
    let hi := gaussianIntensity σ
    let μ := frobeniusNodeMeasure wd hi
    ‖inducedLaplacianL1 wd hi μ z x - inducedLaplacianL1 wd hi μ x₀ x‖ ≤
      gridStabilityConst R σ * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖z - x₀‖ := by
  intro wd hi μ
  have hR0 : 0 ≤ R := by linarith
  have h2R1_pos : 0 < 2 * R + 1 := by linarith
  have hn_ge_one : (1 : ℝ) ≤ (H * W : ℕ) := by exact_mod_cast (by omega : 1 ≤ H * W)
  have hsqrtn_ge_one : 1 ≤ Real.sqrt (H * W : ℕ) :=
    (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hn_ge_one))
  have hsqrtn_pos : 0 < Real.sqrt (H * W : ℕ) := lt_of_lt_of_le zero_lt_one hsqrtn_ge_one
  let μ_min_0 : ℝ := Real.sqrt (H * W : ℕ) * Real.exp (-(1 / σ ^ 2))
  let μ_min_z : ℝ := (1 / 2 : ℝ) * μ_min_0
  let μ_max_0 : ℝ := (2 * R + 1) * Real.sqrt (H * W : ℕ)
  let L''_bar : ℝ := 2 * σ⁻¹ * (2 * R + 1) * Real.sqrt (H * W : ℕ)
  have hμ0_pos : 0 < μ_min_0 := mul_pos hsqrtn_pos (Real.exp_pos _)
  have hμz_pos : 0 < μ_min_z := by positivity
  have hL'_lip := lipschitzWith_gaussianIntensity hσ
  have hL'_bound : ∀ s t : ℝ, |hi s - hi t| ≤ σ⁻¹ * |s - t| := fun s t ↦ by
    have h := hL'_lip.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk] at h
    exact h
  have hL''_bound : ∀ k : Fin H × Fin W, |μ z k - μ x₀ k| ≤ L''_bar * ‖z - x₀‖ := fun k ↦ by
    have hk := (lipschitzWith_frobeniusNodeMeasure_gridLInf hR0 hL'_lip k).1.dist_le_mul z x₀
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_mk, NNReal.coe_mk] at hk
    exact hk
  have hμz_ge : ∀ k : Fin H × Fin W, μ_min_z ≤ μ z k := fun k ↦ by
    have h0k : μ_min_0 ≤ μ x₀ k :=
      sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf σ hHW hR hx₀ k
    have hdiff := hL''_bound k
    have hrad : L''_bar * ‖z - x₀‖ ≤ (1 / 2 : ℝ) * μ_min_0 := by
      calc L''_bar * ‖z - x₀‖
          ≤ L''_bar * gridStabilityRadius R σ :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (1 / 2 : ℝ) * μ_min_0 := by
            simp only [L''_bar, gridStabilityRadius_def, μ_min_0]
            field_simp [hσ.ne', h2R1_pos.ne']; ring
    have hneg := neg_abs_le (μ z k - μ x₀ k)
    dsimp only [μ_min_z]
    linarith
  have hexp := norm_inducedLaplacianL1_sub_apply_le_explicit
    (isGraphWeight_indicatorIocWeight_gridLInf H W R) (gaussianIntensity_nonneg σ)
    hμz_pos hμ0_pos (indicatorIocWeight_le_one gridLInfDist R) (ncard_support_gridLInf_le hR0)
    hL'_bound hL''_bound (fun _ _ ↦ gaussianIntensity_le_one σ _) hμz_ge
    (fun k ↦ sqrt_card_mul_exp_le_frobeniusNodeMeasure_gridLInf σ hHW hR hx₀ k)
    (fun k ↦ frobeniusNodeMeasure_gridLInf_le hR0 σ x₀ k) x
  have hcoef :
      2 * 1 * (2 * R + 1) ^ 2 * (2 * σ⁻¹ * μ_max_0 + L''_bar * 1) / (μ_min_z * μ_min_0) =
        gridStabilityConst R σ / Real.sqrt (H * W : ℕ) := by
    simp only [μ_max_0, L''_bar, μ_min_z, μ_min_0, gridStabilityConst_def]
    have hE2 : Real.exp (2 / σ ^ 2) = (Real.exp (1 / σ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [Real.exp_neg, hE2]
    have hE_pos : 0 < Real.exp (1 / σ ^ 2) := Real.exp_pos _
    field_simp [hσ.ne', hsqrtn_pos.ne', hE_pos.ne']
    ring
  have hcoef_le : gridStabilityConst R σ / Real.sqrt (H * W : ℕ) ≤ gridStabilityConst R σ :=
    div_le_self (gridStabilityConst_pos hR0 hσ).le hsqrtn_ge_one
  refine hexp.trans ?_
  rw [hcoef]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)) (norm_nonneg _)

/-- **Dimension-independence of the Laplacian stability constant $c$**: for fixed $R \ge 1$ and
$\sigma > 0$, there exists a positive constant $c > 0$ depending **only on $(R, \sigma)$**
(quantified outside the grid dimensions $H, W$) such that for every grid size $H, W \in \mathbb{N}$
with $2 \le H \cdot W$, every gray-scale limit signal $x_0 \in [0, 1]^{H \times W}$, and every
preliminary reconstructor family $(\Psi_\Theta, \Theta)$ satisfying `PsiConvergence Ψ Θ_rule y x₀`,
the $\delta \to 0^+$ Laplacian perturbation bound holds with that same dimension-free constant $c$.
-/
theorem cor_constant_c_independent_of_n {R σ : ℝ} (hR : 1 ≤ R) (hσ : 0 < σ) :
    ∃ c > 0, ∀ {H W : ℕ}, 2 ≤ H * W →
      ∀ {Θ_space Y : Type*} [SeminormedAddCommGroup Y]
        {Ψ : Θ_space → Y → EuclideanSpace ℝ (Fin H × Fin W)}
        {Θ_rule : ℝ → Y → Θ_space} {y : Y}
        {x₀ : EuclideanSpace ℝ (Fin H × Fin W)},
        (∀ p, x₀ p ∈ Set.Icc 0 1) →
        PsiConvergence Ψ Θ_rule y x₀ →
        let wd := indicatorIocWeight (gridLInfDist (H := H) (W := W)) R
        let hi := gaussianIntensity σ
        let μ := frobeniusNodeMeasure wd hi
        ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ y_δ : Y, ‖y_δ - y‖ ≤ δ →
          ∀ x : EuclideanSpace ℝ (Fin H × Fin W),
            ‖inducedLaplacianL1 wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) x -
                inducedLaplacianL1 wd hi μ x₀ x‖ ≤
              c * ‖WithLp.toLp 1 (WithLp.ofLp x)‖ * ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖ := by
  have hR0 : 0 ≤ R := by linarith
  refine ⟨gridStabilityConst R σ, gridStabilityConst_pos hR0 hσ, ?_⟩
  intro H W hHW Θ_space Y _ Ψ Θ_rule y x₀ hx₀ hconv wd hi μ
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (psiConvergence_iff Ψ Θ_rule y x₀).mp hconv
    (gridStabilityRadius R σ) (gridStabilityRadius_pos hR0 hσ)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_le y_δ hy_δ x ↦ ?_⟩
  exact cor_constant_c_independent_of_n_two_point hHW hR hσ hx₀
    (hδ₀ δ hδ_pos hδ_le y_δ hy_δ).le x

end DimensionFreeConstant

/-! ### 4. Reconstruction Metrics and End-to-End 2D Sparse-View CT + `graphLa+Net` Instantiation -/

section MetricsAndInstantiation

/-- Reconstruction relative error
$\mathrm{RRE}(x) = \|x_{\mathrm{gt}} - x\|^2 / \|x_{\mathrm{gt}}\|^2$. -/
noncomputable def rre {X : Type*} [SeminormedAddCommGroup X] (x_gt x : X) : ℝ :=
  ‖x_gt - x‖ ^ 2 / ‖x_gt‖ ^ 2

theorem rre_def {X : Type*} [SeminormedAddCommGroup X] :
    (rre : X → X → ℝ) = fun x_gt x ↦ ‖x_gt - x‖ ^ 2 / ‖x_gt‖ ^ 2 := by rfl

@[simp, grind =]
theorem rre_apply {X : Type*} [SeminormedAddCommGroup X] (x_gt x : X) :
    rre x_gt x = ‖x_gt - x‖ ^ 2 / ‖x_gt‖ ^ 2 := by rfl

/-- `rre` is always nonnegative. -/
theorem rre_nonneg {X : Type*} [SeminormedAddCommGroup X] (x_gt x : X) :
    0 ≤ rre x_gt x :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For a nonzero ground-truth signal $x_{\mathrm{gt}} \ne 0$, the reconstruction relative error
vanishes if and only if $x = x_{\mathrm{gt}}$. -/
theorem rre_eq_zero_iff {X : Type*} [NormedAddCommGroup X] {x_gt : X} (hx_gt : x_gt ≠ 0) (x : X) :
    rre x_gt x = 0 ↔ x = x_gt := by
  have hden : ‖x_gt‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_gt)
  rw [rre_apply, div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    eq_comm]

/-- Whenever $x_k \to x_{\mathrm{gt}}$, the reconstruction relative error $\mathrm{RRE}(x_k)$
converges to $0$. -/
theorem tendsto_rre_zero_of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {x_gt : X} {x_seq : ℕ → X} (h : Tendsto x_seq atTop (𝓝 x_gt)) :
    Tendsto (fun k ↦ rre x_gt (x_seq k)) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun k ↦ ‖x_gt - x_seq k‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x_gt)).sub h).norm
  have hsq : Tendsto (fun k ↦ ‖x_gt - x_seq k‖ ^ 2) atTop (𝓝 0) := by
    simpa using hnorm.pow 2
  simpa only [rre_apply, zero_div] using hsq.div_const (‖x_gt‖ ^ 2)

/-- Peak signal-to-noise ratio $\mathrm{PSNR}(x) = 20 \log_{10}(255 / \|x_{\mathrm{gt}} - x\|)$. -/
noncomputable def psnr {X : Type*} [SeminormedAddCommGroup X] (x_gt x : X) : ℝ :=
  20 * Real.logb 10 (255 / ‖x_gt - x‖)

theorem psnr_def {X : Type*} [SeminormedAddCommGroup X] :
    (psnr : X → X → ℝ) = fun x_gt x ↦ 20 * Real.logb 10 (255 / ‖x_gt - x‖) := by rfl

@[simp, grind =]
theorem psnr_apply {X : Type*} [SeminormedAddCommGroup X] (x_gt x : X) :
    psnr x_gt x = 20 * Real.logb 10 (255 / ‖x_gt - x‖) := by rfl

/-- Strict monotonicity of `psnr` with respect to reconstruction accuracy: among imperfect
reconstructions ($x_1 \ne x_{\mathrm{gt}}$), strictly smaller error norm
$\|x_{\mathrm{gt}} - x_1\| < \|x_{\mathrm{gt}} - x_2\|$ yields strictly higher PSNR. -/
theorem psnr_strictAnti {X : Type*} [NormedAddCommGroup X] {x_gt x₁ x₂ : X}
    (hx₁ : x₁ ≠ x_gt) (herr : ‖x_gt - x₁‖ < ‖x_gt - x₂‖) :
    psnr x_gt x₂ < psnr x_gt x₁ := by
  have he₁_pos : 0 < ‖x_gt - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁.symm)
  have he₂_pos : 0 < ‖x_gt - x₂‖ := he₁_pos.trans herr
  have hdiv : 255 / ‖x_gt - x₂‖ < 255 / ‖x_gt - x₁‖ :=
    div_lt_div_of_pos_left (by norm_num) he₁_pos herr
  rw [psnr_apply, psnr_apply]
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)
      (Set.mem_Ioi.mpr (div_pos (by norm_num) he₂_pos))
      (Set.mem_Ioi.mpr (div_pos (by norm_num) he₁_pos)) hdiv)
    (by norm_num)

/-- Sparse-view two-angle (horizontal + vertical) discrete Radon ray-sum matrix
$A \in \mathbb{R}^{6 \times (3 \times 3)}$ on the $3 \times 3$ pixel grid ($m = 6 < 9 = n$):
rays $0, 1, 2$ integrate rows $0, 1, 2$, and rays $3, 4, 5$ integrate columns $0, 1, 2$. -/
def ct3x3RadonMatrix : Matrix (Fin 6) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun r p ↦
    if r.val < 3 then
      if p.1.val = r.val then 1 else 0
    else
      if p.2.val = r.val - 3 then 1 else 0

/-- `ct3x3RadonMatrix` is a genuine discrete Radon matrix with nonnegative entries and positive
row sums. -/
theorem isDiscreteRadonMatrix_ct3x3RadonMatrix : IsDiscreteRadonMatrix ct3x3RadonMatrix := by
  rw [isDiscreteRadonMatrix_iff]
  refine ⟨fun r p ↦ ?_, fun r ↦ ?_⟩
  · simp only [ct3x3RadonMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  · by_cases hr : r.val < 3
    · refine ⟨(⟨r.val, hr⟩, 0), ?_⟩
      simp [ct3x3RadonMatrix, hr]
    · have hr2 : r.val - 3 < 3 := by omega
      refine ⟨(0, ⟨r.val - 3, hr2⟩), ?_⟩
      simp [ct3x3RadonMatrix, hr]

/-- The $3 \times 3 \to \mathbb{R}^6$ sparse-view discrete Radon operator is genuinely
under-determined (non-injective). -/
theorem not_injective_ct3x3ForwardOp :
    ¬ Function.Injective (matrixForwardOp ct3x3RadonMatrix) := by
  intro hinj
  let v : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    WithLp.toLp 2 fun p ↦
      if p.1 = 0 ∧ p.2 = 0 then 1
      else if p.1 = 0 ∧ p.2 = 1 then -1
      else if p.1 = 1 ∧ p.2 = 0 then -1
      else if p.1 = 1 ∧ p.2 = 1 then 1
      else 0
  have hv_ker : matrixForwardOp ct3x3RadonMatrix v = matrixForwardOp ct3x3RadonMatrix 0 := by
    ext r
    rw [map_zero, PiLp.zero_apply, matrixForwardOp_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases r <;> simp [ct3x3RadonMatrix, v]
  have hv0 : v = 0 := hinj hv_ker
  have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 3 × Fin 3) ↦ u (0, 0)) hv0
  simp [v] at hval

/-- **End-to-end intended-domain non-vacuity and pipeline verification**: on the $3 \times 3$ pixel
grid ($n = 9$) with the under-determined $6$-ray discrete Radon operator ($m = 6 < 9$),
$\ell^\infty$-Gaussian edge weights ($R = 1$, $\sigma = 1$), Frobenius node measure, a
non-constant gray-scale ground-truth phantom $x_{\mathrm{gt}} \in [0, 1]^{3 \times 3}$, and a
residual ReLU neural network reconstructor (`graphLa+Net`), all standing hypotheses hold
simultaneously, a graph-minimizing solution and variational minimizers exist, the Laplacian
perturbation constant is governed by `gridStabilityConst 1 1`, and both asymptotic regularization
convergence ($\alpha(\delta) = \delta$) and fixed-parameter stability apply directly. -/
theorem ct3x3GraphLaNet_end_to_end :
    let K := matrixForwardOp ct3x3RadonMatrix
    let wd := indicatorIocWeight (gridLInfDist (H := 3) (W := 3)) 1
    let hi := gaussianIntensity 1
    let μ := frobeniusNodeMeasure wd hi
    let x_gt : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 1 ∧ p.2 = 1 then 1 else 0
    let y : EuclideanSpace ℝ (Fin 6) := K x_gt
    let B_pre : EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) := K.adjoint
    let netParam : Matrix (Fin 9) (Fin 9) ℝ × (Fin 9 → ℝ) → NeuralNetwork.ANNChain 9 9 :=
      fun θ ↦ .single { weight := θ.1, bias := θ.2 }
    let θ_hat : Matrix (Fin 9) (Fin 9) ℝ × (Fin 9 → ℝ) := (0, 0)
    let Ψ := fun θ ↦ resNetReconstructor B_pre (pixelLexEquiv 3 3) (netParam θ)
    let Θ_rule := constParamRule θ_hat
    let x₀ := Ψ θ_hat y
    let α_sched : ℝ → ℝ := fun δ ↦ δ
    ¬ Function.Injective K ∧
      (∀ p, x_gt p ∈ Set.Icc 0 1) ∧
      ExistenceHypothesis K y ∧
      IsGraphWeight wd ∧
      IsInducedNodeMeasure μ ∧
      PsiConvergence Ψ Θ_rule y x₀ ∧
      (∀ δ y_δ, PsiStability Ψ Θ_rule δ y_δ) ∧
      UniformNullStability wd hi Ψ Θ_rule x₀ ∧
      NullIntersection K wd hi μ x₀ ∧
      KernelMeasureLipschitz hi μ ∧
      (∃ x_sol, IsGraphMinimizingSol K wd hi μ x₀ y x_sol) ∧
      (∀ δ > 0, ∀ y_δ, ∀ α > 0,
        ∃ x_min, IsMinOn (graphLaFunctional K wd hi μ (reconstructorAt Ψ Θ_rule δ y_δ) y_δ α)
          Set.univ x_min) ∧
      (∀ (δ_seq : ℕ → ℝ) (y_seq : ℕ → EuclideanSpace ℝ (Fin 6))
          (x_seq : ℕ → EuclideanSpace ℝ (Fin 3 × Fin 3)),
        (∀ k, 0 < δ_seq k) → Tendsto δ_seq atTop (𝓝 0) → (∀ k, ‖y_seq k - y‖ ≤ δ_seq k) →
        (∀ k, IsMinOn (graphLaFunctional K wd hi μ
          (reconstructorAt Ψ Θ_rule (δ_seq k) (y_seq k)) (y_seq k) (α_sched (δ_seq k)))
          Set.univ (x_seq k)) →
        ∃ (φ : ℕ → ℕ) (x_sol : EuclideanSpace ℝ (Fin 3 × Fin 3)),
          StrictMono φ ∧ Tendsto (x_seq ∘ φ) atTop (𝓝 x_sol) ∧
          IsGraphMinimizingSol K wd hi μ x₀ y x_sol) := by
  intro K wd hi μ x_gt y B_pre netParam θ_hat Ψ Θ_rule x₀ α_sched
  have hex : ExistenceHypothesis K y := (existenceHypothesis_iff K y).mpr ⟨x_gt, rfl⟩
  have hwd : IsGraphWeight wd := isGraphWeight_indicatorIocWeight_gridLInf 3 3 1
  have hhi : ∀ t, 0 ≤ hi t := gaussianIntensity_nonneg 1
  obtain ⟨hμ, hnull, hinter⟩ :=
    prop_validity1 (H := 3) (W := 3) (R := 1) 1 (by decide) le_rfl
      isDiscreteRadonMatrix_ct3x3RadonMatrix Ψ Θ_rule x₀
  have hLip : KernelMeasureLipschitz hi μ := prop_validity2 3 3 zero_le_one zero_lt_one
  have hconv : PsiConvergence Ψ Θ_rule y x₀ :=
    psiConvergence_resNetReconstructor_param B_pre (pixelLexEquiv 3 3) netParam θ_hat y
  have hstab : ∀ δ y_δ, PsiStability Ψ Θ_rule δ y_δ := fun δ y_δ ↦
    psiStability_resNetReconstructor B_pre (pixelLexEquiv 3 3) netParam θ_hat δ y_δ
  have hα_pos : ∀ δ > 0, 0 < α_sched δ := fun _ hδ ↦ hδ
  have hα_lim : Tendsto α_sched (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hδα_lim : Tendsto (fun δ : ℝ ↦ δ ^ 2 / α_sched δ) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ hα_lim
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_ne : δ ≠ 0 := (Set.mem_Ioi.mp hδ).ne'
    dsimp [α_sched]; rw [sq, mul_div_cancel_right₀ δ hδ_ne]
  refine ⟨not_injective_ct3x3ForwardOp,
    fun p ↦ by dsimp [x_gt]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩,
    hex, hwd, hμ, hconv, hstab, hnull, hinter, hLip,
    prop_existence_min K hex hinter,
    fun δ hδ y_δ α hα ↦ prop_well_posedness K hwd hhi hμ hnull hinter hδ y_δ hα, ?_⟩
  intro δ_seq y_seq x_seq hδ_pos hδ_lim hnoise hmin
  obtain ⟨φ, x_sol, hφ, hx_conv, hsol, -⟩ :=
    thm_convergence hex hwd hhi hμ hconv hnull hinter hLip hα_pos hα_lim hδα_lim hδ_pos hδ_lim
      hnoise hmin
  exact ⟨φ, x_sol, hφ, hx_conv, hsol⟩

end MetricsAndInstantiation

end Papers.arxiv_2312_16936
