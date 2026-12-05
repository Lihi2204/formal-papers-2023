module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.UniversalKriging

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gaussian Process Posterior Moments and Variational Variance Bounds

This module formalizes the Gaussian process (GP) posterior regression formulas and Schur-complement
monotonicity properties from Section 2.1 (`e:GP`) and Section 3 (`lm:gpvariance`) of Renganathan
and Carlson, *qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal
Thompson Sampling* (`arXiv:2310.15788`):

- **GP posterior regression (`e:GP`)**: `kernelGramMatrix`, `kernelCrossVec`, `gpPosteriorMean`,
  `gpPosteriorVar`, and `gpPosteriorCov` for a covariance kernel `k : α → α → ℝ`, observation
  sites `sites : Fin n → α`, observations `y : Fin n → ℝ`, and noise variance `τSq ≥ 0`, built
  directly on `ProbabilityTheory.nuggetMatrix`.
- **Kernel Gram and bordered matrix positivity**: `posSemidef_kernelGramMatrix`,
  `posSemidef_borderedKernelMatrix`, `gpPosteriorCov_symm`, `gpPosteriorVar_le_prior`, and
  `gpPosteriorVar_nonneg`.
- **Interpolation and variational bounds**: noiseless site interpolation
  (`gpPosteriorVar_at_site_zero`, `gpPosteriorMean_at_site`), single-site variance bounds
  (`gpPosteriorVar_le_single_site`, `gpPosteriorVar_zero_le_single_site`), quadratic variational
  bound (`gpPosteriorVar_le_quadForm`), and monotonicity under design enlargement
  (`gpPosteriorVar_le_of_embedding`).

## Main declarations

- `Papers.arxiv_2310_15788.kernelGramMatrix`, `Papers.arxiv_2310_15788.kernelCrossVec`,
  `Papers.arxiv_2310_15788.gpPosteriorMean`, `Papers.arxiv_2310_15788.gpPosteriorVar`,
  `Papers.arxiv_2310_15788.gpPosteriorCov`
- `Papers.arxiv_2310_15788.posSemidef_kernelGramMatrix`,
  `Papers.arxiv_2310_15788.posSemidef_borderedKernelMatrix`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_nonneg`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_at_site_zero`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_pos_of_posDef_snoc`,
  `Papers.arxiv_2310_15788.gpPosteriorMean_at_site`
- `Papers.arxiv_2310_15788.gpPosteriorVar_le_single_site`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_le_quadForm`,
  `Papers.arxiv_2310_15788.gpPosteriorVar_le_of_embedding`

## Source correspondence

All references are to `preprint.tex`:
- Section 2.1 (`\label{e:GP}`, lines 210–221): `kernelGramMatrix`, `kernelCrossVec`,
  `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorCov`, `gpPosteriorVar_nonneg`,
  `gpPosteriorVar_at_site_zero`, `gpPosteriorMean_at_site`.
- Section 3 & Appendix A.1 (`\label{lm:gpvariance}`, lines 457–460 and 667–677):
  `gpPosteriorVar_le_single_site`, `gpPosteriorVar_zero_le_single_site`,
  `gpPosteriorVar_le_of_embedding`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 2.5 and Lemma
`lm:gpvariance` discrepancies addressed in `PosteriorAnalysis.lean` and `Counterexamples.lean`.
-/

@[expose] public section

open Matrix ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2310_15788

/-! ### GP Posterior Mean, Variance, and Variational Bounds -/

section GPPosterior

variable {α : Type*}

private lemma isUnit_det_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hpd : A.PosDef) :
    IsUnit A.det :=
  isUnit_iff_ne_zero.mpr hpd.det_pos.ne'

private lemma transpose_eq_self_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hpd : A.PosDef) : Aᵀ = A :=
  hpd.isHermitian.isSymm.eq

/-- Kernel Gram matrix `K_n = (k(x_i, x_j))_{i, j}` for `n` observation sites
`sites : Fin n → α`. -/
def kernelGramMatrix {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ k (sites i) (sites j)

/-- Definitional unfolding of `kernelGramMatrix`. -/
theorem kernelGramMatrix_def {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) :
    kernelGramMatrix k sites = Matrix.of fun i j ↦ k (sites i) (sites j) := rfl

/-- Entrywise evaluation of `kernelGramMatrix`. -/
@[simp, grind =]
theorem kernelGramMatrix_apply {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) (i j : Fin n) :
    kernelGramMatrix k sites i j = k (sites i) (sites j) := rfl

/-- Cross-covariance vector `k_n(x) = (k(x, x_i))_i` between a query point `x` and `n` sites. -/
def kernelCrossVec {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) (x : α) : Fin n → ℝ :=
  fun i ↦ k x (sites i)

/-- Definitional unfolding of `kernelCrossVec`. -/
theorem kernelCrossVec_def {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) (x : α) :
    kernelCrossVec k sites x = fun i ↦ k x (sites i) := rfl

/-- Entrywise evaluation of `kernelCrossVec`. -/
@[simp, grind =]
theorem kernelCrossVec_apply {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α) (x : α) (i : Fin n) :
    kernelCrossVec k sites x i = k x (sites i) := rfl

/-- The Gram matrix of a covariance kernel is positive semidefinite for any finite site tuple. -/
theorem posSemidef_kernelGramMatrix {n : ℕ} {k : α → α → ℝ} (hk : IsCovarianceKernel k)
    (sites : Fin n → α) : (kernelGramMatrix k sites).PosSemidef := by
  classical
  have hsymm : (kernelGramMatrix k sites).IsHermitian := by
    ext i j
    simp [kernelGramMatrix_apply, hk.symm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun v ↦ ?_⟩
  let I : Finset α := Finset.univ.image sites
  let w : I → ℝ := fun a ↦ ∑ i : Fin n with sites i = a.1, v i
  have hIpsd : (Matrix.of fun a b : I ↦ k a.1 b.1).PosSemidef := hk I
  have hsum : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = ∑ a : I, ∑ i ∈ Finset.univ.filter (fun i ↦ sites i = a.1), f i := by
    intro f
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := I)
      (g := sites) (f := f) (fun i _ ↦ Finset.mem_image_of_mem sites (Finset.mem_univ i))
    rw [← hfib, ← Finset.sum_coe_sort I]
  have hquad : star v ⬝ᵥ (kernelGramMatrix k sites *ᵥ v) =
      star w ⬝ᵥ ((Matrix.of fun a b : I ↦ k a.1 b.1) *ᵥ w) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Matrix.of_apply]
    have hL : ∑ i : Fin n, v i * ∑ j : Fin n, k (sites i) (sites j) * v j =
        ∑ a : I, ∑ b : I, k a.1 b.1 * w a * w b := by
      rw [hsum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ sites i = a.1),
          v i * (∑ j : Fin n, k (sites i) (sites j) * v j) =
            v i * (∑ b : I, k a.1 b.1 * w b) := by
        intro i hi
        have hi' : sites i = a.1 := (Finset.mem_filter.mp hi).2
        congr 1
        rw [hsum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hi', (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change w a * (k a.1 b.1 * w b) = k a.1 b.1 * w a * w b
      ring
    have hR : ∑ a : I, w a * ∑ b : I, k a.1 b.1 * w b =
        ∑ a : I, ∑ b : I, k a.1 b.1 * w a * w b := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hL, hR]
  rw [hquad]
  exact hIpsd.dotProduct_mulVec_nonneg w

/-- The `(n + 1) × (n + 1)` bordered kernel matrix on `sites` and query point `x` is positive
semidefinite whenever `k` is a covariance kernel. -/
theorem posSemidef_borderedKernelMatrix {n : ℕ} {k : α → α → ℝ} (hk : IsCovarianceKernel k)
    (sites : Fin n → α) (x : α) :
    (Matrix.fromBlocks (kernelGramMatrix k sites)
      (Matrix.of fun i (_ : Fin 1) ↦ kernelCrossVec k sites x i)
      (Matrix.of fun (_ : Fin 1) j ↦ kernelCrossVec k sites x j)
      (Matrix.of fun _ _ : Fin 1 ↦ k x x)).PosSemidef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let extSites : Fin (n + 1) → α := Sum.elim sites (fun _ ↦ x) ∘ e.symm
  have hpsd := (posSemidef_kernelGramMatrix hk extSites).submatrix e
  have hblock :
      Matrix.fromBlocks (kernelGramMatrix k sites)
        (Matrix.of fun i (_ : Fin 1) ↦ kernelCrossVec k sites x i)
        (Matrix.of fun (_ : Fin 1) j ↦ kernelCrossVec k sites x j)
        (Matrix.of fun _ _ : Fin 1 ↦ k x x) =
      (kernelGramMatrix k extSites).submatrix e e := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites]
      | inr j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites, hk.symm x (sites i)]
    | inr i =>
      cases b with
      | inl j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites]
      | inr j => simp [Matrix.fromBlocks, Matrix.submatrix, extSites]
  rwa [hblock]

/-- Zero-mean GP posterior mean `μ_n(x) = k_n(x)ᵀ (K_n + τ² I)⁻¹ y_n` (`e:GP`). -/
noncomputable def gpPosteriorMean {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (y : Fin n → ℝ) (τSq : ℝ) (x : α) : ℝ :=
  dotProduct (kernelCrossVec k sites x)
    ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ y)

/-- Definitional unfolding of `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (y : Fin n → ℝ) (τSq : ℝ) (x : α) :
    gpPosteriorMean k sites y τSq x =
      dotProduct (kernelCrossVec k sites x)
        ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ y) := rfl

/-- GP posterior variance `σ_n²(x) = k(x, x) - k_n(x)ᵀ (K_n + τ² I)⁻¹ k_n(x)` (`e:GP`). -/
noncomputable def gpPosteriorVar {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (τSq : ℝ) (x : α) : ℝ :=
  k x x - dotProduct (kernelCrossVec k sites x)
    ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x)

/-- Definitional unfolding of `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (τSq : ℝ) (x : α) :
    gpPosteriorVar k sites τSq x =
      k x x - dotProduct (kernelCrossVec k sites x)
        ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x) := rfl

/-- Two-point GP posterior covariance kernel
`k_n(x, x') = k(x, x') - k_n(x)ᵀ (K_n + τ² I)⁻¹ k_n(x')`. -/
noncomputable def gpPosteriorCov {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (τSq : ℝ) (x x' : α) : ℝ :=
  k x x' - dotProduct (kernelCrossVec k sites x)
    ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x')

/-- Definitional unfolding of `gpPosteriorCov`. -/
theorem gpPosteriorCov_def {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (τSq : ℝ) (x x' : α) :
    gpPosteriorCov k sites τSq x x' =
      k x x' - dotProduct (kernelCrossVec k sites x)
        ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x') := rfl

/-- Evaluating `gpPosteriorCov` on the diagonal recovers `gpPosteriorVar`. -/
@[simp, grind =]
theorem gpPosteriorCov_self {n : ℕ} (k : α → α → ℝ) (sites : Fin n → α)
    (τSq : ℝ) (x : α) :
    gpPosteriorCov k sites τSq x x = gpPosteriorVar k sites τSq x := rfl

/-- Symmetry of the two-point GP posterior covariance kernel `gpPosteriorCov` whenever `k` is a
covariance kernel and `K_n + τ² I` is positive definite. -/
theorem gpPosteriorCov_symm {n : ℕ} {k : α → α → ℝ} (hk : IsCovarianceKernel k)
    {sites : Fin n → α} {τSq : ℝ}
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x x' : α) :
    gpPosteriorCov k sites τSq x x' = gpPosteriorCov k sites τSq x' x := by
  rw [gpPosteriorCov_def, gpPosteriorCov_def, hk.symm x x']
  congr 1
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  have hinv : A⁻¹ᵀ = A⁻¹ := transpose_eq_self_of_posDef hpd.inv
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv, dotProduct_comm]

/-- The GP posterior variance is bounded above by the prior variance `k(x, x)` whenever the
nugget-regularized Gram matrix is positive definite. -/
theorem gpPosteriorVar_le_prior {n : ℕ} {k : α → α → ℝ} {sites : Fin n → α} {τSq : ℝ}
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) :
    gpPosteriorVar k sites τSq x ≤ k x x := by
  rw [gpPosteriorVar_def]
  have hnn : 0 ≤ dotProduct (kernelCrossVec k sites x)
      ((nuggetMatrix (kernelGramMatrix k sites) τSq)⁻¹ *ᵥ kernelCrossVec k sites x) := by
    simpa [star_trivial] using
      hpd.inv.posSemidef.dotProduct_mulVec_nonneg (kernelCrossVec k sites x)
  linarith

/-- The GP posterior variance is nonnegative whenever `k` is a covariance kernel, `0 ≤ τSq`, and
`K_n + τ² I` is positive definite. -/
theorem gpPosteriorVar_nonneg {n : ℕ} {k : α → α → ℝ} (hk : IsCovarianceKernel k)
    {sites : Fin n → α} {τSq : ℝ} (hτ : 0 ≤ τSq)
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) :
    0 ≤ gpPosteriorVar k sites τSq x := by
  have hbord := posSemidef_borderedKernelMatrix hk sites x
  have hdiag : (Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    have hsymm : (Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
      ext a b
      cases a <;> cases b <;> simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun u ↦ ?_⟩
    rw [star_trivial, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have h1 : (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (u ∘ Sum.inl) =
        τSq • (u ∘ Sum.inl) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    nlinarith [sq_nonneg (u (Sum.inl i))]
  let v := kernelCrossVec k sites x
  let colV : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  let rowV : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ v j
  have hsum : (Matrix.fromBlocks (nuggetMatrix (kernelGramMatrix k sites) τSq)
      colV rowV (Matrix.of fun _ _ : Fin 1 ↦ k x x)).PosSemidef := by
    have heq : Matrix.fromBlocks (nuggetMatrix (kernelGramMatrix k sites) τSq)
        colV rowV (Matrix.of fun _ _ : Fin 1 ↦ k x x) =
      Matrix.fromBlocks (kernelGramMatrix k sites) colV rowV
        (Matrix.of fun _ _ : Fin 1 ↦ k x x) +
      Matrix.fromBlocks (τSq • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.fromBlocks_add, nuggetMatrix_def, add_zero, add_zero, add_zero]
    rw [heq]
    exact hbord.add hdiag
  rw [gpPosteriorVar_def]
  exact schurComplement_nonneg_of_fromBlocks_posSemidef hpd hsum

/-- At any observed site `sites i`, the noiseless (`τSq = 0`) GP posterior variance vanishes
whenever `K_n` is positive definite. -/
theorem gpPosteriorVar_at_site_zero {n : ℕ} {k : α → α → ℝ}
    {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef) (i : Fin n) :
    gpPosteriorVar k sites 0 (sites i) = 0 := by
  rw [gpPosteriorVar_def, nuggetMatrix_zero]
  have hsymm := transpose_eq_self_of_posDef hpd
  have hcol : kernelCrossVec k sites (sites i) = (kernelGramMatrix k sites) *ᵥ Pi.single i 1 := by
    ext j
    have hij : k (sites i) (sites j) = k (sites j) (sites i) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hsymm
      simpa [Matrix.transpose_apply, kernelGramMatrix_apply] using this
    simp [kernelCrossVec_apply, Matrix.mulVec_single, kernelGramMatrix_apply, hij]
  have hinv : (kernelGramMatrix k sites)⁻¹ *ᵥ kernelCrossVec k sites (sites i) = Pi.single i 1 := by
    rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  rw [hinv, dotProduct_single, mul_one, kernelCrossVec_apply, sub_self]

/-- At any observed site `sites i`, the noiseless (`τSq = 0`) GP posterior mean interpolates `y i`
whenever `K_n` is positive definite. -/
theorem gpPosteriorMean_at_site {n : ℕ} {k : α → α → ℝ}
    {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef) (y : Fin n → ℝ) (i : Fin n) :
    gpPosteriorMean k sites y 0 (sites i) = y i := by
  rw [gpPosteriorMean_def, nuggetMatrix_zero]
  have hsymm := transpose_eq_self_of_posDef hpd
  have hcol : kernelCrossVec k sites (sites i) = (kernelGramMatrix k sites) *ᵥ Pi.single i 1 := by
    ext j
    have hij : k (sites i) (sites j) = k (sites j) (sites i) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hsymm
      simpa [Matrix.transpose_apply, kernelGramMatrix_apply] using this
    simp [kernelCrossVec_apply, Matrix.mulVec_single, kernelGramMatrix_apply, hij]
  have hinv_symm : (kernelGramMatrix k sites)⁻¹ᵀ = (kernelGramMatrix k sites)⁻¹ :=
    transpose_eq_self_of_posDef hpd.inv
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_symm, hcol,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hpd), Matrix.one_mulVec,
    single_dotProduct, one_mul]

/-- **Single-site variance comparison**: for any positive definite `K_n + τ² I` and any observed
site `sites i`, the GP posterior variance at `x` is at most the single-site conditional variance
`k(x, x) - k(x, x_i)² / (k(x_i, x_i) + τ²)`. -/
theorem gpPosteriorVar_le_single_site {n : ℕ} {k : α → α → ℝ}
    {sites : Fin n → α} {τSq : ℝ}
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) (i : Fin n) :
    gpPosteriorVar k sites τSq x ≤
      k x x - (k x (sites i)) ^ 2 / (k (sites i) (sites i) + τSq) := by
  rw [gpPosteriorVar_def]
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  set v := kernelCrossVec k sites x
  have hAii_pos : 0 < A i i := by
    have h := hpd.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) (by simp)
    simpa [star_trivial, Matrix.mulVec_single, single_dotProduct] using h
  have hAii_eq : A i i = k (sites i) (sites i) + τSq := by
    simp [A, kernelGramMatrix_apply]
  let u : Fin n → ℝ := A⁻¹ *ᵥ v
  let e : Fin n → ℝ := Pi.single i (1 : ℝ)
  let c : ℝ := v i / A i i
  have hnn : 0 ≤ (u - c • e) ⬝ᵥ (A *ᵥ (u - c • e)) := by
    simpa [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg (u - c • e)
  have hAu : A *ᵥ u = v := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  have huAv : u ⬝ᵥ v = v ⬝ᵥ (A⁻¹ *ᵥ v) := dotProduct_comm u v
  have heAe : e ⬝ᵥ (A *ᵥ e) = A i i := by
    simp [e, Matrix.mulVec_single, single_dotProduct]
  have heAv : e ⬝ᵥ v = v i := by
    simp [e, single_dotProduct]
  have huAe : u ⬝ᵥ (A *ᵥ e) = v i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_eq_self_of_posDef hpd, hAu,
      dotProduct_comm, heAv]
  have hexp : (u - c • e) ⬝ᵥ (A *ᵥ (u - c • e)) =
      v ⬝ᵥ (A⁻¹ *ᵥ v) - (v i) ^ 2 / A i i := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      hAu, huAv, huAe, heAv, heAe]
    simp only [smul_eq_mul, c]
    have hne : A i i ≠ 0 := hAii_pos.ne'
    field_simp [hne]
    ring
  rw [hexp] at hnn
  have hvi : v i = k x (sites i) := rfl
  rw [hvi, hAii_eq] at hnn
  linarith

/-- Pointwise single-site bound in the noiseless (`τSq = 0`) case. -/
theorem gpPosteriorVar_zero_le_single_site {n : ℕ} {k : α → α → ℝ}
    {sites : Fin n → α} (hpd : (kernelGramMatrix k sites).PosDef) (x : α) (i : Fin n) :
    gpPosteriorVar k sites 0 x ≤ k x x - (k x (sites i)) ^ 2 / k (sites i) (sites i) := by
  have hpd' : (nuggetMatrix (kernelGramMatrix k sites) 0).PosDef := by
    rwa [nuggetMatrix_zero]
  simpa only [add_zero] using gpPosteriorVar_le_single_site hpd' x i

/-- **Quadratic variational bound for GP posterior variance**: for any positive definite
`K_n + τ² I` and any test weight vector `w : Fin n → ℝ`, the GP posterior variance at `x` is
bounded above by `k(x, x) - 2 wᵀ k_n(x) + wᵀ (K_n + τ² I) w`. -/
theorem gpPosteriorVar_le_quadForm {n : ℕ} {k : α → α → ℝ} {sites : Fin n → α} {τSq : ℝ}
    (hpd : (nuggetMatrix (kernelGramMatrix k sites) τSq).PosDef) (x : α) (w : Fin n → ℝ) :
    gpPosteriorVar k sites τSq x ≤
      k x x - 2 * (w ⬝ᵥ kernelCrossVec k sites x) +
        (w ⬝ᵥ (nuggetMatrix (kernelGramMatrix k sites) τSq *ᵥ w)) := by
  rw [gpPosteriorVar_def]
  set A := nuggetMatrix (kernelGramMatrix k sites) τSq
  set v := kernelCrossVec k sites x
  let u : Fin n → ℝ := A⁻¹ *ᵥ v
  have hnn : 0 ≤ (u - w) ⬝ᵥ (A *ᵥ (u - w)) := by
    simpa [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hAu : A *ᵥ u = v := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  have huAv : u ⬝ᵥ v = v ⬝ᵥ (A⁻¹ *ᵥ v) := dotProduct_comm u v
  have huAw : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_eq_self_of_posDef hpd, hAu,
      dotProduct_comm]
  have hexp : (u - w) ⬝ᵥ (A *ᵥ (u - w)) =
      v ⬝ᵥ (A⁻¹ *ᵥ v) - 2 * (w ⬝ᵥ v) + w ⬝ᵥ (A *ᵥ w) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAu, huAv, huAw]
    ring
  rw [hexp] at hnn
  linarith

/-- **Sub-sequence / enlargement monotonicity**: if `sites₁` embeds into `sites₂` via an injection
`σ : Fin m ↪ Fin n` (`sites₂ ∘ σ = sites₁`) and both regularized Gram matrices are positive
definite, then `gpPosteriorVar k sites₂ τSq x ≤ gpPosteriorVar k sites₁ τSq x`. -/
theorem gpPosteriorVar_le_of_embedding {m n : ℕ} {k : α → α → ℝ}
    {sites₁ : Fin m → α} {sites₂ : Fin n → α} {τSq : ℝ}
    (σ : Fin m ↪ Fin n) (hσ : ∀ i, sites₂ (σ i) = sites₁ i)
    (hpd₁ : (nuggetMatrix (kernelGramMatrix k sites₁) τSq).PosDef)
    (hpd₂ : (nuggetMatrix (kernelGramMatrix k sites₂) τSq).PosDef) (x : α) :
    gpPosteriorVar k sites₂ τSq x ≤ gpPosteriorVar k sites₁ τSq x := by
  classical
  rw [gpPosteriorVar_def, gpPosteriorVar_def]
  set A₁ := nuggetMatrix (kernelGramMatrix k sites₁) τSq
  set A₂ := nuggetMatrix (kernelGramMatrix k sites₂) τSq
  set v₁ := kernelCrossVec k sites₁ x
  set v₂ := kernelCrossVec k sites₂ x
  let u₁ : Fin m → ℝ := A₁⁻¹ *ᵥ v₁
  let u₂ : Fin n → ℝ := A₂⁻¹ *ᵥ v₂
  let ext : Fin n → ℝ := fun j ↦ if h : ∃ i, σ i = j then u₁ h.choose else 0
  have hext_σ : ∀ i : Fin m, ext (σ i) = u₁ i := by
    intro i
    have hex : ∃ i', σ i' = σ i := ⟨i, rfl⟩
    simp only [ext, dite_eq_left, hex]
    exact congrArg u₁ (σ.injective hex.choose_spec)
  have hext_eq_sum : ∀ (f : Fin n → ℝ), ext ⬝ᵥ f = ∑ i : Fin m, u₁ i * f (σ i) := by
    intro f
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hext_σ i]
    · intro j _ hj
      have hne : ¬ ∃ i, σ i = j := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_image_of_mem σ (Finset.mem_univ i))
      simp [ext, hne]
  have hA2_ext_σ : ∀ i : Fin m, (A₂ *ᵥ ext) (σ i) = (A₁ *ᵥ u₁) i := by
    intro i
    simp only [Matrix.mulVec]
    rw [dotProduct_comm, hext_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hAij : A₂ (σ i) (σ j) = A₁ i j := by
      simp only [A₁, A₂, nuggetMatrix_apply, kernelGramMatrix_apply, hσ]
      by_cases hij : i = j
      · subst hij; simp
      · have hsne : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hsne]
    rw [hAij, mul_comm]
  have hA1u1 : A₁ *ᵥ u₁ = v₁ := by
    simp only [u₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd₁),
      Matrix.one_mulVec]
  have hA2u2 : A₂ *ᵥ u₂ = v₂ := by
    simp only [u₂, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd₂),
      Matrix.one_mulVec]
  have hext_v2 : ext ⬝ᵥ v₂ = v₁ ⬝ᵥ u₁ := by
    rw [hext_eq_sum]
    simp only [dotProduct, v₁, v₂, kernelCrossVec_apply, hσ, mul_comm]
  have hext_A2_ext : ext ⬝ᵥ (A₂ *ᵥ ext) = v₁ ⬝ᵥ u₁ := by
    rw [hext_eq_sum]
    simp only [hA2_ext_σ, hA1u1, dotProduct, mul_comm]
  have hu2_A2_ext : u₂ ⬝ᵥ (A₂ *ᵥ ext) = v₁ ⬝ᵥ u₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_eq_self_of_posDef hpd₂,
      hA2u2, dotProduct_comm, hext_v2]
  have hnn : 0 ≤ (u₂ - ext) ⬝ᵥ (A₂ *ᵥ (u₂ - ext)) := by
    simpa [star_trivial] using hpd₂.posSemidef.dotProduct_mulVec_nonneg (u₂ - ext)
  have hexp : (u₂ - ext) ⬝ᵥ (A₂ *ᵥ (u₂ - ext)) = v₂ ⬝ᵥ u₂ - v₁ ⬝ᵥ u₁ := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hA2u2, dotProduct_comm u₂ v₂, hu2_A2_ext, hext_v2, hext_A2_ext]
    ring
  rw [hexp] at hnn
  linarith

/-- If both `K_n` on `sites` and `K_{n+1}` on `Fin.snoc sites x` are positive definite, then the
noiseless GP posterior variance `gpPosteriorVar k sites 0 x` is strictly positive. -/
theorem gpPosteriorVar_pos_of_posDef_snoc {n : ℕ} {k : α → α → ℝ}
    {sites : Fin n → α} {x : α}
    (hpd : (kernelGramMatrix k sites).PosDef)
    (hpd_ext : (kernelGramMatrix k (Fin.snoc sites x)).PosDef) :
    0 < gpPosteriorVar k sites 0 x := by
  set K := kernelGramMatrix k sites
  set v := kernelCrossVec k sites x
  set u : Fin n → ℝ := K⁻¹ *ᵥ v
  let w : Fin (n + 1) → ℝ := Fin.snoc (-u) 1
  have hw_ne : w ≠ 0 := fun h ↦ by
    have hlast := congrFun h (Fin.last n)
    simp [w] at hlast
  have hpos := hpd_ext.dotProduct_mulVec_pos hw_ne
  have hsymm_ext := transpose_eq_self_of_posDef hpd_ext
  have hKu : K *ᵥ u = v := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpd),
      Matrix.one_mulVec]
  have hcast : ∀ i : Fin n,
      (kernelGramMatrix k (Fin.snoc sites x) *ᵥ w) i.castSucc = 0 := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, kernelGramMatrix_apply, w,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, mul_neg, mul_one]
    have hkx : k (sites i) x = v i := by
      have h := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M (Fin.last n) i.castSucc)
        hsymm_ext
      simpa [Matrix.transpose_apply, kernelGramMatrix_apply, v] using h
    have hsum : (∑ j : Fin n, -(k (sites i) (sites j) * u j)) = -(K *ᵥ u) i := by
      simp [K, Matrix.mulVec, dotProduct]
    rw [hsum, hKu, hkx, neg_add_cancel]
  have hlast : (kernelGramMatrix k (Fin.snoc sites x) *ᵥ w) (Fin.last n) =
      gpPosteriorVar k sites 0 x := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, kernelGramMatrix_apply, w,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, mul_neg, mul_one, gpPosteriorVar_def,
      nuggetMatrix_zero]
    have hsum : (∑ j : Fin n, -(k x (sites j) * u j)) = -(v ⬝ᵥ u) := by
      simp [v, dotProduct]
    rw [hsum]
    dsimp [v, u, K, Matrix.mulVec, dotProduct]
    ring
  simpa [star_trivial, dotProduct, Fin.sum_univ_castSucc, w, hcast, hlast] using hpos

end GPPosterior

end Papers.arxiv_2310_15788
