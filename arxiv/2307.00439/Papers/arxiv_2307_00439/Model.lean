module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Yifei Lou, Fredrick Park, Jack
   Xin, "Weighted Anisotropic-Isotropic Total Variation for Poisson Denoising", arXiv:2307.00439
   (v1), https://arxiv.org/abs/2307.00439v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.L1MinusL2.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variational AITV Model for Poisson Image Denoising

Formalization of the finite-dimensional image and discrete gradient spaces, mixed gradient
norms, periodic discrete gradient operator, Poisson maximum a posteriori (MAP) negative
log-likelihood and generalized Kullback–Leibler divergence, weighted anisotropic–isotropic total
variation (AITV) regularizer, and constrained ADMM reformulation from Sections 1 and 2.1 of
Bui, Lou, Park, and Xin, *Weighted Anisotropic -- Isotropic Total Variation for Poisson Denoising*
(`arXiv:2307.00439v1`).

## Main declarations

- `Image2D`, `Grad2D`, `grad2D_inner_eq`, `grad2D_norm_sq_eq`, `gradPixel`, `norm_gradPixel_sq`:
  Euclidean $M \times N$ image space $X = \mathbb{R}^{M \times N}$ and product gradient space
  $Y = X \times X$ equipped with the $\ell_2$ inner product and pixelwise gradient vectors.
- `gradL1Norm`, `gradL2Norm`, `gradL21Norm`, `gradL2Norm_le_gradL21Norm`,
  `gradL21Norm_le_gradL1Norm`, `gradL1Norm_le_sqrt_two_mul_gradL21Norm`,
  `gradL21Norm_le_sqrt_mul_gradL2Norm`: mixed $\|\cdot\|_1$, $\|\cdot\|_2$, and $\|\cdot\|_{2,1}$
  norms on $Y$ and their sharp comparison inequalities.
- `diffX`, `diffY`, `grad2D`, `grad2D_eq_zero_iff_const`, `not_surjective_grad2D`,
  `exists_nonGradient_witness_of_two_le`: periodic horizontal/vertical finite-difference operators
  and discrete gradient $\nabla : X \to Y$, kernel characterization by constant images, and
  non-surjectivity of $\nabla$.
- `poissonPMF`, `poissonPMF_nonneg`, `tsum_poissonPMF_eq_one`, `poissonNegLogLik`,
  `neg_log_prod_poissonPMF_eq`, `poissonNegLogLik_sub_eq_klDiv`, `klDiv_term_nonneg`,
  `convexOn_poissonNegLogLik`, `strictConvexOn_poissonNegLogLik`: Poisson distribution, MAP
  negative log-likelihood identity, generalized KL / Bregman divergence nonnegativity, and
  convexity / strict convexity on positive images.
- `aitvReg`, `aitvReg_eq_sum_l1SubL2`, `aitvReg_nonneg`, `aitvReg_eq_zero_iff`,
  `isotropicTVPoissonObj`, `aitvPoissonObj`, `IsPositiveImage`, `IsPoissonDomain`,
  `constrainedAitvObj`, `isMinOn_aitvPoissonObj_iff_constrained`: AITV regularizer, isotropic TV
  and AITV Poisson denoising objectives, and exact global-minimizer equivalence with the
  variable-splitting constrained problem.

## Source correspondence

Corresponds to `ICASSP.tex`:
- Section 1 (Introduction): Poisson PMF, MAP likelihood, and isotropic TV Poisson model.
- Section 2.1 (Model Formulation): spaces $X$ and $Y$, inner product and mixed norms on $Y$,
  periodic discrete gradient $\nabla$, AITV penalty $\|\nabla u\|_1 - \alpha \|\nabla u\|_{2,1}$,
  and the unconstrained AITV Poisson denoising problem.
- Section 2.2 (opening split and surjectivity remark): constrained reformulation with auxiliary
  variables $(v, w)$ and non-surjectivity of $\nabla$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Nat

namespace Papers.arxiv_2307_00439

/-! ### 1. Image space `Image2D` and discrete gradient space `Grad2D` -/

section Spaces

/-- The Euclidean space $X = \mathbb{R}^{M \times N}$ of $M \times N$ real-valued images equipped
with the standard $\ell_2$ inner product and norm. -/
abbrev Image2D (M N : ℕ) : Type := EuclideanSpace ℝ (Fin M × Fin N)

/-- The discrete gradient space $Y = X \times X$ equipped with the product $\ell_2$ inner product
and norm. -/
abbrev Grad2D (M N : ℕ) : Type := WithLp 2 (Image2D M N × Image2D M N)

/-- Inner product decomposition on `Grad2D M N`:
$\langle p, q \rangle = \langle p_1, q_1 \rangle_X + \langle p_2, q_2 \rangle_X$. -/
theorem grad2D_inner_eq {M N : ℕ} (p q : Grad2D M N) :
    ⟪p, q⟫_ℝ = ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ :=
  WithLp.prod_inner_apply p q

/-- Squared Euclidean norm decomposition on `Grad2D M N`:
$\|p\|_2^2 = \|p_1\|_2^2 + \|p_2\|_2^2$. -/
theorem grad2D_norm_sq_eq {M N : ℕ} (p : Grad2D M N) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

/-- Two-dimensional gradient vector $p_{i,j} = ((p_1)_{i,j}, (p_2)_{i,j}) \in \mathbb{R}^2$ at
pixel $(i, j)$. -/
noncomputable def gradPixel {M N : ℕ} (p : Grad2D M N) (i : Fin M) (j : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[p.fst (i, j), p.snd (i, j)]

/-- Definitional unfolding of `gradPixel`. -/
theorem gradPixel_def {M N : ℕ} (p : Grad2D M N) (i : Fin M) (j : Fin N) :
    gradPixel p i j = !₂[p.fst (i, j), p.snd (i, j)] := rfl

/-- Coordinate evaluation of `gradPixel`. -/
@[simp, grind =]
theorem gradPixel_apply {M N : ℕ} (p : Grad2D M N) (i : Fin M) (j : Fin N) (k : Fin 2) :
    gradPixel p i j k = ![p.fst (i, j), p.snd (i, j)] k := rfl

/-- Vanishing characterization for `gradPixel`. -/
@[simp, grind =]
theorem gradPixel_eq_zero_iff {M N : ℕ} (p : Grad2D M N) (i : Fin M) (j : Fin N) :
    gradPixel p i j = 0 ↔ p.fst (i, j) = 0 ∧ p.snd (i, j) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [gradPixel_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply] at h0 h1
    exact ⟨h0, h1⟩
  · ext k
    fin_cases k <;> simp [h1, h2]

/-- Squared Euclidean norm of the pixelwise gradient vector `gradPixel p i j`. -/
theorem norm_gradPixel_sq {M N : ℕ} (p : Grad2D M N) (i : Fin M) (j : Fin N) :
    ‖gradPixel p i j‖ ^ 2 = p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

end Spaces

/-! ### 2. Mixed norms on `Grad2D` and comparison inequalities -/

section MixedNorms

/-- Anisotropic $\ell_1$ norm $\|p\|_1 = \sum_{i,j} (|(p_1)_{i,j}| + |(p_2)_{i,j}|)$ on
`Grad2D M N`. -/
noncomputable def gradL1Norm {M N : ℕ} (p : Grad2D M N) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, (|p.fst (i, j)| + |p.snd (i, j)|)

/-- Definitional unfolding of `gradL1Norm`. -/
theorem gradL1Norm_def {M N : ℕ} (p : Grad2D M N) :
    gradL1Norm p = ∑ i : Fin M, ∑ j : Fin N, (|p.fst (i, j)| + |p.snd (i, j)|) := rfl

/-- Expression of `gradL1Norm` as the sum of pixelwise $\ell_1$ norms. -/
theorem gradL1Norm_eq_sum_l1Norm {M N : ℕ} (p : Grad2D M N) :
    gradL1Norm p = ∑ i : Fin M, ∑ j : Fin N, EuclideanSpace.l1Norm (gradPixel p i j) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]

/-- Nonnegativity of `gradL1Norm`. -/
theorem gradL1Norm_nonneg {M N : ℕ} (p : Grad2D M N) : 0 ≤ gradL1Norm p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Evaluation of `gradL1Norm` at `0`. -/
@[simp, grind =]
theorem gradL1Norm_zero {M N : ℕ} : gradL1Norm (0 : Grad2D M N) = 0 := by
  simp [gradL1Norm_def]

/-- Even symmetry of `gradL1Norm` under negation. -/
@[simp, grind =]
theorem gradL1Norm_neg {M N : ℕ} (p : Grad2D M N) : gradL1Norm (-p) = gradL1Norm p := by
  simp [gradL1Norm_def]

/-- Global Euclidean $\ell_2$ norm $\|p\|_2$ on `Grad2D M N`. -/
noncomputable def gradL2Norm {M N : ℕ} (p : Grad2D M N) : ℝ := ‖p‖

/-- Definitional unfolding of `gradL2Norm`. -/
theorem gradL2Norm_def {M N : ℕ} (p : Grad2D M N) : gradL2Norm p = ‖p‖ := rfl

/-- Nonnegativity of `gradL2Norm`. -/
theorem gradL2Norm_nonneg {M N : ℕ} (p : Grad2D M N) : 0 ≤ gradL2Norm p :=
  norm_nonneg p

/-- Evaluation of `gradL2Norm` at `0`. -/
@[simp, grind =]
theorem gradL2Norm_zero {M N : ℕ} : gradL2Norm (0 : Grad2D M N) = 0 := by
  simp [gradL2Norm_def]

/-- Even symmetry of `gradL2Norm` under negation. -/
@[simp, grind =]
theorem gradL2Norm_neg {M N : ℕ} (p : Grad2D M N) : gradL2Norm (-p) = gradL2Norm p := by
  simp [gradL2Norm_def]

/-- Coordinate square-root formula for `gradL2Norm`:
$\|p\|_2 = \sqrt{\sum_{i,j} ((p_1)_{i,j}^2 + (p_2)_{i,j}^2)}$. -/
theorem gradL2Norm_eq_sqrt {M N : ℕ} (p : Grad2D M N) :
    gradL2Norm p =
      Real.sqrt (∑ i : Fin M, ∑ j : Fin N, (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2)) := by
  rw [gradL2Norm_def, ← Real.sqrt_sq (norm_nonneg p), grad2D_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm

/-- Isotropic $\ell_{2,1}$ mixed norm
$\|p\|_{2,1} = \sum_{i,j} \sqrt{(p_1)_{i,j}^2 + (p_2)_{i,j}^2}$ on `Grad2D M N`. -/
noncomputable def gradL21Norm {M N : ℕ} (p : Grad2D M N) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin N, Real.sqrt (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2)

/-- Definitional unfolding of `gradL21Norm`. -/
theorem gradL21Norm_def {M N : ℕ} (p : Grad2D M N) :
    gradL21Norm p =
      ∑ i : Fin M, ∑ j : Fin N, Real.sqrt (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2) := rfl

/-- Expression of `gradL21Norm` as the sum of pixelwise Euclidean norms. -/
theorem gradL21Norm_eq_sum_norm {M N : ℕ} (p : Grad2D M N) :
    gradL21Norm p = ∑ i : Fin M, ∑ j : Fin N, ‖gradPixel p i j‖ := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (gradPixel p i j)), norm_gradPixel_sq]

/-- Nonnegativity of `gradL21Norm`. -/
theorem gradL21Norm_nonneg {M N : ℕ} (p : Grad2D M N) : 0 ≤ gradL21Norm p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Evaluation of `gradL21Norm` at `0`. -/
@[simp, grind =]
theorem gradL21Norm_zero {M N : ℕ} : gradL21Norm (0 : Grad2D M N) = 0 := by
  simp [gradL21Norm_def]

/-- Even symmetry of `gradL21Norm` under negation. -/
@[simp, grind =]
theorem gradL21Norm_neg {M N : ℕ} (p : Grad2D M N) : gradL21Norm (-p) = gradL21Norm p := by
  simp [gradL21Norm_def]

/-- Domination of the global $\ell_2$ norm by the $\ell_{2,1}$ norm: $\|p\|_2 \le \|p\|_{2,1}$. -/
theorem gradL2Norm_le_gradL21Norm {M N : ℕ} (p : Grad2D M N) :
    gradL2Norm p ≤ gradL21Norm p := by
  rw [← sq_le_sq₀ (gradL2Norm_nonneg p) (gradL21Norm_nonneg p), gradL2Norm_eq_sqrt,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    gradL21Norm_eq_sum_norm]
  have hsq : ∑ i : Fin M, ∑ j : Fin N, (p.fst (i, j) ^ 2 + p.snd (i, j) ^ 2) =
      ∑ x : Fin M × Fin N, ‖gradPixel p x.1 x.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      (norm_gradPixel_sq p i j).symm
  have hsum : ∑ i : Fin M, ∑ j : Fin N, ‖gradPixel p i j‖ =
      ∑ x : Fin M × Fin N, ‖gradPixel p x.1 x.2‖ :=
    (Fintype.sum_prod_type fun x : Fin M × Fin N ↦ ‖gradPixel p x.1 x.2‖).symm
  rw [hsq, hsum]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- Domination of the $\ell_{2,1}$ norm by the anisotropic $\ell_1$ norm:
$\|p\|_{2,1} \le \|p\|_1$. -/
theorem gradL21Norm_le_gradL1Norm {M N : ℕ} (p : Grad2D M N) :
    gradL21Norm p ≤ gradL1Norm p := by
  rw [gradL21Norm_eq_sum_norm, gradL1Norm_eq_sum_l1Norm]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    EuclideanSpace.norm_le_l1Norm (gradPixel p i j)

/-- Pixelwise $\sqrt{2}$ equivalence between $\ell_1$ and $\ell_{2,1}$ norms:
$\|p\|_1 \le \sqrt{2} \|p\|_{2,1}$. -/
theorem gradL1Norm_le_sqrt_two_mul_gradL21Norm {M N : ℕ} (p : Grad2D M N) :
    gradL1Norm p ≤ Real.sqrt 2 * gradL21Norm p := by
  rw [gradL1Norm_eq_sum_l1Norm, gradL21Norm_eq_sum_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm (gradPixel p i j)

/-- Global Cauchy–Schwarz bound between $\ell_{2,1}$ and $\ell_2$ norms:
$\|p\|_{2,1} \le \sqrt{M N} \|p\|_2$. -/
theorem gradL21Norm_le_sqrt_mul_gradL2Norm {M N : ℕ} (p : Grad2D M N) :
    gradL21Norm p ≤ Real.sqrt (M * N) * gradL2Norm p := by
  rw [gradL21Norm_eq_sum_norm,
    (Fintype.sum_prod_type fun x : Fin M × Fin N ↦ ‖gradPixel p x.1 x.2‖).symm]
  have h1 : ∑ x : Fin M × Fin N, ‖gradPixel p x.1 x.2‖ =
      ∑ x : Fin M × Fin N, (1 : ℝ) * ‖gradPixel p x.1 x.2‖ := by
    simp
  rw [h1]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin M × Fin N))
    (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖gradPixel p x.1 x.2‖)
  have hcard : ∑ _x : Fin M × Fin N, (1 : ℝ) ^ 2 = (M * N : ℕ) := by
    simp [Fintype.card_prod]
  have hnorm2 : Real.sqrt (∑ x : Fin M × Fin N, ‖gradPixel p x.1 x.2‖ ^ 2) = gradL2Norm p := by
    rw [gradL2Norm_eq_sqrt, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      norm_gradPixel_sq p i j
  simpa [hcard, hnorm2] using hcs

end MixedNorms

/-! ### 3. Periodic discrete gradient operators -/

section DiscreteGradient

/-- Periodic horizontal forward finite-difference operator
$(\nabla_x u)_{i,j} = u_{i, j + 1 \bmod N} - u_{i,j}$ on `Image2D M N`. -/
noncomputable def diffX {M N : ℕ} [NeZero N] : Image2D M N →L[ℝ] Image2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ u (p.1, p.2 + 1) - u p
      map_add' := fun u v ↦ by ext p; simp; ring
      map_smul' := fun c u ↦ by ext p; simp; ring }

/-- Coordinate evaluation of `diffX`. -/
@[simp, grind =]
theorem diffX_apply {M N : ℕ} [NeZero N] (u : Image2D M N) (i : Fin M) (j : Fin N) :
    (diffX u) (i, j) = u (i, j + 1) - u (i, j) := rfl

/-- Periodic vertical forward finite-difference operator
$(\nabla_y u)_{i,j} = u_{i + 1 \bmod M, j} - u_{i,j}$ on `Image2D M N`. -/
noncomputable def diffY {M N : ℕ} [NeZero M] : Image2D M N →L[ℝ] Image2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun p : Fin M × Fin N ↦ u (p.1 + 1, p.2) - u p
      map_add' := fun u v ↦ by ext p; simp; ring
      map_smul' := fun c u ↦ by ext p; simp; ring }

/-- Coordinate evaluation of `diffY`. -/
@[simp, grind =]
theorem diffY_apply {M N : ℕ} [NeZero M] (u : Image2D M N) (i : Fin M) (j : Fin N) :
    (diffY u) (i, j) = u (i + 1, j) - u (i, j) := rfl

/-- Periodic discrete gradient operator $\nabla u = (\nabla_x u, \nabla_y u)$ mapping
`Image2D M N` continuously and linearly into `Grad2D M N`. -/
noncomputable def grad2D {M N : ℕ} [NeZero M] [NeZero N] : Image2D M N →L[ℝ] Grad2D M N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (diffX u, diffY u)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        ext p <;> simp
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective 2
        ext p <;> simp }

/-- Evaluation of `grad2D`. -/
theorem grad2D_apply {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    grad2D u = WithLp.toLp 2 (diffX u, diffY u) := rfl

/-- First component of `grad2D u`. -/
@[simp, grind =]
theorem grad2D_fst {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    (grad2D u).fst = diffX u := rfl

/-- Second component of `grad2D u`. -/
@[simp, grind =]
theorem grad2D_snd {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    (grad2D u).snd = diffY u := rfl

/-- Kernel characterization of `grad2D`: $\nabla u = 0$ if and only if $u$ is constant across all
pixels. -/
theorem grad2D_eq_zero_iff_const {M N : ℕ} [NeZero M] [NeZero N] (u : Image2D M N) :
    grad2D u = 0 ↔ ∃ c : ℝ, ∀ p : Fin M × Fin N, u p = c := by
  refine ⟨fun h ↦ ⟨u (0, 0), fun p ↦ ?_⟩, ?_⟩
  · have hX : ∀ (i : Fin M) (j : Fin N), u (i, j + 1) = u (i, j) := by
      intro i j
      have hx0 : (diffX u) (i, j) = 0 := by
        simpa using congrArg (fun q : Grad2D M N ↦ q.fst (i, j)) h
      rw [diffX_apply] at hx0
      exact sub_eq_zero.mp hx0
    have hY : ∀ (i : Fin M) (j : Fin N), u (i + 1, j) = u (i, j) := by
      intro i j
      have hy0 : (diffY u) (i, j) = 0 := by
        simpa using congrArg (fun q : Grad2D M N ↦ q.snd (i, j)) h
      rw [diffY_apply] at hy0
      exact sub_eq_zero.mp hy0
    have hrow : ∀ (k : ℕ) (hk : k < M) (j : Fin N), u (⟨k, hk⟩, j) = u (0, j) := by
      intro k
      induction k with
      | zero => intro hk j; rfl
      | succ k ih =>
        intro hk j
        have hk' : k < M := Nat.lt_of_succ_lt hk
        have hsucc : (⟨k + 1, hk⟩ : Fin M) = ⟨k, hk'⟩ + 1 := by
          ext
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < M),
            Nat.mod_eq_of_lt hk]
        rw [hsucc]
        exact (hY ⟨k, hk'⟩ j).trans (ih hk' j)
    have hcol : ∀ (l : ℕ) (hl : l < N), u (0, ⟨l, hl⟩) = u (0, 0) := by
      intro l
      induction l with
      | zero => intro hl; rfl
      | succ l ih =>
        intro hl
        have hl' : l < N := Nat.lt_of_succ_lt hl
        have hsucc : (⟨l + 1, hl⟩ : Fin N) = ⟨l, hl'⟩ + 1 := by
          ext
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N),
            Nat.mod_eq_of_lt hl]
        rw [hsucc]
        exact (hX 0 ⟨l, hl'⟩).trans (ih hl')
    rcases p with ⟨i, j⟩
    calc u (i, j)
        = u (⟨i.val, i.isLt⟩, j) := rfl
      _ = u (0, j) := hrow i.val i.isLt j
      _ = u (0, ⟨j.val, j.isLt⟩) := rfl
      _ = u (0, 0) := hcol j.val j.isLt
  · rintro ⟨c, hc⟩
    apply WithLp.ofLp_injective 2
    ext ⟨i, j⟩
    · simp [hc (i, j + 1), hc (i, j)]
    · simp [hc (i + 1, j), hc (i, j)]

/-- Row-wise periodic telescoping identity: the horizontal differences of any image sum to $0$
along each row. -/
theorem sum_diffX_row_eq_zero {M N : ℕ} [NeZero N] (u : Image2D M N) (i : Fin M) :
    ∑ j : Fin N, (diffX u) (i, j) = 0 := by
  simp_rw [diffX_apply, Finset.sum_sub_distrib]
  have hshift : ∑ j : Fin N, u (i, j + 1) = ∑ j : Fin N, u (i, j) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl
  rw [hshift, sub_self]

/-- Non-surjectivity of `grad2D` for all nonzero image dimensions $M, N \ge 1$, proved by
comparing finite-dimensional vector-space ranks: $\dim Y = 2MN > MN = \dim X$. -/
theorem not_surjective_grad2D (M N : ℕ) [NeZero M] [NeZero N] :
    ¬ Function.Surjective (grad2D (M := M) (N := N)) := by
  intro hsurj
  have hrange : LinearMap.range (grad2D (M := M) (N := N)).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank ℝ (Grad2D M N) ≤ Module.finrank ℝ (Image2D M N) := by
    calc Module.finrank ℝ (Grad2D M N)
        = Module.finrank ℝ (⊤ : Submodule ℝ (Grad2D M N)) := (finrank_top ℝ (Grad2D M N)).symm
      _ = Module.finrank ℝ (LinearMap.range (grad2D (M := M) (N := N)).toLinearMap) := by
          rw [hrange]
      _ ≤ Module.finrank ℝ (Image2D M N) :=
          LinearMap.finrank_range_le (grad2D (M := M) (N := N)).toLinearMap
  have hdimX : Module.finrank ℝ (Image2D M N) = M * N := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdimY : Module.finrank ℝ (Grad2D M N) = M * N + M * N := by
    rw [(WithLp.linearEquiv 2 ℝ (Image2D M N × Image2D M N)).finrank_eq,
      Module.finrank_prod, hdimX]
  have hpos : 0 < M * N := Nat.mul_pos (NeZero.pos M) (NeZero.pos N)
  omega

/-- Explicit non-gradient witness in `Grad2D M N` when `2 ≤ N`: a gradient field supported on
a single horizontal edge `(0, 0)` has row sum `1 ≠ 0` and therefore does not lie in the range
of `grad2D`. -/
theorem exists_nonGradient_witness_of_two_le (M N : ℕ) [NeZero M] [NeZero N] (hN : 2 ≤ N) :
    ∃ p : Grad2D M N, p.fst (0, 0) = 1 ∧ p.fst (0, 1) = 0 ∧ p.snd = 0 ∧
      ∀ u : Image2D M N, grad2D u ≠ p := by
  let e : Image2D M N := EuclideanSpace.single ((0 : Fin M), (0 : Fin N)) (1 : ℝ)
  let p : Grad2D M N := WithLp.toLp 2 (e, 0)
  have hne01 : ((0 : Fin M), (1 : Fin N)) ≠ ((0 : Fin M), (0 : Fin N)) := by
    intro h
    have hfin : (1 : Fin N) = 0 := (Prod.ext_iff.mp h).2
    have hval : (1 : Fin N).val = (0 : Fin N).val := congrArg Fin.val hfin
    rw [Fin.val_zero, Fin.val_one'] at hval
    have hmod : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  refine ⟨p, ?_, ?_, rfl, fun u hu ↦ ?_⟩
  · simp [p, e]
  · simp [p, e, hne01]
  · have hsum0 : ∑ j : Fin N, (diffX u) (0, j) = 0 := sum_diffX_row_eq_zero u 0
    have hfst : diffX u = e := congrArg WithLp.fst hu
    have hsum1 : ∑ j : Fin N, e (0, j) = 1 := by
      rw [Fintype.sum_eq_single (0 : Fin N)]
      · simp [e]
      · intro j hj
        have hpair : ((0 : Fin M), j) ≠ ((0 : Fin M), (0 : Fin N)) :=
          fun h ↦ hj (Prod.ext_iff.mp h).2
        simp [e, hpair]
    rw [hfst, hsum1] at hsum0
    exact one_ne_zero hsum0

end DiscreteGradient

/-! ### 4. Poisson likelihood, KL divergence, and AITV variational models -/

section PoissonAndAITV

/-- Poisson probability mass function $\mathbb{P}_\mu(n) = e^{-\mu} \mu^n / n!$ for mean
$\mu \in \mathbb{R}$ and count $n \in \mathbb{N}$. -/
noncomputable def poissonPMF (μ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ n / (n ! : ℝ)

/-- Definitional unfolding of `poissonPMF`. -/
theorem poissonPMF_def (μ : ℝ) (n : ℕ) :
    poissonPMF μ n = Real.exp (-μ) * μ ^ n / (n ! : ℝ) := rfl

/-- Nonnegativity of `poissonPMF μ n` for $\mu \ge 0$. -/
theorem poissonPMF_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) : 0 ≤ poissonPMF μ n := by
  rw [poissonPMF_def]
  positivity

/-- Strict positivity of `poissonPMF μ n` for $\mu > 0$. -/
theorem poissonPMF_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 < poissonPMF μ n := by
  rw [poissonPMF_def]
  positivity

/-- Normalization of the Poisson distribution: $\sum_{n=0}^{\infty} \mathbb{P}_\mu(n) = 1$ for
every $\mu \ge 0$. -/
theorem tsum_poissonPMF_eq_one {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑' n : ℕ, poissonPMF μ n = 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure ⟨μ, hμ⟩
  change HasSum (poissonPMF μ) 1 at h
  exact h.tsum_eq

/-- Poisson data-fidelity negative log-likelihood functional
$\sum_{p} (u_p - f_p \log u_p)$ on `Image2D M N`. -/
noncomputable def poissonNegLogLik {M N : ℕ} (f u : Image2D M N) : ℝ :=
  ∑ p : Fin M × Fin N, (u p - f p * Real.log (u p))

/-- Definitional unfolding of `poissonNegLogLik`. -/
theorem poissonNegLogLik_def {M N : ℕ} (f u : Image2D M N) :
    poissonNegLogLik f u = ∑ p : Fin M × Fin N, (u p - f p * Real.log (u p)) := rfl

/-- MAP negative-log-likelihood identity: for integer photon-count data $f : \mathrm{Fin}\, M
\times \mathrm{Fin}\, N \to \mathbb{N}$ and positive intensity $u > 0$,
$-\log \prod_p \mathbb{P}_{u_p}(f_p) = \mathrm{poissonNegLogLik}(f, u) + \sum_p \log(f_p!)$. -/
theorem neg_log_prod_poissonPMF_eq {M N : ℕ} (f : Fin M × Fin N → ℕ)
    {u : Image2D M N} (hu : ∀ p : Fin M × Fin N, 0 < u p) :
    -Real.log (∏ p : Fin M × Fin N, poissonPMF (u p) (f p)) =
      poissonNegLogLik (WithLp.toLp 2 fun p ↦ (f p : ℝ)) u +
        ∑ p : Fin M × Fin N, Real.log ((f p)! : ℝ) := by
  have hne : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin N)),
      poissonPMF (u p) (f p) ≠ 0 :=
    fun p _ ↦ (poissonPMF_pos (hu p) (f p)).ne'
  rw [Real.log_prod hne, ← Finset.sum_neg_distrib, poissonNegLogLik_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp_ne : Real.exp (-u p) ≠ 0 := Real.exp_ne_zero (-u p)
  have hpow_ne : u p ^ f p ≠ 0 := pow_ne_zero (f p) (hu p).ne'
  have hfac_pos : (0 : ℝ) < ((f p)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (f p))
  rw [poissonPMF_def, Real.log_div (mul_ne_zero hexp_ne hpow_ne) hfac_pos.ne',
    Real.log_mul hexp_ne hpow_ne, Real.log_exp, Real.log_pow]
  change -( -u p + (f p : ℝ) * Real.log (u p) - Real.log ((f p)! : ℝ) ) =
    u p - (f p : ℝ) * Real.log (u p) + Real.log ((f p)! : ℝ)
  ring

/-- Nonnegativity of the scalar generalized Kullback–Leibler (Bregman) divergence term
$x - y - y \log(x / y) \ge 0$ for $y \ge 0$ and $x > 0$. -/
theorem klDiv_term_nonneg {y x : ℝ} (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ x - y - y * Real.log (x / y) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [hx.le]
  · have hlog : Real.log (x / y) ≤ x / y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx hypos)
    have hmul : y * Real.log (x / y) ≤ y * (x / y - 1) :=
      mul_le_mul_of_nonneg_left hlog hypos.le
    have hyx : y * (x / y - 1) = x - y := by
      field_simp [hypos.ne']
    linarith

/-- Characterization of equality in the scalar generalized KL divergence term for $y \ge 0$
and $x > 0$: $x - y - y \log(x / y) = 0$ if and only if $x = y$. -/
theorem klDiv_term_eq_zero_iff {y x : ℝ} (hy : 0 ≤ y) (hx : 0 < x) :
    x - y - y * Real.log (x / y) = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; by_cases hx0 : x = 0 <;> simp [hx0]⟩
  rcases eq_or_lt_of_le hy with rfl | hypos
  · linarith [show x - 0 - 0 * Real.log (x / 0) = x by simp]
  · by_contra hxy
    have hdiv_pos : 0 < x / y := div_pos hx hypos
    have hdiv_ne : x / y ≠ 1 := fun h1 ↦ hxy ((div_eq_one_iff_eq hypos.ne').mp h1)
    have hlog_ne : Real.log (x / y) ≠ 0 := by
      intro h0
      have hexp := congrArg Real.exp h0
      rw [Real.exp_log hdiv_pos, Real.exp_zero] at hexp
      exact hdiv_ne hexp
    have hlt : Real.log (x / y) < x / y - 1 := by
      linarith [Real.add_one_lt_exp hlog_ne, Real.exp_log hdiv_pos]
    have hmul : y * Real.log (x / y) < y * (x / y - 1) :=
      mul_lt_mul_of_pos_left hlt hypos
    have hyx : y * (x / y - 1) = x - y := by
      field_simp [hypos.ne']
    linarith

/-- Generalized Kullback–Leibler (Bregman) identity for `poissonNegLogLik`: for $f \ge 0$ and
$u > 0$, $\mathrm{poissonNegLogLik}(f, u) - \mathrm{poissonNegLogLik}(f, f)$ equals
$\sum_p (u_p - f_p - f_p \log(u_p / f_p))$. -/
theorem poissonNegLogLik_sub_eq_klDiv {M N : ℕ} {f u : Image2D M N}
    (hf : ∀ p : Fin M × Fin N, 0 ≤ f p) (hu : ∀ p : Fin M × Fin N, 0 < u p) :
    poissonNegLogLik f u - poissonNegLogLik f f =
      ∑ p : Fin M × Fin N, (u p - f p - f p * Real.log (u p / f p)) := by
  rw [poissonNegLogLik_def, poissonNegLogLik_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases eq_or_lt_of_le (hf p) with hfp0 | hfp_pos
  · simp [← hfp0]
  · rw [Real.log_div (hu p).ne' hfp_pos.ne']
    ring

/-- Nonnegativity of the image-wide generalized KL divergence
$\sum_p (u_p - f_p - f_p \log(u_p / f_p))$ for $f \ge 0$ and $u > 0$. -/
theorem klDiv_nonneg {M N : ℕ} {f u : Image2D M N}
    (hf : ∀ p : Fin M × Fin N, 0 ≤ f p) (hu : ∀ p : Fin M × Fin N, 0 < u p) :
    0 ≤ ∑ p : Fin M × Fin N, (u p - f p - f p * Real.log (u p / f p)) :=
  Finset.sum_nonneg fun p _ ↦ klDiv_term_nonneg (hf p) (hu p)

/-- Global optimality of $u = f$ for `poissonNegLogLik f` on positive images when $f \ge 0$. -/
theorem poissonNegLogLik_self_le {M N : ℕ} {f u : Image2D M N}
    (hf : ∀ p : Fin M × Fin N, 0 ≤ f p) (hu : ∀ p : Fin M × Fin N, 0 < u p) :
    poissonNegLogLik f f ≤ poissonNegLogLik f u := by
  have hnonneg : 0 ≤ poissonNegLogLik f u - poissonNegLogLik f f := by
    rw [poissonNegLogLik_sub_eq_klDiv hf hu]
    exact klDiv_nonneg hf hu
  linarith

/-- Convexity of `poissonNegLogLik f` on positive images `{u | ∀ p, 0 < u p}` whenever
`∀ p, 0 ≤ f p`. -/
theorem convexOn_poissonNegLogLik {M N : ℕ} {f : Image2D M N}
    (hf : ∀ p : Fin M × Fin N, 0 ≤ f p) :
    ConvexOn ℝ {u : Image2D M N | ∀ p, 0 < u p} (poissonNegLogLik f) := by
  have hconv_set : Convex ℝ {u : Image2D M N | ∀ p, 0 < u p} := by
    intro u hu v hv a b ha hb hab p
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa using hv p
    · have h1 : 0 < a * u p := mul_pos ha_pos (hu p)
      have h2 : 0 ≤ b * v p := mul_nonneg hb (hv p).le
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg h1 h2
  refine ⟨hconv_set, fun u hu v hv a b ha hb hab ↦ ?_⟩
  rw [poissonNegLogLik_def, poissonNegLogLik_def, poissonNegLogLik_def, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1d : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t - f p * Real.log t) :=
    (convexOn_id (convex_Ioi (0 : ℝ))).sub (strictConcaveOn_log_Ioi.concaveOn.smul (hf p))
  have hp := h1d.2 (hu p) (hv p) ha hb hab
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hp

private lemma strictConvexOn_id_sub_mul_log {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t - c * Real.log t) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlog : a * Real.log x + b * Real.log y < Real.log (a * x + b * y) :=
    strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have hmul : c * (a * Real.log x + b * Real.log y) < c * Real.log (a * x + b * y) :=
    mul_lt_mul_of_pos_left hlog hc
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `poissonNegLogLik f` on positive images `{u | ∀ p, 0 < u p}` whenever
`∀ p, 0 < f p`. -/
theorem strictConvexOn_poissonNegLogLik {M N : ℕ} {f : Image2D M N}
    (hf : ∀ p : Fin M × Fin N, 0 < f p) :
    StrictConvexOn ℝ {u : Image2D M N | ∀ p, 0 < u p} (poissonNegLogLik f) := by
  refine ⟨(convexOn_poissonNegLogLik fun p ↦ (hf p).le).1,
    fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hex : ∃ p₀ : Fin M × Fin N, u p₀ ≠ v p₀ := by
    by_contra hall
    push Not at hall
    exact huv (by ext p; exact hall p)
  rcases hex with ⟨p₀, hp₀⟩
  rw [poissonNegLogLik_def, poissonNegLogLik_def, poissonNegLogLik_def, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
  · have h1d : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t - f p * Real.log t) :=
      (convexOn_id (convex_Ioi (0 : ℝ))).sub
        (strictConcaveOn_log_Ioi.concaveOn.smul (hf p).le)
    have hp := h1d.2 (hu p) (hv p) ha.le hb.le hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hp
  · have hp := (strictConvexOn_id_sub_mul_log (hf p₀)).2 (hu p₀) (hv p₀) hp₀ ha hb hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hp

/-- Counterexample showing strict positivity of `f` is sharp for strict convexity: when `f = 0`
on `1 × 2` images, `poissonNegLogLik 0` is linear and fails strict convexity on positive
images. -/
theorem not_strictConvexOn_poissonNegLogLik_zero :
    ¬ StrictConvexOn ℝ {u : Image2D 1 2 | ∀ p, 0 < u p} (poissonNegLogLik (0 : Image2D 1 2)) := by
  intro hsc
  let u : Image2D 1 2 := WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 1 else 2
  let v : Image2D 1 2 := WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 2 else 1
  have hu : u ∈ {w : Image2D 1 2 | ∀ p, 0 < w p} := by
    intro p; fin_cases p <;> simp [u]
  have hv : v ∈ {w : Image2D 1 2 | ∀ p, 0 < w p} := by
    intro p; fin_cases p <;> simp [v]
  have huv : u ≠ v := by
    intro h
    have h0 := congrArg (fun w : Image2D 1 2 ↦ w (0, 0)) h
    simp [u, v] at h0
  have hlt := hsc.2 hu hv huv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hval : poissonNegLogLik (0 : Image2D 1 2) ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) • poissonNegLogLik (0 : Image2D 1 2) u +
        (1 / 2 : ℝ) • poissonNegLogLik (0 : Image2D 1 2) v := by
    simp only [poissonNegLogLik_def, PiLp.zero_apply, zero_mul, sub_zero, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, u, v]
    norm_num
  linarith

/-- Weighted anisotropic–isotropic total variation (AITV) regularizer
$\|\nabla u\|_1 - \alpha \|\nabla u\|_{2,1}$. -/
noncomputable def aitvReg {M N : ℕ} [NeZero M] [NeZero N] (α : ℝ) (u : Image2D M N) : ℝ :=
  gradL1Norm (grad2D u) - α * gradL21Norm (grad2D u)

/-- Definitional unfolding of `aitvReg`. -/
theorem aitvReg_def {M N : ℕ} [NeZero M] [NeZero N] (α : ℝ) (u : Image2D M N) :
    aitvReg α u = gradL1Norm (grad2D u) - α * gradL21Norm (grad2D u) := rfl

/-- Decomposition of `aitvReg α u` into pixelwise $\ell_1 - \alpha \ell_2$ penalties
`Optimization.l1SubL2`. -/
theorem aitvReg_eq_sum_l1SubL2 {M N : ℕ} [NeZero M] [NeZero N] (α : ℝ) (u : Image2D M N) :
    aitvReg α u =
      ∑ i : Fin M, ∑ j : Fin N, Optimization.l1SubL2 α (gradPixel (grad2D u) i j) := by
  rw [aitvReg_def, gradL1Norm_eq_sum_l1Norm, gradL21Norm_eq_sum_norm, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Optimization.l1SubL2_def]

/-- Nonnegativity of `aitvReg α u` for every weight $\alpha \le 1$. -/
theorem aitvReg_nonneg {M N : ℕ} [NeZero M] [NeZero N] {α : ℝ} (hα : α ≤ 1)
    (u : Image2D M N) : 0 ≤ aitvReg α u := by
  rw [aitvReg_eq_sum_l1SubL2]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Optimization.l1SubL2_nonneg hα _

/-- Definiteness of `aitvReg α u` for $\alpha < 1$: `aitvReg α u = 0` if and only if $u$ is
constant. -/
theorem aitvReg_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N] {α : ℝ} (hα : α < 1)
    (u : Image2D M N) :
    aitvReg α u = 0 ↔ ∃ c : ℝ, ∀ p : Fin M × Fin N, u p = c := by
  rw [aitvReg_eq_sum_l1SubL2,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Optimization.l1SubL2_nonneg hα.le _)]
  have hiff : (∀ i ∈ (Finset.univ : Finset (Fin M)),
      ∑ j : Fin N, Optimization.l1SubL2 α (gradPixel (grad2D u) i j) = 0) ↔
      grad2D u = 0 := by
    refine ⟨fun h ↦ ?_, fun h i _ ↦ ?_⟩
    · apply WithLp.ofLp_injective 2
      ext ⟨i, j⟩
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            Optimization.l1SubL2_nonneg hα.le _).mp (h i (Finset.mem_univ i)) j
            (Finset.mem_univ j)
        have hp := (Optimization.l1SubL2_eq_zero_iff_of_lt_one hα _).mp hi
        exact ((gradPixel_eq_zero_iff (grad2D u) i j).mp hp).1
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            Optimization.l1SubL2_nonneg hα.le _).mp (h i (Finset.mem_univ i)) j
            (Finset.mem_univ j)
        have hp := (Optimization.l1SubL2_eq_zero_iff_of_lt_one hα _).mp hi
        exact ((gradPixel_eq_zero_iff (grad2D u) i j).mp hp).2
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(Optimization.l1SubL2_eq_zero_iff_of_lt_one hα _).mpr ?_]
      rw [h]
      ext k
      fin_cases k <;> simp
  exact hiff.trans (grad2D_eq_zero_iff_const u)

/-- Classical isotropic TV Poisson denoising objective
$\lambda \langle u - f \log u, \mathbbm{1} \rangle + \|\nabla u\|_{2,1}$. -/
noncomputable def isotropicTVPoissonObj {M N : ℕ} [NeZero M] [NeZero N]
    (lam : ℝ) (f u : Image2D M N) : ℝ :=
  lam * poissonNegLogLik f u + gradL21Norm (grad2D u)

/-- Definitional unfolding of `isotropicTVPoissonObj`. -/
theorem isotropicTVPoissonObj_def {M N : ℕ} [NeZero M] [NeZero N]
    (lam : ℝ) (f u : Image2D M N) :
    isotropicTVPoissonObj lam f u = lam * poissonNegLogLik f u + gradL21Norm (grad2D u) := rfl

/-- Proposed AITV-regularized Poisson denoising objective
$\lambda \langle u - f \log u, \mathbbm{1} \rangle + \|\nabla u\|_1 - \alpha \|\nabla u\|_{2,1}$. -/
noncomputable def aitvPoissonObj {M N : ℕ} [NeZero M] [NeZero N]
    (lam α : ℝ) (f u : Image2D M N) : ℝ :=
  lam * poissonNegLogLik f u + aitvReg α u

/-- Definitional unfolding of `aitvPoissonObj`. -/
theorem aitvPoissonObj_def {M N : ℕ} [NeZero M] [NeZero N]
    (lam α : ℝ) (f u : Image2D M N) :
    aitvPoissonObj lam α f u = lam * poissonNegLogLik f u + aitvReg α u := rfl

/-- Predicate stating that every pixel of image $u$ is strictly positive. -/
def IsPositiveImage {M N : ℕ} (u : Image2D M N) : Prop :=
  ∀ p : Fin M × Fin N, 0 < u p

/-- Definitional unfolding of `IsPositiveImage`. -/
theorem isPositiveImage_def {M N : ℕ} (u : Image2D M N) :
    IsPositiveImage u = (∀ p : Fin M × Fin N, 0 < u p) := rfl

/-- Predicate defining the natural Poisson likelihood domain relative to data $f$: every pixel of
$v$ is nonnegative and strictly positive wherever $f_p > 0$. -/
def IsPoissonDomain {M N : ℕ} (f v : Image2D M N) : Prop :=
  ∀ p : Fin M × Fin N, 0 ≤ v p ∧ (0 < f p → 0 < v p)

/-- Definitional unfolding of `IsPoissonDomain`. -/
theorem isPoissonDomain_def {M N : ℕ} (f v : Image2D M N) :
    IsPoissonDomain f v = (∀ p : Fin M × Fin N, 0 ≤ v p ∧ (0 < f p → 0 < v p)) := rfl

/-- Every strictly positive image lies in `IsPoissonDomain f`. -/
theorem IsPositiveImage.isPoissonDomain {M N : ℕ} {f v : Image2D M N}
    (hv : IsPositiveImage v) : IsPoissonDomain f v :=
  fun p ↦ ⟨(hv p).le, fun _ ↦ hv p⟩

/-- Variable-splitting objective for the constrained AITV Poisson optimization problem:
$\lambda \langle v - f \log v, \mathbbm{1} \rangle + \|w\|_1 - \alpha \|w\|_{2,1}$. -/
noncomputable def constrainedAitvObj {M N : ℕ}
    (lam α : ℝ) (f v : Image2D M N) (w : Grad2D M N) : ℝ :=
  lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w

/-- Definitional unfolding of `constrainedAitvObj`. -/
theorem constrainedAitvObj_def {M N : ℕ}
    (lam α : ℝ) (f v : Image2D M N) (w : Grad2D M N) :
    constrainedAitvObj lam α f v w =
      lam * poissonNegLogLik f v + gradL1Norm w - α * gradL21Norm w := rfl

/-- Evaluation of `constrainedAitvObj` on the feasible slice `v = u`, `w = grad2D u`. -/
@[simp, grind =]
theorem constrainedAitvObj_self {M N : ℕ} [NeZero M] [NeZero N]
    (lam α : ℝ) (f u : Image2D M N) :
    constrainedAitvObj lam α f u (grad2D u) = aitvPoissonObj lam α f u := by
  rw [constrainedAitvObj_def, aitvPoissonObj_def, aitvReg_def, add_sub_assoc]

/-- Exact equivalence of global minimizers between the unconstrained AITV Poisson problem over
any feasible image set `S` and the ADMM variable-splitting problem over
`{q : Image2D M N × Image2D M N × Grad2D M N | q.2.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2}`. -/
theorem isMinOn_aitvPoissonObj_iff_constrained {M N : ℕ} [NeZero M] [NeZero N]
    (lam α : ℝ) (f : Image2D M N) (S : Set (Image2D M N)) (u : Image2D M N) :
    IsMinOn (aitvPoissonObj lam α f) S u ↔
      IsMinOn (fun q : Image2D M N × Image2D M N × Grad2D M N ↦
        constrainedAitvObj lam α f q.2.1 q.2.2)
        {q : Image2D M N × Image2D M N × Grad2D M N |
          q.2.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2}
        (u, u, grad2D u) := by
  refine ⟨fun hmin q hq ↦ ?_, fun hmin v hv ↦ ?_⟩
  · rcases hq with ⟨hvS, huv, hwu⟩
    have hle := hmin hvS
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rw [constrainedAitvObj_self, ← hwu, huv, constrainedAitvObj_self]
    exact hle
  · have hq : (v, v, grad2D v) ∈ {q : Image2D M N × Image2D M N × Grad2D M N |
        q.2.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2} :=
      ⟨hv, rfl, rfl⟩
    have hle := hmin hq
    simp only [Set.mem_ofPred_eq] at hle ⊢
    rwa [constrainedAitvObj_self, constrainedAitvObj_self] at hle

/-- Full feasible-triple characterization of constrained minimizers for `constrainedAitvObj`. -/
theorem constrainedAitvObj_minimizer_iff {M N : ℕ} [NeZero M] [NeZero N]
    (lam α : ℝ) (f : Image2D M N) (S : Set (Image2D M N))
    (q : Image2D M N × Image2D M N × Grad2D M N) :
    (q ∈ {q : Image2D M N × Image2D M N × Grad2D M N |
        q.2.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2} ∧
      IsMinOn (fun q : Image2D M N × Image2D M N × Grad2D M N ↦
        constrainedAitvObj lam α f q.2.1 q.2.2)
        {q : Image2D M N × Image2D M N × Grad2D M N |
          q.2.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2} q) ↔
      (q.1 ∈ S ∧ q.1 = q.2.1 ∧ grad2D q.1 = q.2.2 ∧
        IsMinOn (aitvPoissonObj lam α f) S q.1) := by
  rcases q with ⟨u, v, w⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hvS, huv, hwu⟩, hmin⟩ ↦ ?_, fun ⟨huS, huv, hwu, hmin⟩ ↦ ?_⟩
  · subst huv
    subst hwu
    exact ⟨hvS, rfl, rfl, (isMinOn_aitvPoissonObj_iff_constrained lam α f S u).mpr hmin⟩
  · subst huv
    subst hwu
    exact ⟨⟨huS, rfl, rfl⟩, (isMinOn_aitvPoissonObj_iff_constrained lam α f S u).mp hmin⟩

end PoissonAndAITV

end Papers.arxiv_2307_00439
