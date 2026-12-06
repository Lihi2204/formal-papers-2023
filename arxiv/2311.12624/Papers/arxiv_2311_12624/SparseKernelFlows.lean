module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2311_12624.KernelFlows
public import Papers.arxiv_2311_12624.MdlAndAit

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Sparse Kernel Flows and Minimum Description Length (`arXiv:2311.12624v1`, Section 4)

This module formalizes Section 4 (lines 369–403) of Boumediene Hamzi,
Marcus Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory and Machine Learning: A
New Approach to Kernel Learning"* (`arXiv:2311.12624v1`):

1. **Parameterized kernel combinations**:
   - Quadratic-weight kernel mixtures
     $K_{\beta,\theta}(x, y) = \sum_{i=1}^m \theta_i^2 k_i(x, y; \beta)$ (`combinedKernel`).
   - Positive semidefiniteness (`posSemidef_combinedKernel`), strict positive definiteness when at
     least one active component is strictly positive definite (`isStrictlyPosDef_combinedKernel`),
     and quadratic homogeneity $K_{\beta, c\theta} = c^2 K_{\beta,\theta}$ (`combinedKernel_smul`).
2. **Gram matrices, RKHS interpolant norms, and Kernel Flows relative error**:
   - Nodal Gram matrices `skfGram`, quadratic forms $y^\top K^{-1} y$ (`skfQuadForm`), and
     canonical RKHS interpolants `skfInterpolant`.
   - Exact RKHS norm identity $\|v_b\|^2 = y_b^\top K^{-1} y_b$ (`skfInterpolant_norm_sq`),
     orthogonal projection Pythagoras identity $\|v_b\|^2 = \|v_b - v_c\|^2 + \|v_c\|^2$, and
     exact identification of the relative error
     $\rho = 1 - y_c^\top K_c^{-1} y_c / (y_b^\top K_b^{-1} y_b)
     = \|v_b - v_c\|^2 / \|v_b\|^2 \in [0, 1]$ (`skf_pythagoras_and_relError_eq`).
   - Degree-0 scale invariance of the Kernel Flows relative error `kfRelativeLoss` under nonzero
     rescalings $\theta \mapsto c \theta$ (`skfQuadForm_combinedKernel_smul`,
     `kfLoss_scale_invariant`).
3. **Combinatorial MDL Kernel Flows and $2^m - 1$ nonempty support decomposition**:
   - Exact $\ell_0$ support `l0Support` and cardinality `Convex.l0Card`, and the combinatorial MDL
     Kernel Flows objective `combinatorialMdlKfLoss` with penalty $\frac{\|\theta\|_0}{2} \log N$.
   - Enumeration of the $2^m - 1$ nonempty support subsets (`card_nonempty_finset_fin`),
     support-indicator reduction (`combinatorialMdlKfLoss_eq_subproblem`), lower bound
     $\frac{1}{2} \log N$ (`half_log_le_sInf_combinatorialMdlKfLoss`), and equivalence between the
     global infimum over $\theta \ne 0$ and the minimum over all $2^m - 1$ nonempty support
     subproblems (`combinatorialMdlKfLoss_sInf_eq_iInf_support`).
4. **Sparse Kernel Flows $L_1$ surrogate, convexity, $\ell_1$-vs-$\ell_0$ bounds, and attainment**:
   - The $L_1$-regularized Sparse Kernel Flows objective `sparseKfLoss` using `Convex.l1Norm`.
   - Convexity of `Convex.l1Norm` (`Convex.convexOn_l1Norm_univ`, `convexOn_mul_l1Norm`)
     contrasted with non-convexity of `Convex.l0Card` for $m \ge 1$ (`not_convexOn_l0Card`).
   - Sharp $\ell_1$-vs-$\ell_0$ inequalities via `Convex.l1Norm_le_l0Card`,
     `EuclideanSpace.one_le_l1Norm_of_norm_eq_one`, `EuclideanSpace.l1Norm_le_sqrt_l0Norm_mul_norm`,
     and unit-sphere equality `l1Norm_eq_one_iff_l0Norm_eq_one_of_norm_sq_eq_one`.
   - Continuity away from $0$, attainment of the global minimum on the compact Euclidean unit
     sphere (`exists_isMinOn_sparseKfLoss_sphere`) and on the $L_1$ sphere, exact rescaled
     sublevel optimality on $L_1$-norm balls (`sparseKfLoss_rescaled_sublevel`), and connection to
     the RML framework (`sparseKfLoss_eq_rmlObjective`).
5. **Concrete non-degenerate intended-domain witness (`euclideanTwoSkfWitness`)**:
   - Two-kernel Gaussian–Laplace mixture on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with
     $N = 4$ non-collinear points and a $2$-point subsample, establishing strict positive
     definiteness for all $\theta \ne 0$, nodal invertibility, positive quadratic form, relative
     error bounds in $[0, 1]$, combinatorial $2^m - 1$ support decomposition, and sphere attainment.

## Source correspondence

* `main_accepted_29032024_arxiv.tex` (Section 4,
  lines 369–403):
  - Lines 374–376: `combinedKernel`, `posSemidef_combinedKernel`,
    `isStrictlyPosDef_combinedKernel`, `combinedKernel_smul`.
  - Lines 379–383: `skfQuadForm`,
    `skfQuadForm_pos_of_posDef`, `skf_pythagoras_and_relError_eq`, `kfRelativeLoss`,
    `kfRelativeLoss_eq_kernelFlowsRelError`, `skfQuadForm_combinedKernel_smul`,
    `kfLoss_scale_invariant`, `l0Support`, `combinatorialMdlKfLoss`.
  - Lines 384–386 ($2^m - 1$ nonempty combinatorial support decomposition): `card_finset_fin`,
    `card_nonempty_finset_fin`, `combinatorialMdlKfLoss_eq_subproblem`,
    `bddBelow_combinatorialMdlKfLoss`, `half_log_le_sInf_combinatorialMdlKfLoss`,
    `combinatorialMdlKfLoss_sInf_eq_iInf_support`,
    `combinatorialMdlKfLoss_sInf_joint_eq_iInf_support`.
  - Lines 387–399: `sparseKfLoss`, `convexOn_mul_l1Norm`,
    `not_convexOn_l0Card`, `l1Norm_eq_one_iff_l0Norm_eq_one_of_norm_sq_eq_one`,
    `exists_isMinOn_sparseKfLoss_sphere`, `exists_isMinOn_sparseKfLoss_l1Sphere`,
    `sparseKfLoss_eq_rmlObjective`, `sparseKfLoss_rescaled_sublevel`,
    `not_exists_isMinOn_sparseKfLoss_ne_zero`.
  - Concrete witness: `euclideanTwoSkfWitness`.

## Formalization Notes

- **Joint vs. fixed-$\beta$ optimization in Eq. (13)**: TeX line 380 minimizes jointly over
  $(\beta, \theta)$ with $\theta \ne 0$. Both the fixed-$\beta$ slice decomposition
  (`combinatorialMdlKfLoss_sInf_eq_iInf_support`) and the joint $(\beta, \theta)$ decomposition
  (`combinatorialMdlKfLoss_sInf_joint_eq_iInf_support`) over the $2^m - 1$ nonempty active-support
  subsets are formalized.
- **Unconstrained non-existence, formalization sphere constraint, and fixed-$\beta$ scope in
  Eq. (14)**: TeX Eq. (14) (lines 387–391) writes an unconstrained $\arg\min_{\beta, \theta}$
  with no unit-sphere constraint. However, because `kfRelativeLoss` is degree-0 scale-invariant
  (`kfLoss_scale_invariant`) while `lam * Convex.l1Norm θ` is strictly positive and degree-1
  positively homogeneous on $\theta \ne 0$, for fixed $\beta : B$ and `0 < lam` no unconstrained
  minimizer of `sparseKfLoss` exists on `{θ | θ ≠ 0}` (`not_exists_isMinOn_sparseKfLoss_ne_zero`,
  and scaling `c • θ` strictly decreases the objective for `0 < c < 1`,
  `sparseKfLoss_rescaled_sublevel`). To obtain minimum attainment, the formalization introduces a
  compact unit-sphere constraint on $\theta$, proved both on the Euclidean $L_2$ unit sphere
  (`exists_isMinOn_sparseKfLoss_sphere`) and on the $L_1$ unit sphere
  (`exists_isMinOn_sparseKfLoss_l1Sphere`). Unlike Eq. (13) (which also has the joint
  $(\beta, \theta)$ theorem `combinatorialMdlKfLoss_sInf_joint_eq_iInf_support`), the Eq. (14)
  attainment and non-existence theorems fix $\beta : B$ rather than optimizing jointly over
  $(\beta, \theta)$; moreover, on the $L_1$ sphere `{θ | Convex.l1Norm θ = 1}`, the penalty
  `lam * Convex.l1Norm θ = lam` is constant (`isMinOn_sparseKfLoss_l1Sphere_iff`), leaving the
  $L_1$ penalty active only on the Euclidean $L_2$ unit sphere.
-/

public section

open InnerProductSpace Matrix
open scoped BigOperators InnerProductSpace MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2311_12624

/-! ### 1. Parameterized Kernel Combinations -/

section ParameterizedKernel

/-- Parameterized quadratic-weight kernel combination
`combinedKernel k β θ x y = ∑ i : Fin m, θ i ^ 2 * k i β x y`. -/
@[expose, nolint defsWithUnderscore] def combinedKernel
    {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (θ : Fin m → ℝ) (x y : X) : ℝ :=
  ∑ i : Fin m, θ i ^ 2 * k i β x y

/-- Definitional unfolding of `combinedKernel`. -/
theorem combinedKernel_def {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (θ : Fin m → ℝ) :
    combinedKernel k β θ = fun x y ↦ ∑ i : Fin m, θ i ^ 2 * k i β x y :=
  rfl

/-- Pointwise evaluation formula for `combinedKernel`. -/
@[simp, grind =]
theorem combinedKernel_apply {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (θ : Fin m → ℝ) (x y : X) :
    combinedKernel k β θ x y = ∑ i : Fin m, θ i ^ 2 * k i β x y :=
  rfl

/-- Evaluating `combinedKernel` at zero mixture weights yields the zero kernel. -/
theorem combinedKernel_zero_weights {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (x y : X) :
    combinedKernel k β 0 x y = 0 := by
  simp [combinedKernel_apply]

/-- A parameterized combination of symmetric kernels is symmetric. -/
theorem combinedKernel_symm {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (hsymm : ∀ i : Fin m, ∀ x y : X, k i β x y = k i β y x)
    (θ : Fin m → ℝ) (x y : X) :
    combinedKernel k β θ x y = combinedKernel k β θ y x := by
  simp only [combinedKernel_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i x y]

/-- Quadratic homogeneity of `combinedKernel` under scalar multiplication of the weights `θ`:
`combinedKernel k β (c • θ) x y = c ^ 2 * combinedKernel k β θ x y`. -/
theorem combinedKernel_smul {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (c : ℝ) (θ : Fin m → ℝ) (x y : X) :
    combinedKernel k β (c • θ) x y = c ^ 2 * combinedKernel k β θ x y := by
  simp only [combinedKernel_apply, Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc,
    Finset.mul_sum]

private lemma posSemidef_finset_sum {X : Type*} {ι : Type*} (s : Finset ι)
    (K : ι → X → X → ℝ) (hK : ∀ i ∈ s, Matrix.PosSemidef (K i)) :
    Matrix.PosSemidef (fun x y : X ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    have hsum : (fun x y : X ↦ ∑ i ∈ insert a s, K i x y) =
        fun x y : X ↦ K a x y + ∑ i ∈ s, K i x y := by
      ext x y
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Any quadratic-weight combination `combinedKernel k β θ` of positive-semidefinite kernels is
positive semidefinite for every weight vector `θ : Fin m → ℝ`. -/
theorem posSemidef_combinedKernel {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (hk : ∀ i : Fin m, Matrix.PosSemidef (k i β)) (θ : Fin m → ℝ) :
    Matrix.PosSemidef (combinedKernel k β θ) := by
  rw [combinedKernel_def]
  exact posSemidef_finset_sum Finset.univ (fun i x y ↦ θ i ^ 2 * k i β x y)
    fun i _ ↦ (hk i).smul (sq_nonneg (θ i))

/-- If every component kernel `k i β` is positive semidefinite and at least one component `i₀` has
nonzero weight `θ i₀ ≠ 0` and is strictly positive definite, then `combinedKernel k β θ` is
strictly positive definite. -/
theorem isStrictlyPosDef_combinedKernel {B X : Type*} {m : ℕ} (k : Fin m → B → X → X → ℝ)
    (β : B) (hk : ∀ i : Fin m, Matrix.PosSemidef (k i β)) (θ : Fin m → ℝ)
    (hstrict : ∃ i₀ : Fin m, θ i₀ ≠ 0 ∧ Matrix.IsStrictlyPosDef (k i₀ β)) :
    Matrix.IsStrictlyPosDef (combinedKernel k β θ) := by
  classical
  obtain ⟨i₀, hθ₀, hk₀⟩ := hstrict
  have hmain : Matrix.IsStrictlyPosDef (fun x y : X ↦ θ i₀ ^ 2 * k i₀ β x y) :=
    hk₀.const_mul_of_pos (sq_pos_of_ne_zero hθ₀)
  have hrest : Matrix.PosSemidef
      (fun x y : X ↦ ∑ i ∈ Finset.univ.erase i₀, θ i ^ 2 * k i β x y) :=
    posSemidef_finset_sum (Finset.univ.erase i₀) (fun i x y ↦ θ i ^ 2 * k i β x y)
      fun i _ ↦ (hk i).smul (sq_nonneg (θ i))
  have heq : combinedKernel k β θ = fun x y : X ↦
      θ i₀ ^ 2 * k i₀ β x y + ∑ i ∈ Finset.univ.erase i₀, θ i ^ 2 * k i β x y := by
    ext x y
    rw [combinedKernel_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  exact heq ▸ hmain.add_posSemidef hrest

/-- If every component kernel `k i β` is strictly positive definite and `θ ≠ 0`, then
`combinedKernel k β θ` is strictly positive definite. -/
theorem isStrictlyPosDef_combinedKernel_of_ne_zero {B X : Type*} {m : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B)
    (hk : ∀ i : Fin m, Matrix.IsStrictlyPosDef (k i β))
    {θ : Fin m → ℝ} (hθ : θ ≠ 0) :
    Matrix.IsStrictlyPosDef (combinedKernel k β θ) := by
  obtain ⟨i₀, hθ₀⟩ := Function.ne_iff.mp hθ
  exact isStrictlyPosDef_combinedKernel k β (fun i ↦ (hk i).posSemidef) θ ⟨i₀, hθ₀, hk i₀⟩

/-- If every component kernel `k i β` is jointly continuous on `X × X`, then `combinedKernel k β θ`
is jointly continuous on `X × X`. -/
theorem continuous_combinedKernel {B X : Type*} {m : ℕ} [TopologicalSpace X]
    (k : Fin m → B → X → X → ℝ) (β : B)
    (hk : ∀ i : Fin m, Continuous (Function.uncurry (k i β))) (θ : Fin m → ℝ) :
    Continuous (Function.uncurry (combinedKernel k β θ)) := by
  have heq : Function.uncurry (combinedKernel k β θ) =
      fun p : X × X ↦ ∑ i : Fin m, θ i ^ 2 * Function.uncurry (k i β) p := by
    ext ⟨x, y⟩
    simp [combinedKernel_apply]
  rw [heq]
  exact by fun_prop

end ParameterizedKernel

/-! ### 2. Gram Matrices, RKHS Interpolant Norms, and Kernel Flows Relative Error -/

section GramAndInterpolant

/-- The inverse nodal Gram quadratic form `y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def skfQuadForm
    {X : Type*} {N : ℕ} (K : X → X → ℝ)
    (x : Fin N → X) (y : Fin N → ℝ) : ℝ :=
  y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y)

/-- Definitional unfolding of `skfQuadForm`. -/
theorem skfQuadForm_def {X : Type*} {N : ℕ} (K : X → X → ℝ) (x : Fin N → X) (y : Fin N → ℝ) :
    skfQuadForm K x y = y ⬝ᵥ ((kernelGram K x)⁻¹ *ᵥ y) :=
  rfl

/-- When `kernelGram K x` is positive definite and `y ≠ 0`, the inverse Gram quadratic form
`skfQuadForm K x y` is strictly positive. -/
theorem skfQuadForm_pos_of_posDef {X : Type*} {N : ℕ} {K : X → X → ℝ} {x : Fin N → X}
    (hG : (kernelGram K x).PosDef) {y : Fin N → ℝ} (hy : y ≠ 0) :
    0 < skfQuadForm K x y := by
  have hdet : IsUnit (kernelGram K x).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  let z : Fin N → ℝ := (kernelGram K x)⁻¹ *ᵥ y
  have hGz : kernelGram K x *ᵥ z = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hz_ne : z ≠ 0 := fun hz0 ↦ hy (by simpa [hz0] using hGz.symm)
  have hquad : skfQuadForm K x y = star z ⬝ᵥ (kernelGram K x *ᵥ z) := by
    rw [skfQuadForm_def, star_trivial, dotProduct_comm]
    congr 1
    exact hGz.symm
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hz_ne

/-- Orthogonal projection Pythagoras identity and Kernel Flows relative error identity: for full
sample `(x_b, y_b)` and subsample `(x_c, y_c)` via `ι : Fin M ↪ Fin N` under
`K = combinedKernel k β θ`:
(a) `‖v_b‖ ^ 2 = ‖v_b - v_c‖ ^ 2 + ‖v_c‖ ^ 2`,
(b) when `0 < skfQuadForm K x_b y_b`,
    `1 - skfQuadForm K x_c y_c / skfQuadForm K x_b y_b = ‖v_b - v_c‖ ^ 2 / ‖v_b‖ ^ 2`,
(c) `0 ≤ 1 - skfQuadForm K x_c y_c / skfQuadForm K x_b y_b ≤ 1`. -/
theorem skf_pythagoras_and_relError_eq {H B X : Type*} {m N M : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FunLike H X ℝ]
    (k : Fin m → B → X → X → ℝ) (β : B) (θ : Fin m → ℝ)
    (hH : IsClassicalRKHS H (combinedKernel k β θ))
    (x_b : Fin N → X) (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N)
    (hb : IsUnit (kernelGram (combinedKernel k β θ) x_b).det)
    (hc : IsUnit (kernelGram (combinedKernel k β θ) (x_b ∘ ι)).det) :
    let K := combinedKernel k β θ
    let x_c := x_b ∘ ι
    let y_c := y_b ∘ ι
    let v_b := rkhsInterpolant hH x_b y_b
    let v_c := rkhsInterpolant hH x_c y_c
    ‖v_b‖ ^ 2 = ‖v_b - v_c‖ ^ 2 + ‖v_c‖ ^ 2 ∧
    (0 < skfQuadForm K x_b y_b →
      1 - skfQuadForm K x_c y_c / skfQuadForm K x_b y_b = ‖v_b - v_c‖ ^ 2 / ‖v_b‖ ^ 2) ∧
    (0 ≤ 1 - skfQuadForm K x_c y_c / skfQuadForm K x_b y_b ∧
      1 - skfQuadForm K x_c y_c / skfQuadForm K x_b y_b ≤ 1) := by
  intro K x_c y_c v_b v_c
  have hnorm_b : ‖v_b‖ ^ 2 = skfQuadForm K x_b y_b :=
    rkhsInterpolant_norm_sq hH x_b y_b hb
  have hnorm_c : ‖v_c‖ ^ 2 = skfQuadForm K x_c y_c :=
    rkhsInterpolant_norm_sq hH x_c y_c hc
  have hpyth : ‖v_b‖ ^ 2 = ‖v_b - v_c‖ ^ 2 + ‖v_c‖ ^ 2 :=
    norm_sq_interpolant_pythagoras hH x_b y_b hb ι hc
  have hsub_sq : ‖v_b - v_c‖ ^ 2 = ‖v_b‖ ^ 2 - ‖v_c‖ ^ 2 := by linarith
  have hle_quad : skfQuadForm K x_c y_c ≤ skfQuadForm K x_b y_b := by
    rw [← hnorm_b, ← hnorm_c, hpyth]
    linarith [sq_nonneg ‖v_b - v_c‖]
  have hnonneg_b : 0 ≤ skfQuadForm K x_b y_b := hnorm_b ▸ sq_nonneg ‖v_b‖
  have hnonneg_c : 0 ≤ skfQuadForm K x_c y_c := hnorm_c ▸ sq_nonneg ‖v_c‖
  refine ⟨hpyth, fun hpos ↦ ?_, ?_⟩
  · rw [← hnorm_b, ← hnorm_c, one_sub_div (hnorm_b.symm ▸ hpos.ne'), hsub_sq]
  · exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hle_quad hnonneg_b),
      sub_le_self 1 (div_nonneg hnonneg_c hnonneg_b)⟩

/-- Kernel Flows relative error objective
`kfRelativeLoss k x_b y_b ι β θ =
  1 - y_c^T K_{β,θ}(x_c, x_c)^{-1} y_c / (y_b^T K_{β,θ}(x_b, x_b)^{-1} y_b)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kfRelativeLoss {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (θ : Fin m → ℝ) : ℝ :=
  1 - skfQuadForm (combinedKernel k β θ) (x_b ∘ ι) (y_b ∘ ι) /
    skfQuadForm (combinedKernel k β θ) x_b y_b

/-- Definitional unfolding of `kfRelativeLoss`. -/
theorem kfRelativeLoss_def {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (θ : Fin m → ℝ) :
    kfRelativeLoss k x_b y_b ι β θ =
      1 - skfQuadForm (combinedKernel k β θ) (x_b ∘ ι) (y_b ∘ ι) /
        skfQuadForm (combinedKernel k β θ) x_b y_b :=
  rfl

/-- Exact bridge equating `kfRelativeLoss` with `kernelFlowsRelError` on the corresponding
canonical RKHS interpolants whenever `0 < skfQuadForm (combinedKernel k β θ) x_b y_b`. -/
theorem kfRelativeLoss_eq_kernelFlowsRelError {H B X : Type*} {m N M : ℕ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FunLike H X ℝ]
    (k : Fin m → B → X → X → ℝ) (β : B) (θ : Fin m → ℝ)
    (hH : IsClassicalRKHS H (combinedKernel k β θ))
    (x_b : Fin N → X) (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N)
    (hb : IsUnit (kernelGram (combinedKernel k β θ) x_b).det)
    (hc : IsUnit (kernelGram (combinedKernel k β θ) (x_b ∘ ι)).det)
    (hq : 0 < skfQuadForm (combinedKernel k β θ) x_b y_b) :
    kfRelativeLoss k x_b y_b ι β θ =
      kernelFlowsRelError (rkhsInterpolant hH x_b y_b)
        (rkhsInterpolant hH (x_b ∘ ι) (y_b ∘ ι)) := by
  rw [kfRelativeLoss_def, kernelFlowsRelError_eq_one_sub_quadForm hH x_b y_b hb ι hc hq.ne']
  rfl

private lemma matrix_inv_smul_of_ne_zero {N : ℕ} {a : ℝ} (ha : a ≠ 0)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul,
      Fintype.card_fin, Nat.add_sub_cancel]
    simp only [Ring.inverse_eq_inv, smul_smul, mul_inv]
    congr 1
    rw [pow_succ, mul_inv]
    calc (a ^ n)⁻¹ * a⁻¹ * A.det⁻¹ * a ^ n
        = ((a ^ n)⁻¹ * a ^ n) * (a⁻¹ * A.det⁻¹) := by ring
      _ = a⁻¹ * A.det⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero n ha), one_mul]

/-- Inverse quadratic-form scaling under nonzero scalar multiplication of `θ`: for `c ≠ 0`,
`skfQuadForm (combinedKernel k β (c • θ)) x y =
  c⁻¹ ^ 2 * skfQuadForm (combinedKernel k β θ) x y`. -/
theorem skfQuadForm_combinedKernel_smul {B X : Type*} {m N : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B) {c : ℝ} (hc : c ≠ 0)
    (θ : Fin m → ℝ) (x : Fin N → X) (y : Fin N → ℝ) :
    skfQuadForm (combinedKernel k β (c • θ)) x y =
      c⁻¹ ^ 2 * skfQuadForm (combinedKernel k β θ) x y := by
  have hgram : kernelGram (combinedKernel k β (c • θ)) x =
      c ^ 2 • kernelGram (combinedKernel k β θ) x := by
    ext i j
    rw [Matrix.smul_apply, kernelGram_apply, kernelGram_apply, smul_eq_mul, combinedKernel_smul]
  rw [skfQuadForm_def, skfQuadForm_def, hgram,
    matrix_inv_smul_of_ne_zero (pow_ne_zero 2 hc), Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, inv_pow]

/-- Degree-0 scale invariance of the Kernel Flows relative error: for every `c ≠ 0`,
`kfRelativeLoss k x_b y_b ι β (c • θ) = kfRelativeLoss k x_b y_b ι β θ`. -/
theorem kfLoss_scale_invariant {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) {c : ℝ} (hc : c ≠ 0) (θ : Fin m → ℝ) :
    kfRelativeLoss k x_b y_b ι β (c • θ) = kfRelativeLoss k x_b y_b ι β θ := by
  rw [kfRelativeLoss_def, kfRelativeLoss_def,
    skfQuadForm_combinedKernel_smul k β hc,
    skfQuadForm_combinedKernel_smul k β hc,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hc))]

/-- Whenever all component kernels `k i β` are positive semidefinite and the full and subsample
nodal Gram matrices are nonsingular, `0 ≤ kfRelativeLoss k x_b y_b ι β θ ≤ 1`. -/
theorem kfRelativeLoss_nonneg_and_le_one {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B) (hk : ∀ i : Fin m, Matrix.PosSemidef (k i β))
    (θ : Fin m → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N)
    (hb : IsUnit (kernelGram (combinedKernel k β θ) x_b).det)
    (hc : IsUnit (kernelGram (combinedKernel k β θ) (x_b ∘ ι)).det) :
    0 ≤ kfRelativeLoss k x_b y_b ι β θ ∧ kfRelativeLoss k x_b y_b ι β θ ≤ 1 := by
  have hpsd : Matrix.PosSemidef (combinedKernel k β θ) := posSemidef_combinedKernel k β hk θ
  have hsymm : ∀ x y : X, combinedKernel k β θ x y = combinedKernel k β θ y x :=
    fun x y ↦ hpsd.isHermitian.apply y x
  obtain ⟨H, _, _, _, _, hH⟩ := thm1_mooreAronszajn (combinedKernel k β θ) hsymm hpsd
  exact (skf_pythagoras_and_relError_eq k β θ hH x_b y_b ι hb hc).2.2

end GramAndInterpolant

/-! ### 3. Combinatorial MDL Kernel Flows and $2^m - 1$ Nonempty Support Decomposition -/

section CombinatorialMdlKf

/-- Active coordinate support `l0Support θ = Finset.univ.filter fun i ↦ θ i ≠ 0`. -/
@[expose, nolint defsWithUnderscore] noncomputable def l0Support
    {m : ℕ} (θ : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ θ i ≠ 0

/-- Definitional unfolding of `l0Support`. -/
theorem l0Support_def {m : ℕ} (θ : Fin m → ℝ) :
    l0Support θ = Finset.univ.filter fun i ↦ θ i ≠ 0 :=
  rfl

/-- Membership characterization for `l0Support`. -/
@[simp, grind =]
theorem mem_l0Support {m : ℕ} (θ : Fin m → ℝ) (i : Fin m) :
    i ∈ l0Support θ ↔ θ i ≠ 0 := by
  simp [l0Support_def]

/-- The support of the zero vector is empty. -/
@[simp]
theorem l0Support_zero {m : ℕ} : l0Support (0 : Fin m → ℝ) = ∅ := by
  ext i
  simp

/-- Nonzero scalar multiplication preserves `l0Support`. -/
theorem l0Support_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0) (θ : Fin m → ℝ) :
    l0Support (c • θ) = l0Support θ := by
  ext i
  simp [hc]

/-- Any nonzero vector `θ : Fin m → ℝ` has nonempty support `l0Support θ`. -/
theorem l0Support_nonempty_of_ne_zero {m : ℕ} {θ : Fin m → ℝ} (hθ : θ ≠ 0) :
    (l0Support θ).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hθ
  exact ⟨i, (mem_l0Support θ i).mpr hi⟩

/-- Any nonzero vector `θ : Fin m → ℝ` has `1 ≤ Convex.l0Card θ`. -/
theorem one_le_l0Card_of_ne_zero {m : ℕ} {θ : Fin m → ℝ} (hθ : θ ≠ 0) :
    1 ≤ Convex.l0Card θ := by
  classical
  rw [Convex.l0Card_eq_card_filter θ]
  exact (l0Support_nonempty_of_ne_zero hθ).card_pos

/-- Combinatorial MDL Kernel Flows objective combining the relative error `kfRelativeLoss` with the
MDL complexity penalty `(Convex.l0Card θ : ℝ) / 2 * Real.log N`. -/
@[expose, nolint defsWithUnderscore] noncomputable def combinatorialMdlKfLoss
    {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (θ : Fin m → ℝ) : ℝ :=
  kfRelativeLoss k x_b y_b ι β θ + (Convex.l0Card θ : ℝ) / 2 * Real.log N

/-- Definitional unfolding of `combinatorialMdlKfLoss`. -/
theorem combinatorialMdlKfLoss_def {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (θ : Fin m → ℝ) :
    combinatorialMdlKfLoss k x_b y_b ι β θ =
      kfRelativeLoss k x_b y_b ι β θ + (Convex.l0Card θ : ℝ) / 2 * Real.log N :=
  rfl

/-- Connection between `combinatorialMdlKfLoss` and `parametricMdlLength`: projecting `θ` onto its
`d = Convex.l0Card θ` active coordinates yields an instance of `parametricMdlLength` with zero
curvature correction. -/
theorem combinatorialMdlKfLoss_eq_parametricMdlLength {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (θ : Fin m → ℝ) :
    combinatorialMdlKfLoss k x_b y_b ι β θ =
      parametricMdlLength
        (fun _ _ ↦ kfRelativeLoss k x_b y_b ι β θ)
        (fun _ ↦ 0)
        N
        ⟨Convex.l0Card θ, fun _ ↦ 0⟩ := by
  rw [combinatorialMdlKfLoss_def, parametricMdlLength_def, add_zero]

/-- There are `2 ^ m` subsets `S : Finset (Fin m)`. -/
theorem card_finset_fin (m : ℕ) : Fintype.card (Finset (Fin m)) = 2 ^ m := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- There are `2 ^ m - 1` nonempty active-support subsets `{S : Finset (Fin m) // S.Nonempty}`. -/
theorem card_nonempty_finset_fin (m : ℕ) :
    Fintype.card {S : Finset (Fin m) // S.Nonempty} = 2 ^ m - 1 := by
  classical
  have hcard :
      Fintype.card {S : Finset (Fin m) // S.Nonempty} =
        (Finset.univ.erase (∅ : Finset (Fin m))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_erase.mpr ⟨hS.ne_empty, Finset.mem_univ S⟩⟩
        invFun := fun ⟨S, hS⟩ ↦
          ⟨S, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_finset_fin]

/-- Support-indicator reduction for `combinatorialMdlKfLoss` on nonzero `θ : Fin m → ℝ`:
letting `S = l0Support θ`, `S` is nonempty, `θ` vanishes outside `S`, and `combinatorialMdlKfLoss`
agrees with the support-restricted subproblem `(S : Set (Fin m)).indicator θ` plus
`(S.card : ℝ) / 2 * Real.log N`. -/
theorem combinatorialMdlKfLoss_eq_subproblem {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) {θ : Fin m → ℝ} (hθ : θ ≠ 0) :
    let S := l0Support θ
    S.Nonempty ∧
      (∀ i ∉ S, θ i = 0) ∧
      combinatorialMdlKfLoss k x_b y_b ι β θ =
        kfRelativeLoss k x_b y_b ι β ((S : Set (Fin m)).indicator θ) +
          (S.card : ℝ) / 2 * Real.log N := by
  classical
  intro S
  have hout : ∀ i ∉ S, θ i = 0 := fun i hi ↦ not_not.mp (by simpa [S] using hi)
  refine ⟨l0Support_nonempty_of_ne_zero hθ, hout, ?_⟩
  have hind : (S : Set (Fin m)).indicator θ = θ := by
    ext i
    by_cases hi : i ∈ S
    · exact Set.indicator_of_mem hi θ
    · rw [Set.indicator_of_notMem hi θ, hout i hi]
  rw [hind, combinatorialMdlKfLoss_def, Convex.l0Card_eq_card_filter θ]
  rfl

/-- Whenever `1 ≤ N` and `0 ≤ kfRelativeLoss k x_b y_b ι β θ` for all `θ ≠ 0`,
`combinatorialMdlKfLoss` is bounded below on `{θ : Fin m → ℝ | θ ≠ 0}` by `(1 / 2) * Real.log N`. -/
theorem bddBelow_combinatorialMdlKfLoss {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B) (hN : 1 ≤ N)
    (hnonneg : ∀ θ : Fin m → ℝ, θ ≠ 0 → 0 ≤ kfRelativeLoss k x_b y_b ι β θ) :
    BddBelow (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0}) := by
  refine ⟨(1 / 2 : ℝ) * Real.log N, ?_⟩
  rintro _ ⟨θ, hθ : θ ≠ 0, rfl⟩
  rw [combinatorialMdlKfLoss_def]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcard : (1 : ℝ) ≤ (Convex.l0Card θ : ℝ) := by
    exact_mod_cast one_le_l0Card_of_ne_zero hθ
  have hpen : (1 / 2 : ℝ) * Real.log N ≤ (Convex.l0Card θ : ℝ) / 2 * Real.log N := by
    have hdiv : (1 / 2 : ℝ) ≤ (Convex.l0Card θ : ℝ) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv hlog
  linarith [hnonneg θ hθ]

/-- Positive MDL complexity lower bound on nonzero weights: for `1 ≤ m`, `1 ≤ N`, and nonnegative
relative loss on `θ ≠ 0`, `(1 / 2) * Real.log N ≤ sInf (combinatorialMdlKfLoss '' {θ | θ ≠ 0})`. -/
theorem half_log_le_sInf_combinatorialMdlKfLoss {B X : Type*} {m N M : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N)
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B)
    (hnonneg : ∀ θ : Fin m → ℝ, θ ≠ 0 → 0 ≤ kfRelativeLoss k x_b y_b ι β θ) :
    (1 / 2 : ℝ) * Real.log N ≤
      sInf (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0}) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let θ₀ : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
  have hθ₀ : θ₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 i₀
    simp [θ₀] at h
  have hne : (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0}).Nonempty :=
    ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨θ, hθ : θ ≠ 0, rfl⟩
  rw [combinatorialMdlKfLoss_def]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcard : (1 : ℝ) ≤ (Convex.l0Card θ : ℝ) := by
    exact_mod_cast one_le_l0Card_of_ne_zero hθ
  have hpen : (1 / 2 : ℝ) * Real.log N ≤ (Convex.l0Card θ : ℝ) / 2 * Real.log N := by
    have hdiv : (1 / 2 : ℝ) ≤ (Convex.l0Card θ : ℝ) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv hlog
  linarith [hnonneg θ hθ]

/-- Exact $2^m - 1$ nonempty combinatorial support decomposition of the infimum over nonzero
weights: when `1 ≤ m` and bounded below on `{θ : Fin m → ℝ | θ ≠ 0}`,
`sInf (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0})` equals the minimum over
all `2 ^ m - 1` nonempty subsets `S : {S : Finset (Fin m) // S.Nonempty}` of the subproblem
infima over `{θ : Fin m → ℝ | θ ≠ 0 ∧ l0Support θ ⊆ S.1}`. -/
theorem combinatorialMdlKfLoss_sInf_eq_iInf_support {B X : Type*} {m N M : ℕ}
    (hm : 1 ≤ m) (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (β : B)
    (hbdd : BddBelow (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0})) :
    sInf (combinatorialMdlKfLoss k x_b y_b ι β '' {θ : Fin m → ℝ | θ ≠ 0}) =
      ⨅ S : {S : Finset (Fin m) // S.Nonempty},
        sInf {combinatorialMdlKfLoss k x_b y_b ι β θ |
          (θ : Fin m → ℝ) (_ : θ ≠ 0) (_ : l0Support θ ⊆ S.1)} := by
  let f := combinatorialMdlKfLoss k x_b y_b ι β
  let g : {S : Finset (Fin m) // S.Nonempty} → Set ℝ :=
    fun S ↦ {f θ | (θ : Fin m → ℝ) (_ : θ ≠ 0) (_ : l0Support θ ⊆ S.1)}
  have himg : f '' {θ : Fin m → ℝ | θ ≠ 0} = ⋃ S : {S : Finset (Fin m) // S.Nonempty}, g S := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion, g]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨⟨l0Support θ, l0Support_nonempty_of_ne_zero hθ⟩, θ, hθ, Finset.Subset.rfl, rfl⟩
    · rintro ⟨_, θ, hθ, _, rfl⟩
      exact ⟨θ, hθ, rfl⟩
  have hne : ∀ S : {S : Finset (Fin m) // S.Nonempty}, (g S).Nonempty := by
    rintro ⟨S, i₀, hi₀⟩
    let θ₀ : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
    have hθ₀ : θ₀ ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 i₀
      simp [θ₀] at h
    have hsub : l0Support θ₀ ⊆ S := by
      intro i hi
      have hne_i : θ₀ i ≠ 0 := (mem_l0Support θ₀ i).mp hi
      have hi_eq : i = i₀ := by
        by_contra hne'
        simp [θ₀, hne'] at hne_i
      exact hi_eq ▸ hi₀
    exact ⟨f θ₀, θ₀, hθ₀, hsub, rfl⟩
  let S₀ : {S : Finset (Fin m) // S.Nonempty} := ⟨{⟨0, hm⟩}, Finset.singleton_nonempty _⟩
  have : Nonempty {S : Finset (Fin m) // S.Nonempty} := ⟨S₀⟩
  have hunion_ne : (⋃ S : {S : Finset (Fin m) // S.Nonempty}, g S).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne S₀
    exact ⟨y₀, Set.mem_iUnion.mpr ⟨S₀, hy₀⟩⟩
  change sInf (f '' {θ : Fin m → ℝ | θ ≠ 0}) =
    ⨅ S : {S : Finset (Fin m) // S.Nonempty}, sInf (g S)
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun S ↦ csInf_le_csInf (himg ▸ hbdd) (hne S) (Set.subset_iUnion g S)
  · refine le_csInf hunion_ne fun y hy ↦ ?_
    obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hy
    exact (ciInf_le (Finite.bddBelow_range _) S).trans
      (csInf_le ((himg ▸ hbdd).mono (Set.subset_iUnion g S)) hS)

/-- Joint `(β, θ)` $2^m - 1$ nonempty combinatorial support decomposition for Eq. (13):
when `1 ≤ m`, `[Nonempty B]`, and the joint objective is bounded below over all `(β, θ)` with
`θ ≠ 0`, `sInf {combinatorialMdlKfLoss k x_b y_b ι β θ | (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0)}`
equals the minimum over all `2 ^ m - 1` nonempty subsets `S : {S : Finset (Fin m) // S.Nonempty}`
of the joint subproblem infima over `(β, θ)` with `θ ≠ 0` and `l0Support θ ⊆ S.1`. -/
theorem combinatorialMdlKfLoss_sInf_joint_eq_iInf_support {B X : Type*} {m N M : ℕ}
    [Nonempty B] (hm : 1 ≤ m) (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X)
    (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N)
    (hbdd : BddBelow {combinatorialMdlKfLoss k x_b y_b ι β θ |
      (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0)}) :
    sInf {combinatorialMdlKfLoss k x_b y_b ι β θ |
        (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0)} =
      ⨅ S : {S : Finset (Fin m) // S.Nonempty},
        sInf {combinatorialMdlKfLoss k x_b y_b ι β θ |
          (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0) (_ : l0Support θ ⊆ S.1)} := by
  let T : Set ℝ :=
    {combinatorialMdlKfLoss k x_b y_b ι β θ | (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0)}
  let g : {S : Finset (Fin m) // S.Nonempty} → Set ℝ :=
    fun S ↦ {combinatorialMdlKfLoss k x_b y_b ι β θ |
      (β : B) (θ : Fin m → ℝ) (_ : θ ≠ 0) (_ : l0Support θ ⊆ S.1)}
  have himg : T = ⋃ S : {S : Finset (Fin m) // S.Nonempty}, g S := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, T, g]
    constructor
    · rintro ⟨β, θ, hθ, rfl⟩
      exact ⟨⟨l0Support θ, l0Support_nonempty_of_ne_zero hθ⟩, β, θ, hθ, Finset.Subset.rfl, rfl⟩
    · rintro ⟨_, β, θ, hθ, _, rfl⟩
      exact ⟨β, θ, hθ, rfl⟩
  have hne : ∀ S : {S : Finset (Fin m) // S.Nonempty}, (g S).Nonempty := by
    rintro ⟨S, i₀, hi₀⟩
    let β₀ : B := Classical.arbitrary B
    let θ₀ : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
    have hθ₀ : θ₀ ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 i₀
      simp [θ₀] at h
    have hsub : l0Support θ₀ ⊆ S := by
      intro i hi
      have hne_i : θ₀ i ≠ 0 := (mem_l0Support θ₀ i).mp hi
      have hi_eq : i = i₀ := by
        by_contra hne'
        simp [θ₀, hne'] at hne_i
      exact hi_eq ▸ hi₀
    exact ⟨combinatorialMdlKfLoss k x_b y_b ι β₀ θ₀, β₀, θ₀, hθ₀, hsub, rfl⟩
  let S₀ : {S : Finset (Fin m) // S.Nonempty} := ⟨{⟨0, hm⟩}, Finset.singleton_nonempty _⟩
  have : Nonempty {S : Finset (Fin m) // S.Nonempty} := ⟨S₀⟩
  have hunion_ne : (⋃ S : {S : Finset (Fin m) // S.Nonempty}, g S).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne S₀
    exact ⟨y₀, Set.mem_iUnion.mpr ⟨S₀, hy₀⟩⟩
  have hbddT : BddBelow T := hbdd
  change sInf T = ⨅ S : {S : Finset (Fin m) // S.Nonempty}, sInf (g S)
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun S ↦ csInf_le_csInf (himg ▸ hbddT) (hne S) (Set.subset_iUnion g S)
  · refine le_csInf hunion_ne fun y hy ↦ ?_
    obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hy
    exact (ciInf_le (Finite.bddBelow_range _) S).trans
      (csInf_le ((himg ▸ hbddT).mono (Set.subset_iUnion g S)) hS)

end CombinatorialMdlKf

/-! ### 4. Sparse Kernel Flows $L_1$ Surrogate, Convexity, and Attainment -/

section SparseKfSurrogate

/-- Continuity of `Convex.l1Norm` on `Fin m → ℝ`. -/
theorem continuous_convexL1Norm {m : ℕ} :
    Continuous (Convex.l1Norm : (Fin m → ℝ) → ℝ) := by
  rw [show (Convex.l1Norm : (Fin m → ℝ) → ℝ) = fun θ : Fin m → ℝ ↦ ∑ i : Fin m, |θ i| from rfl]
  exact by fun_prop

/-- Sparse Kernel Flows `L₁`-regularized objective
`sparseKfLoss k x_b y_b ι lam β θ = kfRelativeLoss k x_b y_b ι β θ + lam * Convex.l1Norm θ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def sparseKfLoss {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (lam : ℝ) (β : B) (θ : Fin m → ℝ) : ℝ :=
  kfRelativeLoss k x_b y_b ι β θ + lam * Convex.l1Norm θ

/-- Definitional unfolding of `sparseKfLoss`. -/
theorem sparseKfLoss_def {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (lam : ℝ) (β : B) (θ : Fin m → ℝ) :
    sparseKfLoss k x_b y_b ι lam β θ =
      kfRelativeLoss k x_b y_b ι β θ + lam * Convex.l1Norm θ :=
  rfl

/-- For `0 ≤ lam`, the scaled `ℓ₁` regularizer `θ ↦ lam * Convex.l1Norm θ` is convex on
`Fin m → ℝ`. -/
theorem convexOn_mul_l1Norm {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun θ : Fin m → ℝ ↦ lam * Convex.l1Norm θ) :=
  (Convex.convexOn_l1Norm_univ (Fin m)).smul hlam

/-- Non-convexity of the `ℓ₀` cardinality penalty `θ ↦ (Convex.l0Card θ : ℝ)` for every `1 ≤ m`,
contrasting with `Convex.convexOn_l1Norm_univ`. -/
theorem not_convexOn_l0Card {m : ℕ} (hm : 1 ≤ m) :
    ¬ ConvexOn ℝ Set.univ (fun θ : Fin m → ℝ ↦ (Convex.l0Card θ : ℝ)) := by
  classical
  intro hconv
  let i₀ : Fin m := ⟨0, hm⟩
  let θ₂ : Fin m → ℝ := Pi.single i₀ 1
  have hsup₂ : l0Support θ₂ = {i₀} := by
    ext i
    by_cases hi : i = i₀ <;> simp [θ₂, hi]
  have hnorm₂ : Convex.l0Card θ₂ = 1 := by
    rw [Convex.l0Card_eq_card_filter θ₂]
    change (l0Support θ₂).card = 1
    rw [hsup₂, Finset.card_singleton]
  have hsup_mid :
      l0Support ((1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • θ₂) = {i₀} := by
    ext i
    by_cases hi : i = i₀ <;> simp [θ₂, hi]
  have hnorm_mid :
      Convex.l0Card ((1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • θ₂) = 1 := by
    rw [Convex.l0Card_eq_card_filter _]
    change (l0Support ((1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • θ₂)).card = 1
    rw [hsup_mid, Finset.card_singleton]
  have hineq := hconv.2 (Set.mem_univ (0 : Fin m → ℝ)) (Set.mem_univ θ₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  change ((Convex.l0Card ((1 / 2 : ℝ) • (0 : Fin m → ℝ) + (1 / 2 : ℝ) • θ₂) : ℕ) : ℝ) ≤
    (1 / 2 : ℝ) * (Convex.l0Card (0 : Fin m → ℝ) : ℝ) +
      (1 / 2 : ℝ) * (Convex.l0Card θ₂ : ℝ) at hineq
  rw [hnorm_mid, Convex.l0Card_zero, hnorm₂] at hineq
  norm_num at hineq

/-- On the Euclidean unit sphere `‖θ‖ = 1` in `EuclideanSpace ℝ (Fin m)`,
`EuclideanSpace.l1Norm θ = 1` if and only if `EuclideanSpace.l0Norm θ = 1` (i.e., `θ` is a signed
standard basis vector). -/
theorem l1Norm_eq_one_iff_l0Norm_eq_one_of_norm_sq_eq_one {m : ℕ}
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : ‖θ‖ = 1) :
    EuclideanSpace.l1Norm θ = 1 ↔ EuclideanSpace.l0Norm θ = 1 := by
  classical
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
  have hsq_sum : (∑ i : Fin m, (θ i) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hθ, one_pow]
  constructor
  · intro hl1
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (EuclideanSpace.l0Norm θ) := by
      have hcs := EuclideanSpace.l1Norm_le_sqrt_l0Norm_mul_norm θ
      rw [hl1, hθ, mul_one] at hcs
      exact hcs
    have hge : 1 ≤ EuclideanSpace.l0Norm θ := EuclideanSpace.l0Norm_pos_of_ne_zero hθ_ne
    have hle : EuclideanSpace.l0Norm θ ≤ 1 := by
      rw [EuclideanSpace.l0Norm_def, Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      let s : Finset (Fin m) := {i, j}
      have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
      have hsplit1 : (1 : ℝ) = |θ i| + |θ j| + ∑ k ∈ Finset.univ \ s, |θ k| := by
        rw [← hl1, EuclideanSpace.l1Norm_def, ← Finset.sum_sdiff hs_sub, Finset.sum_pair hij]
        ring
      have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ \ s, |θ k| :=
        Finset.sum_nonneg fun k _ ↦ abs_nonneg (θ k)
      have hab_nn : 0 ≤ |θ i| + |θ j| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsq_rest : (∑ k ∈ Finset.univ \ s, |θ k| ^ 2) ≤
          (∑ k ∈ Finset.univ \ s, |θ k|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (θ k)
      have hsq_abs : (∑ k : Fin m, (θ k) ^ 2) = ∑ k : Fin m, |θ k| ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ (sq_abs (θ k)).symm
      have hsplit2 : (1 : ℝ) = |θ i| ^ 2 + |θ j| ^ 2 + ∑ k ∈ Finset.univ \ s, |θ k| ^ 2 := by
        rw [← hsq_sum, hsq_abs, ← Finset.sum_sdiff hs_sub, Finset.sum_pair hij]
        ring
      have hsq_exp : (1 : ℝ) = (|θ i| + |θ j|) ^ 2 + (∑ k ∈ Finset.univ \ s, |θ k|) ^ 2 +
          2 * (|θ i| + |θ j|) * (∑ k ∈ Finset.univ \ s, |θ k|) := by
        conv_lhs => rw [← one_pow 2, hsplit1]
        ring
      have hcross : |θ i| * |θ j| ≤ 0 := by
        nlinarith [mul_nonneg hab_nn hrest_nn]
      have hpos_ij : 0 < |θ i| * |θ j| :=
        mul_pos (abs_pos.mpr (Finset.mem_filter.mp hi).2)
          (abs_pos.mpr (Finset.mem_filter.mp hj).2)
      linarith
    omega
  · intro hl0
    have h1 : 1 ≤ EuclideanSpace.l1Norm θ := EuclideanSpace.one_le_l1Norm_of_norm_eq_one hθ
    have h2 : EuclideanSpace.l1Norm θ ≤ Real.sqrt (EuclideanSpace.l0Norm θ) := by
      simpa [hθ] using EuclideanSpace.l1Norm_le_sqrt_l0Norm_mul_norm θ
    rw [hl0, Nat.cast_one, Real.sqrt_one] at h2
    linarith

private lemma continuous_kernelGram_combinedKernel {B X : Type*} {m N : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B) (x : Fin N → X) :
    Continuous (fun θ : Fin m → ℝ ↦ kernelGram (combinedKernel k β θ) x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [kernelGram_apply, combinedKernel_apply]
  exact by fun_prop

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_skfQuadForm_combinedKernel {B X : Type*} {m N : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B) (x : Fin N → X) (y : Fin N → ℝ)
    {θ : Fin m → ℝ} (hdet : IsUnit (kernelGram (combinedKernel k β θ) x).det) :
    ContinuousAt (fun ϑ : Fin m → ℝ ↦ skfQuadForm (combinedKernel k β ϑ) x y) θ := by
  have hgram : Continuous (fun ϑ : Fin m → ℝ ↦ kernelGram (combinedKernel k β ϑ) x) :=
    continuous_kernelGram_combinedKernel k β x
  have hdet_ne : (kernelGram (combinedKernel k β θ) x).det ≠ 0 := hdet.ne_zero
  have hinv_det : ContinuousAt
      (fun ϑ : Fin m → ℝ ↦ Ring.inverse (kernelGram (combinedKernel k β ϑ) x).det) θ := by
    simp_rw [Ring.inverse_eq_inv]
    exact hgram.matrix_det.continuousAt.inv₀ hdet_ne
  have hadj : Continuous (fun ϑ : Fin m → ℝ ↦ (kernelGram (combinedKernel k β ϑ) x).adjugate) :=
    hgram.matrix_adjugate
  have hinv : ContinuousAt (fun ϑ : Fin m → ℝ ↦ (kernelGram (combinedKernel k β ϑ) x)⁻¹) θ := by
    simp_rw [Matrix.inv_def]
    exact hinv_det.smul hadj.continuousAt
  simp only [skfQuadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine continuousAt_finset_sum' Finset.univ fun i _ ↦
    continuousAt_finset_sum' Finset.univ fun j _ ↦ ?_
  have hentry : ContinuousAt
      (fun ϑ : Fin m → ℝ ↦ (kernelGram (combinedKernel k β ϑ) x)⁻¹ i j) θ :=
    ((continuous_apply j).comp
      (continuous_apply i : Continuous fun A : Matrix (Fin N) (Fin N) ℝ ↦ A i)).continuousAt.comp
      hinv
  exact continuousAt_const.mul (hentry.mul continuousAt_const)

/-- When every component kernel `k i β` is strictly positive definite, `x_b` has pairwise distinct
points, and `y_b ∘ ι ≠ 0` (with injective `ι`), `θ ↦ sparseKfLoss k x_b y_b ι lam β θ` is
continuous on `{θ : Fin m → ℝ | θ ≠ 0}`. -/
theorem continuousOn_sparseKfLoss_ne_zero {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (β : B)
    (hk : ∀ i : Fin m, Matrix.IsStrictlyPosDef (k i β))
    (x_b : Fin N → X) (hxb : Function.Injective x_b)
    (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N) (hyc : y_b ∘ ι ≠ 0) (lam : ℝ) :
    ContinuousOn (sparseKfLoss k x_b y_b ι lam β) {θ : Fin m → ℝ | θ ≠ 0} := by
  intro θ (hθ : θ ≠ 0)
  have hK : Matrix.IsStrictlyPosDef (combinedKernel k β θ) :=
    isStrictlyPosDef_combinedKernel_of_ne_zero k β hk hθ
  have hGb_pos : (kernelGram (combinedKernel k β θ) x_b).PosDef := hK.posDef_submatrix hxb
  have hGb_unit : IsUnit (kernelGram (combinedKernel k β θ) x_b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hK.isUnit_submatrix hxb)
  have hGc_unit : IsUnit (kernelGram (combinedKernel k β θ) (x_b ∘ ι)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hK.isUnit_submatrix (hxb.comp ι.injective))
  have hyb_ne : y_b ≠ 0 := fun h0 ↦ hyc (by simp [h0])
  have hqb_pos : 0 < skfQuadForm (combinedKernel k β θ) x_b y_b :=
    skfQuadForm_pos_of_posDef hGb_pos hyb_ne
  have hcont_c : ContinuousAt
      (fun ϑ : Fin m → ℝ ↦ skfQuadForm (combinedKernel k β ϑ) (x_b ∘ ι) (y_b ∘ ι)) θ :=
    continuousAt_skfQuadForm_combinedKernel k β (x_b ∘ ι) (y_b ∘ ι) hGc_unit
  have hcont_b : ContinuousAt
      (fun ϑ : Fin m → ℝ ↦ skfQuadForm (combinedKernel k β ϑ) x_b y_b) θ :=
    continuousAt_skfQuadForm_combinedKernel k β x_b y_b hGb_unit
  have hcont_loss : ContinuousAt (kfRelativeLoss k x_b y_b ι β) θ :=
    continuousAt_const.sub (hcont_c.div hcont_b hqb_pos.ne')
  have hcont_reg : ContinuousAt (fun ϑ : Fin m → ℝ ↦ lam * Convex.l1Norm ϑ) θ :=
    (continuous_const.mul continuous_convexL1Norm).continuousAt
  exact (hcont_loss.add hcont_reg).continuousWithinAt

/-- Global minimum attainment on the compact Euclidean unit sphere: when `1 ≤ m`, all component
kernels `k i β` are strictly positive definite, `x_b` has pairwise distinct points, and
`y_b ∘ ι ≠ 0` (with `ι : Fin M ↪ Fin N`), `θ ↦ sparseKfLoss k x_b y_b ι lam β θ` attains its
global minimum on `{θ : EuclideanSpace ℝ (Fin m) | ‖θ‖ = 1}`. -/
theorem exists_isMinOn_sparseKfLoss_sphere {B X : Type*} {m N M : ℕ}
    (hm : 1 ≤ m) (k : Fin m → B → X → X → ℝ) (β : B)
    (hk : ∀ i : Fin m, Matrix.IsStrictlyPosDef (k i β))
    (x_b : Fin N → X) (hxb : Function.Injective x_b)
    (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N) (hyc : y_b ∘ ι ≠ 0) (lam : ℝ) :
    ∃ θ ∈ {θ : EuclideanSpace ℝ (Fin m) | ‖θ‖ = 1},
      IsMinOn (fun ϑ : EuclideanSpace ℝ (Fin m) ↦ sparseKfLoss k x_b y_b ι lam β ϑ)
        {θ : EuclideanSpace ℝ (Fin m) | ‖θ‖ = 1} θ := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {θ : EuclideanSpace ℝ (Fin m) | ‖θ‖ = 1}
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    ext θ
    simp [S]
  have hS_compact : IsCompact S := hS_eq ▸ isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), ?_⟩
    rw [Set.mem_ofPred_eq, EuclideanSpace.norm_eq]
    simp
  have hcoe_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin m) ↦ (θ : Fin m → ℝ)) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
  have hcont_on : ContinuousOn
      (fun ϑ : EuclideanSpace ℝ (Fin m) ↦ sparseKfLoss k x_b y_b ι lam β ϑ) S := by
    refine (continuousOn_sparseKfLoss_ne_zero k β hk x_b hxb y_b ι hyc lam).comp
      hcoe_cont.continuousOn fun θ (hθ : ‖θ‖ = 1) ↦ ?_
    intro h0
    have hθ0 : θ = 0 := PiLp.ext fun i ↦ congrFun h0 i
    rw [hθ0, norm_zero] at hθ
    exact zero_ne_one hθ
  exact hS_compact.exists_isMinOn hS_ne hcont_on

private lemma convexL1Norm_eq_zero_iff {m : ℕ} (θ : Fin m → ℝ) :
    Convex.l1Norm θ = 0 ↔ θ = 0 := by
  rw [Convex.l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (θ i))]
  simp [funext_iff]

/-- Global minimum attainment on the compact `L₁` unit sphere
`{θ : Fin m → ℝ | Convex.l1Norm θ = 1}`: under the hypotheses of
`exists_isMinOn_sparseKfLoss_sphere`, `sparseKfLoss k x_b y_b ι lam β` also attains its minimum on
`{θ : Fin m → ℝ | Convex.l1Norm θ = 1}`. -/
theorem exists_isMinOn_sparseKfLoss_l1Sphere {B X : Type*} {m N M : ℕ}
    (hm : 1 ≤ m) (k : Fin m → B → X → X → ℝ) (β : B)
    (hk : ∀ i : Fin m, Matrix.IsStrictlyPosDef (k i β))
    (x_b : Fin N → X) (hxb : Function.Injective x_b)
    (y_b : Fin N → ℝ) (ι : Fin M ↪ Fin N) (hyc : y_b ∘ ι ≠ 0) (lam : ℝ) :
    ∃ θ ∈ {θ : Fin m → ℝ | Convex.l1Norm θ = 1},
      IsMinOn (sparseKfLoss k x_b y_b ι lam β) {θ : Fin m → ℝ | Convex.l1Norm θ = 1} θ := by
  let S : Set (Fin m → ℝ) := {θ : Fin m → ℝ | Convex.l1Norm θ = 1}
  have hS_closed : IsClosed S := isClosed_eq continuous_convexL1Norm continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun θ (hθ : Convex.l1Norm θ = 1) ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, ← hθ, Convex.l1Norm_def]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (θ j)) (Finset.mem_univ i)
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hS_ne : S.Nonempty := by
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
    simp only [S, Set.mem_ofPred_eq, Convex.l1Norm_def, Pi.single_apply]
    simp_rw [apply_ite abs, abs_one, abs_zero]
    rw [Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ (1 : ℝ))]
    simp
  have hcont_on : ContinuousOn (sparseKfLoss k x_b y_b ι lam β) S := by
    refine (continuousOn_sparseKfLoss_ne_zero k β hk x_b hxb y_b ι hyc lam).mono ?_
    intro θ (hθ : Convex.l1Norm θ = 1) h0
    rw [h0, Convex.l1Norm_zero] at hθ
    exact zero_ne_one hθ
  exact hS_compact.exists_isMinOn hS_ne hcont_on

/-- Connection between `sparseKfLoss` and `rmlObjective`: `sparseKfLoss` is an instance of
`rmlObjective` with regularization penalty `Convex.l1Norm` and regularization weight `lam`. -/
theorem sparseKfLoss_eq_rmlObjective {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (lam : ℝ) (β : B) (θ : Fin m → ℝ) :
    sparseKfLoss k x_b y_b ι lam β θ =
      rmlObjective (fun y_hat _ ↦ y_hat) (Convex.l1Norm (n := Fin m)) lam
        (fun _ : Fin 1 ↦ ()) (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun ϑ _ ↦ kfRelativeLoss k x_b y_b ι β ϑ) θ := by
  rw [sparseKfLoss_def, rmlObjective_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]

/-- On any `L₁` sphere `{θ : Fin m → ℝ | Convex.l1Norm θ = r}`, minimizing `sparseKfLoss` is
equivalent to minimizing `kfRelativeLoss`. -/
theorem isMinOn_sparseKfLoss_l1Sphere_iff {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) (lam r : ℝ) (β : B) {θ : Fin m → ℝ} (hθ : Convex.l1Norm θ = r) :
    IsMinOn (sparseKfLoss k x_b y_b ι lam β) {ϑ : Fin m → ℝ | Convex.l1Norm ϑ = r} θ ↔
      IsMinOn (kfRelativeLoss k x_b y_b ι β) {ϑ : Fin m → ℝ | Convex.l1Norm ϑ = r} θ := by
  refine ⟨fun hmin ϑ (hϑ : Convex.l1Norm ϑ = r) ↦ ?_,
    fun hmin ϑ (hϑ : Convex.l1Norm ϑ = r) ↦ ?_⟩
  · have hle : sparseKfLoss k x_b y_b ι lam β θ ≤ sparseKfLoss k x_b y_b ι lam β ϑ :=
      hmin hϑ
    rw [sparseKfLoss_def, sparseKfLoss_def, hθ, hϑ] at hle
    exact (add_le_add_iff_right (lam * r)).mp hle
  · have hle : kfRelativeLoss k x_b y_b ι β θ ≤ kfRelativeLoss k x_b y_b ι β ϑ :=
      hmin hϑ
    change sparseKfLoss k x_b y_b ι lam β θ ≤ sparseKfLoss k x_b y_b ι lam β ϑ
    rw [sparseKfLoss_def, sparseKfLoss_def, hθ, hϑ]
    exact (add_le_add_iff_right (lam * r)).mpr hle

/-- Rescaled sublevel optimality: for `0 < lam` and `0 < r` (in particular `r = 1`), any
minimizer `θ*` of `sparseKfLoss k x_b y_b ι lam β` on `{θ | Convex.l1Norm θ = r}` minimizes
`kfRelativeLoss k x_b y_b ι β` over all nonzero vectors and over the nonzero sublevel ball
`{θ | θ ≠ 0 ∧ Convex.l1Norm θ ≤ r}`, with strict radial shrinkage
`sparseKfLoss ... (c • θ_star) < sparseKfLoss ... θ_star` for `0 < c < 1` and exact rescaled
comparison `sparseKfLoss ... θ_star ≤ sparseKfLoss ... ((r / Convex.l1Norm θ) • θ)`. -/
theorem sparseKfLoss_rescaled_sublevel {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) (β : B)
    {θ_star : Fin m → ℝ} (hθ_mem : Convex.l1Norm θ_star = r)
    (hmin : IsMinOn (sparseKfLoss k x_b y_b ι lam β)
      {θ : Fin m → ℝ | Convex.l1Norm θ = r} θ_star) :
    (∀ θ : Fin m → ℝ, θ ≠ 0 →
      kfRelativeLoss k x_b y_b ι β θ_star ≤ kfRelativeLoss k x_b y_b ι β θ ∧
        sparseKfLoss k x_b y_b ι lam β θ_star ≤
          sparseKfLoss k x_b y_b ι lam β ((r / Convex.l1Norm θ) • θ)) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 →
      sparseKfLoss k x_b y_b ι lam β (c • θ_star) <
        sparseKfLoss k x_b y_b ι lam β θ_star) ∧
    IsMinOn (kfRelativeLoss k x_b y_b ι β)
      {θ : Fin m → ℝ | θ ≠ 0 ∧ Convex.l1Norm θ ≤ r} θ_star := by
  have hrel_min :
      IsMinOn (kfRelativeLoss k x_b y_b ι β) {θ : Fin m → ℝ | Convex.l1Norm θ = r} θ_star :=
    (isMinOn_sparseKfLoss_l1Sphere_iff k x_b y_b ι lam r β hθ_mem).mp hmin
  have hnz : ∀ θ : Fin m → ℝ, θ ≠ 0 →
      kfRelativeLoss k x_b y_b ι β θ_star ≤ kfRelativeLoss k x_b y_b ι β θ ∧
        sparseKfLoss k x_b y_b ι lam β θ_star ≤
          sparseKfLoss k x_b y_b ι lam β ((r / Convex.l1Norm θ) • θ) := by
    intro θ hθ
    have hl1_pos : 0 < Convex.l1Norm θ :=
      lt_of_le_of_ne (Convex.l1Norm_nonneg θ)
        (Ne.symm ((convexL1Norm_eq_zero_iff θ).not.mpr hθ))
    have hc_pos : 0 < r / Convex.l1Norm θ := div_pos hr hl1_pos
    have hscaled_mem : Convex.l1Norm ((r / Convex.l1Norm θ) • θ) = r := by
      rw [Convex.l1Norm_smul, abs_of_pos hc_pos, div_mul_cancel₀ r hl1_pos.ne']
    have hrel_le : kfRelativeLoss k x_b y_b ι β θ_star ≤ kfRelativeLoss k x_b y_b ι β θ := by
      have h1 : kfRelativeLoss k x_b y_b ι β θ_star ≤
          kfRelativeLoss k x_b y_b ι β ((r / Convex.l1Norm θ) • θ) := hrel_min hscaled_mem
      rwa [kfLoss_scale_invariant k x_b y_b ι β hc_pos.ne' θ] at h1
    refine ⟨hrel_le, ?_⟩
    rw [sparseKfLoss_def, sparseKfLoss_def, hθ_mem, hscaled_mem,
      kfLoss_scale_invariant k x_b y_b ι β hc_pos.ne' θ]
    exact (add_le_add_iff_right (lam * r)).mpr hrel_le
  refine ⟨hnz, fun {c} hc0 hc1 ↦ ?_, fun θ hθ ↦ (hnz θ hθ.1).1⟩
  rw [sparseKfLoss_def, sparseKfLoss_def,
    kfLoss_scale_invariant k x_b y_b ι β hc0.ne' θ_star,
    Convex.l1Norm_smul, abs_of_pos hc0, hθ_mem]
  have hcr : lam * (c * r) < lam * r := mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hr hc1) hlam
  linarith

/-- Non-existence of an unconstrained minimizer on `{θ : Fin m → ℝ | θ ≠ 0}` for `0 < lam`:
because `kfRelativeLoss` is degree-0 scale-invariant (`kfLoss_scale_invariant`) while
`Convex.l1Norm` is positively homogeneous of degree 1 and strictly positive on `θ ≠ 0`,
halving `θ ↦ (1 / 2 : ℝ) • θ` strictly decreases `sparseKfLoss` at fixed `β`, motivating the
compact unit-sphere constraint (`‖θ‖ = 1` or `Convex.l1Norm θ = 1`) added by the formalization
for Eq. (14). -/
theorem not_exists_isMinOn_sparseKfLoss_ne_zero {B X : Type*} {m N M : ℕ}
    (k : Fin m → B → X → X → ℝ) (x_b : Fin N → X) (y_b : Fin N → ℝ)
    (ι : Fin M ↪ Fin N) {lam : ℝ} (hlam : 0 < lam) (β : B) :
    ¬ ∃ θ ∈ {θ : Fin m → ℝ | θ ≠ 0},
      IsMinOn (sparseKfLoss k x_b y_b ι lam β) {θ : Fin m → ℝ | θ ≠ 0} θ := by
  rintro ⟨θ, hθ : θ ≠ 0, hmin⟩
  have hhalf_ne : ((1 / 2 : ℝ) • θ) ≠ 0 := smul_ne_zero (by norm_num) hθ
  have hle : sparseKfLoss k x_b y_b ι lam β θ ≤
      sparseKfLoss k x_b y_b ι lam β ((1 / 2 : ℝ) • θ) := hmin hhalf_ne
  have hl1_pos : 0 < Convex.l1Norm θ :=
    lt_of_le_of_ne (Convex.l1Norm_nonneg θ)
      (Ne.symm ((convexL1Norm_eq_zero_iff θ).not.mpr hθ))
  rw [sparseKfLoss_def, sparseKfLoss_def,
    kfLoss_scale_invariant k x_b y_b ι β (by norm_num) θ,
    Convex.l1Norm_smul, abs_of_pos (by norm_num)] at hle
  have hlt : lam * ((1 / 2 : ℝ) * Convex.l1Norm θ) < lam * Convex.l1Norm θ :=
    mul_lt_mul_of_pos_left (by linarith) hlam
  linarith

end SparseKfSurrogate

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witness -/

section ConcreteWitness

/-- Two-kernel family on `EuclideanSpace ℝ (Fin 2)` combining `gaussianKernel (β 0)` and
`laplaceKernel (β 1)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def euclideanTwoSkfKernels :
    Fin 2 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun β ↦ gaussianKernel (β 0), fun β ↦ laplaceKernel (β 1)]

/-- Default unit bandwidth parameter vector `β = ![1, 1]` for `euclideanTwoSkfKernels`. -/
@[expose, nolint defsWithUnderscore] def euclideanTwoSkfBeta : Fin 2 → ℝ := ![1, 1]

/-- Four non-collinear sample points `(0, 0), (1, 0), (0, 1), (1, 1)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def euclideanTwoSkfPoints :
    Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]]

/-- Sample target values `![1, 2, 0, 1]` on the four sample points. -/
@[expose, nolint defsWithUnderscore] def euclideanTwoSkfLabels : Fin 4 → ℝ := ![1, 2, 0, 1]

/-- Two-point subsample embedding `Fin 2 ↪ Fin 4` selecting indices `0` and `1`. -/
@[expose, nolint defsWithUnderscore] def euclideanTwoSkfSubsample : Fin 2 ↪ Fin 4 :=
  ⟨![0, 1], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The four witness sample points `euclideanTwoSkfPoints` are pairwise distinct. -/
theorem euclideanTwoSkfPoints_injective : Function.Injective euclideanTwoSkfPoints := by
  intro i j hij
  have h0 : euclideanTwoSkfPoints i 0 = euclideanTwoSkfPoints j 0 := congrArg (· 0) hij
  have h1 : euclideanTwoSkfPoints i 1 = euclideanTwoSkfPoints j 1 := congrArg (· 1) hij
  fin_cases i <;> fin_cases j <;> simp_all [euclideanTwoSkfPoints]

/-- Combined non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying injectivity of the
full sample and subsample, strict positive definiteness of `combinedKernel` for all `θ ≠ 0`,
nonsingularity of the nodal Gram matrix, positivity of the inverse Gram quadratic form, relative
error bounds in `[0, 1]`, combinatorial `2^2 - 1 = 3` nonempty support decomposition with MDL
lower bound `(1 / 2) * Real.log 4`, and global minimum attainment of `sparseKfLoss` on the unit
sphere. -/
theorem euclideanTwoSkfWitness :
    Function.Injective euclideanTwoSkfPoints ∧
    Function.Injective euclideanTwoSkfSubsample ∧
    (∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      Matrix.IsStrictlyPosDef
        (combinedKernel euclideanTwoSkfKernels euclideanTwoSkfBeta θ)) ∧
    (∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      IsUnit
        (kernelGram (combinedKernel euclideanTwoSkfKernels euclideanTwoSkfBeta θ)
          euclideanTwoSkfPoints).det) ∧
    (∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      0 < skfQuadForm (combinedKernel euclideanTwoSkfKernels euclideanTwoSkfBeta θ)
        euclideanTwoSkfPoints euclideanTwoSkfLabels) ∧
    (∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      0 ≤ kfRelativeLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta θ ∧
      kfRelativeLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta θ ≤ 1) ∧
    ((1 / 2 : ℝ) * Real.log 4 ≤
      sInf (combinatorialMdlKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta ''
          {θ : Fin 2 → ℝ | θ ≠ 0}) ∧
      sInf (combinatorialMdlKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta ''
          {θ : Fin 2 → ℝ | θ ≠ 0}) =
        ⨅ S : {S : Finset (Fin 2) // S.Nonempty},
          sInf {combinatorialMdlKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
            euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta θ |
            (θ : Fin 2 → ℝ) (_ : θ ≠ 0) (_ : l0Support θ ⊆ S.1)}) ∧
    (∀ lam : ℝ,
      ∃ θ ∈ {θ : EuclideanSpace ℝ (Fin 2) | ‖θ‖ = 1},
        IsMinOn
          (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦
            sparseKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
              euclideanTwoSkfLabels euclideanTwoSkfSubsample lam euclideanTwoSkfBeta ϑ)
          {θ : EuclideanSpace ℝ (Fin 2) | ‖θ‖ = 1} θ) := by
  have hk_spd : ∀ i : Fin 2,
      Matrix.IsStrictlyPosDef (euclideanTwoSkfKernels i euclideanTwoSkfBeta) := by
    intro i
    fin_cases i
    · simpa [euclideanTwoSkfKernels, euclideanTwoSkfBeta] using
        isStrictlyPosDef_gaussianKernel 2 one_ne_zero
    · simpa [euclideanTwoSkfKernels, euclideanTwoSkfBeta] using
        isStrictlyPosDef_laplaceKernel 2 zero_lt_one
  have hcomb_spd : ∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      Matrix.IsStrictlyPosDef
        (combinedKernel euclideanTwoSkfKernels euclideanTwoSkfBeta θ) :=
    fun θ hθ ↦ isStrictlyPosDef_combinedKernel_of_ne_zero
      euclideanTwoSkfKernels euclideanTwoSkfBeta hk_spd hθ
  have hy_ne : euclideanTwoSkfLabels ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    simp [euclideanTwoSkfLabels] at h
  have hyc_ne : euclideanTwoSkfLabels ∘ euclideanTwoSkfSubsample ≠ 0 := fun h0 ↦ by
    have h : (1 : ℝ) = 0 := congrFun h0 0
    exact one_ne_zero h
  have hloss_bounds : ∀ θ : Fin 2 → ℝ, θ ≠ 0 →
      0 ≤ kfRelativeLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta θ ∧
      kfRelativeLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta θ ≤ 1 :=
    fun θ hθ ↦ kfRelativeLoss_nonneg_and_le_one
      euclideanTwoSkfKernels euclideanTwoSkfBeta (fun i ↦ (hk_spd i).posSemidef) θ
      euclideanTwoSkfPoints euclideanTwoSkfLabels euclideanTwoSkfSubsample
      ((Matrix.isUnit_iff_isUnit_det _).mp
        ((hcomb_spd θ hθ).isUnit_submatrix euclideanTwoSkfPoints_injective))
      ((Matrix.isUnit_iff_isUnit_det _).mp
        ((hcomb_spd θ hθ).isUnit_submatrix
          (euclideanTwoSkfPoints_injective.comp euclideanTwoSkfSubsample.injective)))
  have hbdd_comb :
      BddBelow (combinatorialMdlKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
        euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta ''
          {θ : Fin 2 → ℝ | θ ≠ 0}) :=
    bddBelow_combinatorialMdlKfLoss euclideanTwoSkfKernels euclideanTwoSkfPoints
      euclideanTwoSkfLabels euclideanTwoSkfSubsample euclideanTwoSkfBeta (by omega : 1 ≤ 4)
      (fun θ hθ ↦ (hloss_bounds θ hθ).1)
  refine ⟨euclideanTwoSkfPoints_injective, euclideanTwoSkfSubsample.injective, hcomb_spd,
    fun θ hθ ↦ (Matrix.isUnit_iff_isUnit_det _).mp
      ((hcomb_spd θ hθ).isUnit_submatrix euclideanTwoSkfPoints_injective),
    fun θ hθ ↦ skfQuadForm_pos_of_posDef
      ((hcomb_spd θ hθ).posDef_submatrix euclideanTwoSkfPoints_injective) hy_ne,
    hloss_bounds,
    ⟨by simpa using (half_log_le_sInf_combinatorialMdlKfLoss (by omega : 1 ≤ 2) (by omega : 1 ≤ 4)
        euclideanTwoSkfKernels euclideanTwoSkfPoints euclideanTwoSkfLabels
        euclideanTwoSkfSubsample euclideanTwoSkfBeta (fun θ hθ ↦ (hloss_bounds θ hθ).1)),
      combinatorialMdlKfLoss_sInf_eq_iInf_support (by omega : 1 ≤ 2)
        euclideanTwoSkfKernels euclideanTwoSkfPoints euclideanTwoSkfLabels
        euclideanTwoSkfSubsample euclideanTwoSkfBeta hbdd_comb⟩,
    fun lam ↦ exists_isMinOn_sparseKfLoss_sphere (by omega : 1 ≤ 2)
      euclideanTwoSkfKernels euclideanTwoSkfBeta hk_spd
      euclideanTwoSkfPoints euclideanTwoSkfPoints_injective
      euclideanTwoSkfLabels euclideanTwoSkfSubsample hyc_ne lam⟩

end ConcreteWitness

end Papers.arxiv_2311_12624

end
