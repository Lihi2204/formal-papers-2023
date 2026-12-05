module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Ellison, "Realizing abstract simplicial complexes with specified edge lengths",
arXiv:2312.05376 (v1), https://arxiv.org/abs/2312.05376v1. Original paper copyright (c) 2023
Matthew Ellison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Perturbing Simplicial Vertex Configurations to Prescribed Edge Lengths

This module formalizes the edge-length perturbation analysis for finite abstract simplicial
complexes realized in $\mathbb{R}^d$. Given an abstract simplicial complex $K$ on a finite vertex
type $V$, we study the smooth quadratic map
$$l^2 : (\mathbb{R}^d)^V \longrightarrow \mathbb{R}^{E(K)}$$
sending a vertex configuration $\alpha$ to the vector of squared Euclidean edge lengths of the
$1$-cells of $K$. When $\dim \mathbb{R}^{E(K)} \le \dim (\mathbb{R}^d)^V$, the smallest singular
value $\sigma_{\min} > 0$ of the Fréchet derivative $Dl^2(\alpha)$ controls the inverse of the
restriction of $Dl^2(\alpha)$ to $(\ker Dl^2(\alpha))^\perp$. Combining the exact second-order
expansion of $l^2$ with Brouwer's fixed-point theorem yields explicit quantitative balls around
$l^2(\alpha)$ in the image of balls around $\alpha$, sufficient conditions for realizing target
squared edge lengths $l^2_*$, and an explicit upper bound on the perturbation norm
$\|\alpha^* - \alpha\|$.

## Main declarations

* `Papers.arxiv_2312_05376.minSingularValue`: the smallest singular value
  $\sigma_{\min(m, n) - 1}(A)$ of a linear map $A : E \to_{\mathbb{R}} F$ between
  finite-dimensional real inner product spaces.
* `Papers.arxiv_2312_05376.minSingularValue_mul_norm_le_of_mem_ker_orthogonal` and
  `Papers.arxiv_2312_05376.kerOrthogonalEquiv`: lower bound $\sigma_{\min} \|x\| \le \|A x\|$ on
  $(\ker A)^\perp$ and the induced continuous linear equivalence $(\ker A)^\perp \simeq_L F$ when
  $\dim F \le \dim E$ and $\sigma_{\min} > 0$.
* `Papers.arxiv_2312_05376.gradient_norm_sub_sq_left`,
  `Papers.arxiv_2312_05376.fderiv_gradient_norm_sub_sq_left_left`,
  `Papers.arxiv_2312_05376.fderiv_gradient_norm_sub_sq_left_right`: first and second derivatives
  (in both operator and coordinate forms) of $(x, y) \mapsto \|x - y\|^2$ on $\mathbb{R}^d$.
* `Papers.arxiv_2312_05376.VertexConfig`, `Papers.arxiv_2312_05376.EdgeSpace`,
  `Papers.arxiv_2312_05376.edgeSqLengthMap`, `Papers.arxiv_2312_05376.edgeSqLengthDeriv`: the
  Euclidean configuration space $(\mathbb{R}^d)^V$, edge space $\mathbb{R}^{E(K)}$, squared
  edge-length map $l^2$, and its Fréchet derivative $Dl^2(\alpha)$.
* `Papers.arxiv_2312_05376.edgeSqLengthMap_add_sub` and
  `Papers.arxiv_2312_05376.edgeSqLengthMap_add_sub_sum_single`: exact second-order Taylor
  expansion of $l^2(\alpha + \varepsilon) - l^2(\alpha)$.
* `Papers.arxiv_2312_05376.closedBall_subset_image_edgeSqLengthMap_closedBall_of_le` and
  `Papers.arxiv_2312_05376.closedBall_subset_image_edgeSqLengthMap_closedBall`: quantitative
  ball-surjection lemmas for $l^2$ around $\alpha$.
* `Papers.arxiv_2312_05376.exists_realization_of_perturbation_bounds` and
  `Papers.arxiv_2312_05376.exists_realization_norm_sub_le`: existence of a realization
  $\alpha^*$ with $l^2(\alpha^*) = l^2_*$ and explicit perturbation distance bound.

## Source correspondence

Formalizes Section 2 ("Perturbing to obtain edge lengths", lines 55–140) of Matthew Ellison,
*Realizing abstract simplicial complexes with specified edge lengths*, `arXiv:2312.05376v1`:

* `\label{l2_jac_lemma}` (lines 65–73) $\leftrightarrow$ `hasFDerivAt_norm_sub_sq_left`,
  `gradient_norm_sub_sq_left`, `deriv_norm_sub_sq_coord_left`.
* `\label{l2_hess_lemma}` (lines 76–84) $\leftrightarrow$
  `fderiv_gradient_norm_sub_sq_left_left`, `fderiv_gradient_norm_sub_sq_right_right`,
  `fderiv_gradient_norm_sub_sq_left_right`, `fderiv_gradient_norm_sub_sq_right_left`,
  `deriv_deriv_norm_sub_sq_coord_left_right`, `deriv_deriv_norm_sub_sq_coord_left_left`,
  `iteratedFDeriv_edgeSqLengthMap_eq_zero`.
* `\label{taylor_expansion}` (Eq. (1), lines 85–97) $\leftrightarrow$
  `edgeSqLengthMap_add_sub`, `edgeSqLengthMap_add_sub_sum_single`,
  `norm_edgeSqLengthMap_le`, `minSingularValue_sub_le_norm_edgeSqLengthMap_add_sub`.
* Unlabelled ball-surjection lemma (lines 99–115) $\leftrightarrow$
  `closedBall_subset_image_edgeSqLengthMap_closedBall` and
  `ball_subset_image_edgeSqLengthMap_closedBall`.
* `\label{can perturb}` (lines 117–125) $\leftrightarrow$
  `exists_realization_of_perturbation_bounds`.
* `\label{sol dist}` (lines 127–140) $\leftrightarrow$
  `exists_realization_norm_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05376

open scoped RealInnerProductSpace

/-! ### Smallest singular value and orthogonal-complement inverse bounds -/

section MinSingularValue

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The smallest singular value $\sigma_{\min(m, n) - 1}(A)$ of a linear map
$A : E \to_{\mathbb{R}} F$ between finite-dimensional real inner product spaces of dimensions
$m = \dim E$ and $n = \dim F$ (equal to $0$ when either space is zero-dimensional). -/
noncomputable def minSingularValue (A : E →ₗ[ℝ] F) : ℝ :=
  A.singularValues (min (Module.finrank ℝ E) (Module.finrank ℝ F) - 1)

theorem minSingularValue_def (A : E →ₗ[ℝ] F) :
    minSingularValue A =
      A.singularValues (min (Module.finrank ℝ E) (Module.finrank ℝ F) - 1) :=
  (rfl)

/-- The smallest singular value of a linear map is nonnegative. -/
theorem minSingularValue_nonneg (A : E →ₗ[ℝ] F) : 0 ≤ minSingularValue A :=
  A.singularValues_nonneg _

/-- When $\dim F \le \dim E$, the smallest singular value of $A : E \to_{\mathbb{R}} F$ is the
$(\dim F - 1)$-th singular value. -/
theorem minSingularValue_eq_of_finrank_le (A : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    minSingularValue A = A.singularValues (Module.finrank ℝ F - 1) := by
  rw [minSingularValue_def, min_eq_right h]

/-- When $\dim E \le \dim F$, the smallest singular value of $A : E \to_{\mathbb{R}} F$ is the
$(\dim E - 1)$-th singular value. -/
theorem minSingularValue_eq_of_le_finrank (A : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    minSingularValue A = A.singularValues (Module.finrank ℝ E - 1) := by
  rw [minSingularValue_def, min_eq_left h]

/-- Postcomposing with a linear isometric equivalence preserves the smallest singular value. -/
@[simp]
theorem minSingularValue_linearIsometryEquiv_comp (U : F ≃ₗᵢ[ℝ] G) (A : E →ₗ[ℝ] F) :
    minSingularValue ((U : F →ₗ[ℝ] G) ∘ₗ A) = minSingularValue A := by
  rw [minSingularValue_def, minSingularValue_def, LinearMap.singularValues_linearIsometryEquiv_comp,
    U.toLinearEquiv.finrank_eq]

/-- Precomposing with a linear isometric equivalence preserves the smallest singular value. -/
@[simp]
theorem minSingularValue_comp_linearIsometryEquiv (A : E →ₗ[ℝ] F) (V : G ≃ₗᵢ[ℝ] E) :
    minSingularValue (A ∘ₗ (V : G →ₗ[ℝ] E)) = minSingularValue A := by
  rw [minSingularValue_def, minSingularValue_def, LinearMap.singularValues_comp_linearIsometryEquiv,
    V.toLinearEquiv.finrank_eq]

/-- If the smallest singular value of $A : E \to_{\mathbb{R}} F$ is strictly positive, then both
$E$ and $F$ have strictly positive dimension. -/
theorem finrank_pos_of_minSingularValue_pos {A : E →ₗ[ℝ] F} (h : 0 < minSingularValue A) :
    0 < Module.finrank ℝ E ∧ 0 < Module.finrank ℝ F := by
  constructor
  · by_contra! hE
    have h0 : minSingularValue A = 0 :=
      A.singularValues_of_finrank_le (by omega)
    linarith
  · by_contra! hF
    have h0 : minSingularValue A = 0 :=
      A.singularValues_of_finrank_le_right (by omega)
    linarith

/-- If $\dim F \le \dim E$ and $A$ has strictly positive smallest singular value, then $A$ is
surjective. -/
theorem surjective_of_minSingularValue_pos_of_finrank_le {A : E →ₗ[ℝ] F}
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A) :
    Function.Surjective A := by
  have hF : 0 < Module.finrank ℝ F := (finrank_pos_of_minSingularValue_pos hσ).2
  rw [minSingularValue_eq_of_finrank_le A hdim,
    LinearMap.singularValues_pos_iff_lt_finrank_range] at hσ
  have hle : Module.finrank ℝ (LinearMap.range A) ≤ Module.finrank ℝ F :=
    Submodule.finrank_le _
  have heq : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ F := by omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq)

/-- On the orthogonal complement $(\ker A)^\perp$, a linear map $A : E \to_{\mathbb{R}} F$ with
$\dim F \le \dim E$ and $\sigma_{\min}(A) > 0$ expands norms by at least $\sigma_{\min}(A)$. -/
theorem minSingularValue_mul_norm_le_of_mem_ker_orthogonal {A : E →ₗ[ℝ] F}
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A)
    {x : E} (hx : x ∈ (LinearMap.ker A)ᗮ) :
    minSingularValue A * ‖x‖ ≤ ‖A x‖ := by
  have hF : 0 < Module.finrank ℝ F := (finrank_pos_of_minSingularValue_pos hσ).2
  rw [minSingularValue_eq_of_finrank_le A hdim]
  refine A.singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]
  intro i hi
  have hle : Module.finrank ℝ F ≤ (i : ℕ) := by
    simp only [Set.mem_ofPred_eq, not_le] at hi
    omega
  have hker : A.rightSingularBasis i ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, A.apply_rightSingularBasis_eq_zero_iff]
    exact A.singularValues_of_finrank_le_right hle
  rw [A.rightSingularBasis.repr_apply_apply]
  exact (Submodule.mem_orthogonal (LinearMap.ker A) x).mp hx _ hker

private lemma bijective_comp_kerOrthogonal_subtype (A : E →ₗ[ℝ] F)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A) :
    Function.Bijective (A.comp (LinearMap.ker A)ᗮ.subtype) := by
  have hinj : Function.Injective (A.comp (LinearMap.ker A)ᗮ.subtype) := by
    intro u v huv
    have hsub : A (((u - v : (LinearMap.ker A)ᗮ) : E)) = 0 := by
      rw [Submodule.coe_sub, map_sub, sub_eq_zero]
      exact huv
    have hle := minSingularValue_mul_norm_le_of_mem_ker_orthogonal hdim hσ (u - v).2
    rw [hsub, norm_zero] at hle
    exact sub_eq_zero.mp (Subtype.ext <| norm_le_zero_iff.mp <|
      nonpos_of_mul_nonpos_right hle hσ)
  refine ⟨hinj, ?_⟩
  have hsurj := surjective_of_minSingularValue_pos_of_finrank_le hdim hσ
  have hran : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ F := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
  have h2 := LinearMap.finrank_range_add_finrank_ker A
  have hfin : Module.finrank ℝ (LinearMap.ker A)ᗮ = Module.finrank ℝ F := by omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

/-- When $\dim F \le \dim E$ and $\sigma_{\min}(A) > 0$, restricting $A : E \to_{\mathbb{R}} F$ to
$(\ker A)^\perp$ yields a continuous linear equivalence $(\ker A)^\perp \simeq_L F$. -/
noncomputable def kerOrthogonalEquiv (A : E →ₗ[ℝ] F)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A) :
    (LinearMap.ker A)ᗮ ≃L[ℝ] F :=
  (LinearEquiv.ofBijective (A.comp (LinearMap.ker A)ᗮ.subtype)
    (bijective_comp_kerOrthogonal_subtype A hdim hσ)).toContinuousLinearEquiv

@[simp, grind =]
theorem kerOrthogonalEquiv_apply (A : E →ₗ[ℝ] F)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A)
    (x : (LinearMap.ker A)ᗮ) :
    kerOrthogonalEquiv A hdim hσ x = A x :=
  (rfl)

/-- Applying $A$ to `(kerOrthogonalEquiv A hdim hσ).symm y` recovers $y$. -/
@[simp, grind =]
theorem apply_kerOrthogonalEquiv_symm (A : E →ₗ[ℝ] F)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A)
    (y : F) :
    A ((kerOrthogonalEquiv A hdim hσ).symm y : E) = y := by
  change kerOrthogonalEquiv A hdim hσ ((kerOrthogonalEquiv A hdim hσ).symm y) = y
  exact (kerOrthogonalEquiv A hdim hσ).apply_symm_apply y

/-- The minimum-norm right inverse `(kerOrthogonalEquiv A hdim hσ).symm` satisfies
$\sigma_{\min}(A) \|e^{-1}(y)\| \le \|y\|$ for every $y \in F$. -/
theorem minSingularValue_mul_norm_kerOrthogonalEquiv_symm_le (A : E →ₗ[ℝ] F)
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) (hσ : 0 < minSingularValue A)
    (y : F) :
    minSingularValue A * ‖((kerOrthogonalEquiv A hdim hσ).symm y : E)‖ ≤ ‖y‖ := by
  simpa [apply_kerOrthogonalEquiv_symm] using
    minSingularValue_mul_norm_le_of_mem_ker_orthogonal hdim hσ
      ((kerOrthogonalEquiv A hdim hσ).symm y).2

end MinSingularValue

/-! ### First and second derivatives of squared Euclidean distance -/

section NormSubSqDerivatives

variable {d : ℕ}

private lemma toLp_update_eq_add_smul_single (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp i t) =
      x + (t - x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

private lemma hasDerivAt_toLp_update (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update x.ofLp i t))
      (EuclideanSpace.single i (1 : ℝ)) t₀ := by
  simp_rw [toLp_update_eq_add_smul_single x i]
  have h1 : HasDerivAt (fun t : ℝ ↦ t - x i) (1 : ℝ) t₀ := (hasDerivAt_id t₀).sub_const (x i)
  simpa using (h1.smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x

/-- The Fréchet derivative of $z \mapsto \|z - y\|^2$ at $x \in \mathbb{R}^d$ is
$2 \langle x - y, \cdot \rangle$. -/
theorem hasFDerivAt_norm_sub_sq_left (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - y)) x := by
  refine (((hasFDerivAt_id x).sub_const y).norm_sq).congr_fderiv ?_
  ext w
  simp [Nat.cast_ofNat]

/-- The Fréchet derivative of $z \mapsto \|x - z\|^2$ at $y \in \mathbb{R}^d$ is
$2 \langle y - x, \cdot \rangle$. -/
theorem hasFDerivAt_norm_sub_sq_right (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (y - x)) y := by
  simp_rw [norm_sub_rev x]
  exact hasFDerivAt_norm_sub_sq_left y x

/-- Explicit formula for `fderiv` of $z \mapsto \|z - y\|^2$ at $x \in \mathbb{R}^d$. -/
theorem fderiv_norm_sub_sq_left (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ (x - y) :=
  (hasFDerivAt_norm_sub_sq_left x y).fderiv

/-- Explicit formula for `fderiv` of $z \mapsto \|x - z\|^2$ at $y \in \mathbb{R}^d$. -/
theorem fderiv_norm_sub_sq_right (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - z‖ ^ 2) y =
      (2 : ℝ) • innerSL ℝ (y - x) :=
  (hasFDerivAt_norm_sub_sq_right x y).fderiv

/-- The gradient of $z \mapsto \|z - y\|^2$ at $x \in \mathbb{R}^d$ is $2(x - y)$. -/
theorem gradient_norm_sub_sq_left (x y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - y‖ ^ 2) x = (2 : ℝ) • (x - y) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_norm_sub_sq_left x y).congr_fderiv ?_
  ext w
  simp

/-- The gradient of $z \mapsto \|x - z\|^2$ at $y \in \mathbb{R}^d$ is $2(y - x)$. -/
theorem gradient_norm_sub_sq_right (x y : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖x - z‖ ^ 2) y = (2 : ℝ) • (y - x) := by
  simp_rw [norm_sub_rev x]
  exact gradient_norm_sub_sq_left y x

/-- Coordinate partial derivative of $\|x - y\|^2$ with respect to the $i$-th coordinate of $x$,
stated via `HasDerivAt`. -/
theorem hasDerivAt_norm_sub_sq_coord_left (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ ‖WithLp.toLp 2 (Function.update x.ofLp i t) - y‖ ^ 2)
      (2 * (x i - y i)) (x i) := by
  let z₀ := WithLp.toLp 2 (Function.update x.ofLp i (x i))
  have h1 : z₀ = x := by
    ext j
    simp [z₀]
  have hcomp := (hasFDerivAt_norm_sub_sq_left z₀ y).comp_hasDerivAt (x i)
    (hasDerivAt_toLp_update x i (x i))
  rw [h1] at hcomp
  refine (show HasDerivAt (fun t : ℝ ↦ ‖WithLp.toLp 2 (Function.update x.ofLp i t) - y‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (x - y)) (EuclideanSpace.single i (1 : ℝ))) (x i) from hcomp
    ).congr_deriv ?_
  rw [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- Coordinate partial derivative $\frac{\partial}{\partial x_i} \|x - y\|^2 = 2(x_i - y_i)$. -/
theorem deriv_norm_sub_sq_coord_left (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    deriv (fun t : ℝ ↦ ‖WithLp.toLp 2 (Function.update x.ofLp i t) - y‖ ^ 2) (x i) =
      2 * (x i - y i) :=
  (hasDerivAt_norm_sub_sq_coord_left x y i).deriv

/-- Operator second partial derivative $\frac{\partial^2}{\partial x^2} \|x - y\|^2 = 2 I$. -/
theorem fderiv_gradient_norm_sub_sq_left_left (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient (fun w ↦ ‖w - y‖ ^ 2) z) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  simp_rw [gradient_norm_sub_sq_left]
  exact (((hasFDerivAt_id x).sub_const y).const_smul (c := (2 : ℝ))).fderiv

/-- Operator second partial derivative $\frac{\partial^2}{\partial y^2} \|x - y\|^2 = 2 I$. -/
theorem fderiv_gradient_norm_sub_sq_right_right (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient (fun w ↦ ‖x - w‖ ^ 2) z) y =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  simp_rw [gradient_norm_sub_sq_right]
  exact (((hasFDerivAt_id y).sub_const x).const_smul (c := (2 : ℝ))).fderiv

/-- Mixed operator second partial derivative
$\frac{\partial^2}{\partial y \, \partial x} \|x - y\|^2 = -2 I$. -/
theorem fderiv_gradient_norm_sub_sq_left_right (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient (fun w ↦ ‖w - z‖ ^ 2) x) y =
      (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  simp_rw [gradient_norm_sub_sq_left]
  refine ((((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x).const_smul (2 : ℝ)).congr_fderiv ?_).fderiv
  ext w
  simp [neg_smul]

/-- Mixed operator second partial derivative
$\frac{\partial^2}{\partial x \, \partial y} \|x - y\|^2 = -2 I$. -/
theorem fderiv_gradient_norm_sub_sq_right_left (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gradient (fun w ↦ ‖z - w‖ ^ 2) y) x =
      (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  simp_rw [gradient_norm_sub_sq_right]
  refine ((((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y).const_smul (2 : ℝ)).congr_fderiv ?_).fderiv
  ext w
  simp [neg_smul]

/-- Coordinate mixed second partial derivative
$\frac{\partial^2}{\partial y_j \, \partial x_i} \|x - y\|^2 = (-2 I)_{i, j}$. -/
theorem deriv_deriv_norm_sub_sq_coord_left_right (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      ‖WithLp.toLp 2 (Function.update x.ofLp i t) -
        WithLp.toLp 2 (Function.update y.ofLp j s)‖ ^ 2) (x i)) (y j) =
      ((-2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  simp_rw [deriv_norm_sub_sq_coord_left]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hfun : (fun s : ℝ ↦ 2 * (x i - (WithLp.toLp 2 (Function.update y.ofLp i s)) i)) =
        fun s : ℝ ↦ 2 * (x i - s) := by
      ext s
      simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (x i - s)) ((2 : ℝ) * (-1)) (y i) :=
      HasDerivAt.const_mul (2 : ℝ) ((hasDerivAt_id (y i)).const_sub (x i))
    exact hd.deriv.trans (by ring)
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    have hfun : (fun s : ℝ ↦ 2 * (x i - (WithLp.toLp 2 (Function.update y.ofLp j s)) i)) =
        fun _ : ℝ ↦ 2 * (x i - y i) := by
      ext s
      simp [hij]
    rw [hfun, deriv_const]

/-- Coordinate unmixed second partial derivative
$\frac{\partial^2}{\partial x_j \, \partial x_i} \|x - y\|^2 = (2 I)_{i, j}$. -/
theorem deriv_deriv_norm_sub_sq_coord_left_left (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    deriv (fun s : ℝ ↦
      let z := WithLp.toLp 2 (Function.update x.ofLp j s)
      deriv (fun t : ℝ ↦ ‖WithLp.toLp 2 (Function.update z.ofLp i t) - y‖ ^ 2) (z i)) (x j) =
      ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
  have hlhs : (fun s : ℝ ↦
      let z := WithLp.toLp 2 (Function.update x.ofLp j s)
      deriv (fun t : ℝ ↦ ‖WithLp.toLp 2 (Function.update z.ofLp i t) - y‖ ^ 2) (z i)) =
      fun s : ℝ ↦ 2 * ((WithLp.toLp 2 (Function.update x.ofLp j s)) i - y i) :=
    funext fun s ↦ deriv_norm_sub_sq_coord_left _ y i
  rw [hlhs]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hfun : (fun s : ℝ ↦ 2 * ((WithLp.toLp 2 (Function.update x.ofLp i s)) i - y i)) =
        fun s : ℝ ↦ 2 * (s - y i) := by
      ext s
      simp
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (s - y i)) ((2 : ℝ) * 1) (x i) :=
      HasDerivAt.const_mul (2 : ℝ) ((hasDerivAt_id (x i)).sub_const (y i))
    exact hd.deriv.trans (by ring)
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    have hfun : (fun s : ℝ ↦ 2 * ((WithLp.toLp 2 (Function.update x.ofLp j s)) i - y i)) =
        fun _ : ℝ ↦ 2 * (x i - y i) := by
      ext s
      simp [hij]
    rw [hfun, deriv_const]

end NormSubSqDerivatives

/-! ### Simplicial vertex configurations, edge lengths, and quantitative perturbation -/

/-- An assignment of Euclidean coordinates in $\mathbb{R}^d$ to each vertex in $V$, endowed with
the $\ell^2$ product norm on $(\mathbb{R}^d)^V \cong \mathbb{R}^{d|V|}$. -/
abbrev VertexConfig (V : Type*) (d : ℕ) : Type _ :=
  PiLp 2 (fun _ : V ↦ EuclideanSpace ℝ (Fin d))

/-- Replaces the position of a single vertex $v \in V$ in a configuration $\alpha$ by $p \in
\mathbb{R}^d$, leaving all other vertices unchanged. -/
noncomputable def updateVertexConfig {V : Type*} {d : ℕ} (α : VertexConfig V d) (v : V)
    (p : EuclideanSpace ℝ (Fin d)) : VertexConfig V d :=
  WithLp.toLp 2 (@Function.update V _ (Classical.decEq V) α.ofLp v p)

@[simp, grind =]
theorem updateVertexConfig_self {V : Type*} {d : ℕ} (α : VertexConfig V d) (v : V)
    (p : EuclideanSpace ℝ (Fin d)) :
    updateVertexConfig α v p v = p := by
  classical
  change @Function.update V _ (Classical.decEq V) α.ofLp v p v = p
  exact @Function.update_self V _ (Classical.decEq V) v p α.ofLp

@[simp, grind =]
theorem updateVertexConfig_of_ne {V : Type*} {d : ℕ} (α : VertexConfig V d) {v w : V}
    (p : EuclideanSpace ℝ (Fin d)) (h : w ≠ v) :
    updateVertexConfig α v p w = α w := by
  classical
  change @Function.update V _ (Classical.decEq V) α.ofLp v p w = α w
  exact @Function.update_of_ne V _ (Classical.decEq V) w v h p α.ofLp

@[simp]
theorem updateVertexConfig_apply_eq_self {V : Type*} {d : ℕ} (α : VertexConfig V d) (v : V) :
    updateVertexConfig α v (α v) = α := by
  ext w j
  rcases eq_or_ne w v with rfl | hwv
  · simp
  · simp [hwv]

/-- Moving a single vertex $v$ from $\alpha(v)$ to $p$ changes the configuration in $\ell^2$ norm
by exactly $\|p - \alpha(v)\|$. -/
theorem norm_updateVertexConfig_sub_self {V : Type*} [Fintype V] {d : ℕ} (α : VertexConfig V d)
    (v : V) (p : EuclideanSpace ℝ (Fin d)) :
    ‖updateVertexConfig α v p - α‖ = ‖p - α v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single v]
  · simp
  · intro w _ hwv
    simp [hwv]
  · intro hv
    exact (hv (Finset.mem_univ v)).elim

/-- On a finite vertex type, the $n$-cells of an abstract simplicial complex form a `Fintype`. -/
noncomputable scoped instance instFintypeRealizationCell {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) (n : ℕ) : Fintype (K.RealizationCell n) :=
  Fintype.ofFinite _

/-- The Euclidean space $\mathbb{R}^{E(K)}$ indexed by the $1$-cells (edges) of $K$. -/
abbrev EdgeSpace {V : Type*} (K : AbstractSimplicialComplex V) : Type _ :=
  EuclideanSpace ℝ (K.RealizationCell 1)

/-- The real vector space `VertexConfig V d` has dimension $|V| \cdot d$. -/
theorem finrank_vertexConfig {V : Type*} [Fintype V] {d : ℕ} :
    Module.finrank ℝ (VertexConfig V d) = Fintype.card V * d := by
  rw [(WithLp.linearEquiv 2 ℝ (∀ _ : V, EuclideanSpace ℝ (Fin d))).finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- The real vector space `EdgeSpace K` has dimension $|E(K)|$. -/
theorem finrank_edgeSpace {V : Type*} [Finite V] (K : AbstractSimplicialComplex V) :
    Module.finrank ℝ (EdgeSpace K) = Fintype.card (K.RealizationCell 1) :=
  finrank_euclideanSpace

/-- The squared edge-length map $l^2 : (\mathbb{R}^d)^V \to \mathbb{R}^{E(K)}$, defined
canonically without any choice of vertex ordering via
$l^2(\alpha)_e = \frac{1}{2} \sum_{u \in e} \sum_{v \in e} \|\alpha(u) - \alpha(v)\|^2$. -/
noncomputable def edgeSqLengthMap {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) : EdgeSpace K :=
  WithLp.toLp 2 fun e : K.RealizationCell 1 ↦
    (1 / 2 : ℝ) * ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ‖α u - α v‖ ^ 2

theorem edgeSqLengthMap_def {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) :
    edgeSqLengthMap K d α = WithLp.toLp 2 fun e : K.RealizationCell 1 ↦
      (1 / 2 : ℝ) * ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ‖α u - α v‖ ^ 2 :=
  (rfl)

theorem edgeSqLengthMap_apply {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) (e : K.RealizationCell 1) :
    edgeSqLengthMap K d α e = (1 / 2 : ℝ) * ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ‖α u - α v‖ ^ 2 :=
  (rfl)

private lemma exists_pair_of_edge {V : Type*} {K : AbstractSimplicialComplex V}
    (e : K.RealizationCell 1) :
    ∃ u v : V, u ≠ v ∧ (e.1.1 : Set V) = {u, v} := by
  classical
  obtain ⟨u, v, hne, huv⟩ := Finset.card_eq_two.mp e.2
  refine ⟨u, v, hne, ?_⟩
  rw [huv]
  simp

private lemma coe_edge_eq_pair_vertexEmbedding {V : Type*} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (e : K.RealizationCell 1) :
    (e.1.1 : Set V) = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
  rw [← e.image_vertexEmbedding]
  ext w
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [Fin.exists_fin_two]
  simp only [eq_comm]

/-- For an edge $e$ with vertex set $\{u, v\}$, $l^2(\alpha)_e = \|\alpha(u) - \alpha(v)\|^2$. -/
theorem edgeSqLengthMap_apply_of_pair {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) (e : K.RealizationCell 1) {u v : V}
    (he : (e.1.1 : Set V) = {u, v}) :
    edgeSqLengthMap K d α e = ‖α u - α v‖ ^ 2 := by
  classical
  have he' : e.1.1 = ({u, v} : Finset V) :=
    Finset.coe_inj.mp (by simpa using he)
  have hne : u ≠ v := by
    rintro rfl
    have hcard := e.2
    rw [he', Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  rw [edgeSqLengthMap_apply, he', Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
    norm_sub_rev (α v) (α u)]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- When $V$ is linearly ordered, $l^2(\alpha)_e = \|\alpha(e_0) - \alpha(e_1)\|^2$ for the
canonical increasing enumeration $e_0 < e_1$ of the vertices of $e$. -/
@[simp, grind =]
theorem edgeSqLengthMap_apply_vertexEmbedding {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (d : ℕ) (α : VertexConfig V d) (e : K.RealizationCell 1) :
    edgeSqLengthMap K d α e = ‖α (e.vertexEmbedding 0) - α (e.vertexEmbedding 1)‖ ^ 2 :=
  edgeSqLengthMap_apply_of_pair K d α e (coe_edge_eq_pair_vertexEmbedding e)

/-- The Fréchet derivative $Dl^2(\alpha) : (\mathbb{R}^d)^V \to_L \mathbb{R}^{E(K)}$ of the
squared edge-length map at $\alpha$, given on edge $e$ by
$(Dl^2(\alpha)\varepsilon)_e = \sum_{u \in e} \sum_{v \in e}
\langle \alpha(u) - \alpha(v), \varepsilon(u) - \varepsilon(v) \rangle$. -/
noncomputable def edgeSqLengthDeriv {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) : VertexConfig V d →L[ℝ] EdgeSpace K where
  toFun ε := WithLp.toLp 2 fun e : K.RealizationCell 1 ↦
    ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ⟪α u - α v, ε u - ε v⟫
  map_add' ε₁ ε₂ := by
    ext e
    simp only [PiLp.add_apply]
    simp_rw [add_sub_add_comm, inner_add_right, Finset.sum_add_distrib]
  map_smul' c ε := by
    ext e
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    simp_rw [← smul_sub, inner_smul_right, Finset.mul_sum]
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun e ↦ ?_
    refine continuous_finsetSum e.1.1 fun u _ ↦ continuous_finsetSum e.1.1 fun v _ ↦ ?_
    exact continuous_const.inner
      ((PiLp.continuous_apply 2 _ u).sub (PiLp.continuous_apply 2 _ v))

theorem edgeSqLengthDeriv_def {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α ε : VertexConfig V d) :
    edgeSqLengthDeriv K d α ε = WithLp.toLp 2 fun e : K.RealizationCell 1 ↦
      ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ⟪α u - α v, ε u - ε v⟫ :=
  (rfl)

theorem edgeSqLengthDeriv_apply {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α ε : VertexConfig V d) (e : K.RealizationCell 1) :
    edgeSqLengthDeriv K d α ε e = ∑ u ∈ e.1.1, ∑ v ∈ e.1.1, ⟪α u - α v, ε u - ε v⟫ :=
  (rfl)

/-- For an edge $e$ with vertex set $\{u, v\}$,
$(Dl^2(\alpha)\varepsilon)_e =
2 \langle \alpha(u) - \alpha(v), \varepsilon(u) - \varepsilon(v) \rangle$. -/
theorem edgeSqLengthDeriv_apply_of_pair {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α ε : VertexConfig V d) (e : K.RealizationCell 1) {u v : V}
    (he : (e.1.1 : Set V) = {u, v}) :
    edgeSqLengthDeriv K d α ε e = 2 * ⟪α u - α v, ε u - ε v⟫ := by
  classical
  have he' : e.1.1 = ({u, v} : Finset V) :=
    Finset.coe_inj.mp (by simpa using he)
  have hne : u ≠ v := by
    rintro rfl
    have hcard := e.2
    rw [he', Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  have hrev : ⟪α v - α u, ε v - ε u⟫ = ⟪α u - α v, ε u - ε v⟫ := by
    rw [← neg_sub (α u) (α v), ← neg_sub (ε u) (ε v), inner_neg_left, inner_neg_right, neg_neg]
  rw [edgeSqLengthDeriv_apply, he', Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
    hrev]
  simp only [sub_self, inner_zero_left]
  ring

/-- When $V$ is linearly ordered, $(Dl^2(\alpha)\varepsilon)_e =
2 \langle \alpha(e_0) - \alpha(e_1), \varepsilon(e_0) - \varepsilon(e_1) \rangle$. -/
@[simp, grind =]
theorem edgeSqLengthDeriv_apply_vertexEmbedding {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (d : ℕ) (α ε : VertexConfig V d)
    (e : K.RealizationCell 1) :
    edgeSqLengthDeriv K d α ε e =
      2 * ⟪α (e.vertexEmbedding 0) - α (e.vertexEmbedding 1),
        ε (e.vertexEmbedding 0) - ε (e.vertexEmbedding 1)⟫ :=
  edgeSqLengthDeriv_apply_of_pair K d α ε e (coe_edge_eq_pair_vertexEmbedding e)

/-- Coordinate-free exact second-order Taylor expansion of $l^2$:
$l^2(\alpha + \varepsilon) - l^2(\alpha) = Dl^2(\alpha)\varepsilon + l^2(\varepsilon)$. -/
theorem edgeSqLengthMap_add_sub {V : Type*} (K : AbstractSimplicialComplex V) (d : ℕ)
    (α ε : VertexConfig V d) :
    edgeSqLengthMap K d (α + ε) - edgeSqLengthMap K d α =
      edgeSqLengthDeriv K d α ε + edgeSqLengthMap K d ε := by
  ext e
  rw [PiLp.sub_apply, PiLp.add_apply, edgeSqLengthMap_apply, edgeSqLengthMap_apply,
    edgeSqLengthDeriv_apply, edgeSqLengthMap_apply]
  have hterm (u v : V) : ‖(α + ε) u - (α + ε) v‖ ^ 2 =
      ‖α u - α v‖ ^ 2 + 2 * ⟪α u - α v, ε u - ε v⟫ + ‖ε u - ε v‖ ^ 2 := by
    have hsplit : (α + ε) u - (α + ε) v = (α u - α v) + (ε u - ε v) := by
      rw [PiLp.add_apply, PiLp.add_apply, add_sub_add_comm]
    rw [hsplit, norm_add_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Standard-basis expansion of $l^2(\alpha + \varepsilon) - l^2(\alpha)$ for a finite linearly
ordered vertex type, expressing the quadratic remainder as a linear combination of the edge basis
vectors `EuclideanSpace.single e 1`. -/
theorem edgeSqLengthMap_add_sub_sum_single {V : Type*} [Finite V] [LinearOrder V]
    (K : AbstractSimplicialComplex V) (d : ℕ) (α ε : VertexConfig V d) :
    edgeSqLengthMap K d (α + ε) - edgeSqLengthMap K d α =
      edgeSqLengthDeriv K d α ε +
        (1 / 2 : ℝ) • ∑ e : K.RealizationCell 1,
          (2 * ⟪ε (e.vertexEmbedding 0), ε (e.vertexEmbedding 0)⟫ -
            4 * ⟪ε (e.vertexEmbedding 0), ε (e.vertexEmbedding 1)⟫ +
            2 * ⟪ε (e.vertexEmbedding 1), ε (e.vertexEmbedding 1)⟫) •
              EuclideanSpace.single e (1 : ℝ) := by
  rw [edgeSqLengthMap_add_sub K d α ε]
  congr 1
  ext e
  change edgeSqLengthMap K d ε e = (1 / 2 : ℝ) *
    (WithLp.ofLp (∑ x : K.RealizationCell 1,
      (2 * ⟪ε (x.vertexEmbedding 0), ε (x.vertexEmbedding 0)⟫ -
        4 * ⟪ε (x.vertexEmbedding 0), ε (x.vertexEmbedding 1)⟫ +
        2 * ⟪ε (x.vertexEmbedding 1), ε (x.vertexEmbedding 1)⟫) •
          EuclideanSpace.single x (1 : ℝ))) e
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single e]
  · simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      edgeSqLengthMap_apply_vertexEmbedding, norm_sub_sq_real, real_inner_self_eq_norm_sq]
    ring
  · intro x _ hxe
    simp [hxe]
  · intro he
    exact (he (Finset.mem_univ e)).elim

section NormedCalculus

/-- Sharp quadratic norm bound $\|l^2(\varepsilon)\| \le 2 \sqrt{|E(K)|} \, \|\varepsilon\|^2$. -/
theorem norm_edgeSqLengthMap_le_two_mul {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (ε : VertexConfig V d) :
    ‖edgeSqLengthMap K d ε‖ ≤
      2 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2 := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hedge (e : K.RealizationCell 1) :
      (edgeSqLengthMap K d ε e) ^ 2 ≤ (2 * ‖ε‖ ^ 2) ^ 2 := by
    obtain ⟨u, v, hne, huv⟩ := exists_pair_of_edge e
    rw [edgeSqLengthMap_apply_of_pair K d ε e huv]
    have h1 : ‖ε u - ε v‖ ≤ ‖ε u‖ + ‖ε v‖ := norm_sub_le (ε u) (ε v)
    have h2 : ‖ε u - ε v‖ ^ 2 ≤ 2 * (‖ε u‖ ^ 2 + ‖ε v‖ ^ 2) := by
      have hsq : (‖ε u‖ + ‖ε v‖) ^ 2 ≤ 2 * (‖ε u‖ ^ 2 + ‖ε v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖ε u‖ - ‖ε v‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
    have h3 : ‖ε u‖ ^ 2 + ‖ε v‖ ^ 2 ≤ ‖ε‖ ^ 2 := by
      have hnorm : ‖ε‖ ^ 2 = ∑ w : V, ‖ε w‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ ε
      rw [hnorm, ← Finset.sum_pair (f := fun w : V ↦ ‖ε w‖ ^ 2) hne]
      exact Finset.sum_le_univ_sum_of_nonneg fun w ↦ sq_nonneg ‖ε w‖
    exact sq_le_sq₀ (sq_nonneg _) (by positivity) |>.mpr (h2.trans (by linarith))
  calc
    ∑ e : K.RealizationCell 1, (edgeSqLengthMap K d ε e) ^ 2
      ≤ ∑ _e : K.RealizationCell 1, (2 * ‖ε‖ ^ 2) ^ 2 :=
        Finset.sum_le_sum fun e _ ↦ hedge e
    _ = (Fintype.card (K.RealizationCell 1) : ℝ) * (2 * ‖ε‖ ^ 2) ^ 2 := by
        simp
    _ = (2 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2) ^ 2 := by
        have hsq : (Real.sqrt (Fintype.card (K.RealizationCell 1))) ^ 2 =
            (Fintype.card (K.RealizationCell 1) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        linear_combination -4 * (‖ε‖ ^ 2) ^ 2 * hsq

/-- Quadratic norm bound $\|l^2(\varepsilon)\| \le 4 \sqrt{|E(K)|} \, \|\varepsilon\|^2$. -/
theorem norm_edgeSqLengthMap_le {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (d : ℕ)
    (ε : VertexConfig V d) :
    ‖edgeSqLengthMap K d ε‖ ≤
      4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2 := by
  refine (norm_edgeSqLengthMap_le_two_mul K d ε).trans ?_
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2 := by positivity
  linarith

/-- The squared edge-length map $l^2$ has Fréchet derivative `edgeSqLengthDeriv K d α` at
$\alpha$. -/
theorem hasFDerivAt_edgeSqLengthMap {V : Type*} [Finite V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (α : VertexConfig V d) :
    HasFDerivAt (edgeSqLengthMap K d) (edgeSqLengthDeriv K d α) α := by
  have : Fintype V := Fintype.ofFinite V
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub (ε : VertexConfig V d) :
      edgeSqLengthMap K d (α + ε) - edgeSqLengthMap K d α - edgeSqLengthDeriv K d α ε =
        edgeSqLengthMap K d ε := by
    rw [edgeSqLengthMap_add_sub K d α ε, add_sub_cancel_left]
  simp_rw [hsub]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  set M : ℝ := 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) + 1
  have hM : 0 < M := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (div_pos hc hM)) fun ε hε ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hε
  have hεM : M * ‖ε‖ ≤ c := by
    simpa [mul_comm] using (lt_div_iff₀ hM).mp hε |>.le
  calc
    ‖edgeSqLengthMap K d ε‖
      ≤ 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2 :=
        norm_edgeSqLengthMap_le K d ε
    _ ≤ (M * ‖ε‖) * ‖ε‖ := by
        have hsq : 0 ≤ ‖ε‖ ^ 2 := sq_nonneg ‖ε‖
        nlinarith
    _ ≤ c * ‖ε‖ := mul_le_mul_of_nonneg_right hεM (norm_nonneg ε)

@[simp]
theorem fderiv_edgeSqLengthMap {V : Type*} [Finite V] (K : AbstractSimplicialComplex V) (d : ℕ)
    (α : VertexConfig V d) :
    fderiv ℝ (edgeSqLengthMap K d) α = edgeSqLengthDeriv K d α := by
  have : Fintype V := Fintype.ofFinite V
  exact (hasFDerivAt_edgeSqLengthMap K d α).fderiv

/-- The squared edge-length map $l^2$ is smooth of arbitrary order $n$. -/
theorem contDiff_edgeSqLengthMap {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (d : ℕ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (edgeSqLengthMap K d) := by
  rw [contDiff_euclidean]
  intro e
  simp only [edgeSqLengthMap_apply]
  refine ContDiff.const_smul (1 / 2 : ℝ) <| ContDiff.sum fun u _ ↦ ContDiff.sum fun v _ ↦ ?_
  exact (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) u).contDiff).sub
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : V ↦ EuclideanSpace ℝ (Fin d)) v).contDiff)).norm_sq ℝ

private noncomputable def edgeSqLengthDerivCLM {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) (d : ℕ) :
    VertexConfig V d →L[ℝ] VertexConfig V d →L[ℝ] EdgeSpace K :=
  LinearMap.toContinuousLinearMap
    { toFun := edgeSqLengthDeriv K d
      map_add' := fun α₁ α₂ ↦ by
        ext ε e
        simp only [add_apply, PiLp.add_apply, edgeSqLengthDeriv_apply]
        simp_rw [add_sub_add_comm, inner_add_left, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        ext ε e
        simp only [smul_apply, PiLp.smul_apply, edgeSqLengthDeriv_apply,
          RingHom.id_apply, smul_eq_mul]
        simp_rw [← smul_sub, real_inner_smul_left, Finset.mul_sum] }

/-- All iterated Fréchet derivatives of order $k \ge 3$ of the quadratic map $l^2$ vanish. -/
theorem iteratedFDeriv_edgeSqLengthMap_eq_zero {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) (d : ℕ) {k : ℕ} (hk : 3 ≤ k) (α : VertexConfig V d) :
    iteratedFDeriv ℝ k (edgeSqLengthMap K d) α = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf1 : fderiv ℝ (edgeSqLengthMap K d) = edgeSqLengthDerivCLM K d := by
    funext β
    exact fderiv_edgeSqLengthMap K d β
  have hf2 : fderiv ℝ (edgeSqLengthDerivCLM K d) = fun _ ↦ edgeSqLengthDerivCLM K d := by
    funext β
    exact (edgeSqLengthDerivCLM K d).hasFDerivAt.fderiv
  rw [show 3 + m = (m + 2) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, hf1,
    show m + 2 = (m + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, hf2, iteratedFDeriv_succ_const, Pi.zero_apply,
    LinearIsometryEquiv.map_zero, LinearIsometryEquiv.map_zero]

end NormedCalculus

/-! ### Singular-value lower bounds, ball surjection, and perturbation existence -/

section Perturbation

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (d : ℕ)

private lemma finrank_edgeSpace_le_finrank_vertexConfig
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V) :
    Module.finrank ℝ (EdgeSpace K) ≤ Module.finrank ℝ (VertexConfig V d) := by
  rw [finrank_edgeSpace K, finrank_vertexConfig, mul_comm]
  exact hdim

/-- If $Dl^2(\alpha)$ has strictly positive smallest singular value, then $K$ has at least one
edge. -/
theorem card_edges_pos_of_minSingularValue_pos {α : VertexConfig V d}
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap) :
    0 < Fintype.card (K.RealizationCell 1) := by
  have hpos := (finrank_pos_of_minSingularValue_pos hσ).2
  rwa [finrank_edgeSpace K] at hpos

/-- If $Dl^2(\alpha)$ has strictly positive smallest singular value, then $K$ has at least one
edge and the vertex type $V$ has at least two distinct vertices. -/
theorem nontrivial_of_minSingularValue_pos {α : VertexConfig V d}
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap) :
    0 < Fintype.card (K.RealizationCell 1) ∧ Nontrivial V := by
  have hedge : 0 < Fintype.card (K.RealizationCell 1) :=
    card_edges_pos_of_minSingularValue_pos K d hσ
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hedge
  obtain ⟨u, v, hne, -⟩ := exists_pair_of_edge e
  exact ⟨hedge, ⟨⟨u, v, hne⟩⟩⟩

/-- Reverse-triangle lower bound on $l^2(\alpha + \varepsilon) - l^2(\alpha)$ along the orthogonal
complement $(\ker Dl^2(\alpha))^\perp$. -/
theorem minSingularValue_sub_le_norm_edgeSqLengthMap_add_sub {α ε : VertexConfig V d}
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hε : ε ∈ (LinearMap.ker (edgeSqLengthDeriv K d α).toLinearMap)ᗮ) :
    minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * ‖ε‖ -
        4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * ‖ε‖ ^ 2 ≤
      ‖edgeSqLengthMap K d (α + ε) - edgeSqLengthMap K d α‖ := by
  have hlin : minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * ‖ε‖ ≤
      ‖edgeSqLengthDeriv K d α ε‖ :=
    minSingularValue_mul_norm_le_of_mem_ker_orthogonal
      (finrank_edgeSpace_le_finrank_vertexConfig K d hdim) hσ hε
  have hquad := norm_edgeSqLengthMap_le K d ε
  have htri : ‖edgeSqLengthDeriv K d α ε‖ ≤
      ‖edgeSqLengthMap K d (α + ε) - edgeSqLengthMap K d α‖ + ‖edgeSqLengthMap K d ε‖ := by
    rw [edgeSqLengthMap_add_sub K d α ε]
    simpa using norm_sub_le (edgeSqLengthDeriv K d α ε + edgeSqLengthMap K d ε)
      (edgeSqLengthMap K d ε)
  linarith

/-- Sharp radius-$\delta$ ball surjection: for any $\delta \ge 0$, when $|E(K)| \le d|V|$ and
$\sigma_{\min}(Dl^2(\alpha)) > 0$, the closed ball of radius $\delta$ around $\alpha$ maps under
$l^2$ onto a superset of the closed ball of radius
$\sigma_{\min}\delta - 4\sqrt{|E(K)|}\,\delta^2$ centered at $l^2(\alpha)$. -/
theorem closedBall_subset_image_edgeSqLengthMap_closedBall_of_le (α : VertexConfig V d) {δ : ℝ}
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hδ : 0 ≤ δ) :
    Metric.closedBall (edgeSqLengthMap K d α)
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * δ -
          4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2) ⊆
      edgeSqLengthMap K d '' Metric.closedBall α δ := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  set A := (edgeSqLengthDeriv K d α).toLinearMap
  set W := (LinearMap.ker A)ᗮ
  have hfin := finrank_edgeSpace_le_finrank_vertexConfig K d hdim
  let e : W ≃L[ℝ] EdgeSpace K := kerOrthogonalEquiv A hfin hσ
  let raw : W → W := fun w ↦
    e.symm ((y - edgeSqLengthMap K d α) - edgeSqLengthMap K d (w : VertexConfig V d))
  have hraw_cont : Continuous raw :=
    e.symm.continuous.comp <| continuous_const.sub <|
      (contDiff_edgeSqLengthMap K d (n := 0)).continuous.comp continuous_subtype_val
  have hmaps : Set.MapsTo raw (Metric.closedBall (0 : W) δ) (Metric.closedBall (0 : W) δ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    have hnorm_w : ‖(w : VertexConfig V d)‖ ≤ δ := hw
    have hquad : ‖edgeSqLengthMap K d (w : VertexConfig V d)‖ ≤
        4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2 := by
      refine (norm_edgeSqLengthMap_le K d (w : VertexConfig V d)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2) (by positivity)
    have hsum : ‖(y - edgeSqLengthMap K d α) - edgeSqLengthMap K d (w : VertexConfig V d)‖ ≤
        minSingularValue A * δ := by
      have htri := norm_sub_le (y - edgeSqLengthMap K d α)
        (edgeSqLengthMap K d (w : VertexConfig V d))
      linarith
    have hinv := minSingularValue_mul_norm_kerOrthogonalEquiv_symm_le A hfin hσ
      ((y - edgeSqLengthMap K d α) - edgeSqLengthMap K d (w : VertexConfig V d))
    exact le_of_mul_le_mul_left (hinv.trans hsum) hσ
  obtain ⟨w₀, hw₀⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : W) hδ
    ⟨hmaps.restrict raw _ _, hraw_cont.continuousOn.mapsToRestrict hmaps⟩
  have hfix : raw w₀.1 = w₀.1 := congrArg Subtype.val hw₀
  refine ⟨α + (w₀.1 : VertexConfig V d), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hw₀_mem : w₀.1 ∈ Metric.closedBall (0 : W) δ := w₀.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hw₀_mem
  · have happly : edgeSqLengthDeriv K d α (raw w₀.1 : VertexConfig V d) =
        (y - edgeSqLengthMap K d α) - edgeSqLengthMap K d (w₀.1 : VertexConfig V d) :=
      apply_kerOrthogonalEquiv_symm A hfin hσ _
    rw [hfix] at happly
    have htaylor := edgeSqLengthMap_add_sub K d α (w₀.1 : VertexConfig V d)
    calc
      edgeSqLengthMap K d (α + (w₀.1 : VertexConfig V d))
        = edgeSqLengthMap K d α + (edgeSqLengthDeriv K d α (w₀.1 : VertexConfig V d) +
            edgeSqLengthMap K d (w₀.1 : VertexConfig V d)) := by
            rw [← htaylor, add_sub_cancel]
      _ = y := by
            rw [happly, sub_add_cancel, add_sub_cancel]

/-- Quantitative ball-surjection lemma: when $|E(K)| \le d|V|$, $\sigma_{\min} > 0$, and
$4\sqrt{|E(K)|}\,\delta < \sigma_{\min}$, the image under $l^2$ of the closed ball of radius
$\frac{\sigma_{\min}}{4\sqrt{|E(K)|}}$ around $\alpha$ contains the closed ball of radius
$\sigma_{\min}\delta - 4\sqrt{|E(K)|}\,\delta^2$ centered at $l^2(\alpha)$. -/
theorem closedBall_subset_image_edgeSqLengthMap_closedBall (α : VertexConfig V d) {δ : ℝ}
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hδ : 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ <
      minSingularValue (edgeSqLengthDeriv K d α).toLinearMap) :
    Metric.closedBall (edgeSqLengthMap K d α)
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * δ -
          4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2) ⊆
      edgeSqLengthMap K d '' Metric.closedBall α
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap /
          (4 * Real.sqrt (Fintype.card (K.RealizationCell 1)))) := by
  have hedge : 0 < Fintype.card (K.RealizationCell 1) :=
    card_edges_pos_of_minSingularValue_pos K d hσ
  have hc : 0 < 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) := by positivity
  rcases lt_or_ge δ 0 with hδneg | hδ0
  · have hrad : minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * δ -
        4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2 < 0 := by
      have h1 : minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * δ < 0 :=
        mul_neg_of_pos_of_neg hσ hδneg
      have h2 : 0 ≤ 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2 := by positivity
      linarith
    rw [Metric.closedBall_eq_empty.mpr hrad]
    exact Set.empty_subset _
  · refine (closedBall_subset_image_edgeSqLengthMap_closedBall_of_le K d α hdim hσ hδ0).trans ?_
    refine Set.image_mono (Metric.closedBall_subset_closedBall ?_)
    rw [le_div_iff₀ hc, mul_comm]
    exact hδ.le

/-- Open-ball target version of `closedBall_subset_image_edgeSqLengthMap_closedBall`. -/
theorem ball_subset_image_edgeSqLengthMap_closedBall (α : VertexConfig V d) {δ : ℝ}
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hδ : 4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ <
      minSingularValue (edgeSqLengthDeriv K d α).toLinearMap) :
    Metric.ball (edgeSqLengthMap K d α)
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap * δ -
          4 * Real.sqrt (Fintype.card (K.RealizationCell 1)) * δ ^ 2) ⊆
      edgeSqLengthMap K d '' Metric.closedBall α
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap /
          (4 * Real.sqrt (Fintype.card (K.RealizationCell 1)))) :=
  Metric.ball_subset_closedBall.trans
    (closedBall_subset_image_edgeSqLengthMap_closedBall K d α hdim hσ hδ)

/-- Quantitative existence and perturbation-distance bound: if $|E(K)| \le d|V|$,
$\sigma_{\min} = \sigma_{\min}(Dl^2(\alpha)) > 0$, and
$\rho = \|l^2_* - l^2(\alpha)\| < \sigma_{\min}^2 / (16 \sqrt{|E(K)|})$, then there exists a
configuration $\alpha^*$ realizing the prescribed squared edge lengths $l^2_*$ within distance
$\frac{\sigma_{\min} - \sqrt{\sigma_{\min}^2 - 16 \rho \sqrt{|E(K)|}}}{8 \sqrt{|E(K)|}}$ of
$\alpha$. -/
theorem exists_realization_norm_sub_le (α : VertexConfig V d) (lSqStar : EdgeSpace K)
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hρ : ‖lSqStar - edgeSqLengthMap K d α‖ <
      minSingularValue (edgeSqLengthDeriv K d α).toLinearMap ^ 2 /
        (16 * Real.sqrt (Fintype.card (K.RealizationCell 1)))) :
    ∃ αStar : VertexConfig V d, edgeSqLengthMap K d αStar = lSqStar ∧
      ‖αStar - α‖ ≤
        (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap -
          Real.sqrt (minSingularValue (edgeSqLengthDeriv K d α).toLinearMap ^ 2 -
            16 * ‖lSqStar - edgeSqLengthMap K d α‖ *
              Real.sqrt (Fintype.card (K.RealizationCell 1)))) /
          (8 * Real.sqrt (Fintype.card (K.RealizationCell 1))) := by
  set σ := minSingularValue (edgeSqLengthDeriv K d α).toLinearMap
  set ρ := ‖lSqStar - edgeSqLengthMap K d α‖
  set sqE := Real.sqrt (Fintype.card (K.RealizationCell 1))
  have hedge : 0 < Fintype.card (K.RealizationCell 1) :=
    card_edges_pos_of_minSingularValue_pos K d hσ
  have hsqE : 0 < sqE := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hedge)
  have h16 : 0 < 16 * sqE := by positivity
  have h8 : 0 < 8 * sqE := by positivity
  have hdisc_pos : 0 < σ ^ 2 - 16 * ρ * sqE := by
    have hlt : ρ * (16 * sqE) < σ ^ 2 := (lt_div_iff₀ h16).mp hρ
    linarith
  set s := Real.sqrt (σ ^ 2 - 16 * ρ * sqE)
  have hs_le_σ : s ≤ σ := by
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hle : σ ^ 2 - 16 * ρ * sqE ≤ σ ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hσ.le)
  set δ := (σ - s) / (8 * sqE)
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hs_le_σ) h8.le
  have hrad_eq : σ * δ - 4 * sqE * δ ^ 2 = ρ := by
    have hs_sq : s ^ 2 = σ ^ 2 - 16 * ρ * sqE := Real.sq_sqrt hdisc_pos.le
    have hδ_mul : δ * (8 * sqE) = σ - s := div_mul_cancel₀ (σ - s) h8.ne'
    have hcalc : (σ - δ * (8 * sqE)) ^ 2 = s ^ 2 := by
      rw [hδ_mul]
      ring
    nlinarith
  have hmem : lSqStar ∈ Metric.closedBall (edgeSqLengthMap K d α) (σ * δ - 4 * sqE * δ ^ 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hrad_eq]
  obtain ⟨αStar, hαStar_ball, hαStar_eq⟩ :=
    closedBall_subset_image_edgeSqLengthMap_closedBall_of_le K d α hdim hσ hδ0 hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at hαStar_ball
  exact ⟨αStar, hαStar_eq, hαStar_ball⟩

/-- Sufficient perturbation conditions for realizing prescribed squared edge lengths $l^2_*$: if
$|E(K)| \le d|V|$, $\sigma_{\min}(Dl^2(\alpha)) > 0$, and
$\|l^2_* - l^2(\alpha)\| < \sigma_{\min}^2 / (16 \sqrt{|E(K)|})$, then there exists a vertex
configuration $\alpha^*$ (potentially self-intersecting) such that $l^2(\alpha^*) = l^2_*$. -/
theorem exists_realization_of_perturbation_bounds (α : VertexConfig V d) (lSqStar : EdgeSpace K)
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ : 0 < minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hρ : ‖lSqStar - edgeSqLengthMap K d α‖ <
      minSingularValue (edgeSqLengthDeriv K d α).toLinearMap ^ 2 /
        (16 * Real.sqrt (Fintype.card (K.RealizationCell 1)))) :
    ∃ αStar : VertexConfig V d, edgeSqLengthMap K d αStar = lSqStar := by
  obtain ⟨αStar, hαStar, -⟩ := exists_realization_norm_sub_le K d α lSqStar hdim hσ hρ
  exact ⟨αStar, hαStar⟩

end Perturbation

end Papers.arxiv_2312_05376
