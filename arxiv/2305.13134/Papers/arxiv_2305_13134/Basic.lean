module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v2),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2305_13134.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Preliminaries, Coordinate Reduction, and Geometry Bridges

Formalizes the preliminary lemmas (topological partition interior identity, orthogonal affine
invariance of strong convexity, quadratic-function gradient and strong convexity properties),
the Section 3.3 affine-isometry reduction to canonical minimizer coordinates
$x_1^* = (-r, \mathbf{0})$ and $x_2^* = (r, \mathbf{0})$, and the angle, distance, symmetry,
and continuity toolbox used across the outer, inner, boundary, and correspondence analyses
of `arXiv:2305.13134v2`.

## Main declarations

* `interior_eq_biUnion_inter_diff_frontier`: Lemma 2.1 (`lem: interior eqn`).
* `strongConvex_comp_orthogonal_affine_iff`: Lemma 2.2 (`lem: strong cvx`).
* `strongConvexClass_iff_grad`: equivalence between `strongConvexClass` and the paper's
  gradient-monotonicity definition.
* `gradient_quadFun`, `minEigenvalue_eq_iff_rayleigh`, `quadClass_subset_strongConvexClass`,
  `iUnion_quadClass_subset_strongConvexClass`: quadratic function calculus and inclusion (6).
* `solutionRegion_self`, `solutionRegion_swap`, `outerApprox_swap`, `innerApprox_swap`,
  `solutionRegion_comp_isometry`, `outerApprox_comp_isometry`, `innerApprox_comp_isometry`,
  `exists_affine_isometry_to_canonical`: Section 3.3 reduction and symmetry.
* `signedAngle2D_swap`, `norm_sq_eq_first_sq_add_tailVec_sq`, `norm_sub_canonicalX1_sq`,
  `norm_sub_canonicalX2_sq`, `cos_alphaAngle_canonicalX1`, `cos_alphaAngle_canonicalX2`,
  `sin_alphaAngle_canonicalX1`, `sin_alphaAngle_canonicalX2`, `alphaAngle_le_alphaAngle`,
  `psiAngle_eq_angle_unitDir_neg`, `cos_psiAngle_canonical`, `continuousOn_varphiGap`,
  `outerApprox_axis_symmetry`, `innerApprox_axis_symmetry`.

## Source correspondence

* `contents/sec-preliminaries.tex`:
  `\label{lem: interior eqn}`, `\eqref{eqn: set of functions inclusion}`,
  `\label{lem: strong cvx}`.
* `contents/sec-problem.tex`:
  Section `\ref{subsec: solution approach}`.
* `contents/sec-outer.tex`:
  `\eqref{eqn: psi equality}`, Remark 2, `\eqref{eqn: cos alpha}`, `\eqref{eqn: sin alpha}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric Filter Topology InnerProductGeometry
open scoped InnerProductSpace Matrix

private lemma angle_map_lie {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    angle (U u) (U v) = angle u v :=
  U.toLinearIsometry.angle_map u v

/-- Applying `Matrix.toEuclideanLin 1` is the identity. -/
theorem toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  change ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

/-- Applying `Matrix.toEuclideanLin (A * B)` composes `A` and `B`. -/
theorem toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Transpose adjoint identity for `Matrix.toEuclideanLin` on real Euclidean space. -/
theorem inner_toEuclideanLin_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin Aᵀ v⟫_ℝ := by
  have h1 : ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = v.ofLp ⬝ᵥ A.mulVec u.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have h2 : ⟪u, Matrix.toEuclideanLin Aᵀ v⟫_ℝ = (Aᵀ.mulVec v.ofLp) ⬝ᵥ u.ofLp := by
    simp [PiLp.inner_apply, dotProduct]
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma toEuclideanLin_eigenvectorBasis {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (i : Fin n) :
    Matrix.toEuclideanLin Q ((isSymm_to_isHermitian hQ).eigenvectorBasis i) =
      (isSymm_to_isHermitian hQ).eigenvalues i •
        (isSymm_to_isHermitian hQ).eigenvectorBasis i := by
  ext j
  change (Q.mulVec ((isSymm_to_isHermitian hQ).eigenvectorBasis i).ofLp) j = _
  rw [(isSymm_to_isHermitian hQ).mulVec_eigenvectorBasis i]
  rfl

section TopologyPreliminary

/-- Lemma 2.1 (`lem: interior eqn`): for $\mathcal{G} \subseteq \mathcal{H}$ in a topological
space $X$ and any pairwise-disjoint family $\mathfrak{P}$ partitioning $\mathcal{H}$,
$\mathcal{G}^\circ = \bigsqcup_{\mathcal{Z} \in \mathfrak{P}}
((\mathcal{G} \cap \mathcal{Z}) \setminus (\partial \mathcal{G} \cap \mathcal{Z}))$. -/
theorem interior_eq_biUnion_inter_diff_frontier {X : Type*} [TopologicalSpace X]
    {G H : Set X} {P : Set (Set X)} (hGH : G ⊆ H)
    (hUnion : ⋃ Z ∈ P, Z = H)
    (hDisj : P.PairwiseDisjoint id) :
    interior G = ⋃ Z ∈ P, ((G ∩ Z) \ (frontier G ∩ Z)) ∧
      P.PairwiseDisjoint (fun Z ↦ (G ∩ Z) \ (frontier G ∩ Z)) := by
  have hpart : ∀ Z : Set X, interior G ∩ Z = (G ∩ Z) \ (frontier G ∩ Z) := by
    intro Z
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, frontier]
    constructor
    · rintro ⟨hxI, hxZ⟩
      exact ⟨⟨interior_subset hxI, hxZ⟩, fun h ↦ h.1.2 hxI⟩
    · rintro ⟨⟨hxG, hxZ⟩, hnf⟩
      refine ⟨?_, hxZ⟩
      by_contra hxI
      exact hnf ⟨⟨subset_closure hxG, hxI⟩, hxZ⟩
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_iUnion]
    constructor
    · intro hxI
      have hxH : x ∈ H := hGH (interior_subset hxI)
      rw [← hUnion, mem_iUnion₂] at hxH
      rcases hxH with ⟨Z, hZP, hxZ⟩
      refine ⟨Z, hZP, ?_⟩
      rw [← hpart Z]
      exact ⟨hxI, hxZ⟩
    · rintro ⟨Z, _, hx⟩
      rw [← hpart Z] at hx
      exact hx.1
  · intro Z₁ hZ₁ Z₂ hZ₂ hne
    exact (hDisj hZ₁ hZ₂ hne).mono (fun x hx ↦ hx.1.2) (fun x hx ↦ hx.1.2)

end TopologyPreliminary

section StrongConvexityBridges

/-- For a differentiable function on $\mathbb{R}^n$ and $\sigma \ge 0$, membership in
$\mathcal{S}(x^*, \sigma)$ is equivalent to strong gradient monotonicity with constant $\sigma$
and $\nabla f(x^*) = 0$. -/
theorem strongConvexClass_iff_grad {n : ℕ} {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hσ : 0 ≤ σ) {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ strongConvexClass xStar σ ↔
      Differentiable ℝ f ∧
        (∀ x y, σ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ) ∧
        gradient f xStar = 0 := by
  constructor
  · rintro ⟨hdiff, hsc, hmin⟩
    have hg : ∀ x, HasGradientAt f (gradient f x) x := fun x ↦ (hdiff x).hasGradientAt
    have hmono :=
      (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
        convex_univ (fun x _ ↦ hg x)).mp hsc
    have hconv : ConvexOn ℝ Set.univ f :=
      hsc.convexOn (fun r ↦ by positivity)
    have hgrad0 : gradient f xStar = 0 :=
      (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
        hconv hg xStar).mp hmin
    refine ⟨hdiff, fun x y ↦ hmono y (mem_univ y) x (mem_univ x), hgrad0⟩
  · rintro ⟨hdiff, hmono, hgrad0⟩
    have hg : ∀ x, HasGradientAt f (gradient f x) x := fun x ↦ (hdiff x).hasGradientAt
    have hsc : StrongConvexOn Set.univ σ f :=
      (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
        convex_univ (fun x _ ↦ hg x)).mpr (fun x _ y _ ↦ hmono y x)
    have hconv : ConvexOn ℝ Set.univ f :=
      hsc.convexOn (fun r ↦ by positivity)
    have hmin : IsMinOn f Set.univ xStar :=
      (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
        hconv hg xStar).mpr hgrad0
    exact ⟨hdiff, hsc, hmin⟩

/-- If $f \in \mathcal{S}(x^*, \sigma)$ with $\sigma \ge 0$, then $\nabla f(x^*) = 0$. -/
theorem gradient_eq_zero_of_mem_strongConvexClass {n : ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    {σ : ℝ} (hσ : 0 ≤ σ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ strongConvexClass xStar σ) :
    gradient f xStar = 0 :=
  ((strongConvexClass_iff_grad hσ).mp hf).2.2

/-- If $f \in \mathcal{S}(x^*, \sigma)$ with $\sigma \ge 0$, then
$\langle \nabla f(x) - \nabla f(y), x - y \rangle \ge \sigma \|x - y\|^2$. -/
theorem inner_gradient_sub_ge_of_mem_strongConvexClass {n : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ strongConvexClass xStar σ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫_ℝ :=
  ((strongConvexClass_iff_grad hσ).mp hf).2.1 x y

/-- If $f \in \mathcal{S}(x^*, \sigma)$ with $\sigma \ge 0$, then
$\langle \nabla f(x), x - x^* \rangle \ge \sigma \|x - x^*\|^2$. -/
theorem inner_gradient_ge_of_mem_strongConvexClass {n : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : f ∈ strongConvexClass xStar σ)
    (x : EuclideanSpace ℝ (Fin n)) :
    σ * ‖x - xStar‖ ^ 2 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  have h := inner_gradient_sub_ge_of_mem_strongConvexClass hσ hf x xStar
  rwa [gradient_eq_zero_of_mem_strongConvexClass hσ hf, sub_zero] at h

/-- Monotonicity of $\mathcal{S}(x^*, \sigma)$ in the strong-convexity parameter $\sigma$. -/
theorem strongConvexClass_mono {n : ℕ} {xStar : EuclideanSpace ℝ (Fin n)} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) :
    strongConvexClass xStar σ₂ ⊆ strongConvexClass xStar σ₁ := by
  intro f ⟨hdiff, hsc, hmin⟩
  refine ⟨hdiff, hsc.mono hσ, hmin⟩

/-- An orthogonal matrix induces a linear isometry equivalence on $\mathbb{R}^n$. -/
noncomputable def orthogonalLinearIsometryEquiv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hAA : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hA
  have hATA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  have hinv : Matrix.toEuclideanLin Aᵀ ∘ₗ Matrix.toEuclideanLin A = LinearMap.id := by
    ext x i
    change (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x)) i = x i
    rw [← toEuclideanLin_mul_apply, hATA, toEuclideanLin_one_apply]
  have hinv' : Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin Aᵀ = LinearMap.id := by
    ext x i
    change (Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᵀ x)) i = x i
    rw [← toEuclideanLin_mul_apply, hAA, toEuclideanLin_one_apply]
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin Aᵀ) hinv' hinv
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n), ‖e x‖ = ‖x‖ := by
    intro x
    have hinner : ⟪e x, e x⟫_ℝ = ⟪x, x⟫_ℝ := by
      change ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A x⟫_ℝ = ⟪x, x⟫_ℝ
      rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hATA, toEuclideanLin_one_apply]
    have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using hinner
    nlinarith [norm_nonneg (e x), norm_nonneg x]
  exact ⟨e, hnorm⟩

@[simp]
theorem orthogonalLinearIsometryEquiv_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalLinearIsometryEquiv hA x = Matrix.toEuclideanLin A x :=
  rfl

@[simp]
theorem orthogonalLinearIsometryEquiv_symm_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (orthogonalLinearIsometryEquiv hA).symm x = Matrix.toEuclideanLin Aᵀ x :=
  rfl

/-- Gradient chain rule for precomposition with an affine isometry $x \mapsto U x + b$. -/
theorem gradient_comp_affine_isometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ f (U y + b)) x = U.symm (gradient f (U x + b)) := by
  have h1 : HasFDerivAt (fun y ↦ U y + b) U.toContinuousLinearMap x := by
    simpa using (U.toContinuousLinearMap.hasFDerivAt (x := x)).add_const b
  have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient f (U x + b))) (U x + b) :=
    hasGradientAt_iff_hasFDerivAt.mp (hf (U x + b)).hasGradientAt
  have hcomp : HasFDerivAt (fun y ↦ f (U y + b))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient f (U x + b))).comp U.toContinuousLinearMap) x :=
    h2.comp x h1
  have hgrad : HasGradientAt (fun y ↦ f (U y + b)) (U.symm (gradient f (U x + b))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hcomp using 1
    ext v
    change ⟪U.symm (gradient f (U x + b)), v⟫_ℝ = ⟪gradient f (U x + b), U v⟫_ℝ
    rw [← U.inner_map_map (U.symm (gradient f (U x + b))) v, U.apply_symm_apply]
  exact hgrad.gradient

/-- Strong convexity is invariant under arbitrary affine isometries $x \mapsto U x + b$. -/
theorem strongConvexOn_comp_affine_isometry_iff {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) {σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    StrongConvexOn Set.univ σ f ↔
      StrongConvexOn Set.univ σ (fun x ↦ f (U x + b)) := by
  constructor
  · intro hf
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    have hstep := hf.2 (mem_univ (U x + b)) (mem_univ (U y + b)) ha hc hac
    have hcomb : a • (U x + b) + c • (U y + b) = U (a • x + c • y) + b := by
      have hbc : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
      rw [smul_add, smul_add, map_add, map_smul, map_smul]
      calc a • U x + a • b + (c • U y + c • b)
          = a • U x + c • U y + (a • b + c • b) := by abel
        _ = a • U x + c • U y + b := by rw [hbc]
    have hnorm : ‖(U x + b) - (U y + b)‖ = ‖x - y‖ := by
      rw [add_sub_add_right_eq_sub, ← map_sub, U.norm_map]
    rw [hcomb, hnorm] at hstep
    exact hstep
  · intro hh
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    let x' := U.symm (x - b)
    let y' := U.symm (y - b)
    have hx' : U x' + b = x := by simp [x']
    have hy' : U y' + b = y := by simp [y']
    have hstep := hh.2 (mem_univ x') (mem_univ y') ha hc hac
    have hcomb : U (a • x' + c • y') + b = a • x + c • y := by
      have hbc : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
      have hUx' : U x' = x - b := by simp [x']
      have hUy' : U y' = y - b := by simp [y']
      rw [map_add, map_smul, map_smul, hUx', hUy', smul_sub, smul_sub]
      calc a • x - a • b + (c • y - c • b) + b
          = a • x + c • y - (a • b + c • b) + b := by abel
        _ = a • x + c • y := by rw [hbc, sub_add_cancel]
    have hnorm : ‖x' - y'‖ = ‖x - y‖ := by
      simp [x', y', ← map_sub]
    dsimp only at hstep
    rw [hx', hy', hcomb, hnorm] at hstep
    exact hstep

/-- Lemma 2.2 (`lem: strong cvx`): for an orthogonal matrix $A \in \mathbb{R}^{n \times n}$,
$b \in \mathbb{R}^n$, and differentiable $f : \mathbb{R}^n \to \mathbb{R}$, $f$ is
$\sigma$-strongly convex if and only if $h(x) = f(Ax + b)$ is $\sigma$-strongly convex. -/
theorem strongConvex_comp_orthogonal_affine_iff {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ σ f ↔
      StrongConvexOn Set.univ σ (fun x ↦ f (Matrix.toEuclideanLin A x + b)) :=
  strongConvexOn_comp_affine_isometry_iff (orthogonalLinearIsometryEquiv hA) b

end StrongConvexityBridges

section QuadraticCalculus

/-- The gradient of a symmetric quadratic function
$f(x; Q, b, c) = \frac{1}{2} \langle Q x, x \rangle + \langle b, x \rangle + c$ is $Q x + b$. -/
theorem hasGradientAt_quadFun {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadFun Q b c) (Matrix.toEuclideanLin Q x + b) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪Matrix.toEuclideanLin Q u, v⟫_ℝ = ⟪Matrix.toEuclideanLin Q v, u⟫_ℝ := by
    intro u v
    rw [inner_toEuclideanLin_left, hQ, real_inner_comm]
  have hrem : ∀ h : EuclideanSpace ℝ (Fin n),
      quadFun Q b c (x + h) - quadFun Q b c x - ⟪Matrix.toEuclideanLin Q x + b, h⟫_ℝ =
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q h, h⟫_ℝ := by
    intro h
    simp only [quadFun_apply, map_add, inner_add_left, inner_add_right]
    rw [hsymm h x]
    ring
  simp_rw [hrem]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have hO : (fun h : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q h, h⟫_ℝ) =O[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(1 / 2 : ℝ) * ‖L‖, Filter.Eventually.of_forall fun h ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    have hcs : |⟪L h, h⟫_ℝ| ≤ ‖L h‖ * ‖h‖ := abs_real_inner_le_norm (L h) h
    have hop : ‖L h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
    have hbound : |⟪Matrix.toEuclideanLin Q h, h⟫_ℝ| ≤ ‖L‖ * ‖h‖ ^ 2 := by
      calc |⟪Matrix.toEuclideanLin Q h, h⟫_ℝ| = |⟪L h, h⟫_ℝ| := rfl
        _ ≤ ‖L h‖ * ‖h‖ := hcs
        _ ≤ (‖L‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg h)
        _ = ‖L‖ * ‖h‖ ^ 2 := by ring
    linarith
  have ho : (fun h : EuclideanSpace ℝ (Fin n) ↦ ‖h‖ ^ 2) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin n) ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hO.trans_isLittleO ho

/-- Every symmetric quadratic function is differentiable on $\mathbb{R}^n$. -/
theorem differentiable_quadFun {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Differentiable ℝ (quadFun Q b c) :=
  fun x ↦ (hasGradientAt_quadFun hQ b c x).differentiableAt

/-- Explicit formula for the gradient of a symmetric quadratic function. -/
theorem gradient_quadFun {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadFun Q b c) x = Matrix.toEuclideanLin Q x + b :=
  (hasGradientAt_quadFun hQ b c x).gradient

/-- Every eigenvalue of a real symmetric matrix is at least its minimum eigenvalue. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (i : Fin n) :
    minEigenvalue Q hQ ≤ (isSymm_to_isHermitian hQ).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The minimum eigenvalue of a real symmetric matrix is attained by some eigenindex. -/
theorem exists_eigenvalues_eq_minEigenvalue {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    ∃ i : Fin n, (isSymm_to_isHermitian hQ).eigenvalues i = minEigenvalue Q hQ :=
  Finset.exists_mem_eq_inf' Finset.univ_nonempty (isSymm_to_isHermitian hQ).eigenvalues
    |>.imp fun _ h ↦ h.2.symm

/-- Spectral expansion of $\langle Q x, x \rangle$ in the orthonormal eigenbasis of a symmetric
matrix $Q$. -/
theorem inner_toEuclideanLin_eq_sum_eigenvalues {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ =
      ∑ i : Fin n, (isSymm_to_isHermitian hQ).eigenvalues i *
        ⟪(isSymm_to_isHermitian hQ).eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let hH := isSymm_to_isHermitian hQ
  let b := hH.eigenvectorBasis
  have hx : x = ∑ i : Fin n, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hQx : Matrix.toEuclideanLin Q x =
      ∑ i : Fin n, (hH.eigenvalues i * ⟪b i, x⟫_ℝ) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hQ i, smul_smul, mul_comm]
  rw [hQx, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]
  ring

/-- Rayleigh lower bound: $\lambda_{\min}(Q) \|x\|^2 \le \langle Q x, x \rangle$. -/
theorem minEigenvalue_mul_norm_sq_le_inner {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue Q hQ * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ := by
  let hH := isSymm_to_isHermitian hQ
  let b := hH.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ⟪b i, x⟫_ℝ ^ 2 := by
    have hparseval := b.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs] using hparseval.symm
  rw [inner_toEuclideanLin_eq_sum_eigenvalues hQ x, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hQ i) (sq_nonneg _)

/-- Variational (Rayleigh quotient) characterization of $\lambda_{\min}(Q) = \sigma$. -/
theorem minEigenvalue_eq_iff_rayleigh {n : ℕ} [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (σ : ℝ) :
    minEigenvalue Q hQ = σ ↔
      (∀ x : EuclideanSpace ℝ (Fin n), σ * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ) ∧
        ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ = σ * ‖x‖ ^ 2 := by
  constructor
  · intro hmin
    refine ⟨fun x ↦ hmin ▸ minEigenvalue_mul_norm_sq_le_inner hQ x, ?_⟩
    obtain ⟨i, hi⟩ := exists_eigenvalues_eq_minEigenvalue hQ
    let hH := isSymm_to_isHermitian hQ
    let v := hH.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      norm_num at hv_norm
    refine ⟨v, hv_ne, ?_⟩
    rw [toEuclideanLin_eigenvectorBasis hQ i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hi, hmin]
  · rintro ⟨hge, ⟨x, hxne, hxeq⟩⟩
    have hle : σ ≤ minEigenvalue Q hQ := by
      obtain ⟨i, hi⟩ := exists_eigenvalues_eq_minEigenvalue hQ
      let hH := isSymm_to_isHermitian hQ
      let v := hH.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have h1 := hge v
      rw [toEuclideanLin_eigenvectorBasis hQ i, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv_norm] at h1
      simpa [hi] using h1
    have hge' : minEigenvalue Q hQ ≤ σ := by
      have h1 := minEigenvalue_mul_norm_sq_le_inner hQ x
      rw [hxeq] at h1
      have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
      exact le_of_mul_le_mul_right h1 hpos
    exact le_antisymm hge' hle

/-- Inclusion (6): $\mathcal{Q}^{(n)}(x^*, \sigma) \subseteq \mathcal{S}(x^*, \sigma)$
for $\sigma \ge 0$. -/
theorem quadClass_subset_strongConvexClass {n : ℕ} [NeZero n]
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ) :
    quadClass xStar σ ⊆ strongConvexClass xStar σ := by
  intro f ⟨Q, hQ, b, c, hf, hmin, hstat⟩
  subst hf
  rw [strongConvexClass_iff_grad hσ]
  refine ⟨differentiable_quadFun hQ b c, fun x y ↦ ?_, ?_⟩
  · rw [gradient_quadFun hQ b c x, gradient_quadFun hQ b c y]
    have hsub : (Matrix.toEuclideanLin Q x + b) - (Matrix.toEuclideanLin Q y + b) =
        Matrix.toEuclideanLin Q (x - y) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub, ← hmin]
    exact minEigenvalue_mul_norm_sq_le_inner hQ (x - y)
  · rw [gradient_quadFun hQ b c xStar, hstat, neg_add_cancel]

/-- Inclusion (6) for the curvature union:
$\bigcup_{\tilde{\sigma} \ge \sigma} \mathcal{Q}^{(n)}(x^*, \tilde{\sigma})
\subseteq \mathcal{S}(x^*, \sigma)$ for $\sigma \ge 0$. -/
theorem iUnion_quadClass_subset_strongConvexClass {n : ℕ} [NeZero n]
    {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ) :
    (⋃ σ' ≥ σ, quadClass xStar σ') ⊆ strongConvexClass xStar σ := by
  intro f hf
  simp only [mem_iUnion] at hf
  rcases hf with ⟨σ', hσ', hf'⟩
  exact strongConvexClass_mono hσ'
    (quadClass_subset_strongConvexClass (le_trans hσ hσ') hf')

end QuadraticCalculus

section CoordinateReductionAndSymmetry

/-- Trivial case ($x_1^* = x_2^*$): the potential solution region collapses to $\{x_1^*\}$. -/
theorem solutionRegion_self {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    {σ₁ σ₂ L : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hL : 0 ≤ L) :
    solutionRegion xStar xStar σ₁ σ₂ L = {xStar} := by
  ext x
  simp only [mem_solutionRegion_iff, mem_singleton_iff]
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, hgrad, -, -⟩
    have h1 := inner_gradient_ge_of_mem_strongConvexClass hσ₁.le hf₁ x
    have h2 := inner_gradient_ge_of_mem_strongConvexClass hσ₂.le hf₂ x
    have hsum : (σ₁ + σ₂) * ‖x - xStar‖ ^ 2 ≤ 0 := by
      have : ⟪gradient f₁ x, x - xStar⟫_ℝ + ⟪gradient f₂ x, x - xStar⟫_ℝ = 0 := by
        rw [hgrad, inner_neg_left, neg_add_cancel]
      linarith
    have hnorm0 : ‖x - xStar‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    have hzero : x - xStar = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact sub_eq_zero.mp hzero
  · intro hx
    subst hx
    let Q₁ : Matrix (Fin n) (Fin n) ℝ := σ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let Q₂ : Matrix (Fin n) (Fin n) ℝ := σ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hQ₁ : Q₁.IsSymm := by simp [Q₁, Matrix.IsSymm]
    have hQ₂ : Q₂.IsSymm := by simp [Q₂, Matrix.IsSymm]
    let f₁ := quadFun Q₁ (-σ₁ • x) 0
    let f₂ := quadFun Q₂ (-σ₂ • x) 0
    have hQ₁x : ∀ y, Matrix.toEuclideanLin Q₁ y = σ₁ • y := by
      intro y
      simp only [Q₁, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
    have hQ₂x : ∀ y, Matrix.toEuclideanLin Q₂ y = σ₂ • y := by
      intro y
      simp only [Q₂, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
    have hf₁ : f₁ ∈ strongConvexClass x σ₁ := by
      rw [strongConvexClass_iff_grad hσ₁.le]
      refine ⟨differentiable_quadFun hQ₁ _ _, fun y z ↦ ?_, ?_⟩
      · rw [gradient_quadFun hQ₁, gradient_quadFun hQ₁, hQ₁x, hQ₁x]
        have : (σ₁ • y + -σ₁ • x) - (σ₁ • z + -σ₁ • x) = σ₁ • (y - z) := by
          rw [add_sub_add_right_eq_sub, smul_sub]
        rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
      · rw [gradient_quadFun hQ₁, hQ₁x, neg_smul, add_neg_cancel]
    have hf₂ : f₂ ∈ strongConvexClass x σ₂ := by
      rw [strongConvexClass_iff_grad hσ₂.le]
      refine ⟨differentiable_quadFun hQ₂ _ _, fun y z ↦ ?_, ?_⟩
      · rw [gradient_quadFun hQ₂, gradient_quadFun hQ₂, hQ₂x, hQ₂x]
        have : (σ₂ • y + -σ₂ • x) - (σ₂ • z + -σ₂ • x) = σ₂ • (y - z) := by
          rw [add_sub_add_right_eq_sub, smul_sub]
        rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
      · rw [gradient_quadFun hQ₂, hQ₂x, neg_smul, add_neg_cancel]
    refine ⟨f₁, hf₁, f₂, hf₂, ?_, ?_, ?_⟩
    · rw [gradient_eq_zero_of_mem_strongConvexClass hσ₁.le hf₁,
        gradient_eq_zero_of_mem_strongConvexClass hσ₂.le hf₂, neg_zero]
    · rw [gradient_eq_zero_of_mem_strongConvexClass hσ₁.le hf₁,
        gradient_eq_zero_of_mem_strongConvexClass hσ₂.le hf₂]
    · rw [gradient_eq_zero_of_mem_strongConvexClass hσ₁.le hf₁, norm_zero]
      exact hL

/-- Swapping the two functions leaves $\mathcal{M}$ unchanged. -/
theorem solutionRegion_swap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) :
    solutionRegion x₁Star x₂Star σ₁ σ₂ L = solutionRegion x₂Star x₁Star σ₂ σ₁ L := by
  ext x
  simp only [mem_solutionRegion_iff]
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, hgrad, hnorm, hle⟩
    exact ⟨f₂, hf₂, f₁, hf₁, by rw [hgrad, neg_neg], hnorm.symm, hnorm ▸ hle⟩
  · rintro ⟨f₂, hf₂, f₁, hf₁, hgrad, hnorm, hle⟩
    exact ⟨f₁, hf₁, f₂, hf₂, by rw [hgrad, neg_neg], hnorm.symm, hnorm ▸ hle⟩

/-- Symmetry of $\psi$ under swapping $x_1^*$ and $x_2^*$. -/
theorem psiAngle_swap {n : ℕ} (x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)) :
    psiAngle x₂Star x₁Star x = psiAngle x₁Star x₂Star x := by
  simp only [psiAngle_def, alphaAngle_def]
  have hneg : x₁Star - x₂Star = -(x₂Star - x₁Star) := (neg_sub x₂Star x₁Star).symm
  rw [hneg, angle_neg_right, angle_neg_right]
  ring

/-- Symmetry of `validDomain` under swapping the two indices. -/
theorem validDomain_swap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    validDomain x₁Star x₂Star σ₁ σ₂ L = validDomain x₂Star x₁Star σ₂ σ₁ L := by
  ext x
  simp only [mem_validDomain_iff]
  tauto

/-- Symmetry of `tangentSet` under swapping the two indices. -/
theorem tangentSet_swap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    tangentSet x₁Star x₂Star σ₁ σ₂ L = tangentSet x₂Star x₁Star σ₂ σ₁ L := by
  ext x
  simp only [mem_tangentSet_iff, norm_sub_rev x₁Star x₂Star, add_comm (1 / σ₁) (1 / σ₂)]
  tauto

/-- Symmetry of $\mathcal{M}^\uparrow$ under swapping the two indices. -/
theorem outerApprox_swap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    outerApprox x₁Star x₂Star σ₁ σ₂ L = outerApprox x₂Star x₁Star σ₂ σ₁ L := by
  ext x
  simp only [mem_outerApprox_iff, validDomain_swap, psiAngle_swap, add_comm]

/-- Symmetry of $\mathcal{M}_\downarrow$ under swapping the two indices. -/
theorem innerApprox_swap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    innerApprox x₁Star x₂Star σ₁ σ₂ L = innerApprox x₂Star x₁Star σ₂ σ₁ L := by
  ext x
  simp only [mem_innerApprox_iff, mem_strictAngleSet_iff, validDomain_swap, psiAngle_swap,
    tangentSet_swap, add_comm]

/-- Equivariance of $\mathcal{M}$ under any affine isometry $y \mapsto U y + b$. -/
theorem solutionRegion_comp_isometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    (fun y ↦ U y + b) '' solutionRegion x₁Star x₂Star σ₁ σ₂ L =
      solutionRegion (U x₁Star + b) (U x₂Star + b) σ₁ σ₂ L := by
  ext z
  simp only [mem_image, mem_solutionRegion_iff]
  constructor
  · rintro ⟨y, ⟨f₁, hf₁, f₂, hf₂, hgrad, hnorm, hle⟩, rfl⟩
    let g₁ := fun w ↦ f₁ (U.symm (w - b))
    let g₂ := fun w ↦ f₂ (U.symm (w - b))
    have hg_equiv : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
        f ∈ strongConvexClass xS σ →
        (fun w ↦ f (U.symm w + (-U.symm b))) ∈ strongConvexClass (U xS + b) σ := by
      intro xS σ f ⟨hdiff, hsc, hmin⟩
      have haff : Differentiable ℝ (fun w ↦ U.symm w + (-U.symm b)) :=
        U.symm.toContinuousLinearMap.differentiable.add_const _
      refine ⟨hdiff.comp haff,
        (strongConvexOn_comp_affine_isometry_iff U.symm (-U.symm b)).mp hsc, ?_⟩
      rw [isMinOn_univ_iff]
      intro w
      have hw : U.symm (U xS + b) + -U.symm b = xS := by
        rw [map_add, LinearIsometryEquiv.symm_apply_apply, add_neg_cancel_right]
      rw [hw]
      exact hmin (mem_univ _)
    have hEq1 : g₁ = fun w ↦ f₁ (U.symm w + (-U.symm b)) := by
      ext w; simp [g₁, sub_eq_add_neg]
    have hEq2 : g₂ = fun w ↦ f₂ (U.symm w + (-U.symm b)) := by
      ext w; simp [g₂, sub_eq_add_neg]
    have hg₁ : g₁ ∈ strongConvexClass (U x₁Star + b) σ₁ := hEq1 ▸ hg_equiv x₁Star σ₁ f₁ hf₁
    have hg₂ : g₂ ∈ strongConvexClass (U x₂Star + b) σ₂ := hEq2 ▸ hg_equiv x₂Star σ₂ f₂ hf₂
    have hgrad1 : gradient g₁ (U y + b) = U (gradient f₁ y) := by
      rw [hEq1, gradient_comp_affine_isometry U.symm (-U.symm b) hf₁.1]
      simp [map_add]
    have hgrad2 : gradient g₂ (U y + b) = U (gradient f₂ y) := by
      rw [hEq2, gradient_comp_affine_isometry U.symm (-U.symm b) hf₂.1]
      simp [map_add]
    refine ⟨g₁, hg₁, g₂, hg₂, ?_, ?_, ?_⟩
    · rw [hgrad1, hgrad2, hgrad, map_neg]
    · rw [hgrad1, hgrad2, U.norm_map, U.norm_map, hnorm]
    · rw [hgrad1, U.norm_map]; exact hle
  · rintro ⟨g₁, hg₁, g₂, hg₂, hgrad, hnorm, hle⟩
    let y := U.symm (z - b)
    have hy : U y + b = z := by simp [y]
    refine ⟨y, ?_, hy⟩
    let f₁ := fun w ↦ g₁ (U w + b)
    let f₂ := fun w ↦ g₂ (U w + b)
    have hf_equiv : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ),
        g ∈ strongConvexClass (U xS + b) σ →
        (fun w ↦ g (U w + b)) ∈ strongConvexClass xS σ := by
      intro xS σ g ⟨hdiff, hsc, hmin⟩
      have haff : Differentiable ℝ (fun w ↦ U w + b) :=
        U.toContinuousLinearMap.differentiable.add_const _
      refine ⟨hdiff.comp haff,
        (strongConvexOn_comp_affine_isometry_iff U b).mp hsc, ?_⟩
      rw [isMinOn_univ_iff]
      intro w
      exact hmin (mem_univ _)
    have hf₁ : f₁ ∈ strongConvexClass x₁Star σ₁ := hf_equiv x₁Star σ₁ g₁ hg₁
    have hf₂ : f₂ ∈ strongConvexClass x₂Star σ₂ := hf_equiv x₂Star σ₂ g₂ hg₂
    have hgrad1 : gradient f₁ y = U.symm (gradient g₁ z) := by
      simpa [f₁, hy] using gradient_comp_affine_isometry U b hg₁.1 y
    have hgrad2 : gradient f₂ y = U.symm (gradient g₂ z) := by
      simpa [f₂, hy] using gradient_comp_affine_isometry U b hg₂.1 y
    refine ⟨f₁, hf₁, f₂, hf₂, ?_, ?_, ?_⟩
    · rw [hgrad1, hgrad2, hgrad, map_neg]
    · rw [hgrad1, hgrad2, U.symm.norm_map, U.symm.norm_map, hnorm]
    · rw [hgrad1, U.symm.norm_map]; exact hle

/-- Equivariance of $\mathcal{M}^\uparrow$ under any affine isometry $y \mapsto U y + b$. -/
theorem outerApprox_comp_isometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    (fun y ↦ U y + b) '' outerApprox x₁Star x₂Star σ₁ σ₂ L =
      outerApprox (U x₁Star + b) (U x₂Star + b) σ₁ σ₂ L := by
  ext z
  simp only [mem_image, mem_outerApprox_iff, mem_validDomain_iff, mem_closedBall, dist_eq_norm]
  have hsub : ∀ y p : EuclideanSpace ℝ (Fin n), (U y + b) - (U p + b) = U (y - p) := by
    intro y p; rw [add_sub_add_right_eq_sub, ← map_sub]
  have h12 : (U x₂Star + b) - (U x₁Star + b) = U (x₂Star - x₁Star) := hsub x₂Star x₁Star
  constructor
  · rintro ⟨y, ⟨⟨⟨h1, h2⟩, hne1, hne2⟩, hang⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rwa [hsub, U.norm_map]
    · rwa [hsub, U.norm_map]
    · intro h; exact hne1 (U.injective (add_right_cancel h))
    · intro h; exact hne2 (U.injective (add_right_cancel h))
    · simp only [psiAngle_def, alphaAngle_def, phiTilde_def, hsub,
        U.norm_map, angle_map_lie]
      exact hang
  · rintro ⟨⟨⟨h1, h2⟩, hne1, hne2⟩, hang⟩
    let y := U.symm (z - b)
    have hy : U y + b = z := by simp [y]
    have hs1 : z - (U x₁Star + b) = U (y - x₁Star) := by rw [← hy]; exact hsub y x₁Star
    have hs2 : z - (U x₂Star + b) = U (y - x₂Star) := by rw [← hy]; exact hsub y x₂Star
    refine ⟨y, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, hy⟩
    · rwa [hs1, U.norm_map] at h1
    · rwa [hs2, U.norm_map] at h2
    · intro h; exact hne1 (by rw [← hy, h])
    · intro h; exact hne2 (by rw [← hy, h])
    · simpa only [psiAngle_def, alphaAngle_def, phiTilde_def, hs1, hs2, h12,
        U.norm_map, angle_map_lie] using hang

/-- Equivariance of $\mathcal{M}_\downarrow$ under any affine isometry $y \mapsto U y + b$. -/
theorem innerApprox_comp_isometry {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ L : ℝ) :
    (fun y ↦ U y + b) '' innerApprox x₁Star x₂Star σ₁ σ₂ L =
      innerApprox (U x₁Star + b) (U x₂Star + b) σ₁ σ₂ L := by
  ext z
  simp only [mem_image, mem_innerApprox_iff, mem_strictAngleSet_iff, mem_validDomain_iff,
    mem_closedBall, dist_eq_norm, mem_tangentSet_iff]
  have hsub : ∀ y p : EuclideanSpace ℝ (Fin n), (U y + b) - (U p + b) = U (y - p) := by
    intro y p; rw [add_sub_add_right_eq_sub, ← map_sub]
  have h12 : (U x₂Star + b) - (U x₁Star + b) = U (x₂Star - x₁Star) := hsub x₂Star x₁Star
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨⟨⟨h1, h2⟩, hne1, hne2⟩, hang⟩ | ⟨hd, hd1, hd2⟩
    · left
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rwa [hsub, U.norm_map]
      · rwa [hsub, U.norm_map]
      · intro h; exact hne1 (U.injective (add_right_cancel h))
      · intro h; exact hne2 (U.injective (add_right_cancel h))
      · simp only [psiAngle_def, alphaAngle_def, phiTilde_def, hsub,
          U.norm_map, angle_map_lie]
        exact hang
    · right
      refine ⟨?_, ?_, ?_⟩
      · rwa [h12, U.norm_map]
      · rwa [hsub, U.norm_map]
      · rwa [hsub, U.norm_map]
  · intro hz
    let y := U.symm (z - b)
    have hy : U y + b = z := by simp [y]
    have hs1 : z - (U x₁Star + b) = U (y - x₁Star) := by rw [← hy]; exact hsub y x₁Star
    have hs2 : z - (U x₂Star + b) = U (y - x₂Star) := by rw [← hy]; exact hsub y x₂Star
    refine ⟨y, ?_, hy⟩
    rcases hz with ⟨⟨⟨h1, h2⟩, hne1, hne2⟩, hang⟩ | ⟨hd, hd1, hd2⟩
    · left
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · rwa [hs1, U.norm_map] at h1
      · rwa [hs2, U.norm_map] at h2
      · intro h; exact hne1 (by rw [← hy, h])
      · intro h; exact hne2 (by rw [← hy, h])
      · simpa only [psiAngle_def, alphaAngle_def, phiTilde_def, hs1, hs2, h12,
          U.norm_map, angle_map_lie] using hang
    · right
      refine ⟨?_, ?_, ?_⟩
      · rwa [h12, U.norm_map] at hd
      · rwa [hs1, U.norm_map] at hd1
      · rwa [hs2, U.norm_map] at hd2

/-- Section 3.3 coordinate transformation: for any distinct $x_1^*, x_2^* \in \mathbb{R}^n$,
there exists a linear isometry equivalence $U$ and translation $b = \frac{1}{2}(x_1^* + x_2^*)$
mapping $(-r, \mathbf{0}) \mapsto x_1^*$ and $(r, \mathbf{0}) \mapsto x_2^*$ where
$r = \frac{1}{2} \|x_2^* - x_1^*\| > 0$. -/
theorem exists_affine_isometry_to_canonical {n : ℕ} [NeZero n]
    {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)} (hne : x₁Star ≠ x₂Star) :
    let r := ‖x₂Star - x₁Star‖ / 2
    0 < r ∧ ∃ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      U (canonicalX1 r) + b = x₁Star ∧ U (canonicalX2 r) + b = x₂Star := by
  intro r
  have hd_pos : 0 < ‖x₂Star - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hr : 0 < r := half_pos hd_pos
  refine ⟨hr, ?_⟩
  let e1' : EuclideanSpace ℝ (Fin n) := (‖x₂Star - x₁Star‖⁻¹) • (x₂Star - x₁Star)
  have he1'_norm : ‖e1'‖ = 1 := by
    simp [e1', norm_smul, inv_mul_cancel₀ hd_pos.ne']
  have hv : Orthonormal ℝ (({(0 : Fin n)} : Set (Fin n)).domRestrict (fun _ ↦ e1')) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := hi
    have hj0 : j = 0 := hj
    have heq : (⟨i, hi⟩ : ({(0 : Fin n)} : Set (Fin n))) = ⟨j, hj⟩ :=
      Subtype.ext (hi0.trans hj0.symm)
    simp [heq, he1'_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  obtain ⟨basis, hbasis⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).equiv basis (Equiv.refl (Fin n))
  have hU0 : U (unitVecE1 n) = e1' := by
    have h0 : U (unitVecE1 n) = basis 0 := by
      change (EuclideanSpace.basisFun (Fin n) ℝ).equiv basis (Equiv.refl (Fin n)) (unitVecE1 n) =
        basis 0
      rw [OrthonormalBasis.equiv_apply_euclideanSpace]
      simp [unitVecE1_apply]
    have hb0 : basis 0 = e1' := hbasis 0 (mem_singleton 0)
    exact h0.trans hb0
  let b : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x₁Star + x₂Star)
  refine ⟨U, b, ?_, ?_⟩
  · have hre : r • e1' = (1 / 2 : ℝ) • (x₂Star - x₁Star) := by
      simp only [r, e1', smul_smul]
      congr 1
      field_simp [hd_pos.ne']
    rw [canonicalX1_def, map_smul, hU0, neg_smul, hre]
    ext i
    simp [b]
    ring
  · have hre : r • e1' = (1 / 2 : ℝ) • (x₂Star - x₁Star) := by
      simp only [r, e1', smul_smul]
      congr 1
      field_simp [hd_pos.ne']
    rw [canonicalX2_def, map_smul, hU0, hre]
    ext i
    simp [b]
    ring

end CoordinateReductionAndSymmetry

section GeometryToolbox

/-- Antisymmetry of the 2D signed angle: $\measuredangle(u, v) = -\measuredangle(v, u)$. -/
theorem signedAngle2D_swap (u v : EuclideanSpace ℝ (Fin 2)) :
    signedAngle2D u v = -signedAngle2D v u := by
  simp only [signedAngle2D_def]
  rw [← Real.arcsin_neg]
  congr 1
  have : u 1 * v 0 - u 0 * v 1 = -(v 1 * u 0 - v 0 * u 1) := by ring
  rw [this, neg_div, mul_comm ‖u‖ ‖v‖]

/-- Pythagorean decomposition $\|x\|^2 = x_1^2 + \|\tilde{\mathbf{x}}\|^2$. -/
theorem norm_sq_eq_first_sq_add_tailVec_sq {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖tailVec x‖ ^ 2 := by
  have hx : x = (x 0) • unitVecE1 n + tailVec x := by simp [tailVec_def]
  have horth : ⟪(x 0) • unitVecE1 n, tailVec x⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, inner_tailVec_unitVecE1, mul_zero]
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, horth, norm_smul, norm_unitVecE1, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Distance squared to $x_1^* = (-r, \mathbf{0})$:
$\|x - x_1^*\|^2 = (x_1 + r)^2 + \|\tilde{\mathbf{x}}\|^2$. -/
theorem norm_sub_canonicalX1_sq {n : ℕ} [NeZero n] (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - canonicalX1 r‖ ^ 2 = (x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2 := by
  have h := norm_sq_eq_first_sq_add_tailVec_sq (x - canonicalX1 r)
  have h0 : (x - canonicalX1 r).ofLp 0 = x 0 + r := by simp
  have htail : tailVec (x - canonicalX1 r) = tailVec x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [h, h0, htail]

/-- Distance squared to $x_2^* = (r, \mathbf{0})$:
$\|x - x_2^*\|^2 = (x_1 - r)^2 + \|\tilde{\mathbf{x}}\|^2$. -/
theorem norm_sub_canonicalX2_sq {n : ℕ} [NeZero n] (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - canonicalX2 r‖ ^ 2 = (x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2 := by
  have h := norm_sq_eq_first_sq_add_tailVec_sq (x - canonicalX2 r)
  have h0 : (x - canonicalX2 r).ofLp 0 = x 0 - r := by simp
  have htail : tailVec (x - canonicalX2 r) = tailVec x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [h, h0, htail]

/-- Difference of canonical minimizers: $x_2^* - x_1^* = 2r \boldsymbol{e}_1$. -/
theorem canonicalX2_sub_canonicalX1 {n : ℕ} [NeZero n] (r : ℝ) :
    canonicalX2 (n := n) r - canonicalX1 r = (2 * r) • unitVecE1 n := by
  rw [canonicalX2_def, canonicalX1_def, neg_smul, sub_neg_eq_add, ← add_smul, two_mul]

/-- Distance between canonical minimizers: $\|x_2^* - x_1^*\| = 2r$ for $r > 0$. -/
theorem norm_canonicalX2_sub_canonicalX1 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    ‖canonicalX2 (n := n) r - canonicalX1 r‖ = 2 * r := by
  rw [canonicalX2_sub_canonicalX1, norm_smul, norm_unitVecE1, mul_one,
    Real.norm_of_nonneg (by linarith)]

/-- For $r > 0$, $x_1^* \neq x_2^*$. -/
theorem canonicalX1_ne_canonicalX2 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    canonicalX1 (n := n) r ≠ canonicalX2 r := by
  intro h
  have hnorm : ‖canonicalX2 (n := n) r - canonicalX1 r‖ = 0 := by rw [h, sub_self, norm_zero]
  rw [norm_canonicalX2_sub_canonicalX1 hr] at hnorm
  linarith

/-- Cosine of $\alpha_1(x)$ in canonical coordinates (eq. (18)). -/
theorem cos_alphaAngle_canonicalX1 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) =
      (x 0 + r) / ‖x - canonicalX1 r‖ := by
  rw [alphaAngle_def, canonicalX2_sub_canonicalX1,
    angle_smul_right_of_pos _ _ (by linarith : 0 < 2 * r), cos_angle,
    inner_unitVecE1_right, norm_unitVecE1, mul_one]
  simp [sub_neg_eq_add]

/-- Cosine of $\alpha_2(x)$ in canonical coordinates (eq. (18)). -/
theorem cos_alphaAngle_canonicalX2 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) =
      (x 0 - r) / ‖x - canonicalX2 r‖ := by
  rw [alphaAngle_def, canonicalX2_sub_canonicalX1,
    angle_smul_right_of_pos _ _ (by linarith : 0 < 2 * r), cos_angle,
    inner_unitVecE1_right, norm_unitVecE1, mul_one]
  simp

/-- Sine of $\alpha_1(x)$ in canonical coordinates (eq. (19)). -/
theorem sin_alphaAngle_canonicalX1 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ canonicalX1 r) :
    Real.sin (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) =
      ‖tailVec x‖ / ‖x - canonicalX1 r‖ := by
  have hd : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsin_nn : 0 ≤ Real.sin (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) :=
    sin_angle_nonneg _ _
  have hsq : Real.sin (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) ^ 2 =
      (‖tailVec x‖ / ‖x - canonicalX1 r‖) ^ 2 := by
    rw [Real.sin_sq, cos_alphaAngle_canonicalX1 hr]
    have hpyth := norm_sub_canonicalX1_sq r x
    field_simp [hd.ne']
    linarith
  have hrhs_nn : 0 ≤ ‖tailVec x‖ / ‖x - canonicalX1 r‖ := div_nonneg (norm_nonneg _) hd.le
  nlinarith [sq_nonneg (Real.sin (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) -
    ‖tailVec x‖ / ‖x - canonicalX1 r‖)]

/-- Sine of $\alpha_2(x)$ in canonical coordinates (eq. (19)). -/
theorem sin_alphaAngle_canonicalX2 {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ canonicalX2 r) :
    Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) =
      ‖tailVec x‖ / ‖x - canonicalX2 r‖ := by
  have hd : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hsin_nn : 0 ≤ Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) :=
    sin_angle_nonneg _ _
  have hsq : Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) ^ 2 =
      (‖tailVec x‖ / ‖x - canonicalX2 r‖) ^ 2 := by
    rw [Real.sin_sq, cos_alphaAngle_canonicalX2 hr]
    have hpyth := norm_sub_canonicalX2_sq r x
    field_simp [hd.ne']
    linarith
  have hrhs_nn : 0 ≤ ‖tailVec x‖ / ‖x - canonicalX2 r‖ := div_nonneg (norm_nonneg _) hd.le
  nlinarith [sq_nonneg (Real.sin (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) -
    ‖tailVec x‖ / ‖x - canonicalX2 r‖)]

/-- In canonical coordinates, $\alpha_1(x) \le \alpha_2(x)$ for all
$x \notin \{x_1^*, x_2^*\}$. -/
theorem alphaAngle_le_alphaAngle_canonical {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : x ≠ canonicalX1 r) (hx2 : x ≠ canonicalX2 r) :
    alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x ≤
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x := by
  have hd1 : 0 < ‖x - canonicalX1 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : 0 < ‖x - canonicalX2 r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
  have hcos : Real.cos (alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x) ≤
      Real.cos (alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x) := by
    rw [cos_alphaAngle_canonicalX1 hr, cos_alphaAngle_canonicalX2 hr,
      div_le_div_iff₀ hd2 hd1]
    have hsq1 := norm_sub_canonicalX1_sq r x
    have hsq2 := norm_sub_canonicalX2_sq r x
    have hdiff : ((x 0 + r) * ‖x - canonicalX2 r‖) ^ 2 -
        ((x 0 - r) * ‖x - canonicalX1 r‖) ^ 2 = 4 * r * x 0 * ‖tailVec x‖ ^ 2 := by
      calc ((x 0 + r) * ‖x - canonicalX2 r‖) ^ 2 - ((x 0 - r) * ‖x - canonicalX1 r‖) ^ 2
          = (x 0 + r) ^ 2 * ‖x - canonicalX2 r‖ ^ 2 -
              (x 0 - r) ^ 2 * ‖x - canonicalX1 r‖ ^ 2 := by ring
        _ = (x 0 + r) ^ 2 * ((x 0 - r) ^ 2 + ‖tailVec x‖ ^ 2) -
              (x 0 - r) ^ 2 * ((x 0 + r) ^ 2 + ‖tailVec x‖ ^ 2) := by rw [hsq1, hsq2]
        _ = 4 * r * x 0 * ‖tailVec x‖ ^ 2 := by ring
    by_cases ht : ‖tailVec x‖ = 0
    · have h1 : ‖x - canonicalX1 r‖ = |x 0 + r| := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq1, ht]
        simp [Real.sqrt_sq_eq_abs]
      have h2 : ‖x - canonicalX2 r‖ = |x 0 - r| := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq2, ht]
        simp [Real.sqrt_sq_eq_abs]
      rw [h1, h2]
      rcases lt_trichotomy (x 0) (-r) with hlt | heq | hgt
      · have a1 : x 0 + r < 0 := by linarith
        have a2 : x 0 - r < 0 := by linarith
        rw [abs_of_neg a1, abs_of_neg a2]; ring_nf; exact le_rfl
      · exfalso
        have : ‖x - canonicalX1 r‖ ^ 2 = 0 := by rw [hsq1, heq, ht]; ring
        exact hd1.ne' (sq_eq_zero_iff.mp this)
      · rcases lt_trichotomy (x 0) r with hlt2 | heq2 | hgt2
        · have a1 : 0 < x 0 + r := by linarith
          have a2 : x 0 - r < 0 := by linarith
          rw [abs_of_pos a1, abs_of_neg a2]
          nlinarith
        · exfalso
          have : ‖x - canonicalX2 r‖ ^ 2 = 0 := by rw [hsq2, heq2, ht]; ring
          exact hd2.ne' (sq_eq_zero_iff.mp this)
        · have a1 : 0 < x 0 + r := by linarith
          have a2 : 0 < x 0 - r := by linarith
          rw [abs_of_pos a1, abs_of_pos a2]; ring_nf; exact le_rfl
    · have htpos : 0 < ‖tailVec x‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht))
      by_cases hx0 : 0 ≤ x 0
      · have ha : 0 ≤ (x 0 + r) * ‖x - canonicalX2 r‖ := by nlinarith
        have h4 : 0 ≤ 4 * r * x 0 * ‖tailVec x‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ((x 0 - r) * ‖x - canonicalX1 r‖)]
      · push Not at hx0
        have hb : (x 0 - r) * ‖x - canonicalX1 r‖ ≤ 0 := by nlinarith
        by_cases hxr : 0 ≤ x 0 + r
        · have ha : 0 ≤ (x 0 + r) * ‖x - canonicalX2 r‖ := by nlinarith
          linarith
        · push Not at hxr
          have ha : (x 0 + r) * ‖x - canonicalX2 r‖ ≤ 0 := by nlinarith
          have h4 : 4 * r * x 0 * ‖tailVec x‖ ^ 2 < 0 := by
            have hrx : 4 * r * x 0 < 0 := by nlinarith
            exact mul_neg_of_neg_of_pos hrx htpos
          nlinarith
  have hmem1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x ∈
      Set.Icc 0 Real.pi :=
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hmem2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x ∈
      Set.Icc 0 Real.pi :=
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  exact (Real.strictAntiOn_cos.le_iff_ge hmem2 hmem1).mp hcos

/-- For any distinct $x_1^*, x_2^* \in \mathbb{R}^n$ and $x \notin \{x_1^*, x_2^*\}$,
$\alpha_1(x) \le \alpha_2(x)$. -/
theorem alphaAngle_le_alphaAngle {n : ℕ} {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)}
    (hne : x₁Star ≠ x₂Star) (hx1 : x ≠ x₁Star) (hx2 : x ≠ x₂Star) :
    alphaAngle x₁Star x₁Star x₂Star x ≤ alphaAngle x₂Star x₁Star x₂Star x := by
  have : NeZero n := ⟨by
    intro hn0
    subst hn0
    exact hne (Subsingleton.elim _ _)⟩
  obtain ⟨hr, U, b, hU1, hU2⟩ := exists_affine_isometry_to_canonical hne
  generalize hr_def : ‖x₂Star - x₁Star‖ / 2 = r at hr hU1 hU2
  let y := U.symm (x - b)
  have hy : U y + b = x := by simp [y]
  have hy1 : y ≠ canonicalX1 r := fun h ↦ hx1 (by rw [← hy, h, hU1])
  have hy2 : y ≠ canonicalX2 r := fun h ↦ hx2 (by rw [← hy, h, hU2])
  have h12 : x₂Star - x₁Star = U (canonicalX2 r - canonicalX1 r) := by
    rw [← hU1, ← hU2, add_sub_add_right_eq_sub, ← map_sub]
  have hx1' : x - x₁Star = U (y - canonicalX1 r) := by
    rw [← hy, ← hU1, add_sub_add_right_eq_sub, ← map_sub]
  have hx2' : x - x₂Star = U (y - canonicalX2 r) := by
    rw [← hy, ← hU2, add_sub_add_right_eq_sub, ← map_sub]
  simpa only [alphaAngle_def, h12, hx1', hx2', angle_map_lie] using
    alphaAngle_le_alphaAngle_canonical hr hy1 hy2

/-- Cosine of $\psi(x)$ in canonical coordinates:
$\cos \psi(x) = -\frac{\|x\|^2 - r^2}{\|x - x_1^*\| \|x - x_2^*\|}$. -/
theorem cos_psiAngle_canonical {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : x ≠ canonicalX1 r) (hx2 : x ≠ canonicalX2 r) :
    Real.cos (psiAngle (canonicalX1 r) (canonicalX2 r) x) =
      -(‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ * ‖x - canonicalX2 r‖) := by
  rw [psiAngle_def, Real.cos_pi_sub, Real.cos_sub,
    cos_alphaAngle_canonicalX2 hr, cos_alphaAngle_canonicalX1 hr,
    sin_alphaAngle_canonicalX2 hr hx2, sin_alphaAngle_canonicalX1 hr hx1]
  have hpyth := norm_sq_eq_first_sq_add_tailVec_sq x
  have hd1 : ‖x - canonicalX1 r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1)
  have hd2 : ‖x - canonicalX2 r‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx2)
  field_simp [hd1, hd2]
  linarith

/-- Equation (20) (`eqn: psi equality`): for any distinct $x_1^*, x_2^*$ and
$x \notin \{x_1^*, x_2^*\}$, $\psi(x) = \angle(\mathbf{u}_1(x), -\mathbf{u}_2(x))$. -/
theorem psiAngle_eq_angle_unitDir_neg {n : ℕ} {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)}
    (hne : x₁Star ≠ x₂Star) (hx1 : x ≠ x₁Star) (hx2 : x ≠ x₂Star) :
    psiAngle x₁Star x₂Star x = angle (unitDir x₁Star x) (-unitDir x₂Star x) := by
  have : NeZero n := ⟨by
    intro hn0
    subst hn0
    exact hne (Subsingleton.elim _ _)⟩
  obtain ⟨hr, U, b, hU1, hU2⟩ := exists_affine_isometry_to_canonical hne
  generalize hr_def : ‖x₂Star - x₁Star‖ / 2 = r at hr hU1 hU2
  let y := U.symm (x - b)
  have hy : U y + b = x := by simp [y]
  have hy1 : y ≠ canonicalX1 r := fun h ↦ hx1 (by rw [← hy, h, hU1])
  have hy2 : y ≠ canonicalX2 r := fun h ↦ hx2 (by rw [← hy, h, hU2])
  have h12 : x₂Star - x₁Star = U (canonicalX2 r - canonicalX1 r) := by
    rw [← hU1, ← hU2, add_sub_add_right_eq_sub, ← map_sub]
  have hx1' : x - x₁Star = U (y - canonicalX1 r) := by
    rw [← hy, ← hU1, add_sub_add_right_eq_sub, ← map_sub]
  have hx2' : x - x₂Star = U (y - canonicalX2 r) := by
    rw [← hy, ← hU2, add_sub_add_right_eq_sub, ← map_sub]
  have hpsi_eq : psiAngle x₁Star x₂Star x = psiAngle (canonicalX1 r) (canonicalX2 r) y := by
    simp only [psiAngle_def, alphaAngle_def, h12, hx1', hx2', angle_map_lie]
  have hang_eq : angle (unitDir x₁Star x) (-unitDir x₂Star x) =
      angle (y - canonicalX1 r) (-(y - canonicalX2 r)) := by
    have hd1 : 0 < ‖x - x₁Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
    have hd2 : 0 < ‖x - x₂Star‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx2)
    rw [unitDir_def, unitDir_def, ← smul_neg,
      angle_smul_left_of_pos _ _ (inv_pos.mpr hd1),
      angle_smul_right_of_pos _ _ (inv_pos.mpr hd2),
      hx1', hx2', ← map_neg, angle_map_lie]
  rw [hpsi_eq, hang_eq]
  have hle : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y ≤
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y :=
    alphaAngle_le_alphaAngle_canonical hr hy1 hy2
  have hpsi_mem : psiAngle (canonicalX1 r) (canonicalX2 r) y ∈ Set.Icc 0 Real.pi := by
    rw [psiAngle_def]
    have h1 : 0 ≤ alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y := angle_nonneg _ _
    have h2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y ≤ Real.pi :=
      angle_le_pi _ _
    constructor <;> linarith
  have hang_mem : angle (y - canonicalX1 r) (-(y - canonicalX2 r)) ∈ Set.Icc 0 Real.pi :=
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  apply Real.injOn_cos hpsi_mem hang_mem
  rw [cos_psiAngle_canonical hr hy1 hy2, cos_angle, norm_neg, inner_neg_right]
  congr 1
  have hinner : ⟪y - canonicalX1 r, y - canonicalX2 r⟫_ℝ = ‖y‖ ^ 2 - r ^ 2 := by
    rw [canonicalX1_def, canonicalX2_def, neg_smul, sub_neg_eq_add,
      inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_unitVecE1, inner_unitVecE1_left, inner_unitVecE1_right]
    ring
  rw [hinner]

/-- Bounds $0 \le \psi(x) \le \pi$ for $x \notin \{x_1^*, x_2^*\}$ with $x_1^* \neq x_2^*$. -/
theorem psiAngle_mem_Icc {n : ℕ} {x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)}
    (hne : x₁Star ≠ x₂Star) (hx1 : x ≠ x₁Star) (hx2 : x ≠ x₂Star) :
    psiAngle x₁Star x₂Star x ∈ Set.Icc 0 Real.pi := by
  rw [psiAngle_eq_angle_unitDir_neg hne hx1 hx2]
  exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩

/-- Bounds $0 \le \tilde{\phi}(x) \le \pi / 2$ for $x \in \overline{\mathcal{B}}(x^*, L / \sigma)$
with $\sigma > 0, L > 0$. -/
theorem phiTilde_mem_Icc {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)} {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hx : x ∈ closedBall xStar (L / σ)) :
    phiTilde xStar σ L x ∈ Set.Icc 0 (Real.pi / 2) := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have harg_nn : 0 ≤ σ / L * ‖x - xStar‖ := mul_nonneg (div_nonneg hσ.le hL.le) (norm_nonneg _)
  have harg_le : σ / L * ‖x - xStar‖ ≤ 1 := by
    calc σ / L * ‖x - xStar‖ ≤ σ / L * (L / σ) :=
          mul_le_mul_of_nonneg_left hx (div_nonneg hσ.le hL.le)
      _ = 1 := by field_simp [hσ.ne', hL.ne']
  rw [phiTilde_def]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr harg_nn⟩

/-- Cosine of $\tilde{\phi}(x)$ on $\overline{\mathcal{B}}(x^*, L / \sigma)$. -/
theorem cos_phiTilde {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)} {σ L : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hx : x ∈ closedBall xStar (L / σ)) :
    Real.cos (phiTilde xStar σ L x) = σ / L * ‖x - xStar‖ := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have harg_nn : 0 ≤ σ / L * ‖x - xStar‖ := mul_nonneg (div_nonneg hσ.le hL.le) (norm_nonneg _)
  have harg_le : σ / L * ‖x - xStar‖ ≤ 1 := by
    calc σ / L * ‖x - xStar‖ ≤ σ / L * (L / σ) :=
          mul_le_mul_of_nonneg_left hx (div_nonneg hσ.le hL.le)
      _ = 1 := by field_simp [hσ.ne', hL.ne']
  exact Real.cos_arccos (by linarith) harg_le

/-- Sine of $\tilde{\phi}(x)$. -/
theorem sin_phiTilde {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) (σ L : ℝ) :
    Real.sin (phiTilde xStar σ L x) = Real.sqrt (1 - (σ / L * ‖x - xStar‖) ^ 2) := by
  rw [phiTilde_def, Real.sin_arccos]

/-- Continuity of the gap function $\varphi = \tilde{\phi}_1 + \tilde{\phi}_2 - \psi$ on
$\mathrm{dom}(\varphi) = (\overline{\mathcal{B}}_1 \cap \overline{\mathcal{B}}_2)
\setminus \{x_1^*, x_2^*\}$. -/
theorem continuousOn_varphiGap {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    (hne : x₁Star ≠ x₂Star) (σ₁ σ₂ L : ℝ) :
    ContinuousOn (varphiGap x₁Star x₂Star σ₁ σ₂ L)
      (validDomain x₁Star x₂Star σ₁ σ₂ L) := by
  have hphi : ∀ (xS : EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      Continuous (phiTilde xS σ L) := fun xS σ ↦
    Real.continuous_arccos.comp
      (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
  have halpha : ∀ (xS : EuclideanSpace ℝ (Fin n)),
      ContinuousOn (alphaAngle xS x₁Star x₂Star) {x | x ≠ xS} := by
    intro xS x hx
    have hcont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        angle p.1 p.2) (x - xS, x₂Star - x₁Star) :=
      continuousAt_angle (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hne.symm)
    have hpair : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y - xS, x₂Star - x₁Star)) x :=
      (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
    have hcomp : ContinuousAt (alphaAngle xS x₁Star x₂Star) x :=
      ContinuousAt.comp
        (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ angle p.1 p.2)
        (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y - xS, x₂Star - x₁Star))
        hcont hpair
    exact hcomp.continuousWithinAt
  have hsub1 : validDomain x₁Star x₂Star σ₁ σ₂ L ⊆ {x | x ≠ x₁Star} :=
    fun _ hx ↦ (mem_validDomain_iff.mp hx).2.1
  have hsub2 : validDomain x₁Star x₂Star σ₁ σ₂ L ⊆ {x | x ≠ x₂Star} :=
    fun _ hx ↦ (mem_validDomain_iff.mp hx).2.2
  have hpsi : ContinuousOn (psiAngle x₁Star x₂Star) (validDomain x₁Star x₂Star σ₁ σ₂ L) :=
    continuousOn_const.sub ((halpha x₂Star).mono hsub2 |>.sub ((halpha x₁Star).mono hsub1))
  exact ((hphi x₁Star σ₁).continuousOn.add (hphi x₂Star σ₂).continuousOn).sub hpsi

/-- Remark 2 (axis symmetry of $\mathcal{M}^\uparrow$): in canonical coordinates, membership in
$\mathcal{M}^\uparrow$ depends only on $x_1$ and $\|\tilde{\mathbf{x}}\|$. -/
theorem outerApprox_axis_symmetry {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} (hr : 0 < r)
    {x y : EuclideanSpace ℝ (Fin n)} (h0 : x 0 = y 0) (ht : ‖tailVec x‖ = ‖tailVec y‖) :
    x ∈ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ↔
      y ∈ outerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hd1 : ‖x - canonicalX1 r‖ = ‖y - canonicalX1 r‖ := by
    have h1 := norm_sub_canonicalX1_sq r x
    have h2 := norm_sub_canonicalX1_sq r y
    have hsq : ‖x - canonicalX1 r‖ ^ 2 = ‖y - canonicalX1 r‖ ^ 2 := by rw [h1, h2, h0, ht]
    nlinarith [norm_nonneg (x - canonicalX1 r), norm_nonneg (y - canonicalX1 r)]
  have hd2 : ‖x - canonicalX2 r‖ = ‖y - canonicalX2 r‖ := by
    have h1 := norm_sub_canonicalX2_sq r x
    have h2 := norm_sub_canonicalX2_sq r y
    have hsq : ‖x - canonicalX2 r‖ ^ 2 = ‖y - canonicalX2 r‖ ^ 2 := by rw [h1, h2, h0, ht]
    nlinarith [norm_nonneg (x - canonicalX2 r), norm_nonneg (y - canonicalX2 r)]
  have ha1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x =
      alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y := by
    have hm1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    have hm2 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    apply Real.injOn_cos hm1 hm2
    rw [cos_alphaAngle_canonicalX1 hr, cos_alphaAngle_canonicalX1 hr, h0, hd1]
  have ha2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x =
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y := by
    have hm1 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    have hm2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    apply Real.injOn_cos hm1 hm2
    rw [cos_alphaAngle_canonicalX2 hr, cos_alphaAngle_canonicalX2 hr, h0, hd2]
  have hne1 : x ≠ canonicalX1 r ↔ y ≠ canonicalX1 r := by
    rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, hd1, norm_eq_zero, sub_eq_zero]
  have hne2 : x ≠ canonicalX2 r ↔ y ≠ canonicalX2 r := by
    rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, hd2, norm_eq_zero, sub_eq_zero]
  simp only [mem_outerApprox_iff, mem_validDomain_iff, mem_closedBall, dist_eq_norm,
    phiTilde_def, psiAngle_def, hd1, hd2, ha1, ha2, hne1, hne2]

/-- Remark 2 (axis symmetry of $\mathcal{M}_\downarrow$): in canonical coordinates, membership
in $\mathcal{M}_\downarrow$ depends only on $x_1$ and $\|\tilde{\mathbf{x}}\|$. -/
theorem innerApprox_axis_symmetry {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} (hr : 0 < r)
    {x y : EuclideanSpace ℝ (Fin n)} (h0 : x 0 = y 0) (ht : ‖tailVec x‖ = ‖tailVec y‖) :
    x ∈ innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ↔
      y ∈ innerApprox (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L := by
  have hd1 : ‖x - canonicalX1 r‖ = ‖y - canonicalX1 r‖ := by
    have h1 := norm_sub_canonicalX1_sq r x
    have h2 := norm_sub_canonicalX1_sq r y
    have hsq : ‖x - canonicalX1 r‖ ^ 2 = ‖y - canonicalX1 r‖ ^ 2 := by rw [h1, h2, h0, ht]
    nlinarith [norm_nonneg (x - canonicalX1 r), norm_nonneg (y - canonicalX1 r)]
  have hd2 : ‖x - canonicalX2 r‖ = ‖y - canonicalX2 r‖ := by
    have h1 := norm_sub_canonicalX2_sq r x
    have h2 := norm_sub_canonicalX2_sq r y
    have hsq : ‖x - canonicalX2 r‖ ^ 2 = ‖y - canonicalX2 r‖ ^ 2 := by rw [h1, h2, h0, ht]
    nlinarith [norm_nonneg (x - canonicalX2 r), norm_nonneg (y - canonicalX2 r)]
  have ha1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x =
      alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y := by
    have hm1 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    have hm2 : alphaAngle (canonicalX1 r) (canonicalX1 r) (canonicalX2 r) y ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    apply Real.injOn_cos hm1 hm2
    rw [cos_alphaAngle_canonicalX1 hr, cos_alphaAngle_canonicalX1 hr, h0, hd1]
  have ha2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x =
      alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y := by
    have hm1 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) x ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    have hm2 : alphaAngle (canonicalX2 r) (canonicalX1 r) (canonicalX2 r) y ∈ Set.Icc 0 Real.pi :=
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    apply Real.injOn_cos hm1 hm2
    rw [cos_alphaAngle_canonicalX2 hr, cos_alphaAngle_canonicalX2 hr, h0, hd2]
  have hne1 : x ≠ canonicalX1 r ↔ y ≠ canonicalX1 r := by
    rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, hd1, norm_eq_zero, sub_eq_zero]
  have hne2 : x ≠ canonicalX2 r ↔ y ≠ canonicalX2 r := by
    rw [ne_eq, ← sub_eq_zero, ← norm_eq_zero, hd2, norm_eq_zero, sub_eq_zero]
  simp only [mem_innerApprox_iff, mem_strictAngleSet_iff, mem_validDomain_iff, mem_closedBall,
    dist_eq_norm, phiTilde_def, psiAngle_def, mem_tangentSet_iff, hd1, hd2, ha1, ha2, hne1, hne2]

end GeometryToolbox

end Papers.arxiv_2305_13134
