module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Repaired Nomizu Affine-Connection Lie-Yamaguti Algebra and Closed-Manifold Witness

This module formalizes the repaired differential-geometric example of Example 2.3
(`main.tex`, lines 445-453) of Jia Zhao, Senrong Xu, and Yu Qiao,
*"Post Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
deformations"* (`arXiv:2304.06324v1`): on any Hausdorff smooth manifold equipped with a smooth
affine connection having parallel torsion (`∇T = 0`) and parallel curvature (`∇R = 0`), the space
of smooth vector fields forms a Lie-Yamaguti `ℝ`-algebra under `[X, Y] = -T(X, Y)` and
`{X, Y, Z} = -R(X, Y) Z` (K. Nomizu, *Amer. J. Math.* 76 (1954), Theorem 8.1 and §9), together
with a concrete non-degenerate closed-manifold witness on the round `2`-sphere `S²`.
-/

public section

namespace Papers.arxiv_2304_06324

open Bundle CovariantDerivative Manifold Metric Module VectorField
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Repaired Nomizu Affine-Connection Lie-Yamaguti Algebra -/

section NomizuConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]

private noncomputable def mlieBracketField [FiniteDimensional ℝ E]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨mlieBracket I X Y, contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩

@[simp] private theorem coe_mlieBracketField [FiniteDimensional ℝ E]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(mlieBracketField X Y) = mlieBracket I X Y := rfl

section CovOps

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Smooth directional covariant derivative `∇_X Y` of bundled smooth vector fields. -/
noncomputable def covField (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ cov Y x (X x), cov.contMDiff_apply X.contMDiff Y.contMDiff⟩
theorem covField_def (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(covField cov X Y) = fun x ↦ cov Y x (X x) := by rfl
@[simp] theorem covField_apply (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covField cov X Y x = cov Y x (X x) := by rfl

variable [FiniteDimensional ℝ E]

/-- Torsion tensor `T(X, Y)` evaluated on smooth vector fields, bundled as a smooth vector field. -/
noncomputable def torsionField (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun x := cov.torsion x (X x) (Y x)
  contMDiff_toFun := by
    have heq : ∀ x : M, cov.torsion x (X x) (Y x) =
        cov Y x (X x) - cov X x (Y x) - mlieBracket I X Y x :=
      fun _ ↦ cov.torsion_apply X.mdifferentiableAt Y.mdifferentiableAt
    simp_rw [heq]
    exact ((cov.contMDiff_apply X.contMDiff Y.contMDiff).sub_section
      (cov.contMDiff_apply Y.contMDiff X.contMDiff)).sub_section
      (contMDiff_mlieBracket X.contMDiff Y.contMDiff)
theorem torsionField_def (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(torsionField cov X Y) = fun x ↦ cov.torsion x (X x) (Y x) := by rfl
@[simp] theorem torsionField_apply (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    torsionField cov X Y x = cov.torsion x (X x) (Y x) := by rfl

/-- Pointwise expansion of `torsionField` via `covField` and the manifold Lie bracket. -/
theorem torsionField_eq_covField_sub (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    torsionField cov X Y x = covField cov X Y x - covField cov Y X x - mlieBracket I X Y x :=
  cov.torsion_apply X.mdifferentiableAt Y.mdifferentiableAt

/-- Covariant derivative `(∇_X T)(Y, Z)` of the torsion tensor on smooth vector fields. -/
noncomputable def derivTorsionField (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  covField cov X (torsionField cov Y Z) -
    torsionField cov (covField cov X Y) Z - torsionField cov Y (covField cov X Z)
theorem derivTorsionField_def (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    derivTorsionField cov X Y Z = covField cov X (torsionField cov Y Z) -
      torsionField cov (covField cov X Y) Z - torsionField cov Y (covField cov X Z) := by rfl
@[simp] theorem derivTorsionField_apply
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    derivTorsionField cov X Y Z x = cov (torsionField cov Y Z) x (X x) -
      cov.torsion x (cov Y x (X x)) (Z x) - cov.torsion x (Y x) (cov Z x (X x)) := by rfl

/-- A smooth affine connection has parallel torsion (`∇T = 0`) if `∇_X` acts as a derivation on the
torsion tensor along all smooth vector fields. -/
def HasParallelTorsion : Prop :=
  ∀ (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
    cov (torsionField cov Y Z) x (X x) =
      cov.torsion x (cov Y x (X x)) (Z x) + cov.torsion x (Y x) (cov Z x (X x))
theorem hasParallelTorsion_def :
    HasParallelTorsion cov ↔ ∀ (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
      cov (torsionField cov Y Z) x (X x) =
        cov.torsion x (cov Y x (X x)) (Z x) + cov.torsion x (Y x) (cov Z x (X x)) := by rfl
@[simp] theorem hasParallelTorsion_iff :
    HasParallelTorsion cov ↔
      ∀ X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, derivTorsionField cov X Y Z = 0 := by
  rw [hasParallelTorsion_def]; refine ⟨fun h X Y Z ↦ ?_, fun h X Y Z x ↦ ?_⟩
  · ext x; simp only [derivTorsionField_apply, ContMDiffSection.coe_zero, Pi.zero_apply, h X Y Z x]
    abel
  · have hx := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x) (h X Y Z)
    simp only [derivTorsionField_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hx
    rw [← sub_eq_zero]; convert hx using 1; abel

/-- Every torsion-free smooth affine connection has parallel torsion. -/
theorem hasParallelTorsion_of_torsion_eq_zero (ht : cov.torsion = 0) : HasParallelTorsion cov := by
  rw [hasParallelTorsion_def]; intro X Y Z x
  have hzero : torsionField cov Y Z = 0 := by ext y; simp [ht]
  simp [hzero, ht, cov.zero]

variable [T2Space M]

/-- Curvature tensor `R(X, Y) Z` evaluated on smooth vector fields, bundled as a smooth section. -/
noncomputable def curvatureField (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun x := cov.curvatureTensor x (X x) (Y x) (Z x)
  contMDiff_toFun := by
    have heq : ∀ x : M, cov.curvatureTensor x (X x) (Y x) (Z x) = cov.curvatureOperator X Y Z x :=
      fun x ↦ cov.curvatureTensor_apply x X.contMDiff Y.contMDiff Z.contMDiff
    simp_rw [heq]; exact cov.contMDiff_curvatureOperator X.contMDiff Y.contMDiff Z.contMDiff
theorem curvatureField_def (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(curvatureField cov X Y Z) = fun x ↦ cov.curvatureTensor x (X x) (Y x) (Z x) := by rfl
@[simp] theorem curvatureField_apply
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    curvatureField cov X Y Z x = cov.curvatureTensor x (X x) (Y x) (Z x) := by rfl

/-- **First Bianchi identity with torsion**: for any smooth affine connection on `TM` and smooth
vector fields `X, Y, Z`, the cyclic sum of `(∇_X T)(Y, Z) + T(T(X, Y), Z) - R(X, Y) Z` vanishes. -/
theorem first_bianchi_with_torsion
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (derivTorsionField cov X Y Z x + cov.torsion x (cov.torsion x (X x) (Y x)) (Z x) -
        cov.curvatureTensor x (X x) (Y x) (Z x)) +
      (derivTorsionField cov Y Z X x + cov.torsion x (cov.torsion x (Y x) (Z x)) (X x) -
        cov.curvatureTensor x (Y x) (Z x) (X x)) +
      (derivTorsionField cov Z X Y x + cov.torsion x (cov.torsion x (Z x) (X x)) (Y x) -
        cov.curvatureTensor x (Z x) (X x) (Y x)) = 0 := by
  let VF := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hsub : ∀ A B U : VF, cov (⇑(A - B)) x (U x) = cov A x (U x) - cov B x (U x) := fun A B U ↦ by
    rw [ContMDiffSection.coe_sub,
      cov.isCovariantDerivativeOnUniv.sub A.mdifferentiableAt B.mdifferentiableAt]; rfl
  have hexpT : ∀ A B U : VF, cov (torsionField cov A B) x (U x) = cov (covField cov A B) x (U x) -
      cov (covField cov B A) x (U x) - cov (mlieBracketField A B) x (U x) := fun A B U ↦ by
    have hEq : torsionField cov A B = covField cov A B - covField cov B A - mlieBracketField A B :=
      ContMDiffSection.ext fun _ ↦ cov.torsion_apply A.mdifferentiableAt B.mdifferentiableAt
    rw [hEq, hsub, hsub]
  have hexpTT : ∀ A B C : VF, cov.torsion x (cov.torsion x (A x) (B x)) (C x) =
      cov.torsion x (cov B x (A x)) (C x) - cov.torsion x (cov A x (B x)) (C x) -
        cov C x (mlieBracket I A B x) + cov (mlieBracket I A B) x (C x) +
        mlieBracket I (mlieBracket I A B) C x := fun A B C ↦ by
    have hbr : MDiffAt (T% (mlieBracket I A B)) x :=
      (contMDiff_mlieBracket A.contMDiff B.contMDiff).mdifferentiable (by simp) x
    rw [cov.torsion_apply (x := x) A.mdifferentiableAt B.mdifferentiableAt]
    simp only [map_sub, _root_.sub_apply, cov.torsion_apply (x := x) hbr C.mdifferentiableAt]; abel
  have hanti : ∀ A B C : VF, cov.torsion x (B x) (cov C x (A x)) =
      -cov.torsion x (cov C x (A x)) (B x) := fun A B C ↦ cov.torsion_antisymm (B x) (cov C x (A x))
  have hjac := jacobi_identity_mlieBracket_apply (I := I) (x := x)
    (X.contMDiff.of_le (by simp)).contMDiffAt (Y.contMDiff.of_le (by simp)).contMDiffAt
    (Z.contMDiff.of_le (by simp)).contMDiffAt
  have hjac' : mlieBracket I (mlieBracket I X Y) Z x + mlieBracket I (mlieBracket I Y Z) X x +
      mlieBracket I (mlieBracket I Z X) Y x = 0 := by
    rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z),
      mlieBracket_swap_apply (V := mlieBracket I Y Z) (W := X),
      mlieBracket_swap_apply (V := mlieBracket I Z X) (W := Y), ← neg_eq_zero]
    convert hjac using 1; abel
  simp only [derivTorsionField_apply, hexpT, hexpTT, hanti, coe_mlieBracketField, covField_def,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff Z.contMDiff,
    cov.curvatureTensor_apply x Y.contMDiff Z.contMDiff X.contMDiff,
    cov.curvatureTensor_apply x Z.contMDiff X.contMDiff Y.contMDiff, cov.curvatureOperator_apply]
  convert hjac' using 1; abel

/-- **Second Bianchi identity with torsion**: for any smooth affine connection on `TM` and smooth
vector fields `X, Y, Z, W`, the cyclic sum over `(X, Y, Z)` of `(∇_X R)(Y, Z) W + R(T(X, Y), Z) W`
vanishes. -/
theorem second_bianchi_with_torsion
    (X Y Z W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (cov.derivCurvatureTensor cov x (X x) (Y x) (Z x) (W x) +
        cov.curvatureTensor x (cov.torsion x (X x) (Y x)) (Z x) (W x)) +
      (cov.derivCurvatureTensor cov x (Y x) (Z x) (X x) (W x) +
        cov.curvatureTensor x (cov.torsion x (Y x) (Z x)) (X x) (W x)) +
      (cov.derivCurvatureTensor cov x (Z x) (X x) (Y x) (W x) +
        cov.curvatureTensor x (cov.torsion x (Z x) (X x)) (Y x) (W x)) = 0 := by
  let VF := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  have hcomm := cov.curvatureOperator_commutator_cyclic_eq_zero
    X.contMDiff Y.contMDiff Z.contMDiff W.contMDiff x
  have hRT : ∀ A B C : VF, cov.curvatureTensor x (cov.torsion x (A x) (B x)) (C x) (W x) =
      cov.curvatureOperator (fun y ↦ cov B y (A y)) C W x -
        cov.curvatureOperator (fun y ↦ cov A y (B y)) C W x +
        cov.curvatureOperator C (mlieBracket I A B) W x := fun A B C ↦ by
    have hbr : CMDiff ∞ (T% (mlieBracket I A B)) := contMDiff_mlieBracket A.contMDiff B.contMDiff
    rw [cov.torsion_apply (x := x) A.mdifferentiableAt B.mdifferentiableAt]
    simp only [map_sub, LinearMap.sub_apply,
      cov.curvatureTensor_apply x (cov.contMDiff_apply A.contMDiff B.contMDiff)
        C.contMDiff W.contMDiff,
      cov.curvatureTensor_apply x (cov.contMDiff_apply B.contMDiff A.contMDiff)
        C.contMDiff W.contMDiff,
      cov.curvatureTensor_apply x hbr C.contMDiff W.contMDiff]
    have hanti := congrFun (cov.curvatureOperator_antisymm (mlieBracket I A B) C W) x
    simp only [Pi.neg_apply] at hanti; rw [hanti]; abel
  have hskew : ∀ A B C : VF, cov.curvatureOperator C (fun y ↦ cov A y (B y)) W x =
      -cov.curvatureOperator (fun y ↦ cov A y (B y)) C W x := fun A B C ↦
    congrFun (cov.curvatureOperator_antisymm C (fun y ↦ cov A y (B y)) W) x
  rw [cov.derivCurvatureTensor_apply_eq_curvatureOperator cov x
      X.contMDiff Y.contMDiff Z.contMDiff W.contMDiff,
    cov.derivCurvatureTensor_apply_eq_curvatureOperator cov x
      Y.contMDiff Z.contMDiff X.contMDiff W.contMDiff,
    cov.derivCurvatureTensor_apply_eq_curvatureOperator cov x
      Z.contMDiff X.contMDiff Y.contMDiff W.contMDiff,
    hRT X Y Z, hRT Y Z X, hRT Z X Y, hskew Z X Y, hskew X Y Z, hskew Y Z X]
  convert hcomm using 1; abel

end CovOps

section NomizuStructure

variable [FiniteDimensional ℝ E] [T2Space M]

private theorem curvature_torsion_derivation
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hT : HasParallelTorsion cov)
    (X Y Z W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    cov.curvatureTensor x (X x) (Y x) (cov.torsion x (Z x) (W x)) =
      cov.torsion x (cov.curvatureTensor x (X x) (Y x) (Z x)) (W x) +
        cov.torsion x (Z x) (cov.curvatureTensor x (X x) (Y x) (W x)) := by
  let VF := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  have hpar := (hasParallelTorsion_def cov).mp hT
  have hadd : ∀ S₁ S₂ U : VF, cov (⇑(S₁ + S₂)) x (U x) = cov S₁ x (U x) + cov S₂ x (U x) :=
    fun S₁ S₂ U ↦ by
      rw [ContMDiffSection.coe_add,
        cov.isCovariantDerivativeOnUniv.add S₁.mdifferentiableAt S₂.mdifferentiableAt]; rfl
  have hfun : ∀ B : VF, (fun p ↦ cov (torsionField cov Z W) p (B p)) =
      ⇑(torsionField cov (covField cov B Z) W + torsionField cov Z (covField cov B W)) :=
    fun B ↦ funext fun p ↦ hpar B Z W p
  let brXY := mlieBracketField X Y
  rw [show cov.torsion x (Z x) (W x) = torsionField cov Z W x from rfl,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff (torsionField cov Z W).contMDiff,
    cov.curvatureOperator_apply, hfun Y, hfun X, hadd, hadd,
    hpar X (covField cov Y Z) W x, hpar X Z (covField cov Y W) x,
    hpar Y (covField cov X Z) W x, hpar Y Z (covField cov X W) x,
    show cov (torsionField cov Z W) x (mlieBracket I X Y x) =
      cov (torsionField cov Z W) x (brXY x) from rfl, hpar brXY Z W x,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff Z.contMDiff,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff W.contMDiff,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply]
  simp only [brXY, coe_mlieBracketField, covField_apply, covField_def, map_sub, _root_.sub_apply]
  abel

private theorem curvature_curvature_derivation
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (hR : cov.HasParallelCurvature)
    (X Y Z W V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    cov.curvatureTensor x (X x) (Y x) (cov.curvatureTensor x (Z x) (W x) (V x)) =
      cov.curvatureTensor x (cov.curvatureTensor x (X x) (Y x) (Z x)) (W x) (V x) +
        cov.curvatureTensor x (Z x) (cov.curvatureTensor x (X x) (Y x) (W x)) (V x) +
        cov.curvatureTensor x (Z x) (W x) (cov.curvatureTensor x (X x) (Y x) (V x)) := by
  let VF := Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  have hparOp := cov.hasParallelCurvature_iff_curvatureOperator.mp hR
  have hpar : ∀ (A B C D : VF) (p : M), cov (curvatureField cov B C D) p (A p) =
      curvatureField cov (covField cov A B) C D p + curvatureField cov B (covField cov A C) D p +
        curvatureField cov B C (covField cov A D) p := fun A B C D p ↦ by
    have hEq : ⇑(curvatureField cov B C D) = cov.curvatureOperator B C D :=
      funext fun q ↦ cov.curvatureTensor_apply q B.contMDiff C.contMDiff D.contMDiff
    rw [hEq, hparOp A.contMDiff B.contMDiff C.contMDiff D.contMDiff p,
      ← cov.curvatureTensor_apply p (cov.contMDiff_apply A.contMDiff B.contMDiff)
        C.contMDiff D.contMDiff,
      ← cov.curvatureTensor_apply p B.contMDiff
        (cov.contMDiff_apply A.contMDiff C.contMDiff) D.contMDiff,
      ← cov.curvatureTensor_apply p B.contMDiff C.contMDiff
        (cov.contMDiff_apply A.contMDiff D.contMDiff)]; rfl
  have hadd : ∀ S₁ S₂ U : VF, cov (⇑(S₁ + S₂)) x (U x) = cov S₁ x (U x) + cov S₂ x (U x) :=
    fun S₁ S₂ U ↦ by
      rw [ContMDiffSection.coe_add,
        cov.isCovariantDerivativeOnUniv.add S₁.mdifferentiableAt S₂.mdifferentiableAt]; rfl
  have hfun : ∀ B : VF, (fun p ↦ cov (curvatureField cov Z W V) p (B p)) =
      ⇑(curvatureField cov (covField cov B Z) W V + curvatureField cov Z (covField cov B W) V +
        curvatureField cov Z W (covField cov B V)) := fun B ↦ funext fun p ↦ hpar B Z W V p
  let brXY := mlieBracketField X Y
  rw [show cov.curvatureTensor x (Z x) (W x) (V x) = curvatureField cov Z W V x from rfl,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff (curvatureField cov Z W V).contMDiff,
    cov.curvatureOperator_apply, hfun Y, hfun X, hadd, hadd, hadd, hadd,
    hpar X (covField cov Y Z) W V x, hpar X Z (covField cov Y W) V x,
    hpar X Z W (covField cov Y V) x, hpar Y (covField cov X Z) W V x,
    hpar Y Z (covField cov X W) V x, hpar Y Z W (covField cov X V) x,
    show cov (curvatureField cov Z W V) x (mlieBracket I X Y x) =
      cov (curvatureField cov Z W V) x (brXY x) from rfl, hpar brXY Z W V x,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff Z.contMDiff,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff W.contMDiff,
    cov.curvatureTensor_apply x X.contMDiff Y.contMDiff V.contMDiff,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply, cov.curvatureOperator_apply]
  simp only [brXY, coe_mlieBracketField, curvatureField_apply, covField_apply, covField_def,
    map_sub, LinearMap.sub_apply]; abel

/-- Nomizu's Lie-Yamaguti `ℝ`-algebra on smooth vector fields of `M` equipped with a smooth affine
connection `cov` having parallel torsion (`∇T = 0`) and parallel curvature (`∇R = 0`), with
brackets `[X, Y] = -T(X, Y)` and `{X, Y, Z} = -R(X, Y) Z`. -/
noncomputable def nomizuLieYamaguti
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hT : HasParallelTorsion cov) (hR : cov.HasParallelCurvature) :
    LieYamaguti.Algebra ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  bracket := LinearMap.mk₂ ℝ (fun X Y ↦ -torsionField cov X Y)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ by simp [torsionField_apply]; abel)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ by simp [torsionField_apply, smul_neg])
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ by simp [torsionField_apply]; abel)
    (fun _ _ _ ↦ ContMDiffSection.ext fun _ ↦ by simp [torsionField_apply, smul_neg])
  triple := LinearMap.mk₂ ℝ
    (fun X Y ↦
      { toFun := fun Z ↦ -curvatureField cov X Y Z
        map_add' := fun _ _ ↦ ContMDiffSection.ext fun _ ↦ by simp [curvatureField_apply]; abel
        map_smul' := fun _ _ ↦ ContMDiffSection.ext fun _ ↦ by
          simp [curvatureField_apply, smul_neg] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ ContMDiffSection.ext fun _ ↦ by
      simp [curvatureField_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ ContMDiffSection.ext fun _ ↦ by
      simp [curvatureField_apply, smul_neg])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ ContMDiffSection.ext fun _ ↦ by
      simp [curvatureField_apply]; abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ ContMDiffSection.ext fun _ ↦ by
      simp [curvatureField_apply, smul_neg])
  bracket_skew X Y := ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.mk₂_apply, ContMDiffSection.coe_neg, Pi.neg_apply, torsionField_apply,
      cov.torsion_antisymm (X x) (Y x), neg_neg]
  triple_skew_left X Y Z := ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_neg,
      Pi.neg_apply, curvatureField_apply, cov.curvatureTensor_antisymm x (X x) (Y x),
      LinearMap.neg_apply, neg_neg]
  jacobi_add_triple X Y Z := ContMDiffSection.ext fun x ↦ by
    have hb1 := first_bianchi_with_torsion cov X Y Z x
    have hp1 := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x)
      ((hasParallelTorsion_iff cov).mp hT X Y Z)
    have hp2 := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x)
      ((hasParallelTorsion_iff cov).mp hT Y Z X)
    have hp3 := congrArg (fun s : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ s x)
      ((hasParallelTorsion_iff cov).mp hT Z X Y)
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply] at hp1 hp2 hp3
    rw [hp1, hp2, hp3] at hb1
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add,
      ContMDiffSection.coe_neg, ContMDiffSection.coe_zero, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply, torsionField_apply, curvatureField_apply, map_neg, LinearMap.neg_apply,
      neg_neg]
    convert hb1 using 1; abel
  triple_bracket_cycle X Y Z W := ContMDiffSection.ext fun x ↦ by
    have hb2 := second_bianchi_with_torsion cov X Y Z W x
    rw [cov.hasParallelCurvature_iff.mp hR x] at hb2
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add,
      ContMDiffSection.coe_zero, Pi.add_apply, Pi.zero_apply, torsionField_apply,
      curvatureField_apply, map_neg, LinearMap.neg_apply, neg_neg] at hb2 ⊢
    simpa [zero_add] using hb2
  triple_bracket_right X Y Z W := ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add,
      Pi.add_apply, torsionField_apply, curvatureField_apply, map_neg, LinearMap.neg_apply,
      neg_neg]
    rw [curvature_torsion_derivation hT X Y Z W x]
  triple_triple X Y Z W V := ContMDiffSection.ext fun x ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffSection.coe_add,
      Pi.add_apply, curvatureField_apply, map_neg, LinearMap.neg_apply, neg_neg]
    rw [curvature_curvature_derivation hR X Y Z W V x]

section NomizuAPI

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (hT : HasParallelTorsion cov) (hR : cov.HasParallelCurvature)

theorem nomizuLieYamaguti_bracket_def (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (nomizuLieYamaguti cov hT hR).bracket X Y = -torsionField cov X Y := by rfl
@[simp] theorem nomizuLieYamaguti_bracket_apply
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (nomizuLieYamaguti cov hT hR).bracket X Y x = -cov.torsion x (X x) (Y x) := by rfl
theorem nomizuLieYamaguti_triple_def (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (nomizuLieYamaguti cov hT hR).triple X Y Z = -curvatureField cov X Y Z := by rfl
@[simp] theorem nomizuLieYamaguti_triple_apply
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (nomizuLieYamaguti cov hT hR).triple X Y Z x = -cov.curvatureTensor x (X x) (Y x) (Z x) := by
  rfl

include hT hR in
/-- Smooth vector fields on any Hausdorff smooth manifold equipped with a parallel-torsion,
parallel-curvature affine connection form a Lie-Yamaguti `ℝ`-algebra under `-T` and `-R`. -/
theorem nomizuVectorField_lieYamagutiAlgebra :
    ∃ LY : LieYamaguti.Algebra ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
        LY.bracket X Y x = -cov.torsion x (X x) (Y x)) ∧
      (∀ (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
        LY.triple X Y Z x = -cov.curvatureTensor x (X x) (Y x) (Z x)) :=
  ⟨nomizuLieYamaguti cov hT hR, nomizuLieYamaguti_bracket_apply cov hT hR,
    nomizuLieYamaguti_triple_apply cov hT hR⟩

end NomizuAPI
end NomizuStructure
end NomizuConnection

/-! ### 2. Closed-Manifold Witness on the Unit 2-Sphere `S²` -/

section SphereNomizuWitness

local instance instFactFinrankEuclideanThree :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- Parallel torsion of the Levi-Civita connection on the unit `2`-sphere `S²`. -/
theorem sphereTwo_hasParallelTorsion :
    HasParallelTorsion (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  hasParallelTorsion_of_torsion_eq_zero _
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 2))

/-- Parallel curvature of the Levi-Civita connection on the unit `2`-sphere `S²`. -/
theorem sphereTwo_hasParallelCurvature :
    (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).HasParallelCurvature :=
  TauCeti.hasConstantSectionalCurvature_sphere.hasParallelCurvature
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 2))

/-- Concrete closed-manifold Nomizu Lie-Yamaguti `ℝ`-algebra of smooth vector fields on `S²`. -/
noncomputable def sphereNomizuLieYamaguti :
    LieYamaguti.Algebra ℝ Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
      (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _)⟯ :=
  nomizuLieYamaguti (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    sphereTwo_hasParallelTorsion sphereTwo_hasParallelCurvature
theorem sphereNomizuLieYamaguti_def :
    sphereNomizuLieYamaguti =
      nomizuLieYamaguti (leviCivitaConnection (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        sphereTwo_hasParallelTorsion sphereTwo_hasParallelCurvature := by rfl

/-- Smooth gradient vector field of the ambient height function `q ↦ ⟪a, q⟫` on `S²`. -/
noncomputable def sphereHeightField (a : EuclideanSpace ℝ (Fin 3)) :
    Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
      (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _)⟯ :=
  ⟨fun p ↦ TauCeti.Manifold.mgradient (𝓡 2)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ a (q : EuclideanSpace ℝ (Fin 3))) p,
    TauCeti.Manifold.contMDiff_mgradient
      (((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)⟩
theorem sphereHeightField_def (a : EuclideanSpace ℝ (Fin 3)) :
    sphereHeightField a = ⟨fun p ↦ TauCeti.Manifold.mgradient (𝓡 2)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          inner ℝ a (q : EuclideanSpace ℝ (Fin 3))) p,
      TauCeti.Manifold.contMDiff_mgradient
        (((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)⟩ := by rfl
@[simp] theorem sphereHeightField_apply (a : EuclideanSpace ℝ (Fin 3))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereHeightField a p = TauCeti.Manifold.mgradient (𝓡 2)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ a (q : EuclideanSpace ℝ (Fin 3))) p := by rfl

/-- Non-degeneracy of `sphereNomizuLieYamaguti`: `S²` is compact boundaryless with `-R ≠ 0`. -/
theorem sphereNomizuLieYamaguti_triple_ne_zero :
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    BoundarylessManifold (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    sphereNomizuLieYamaguti.triple (sphereHeightField (EuclideanSpace.single 0 1))
      (sphereHeightField (EuclideanSpace.single 1 1))
      (sphereHeightField (EuclideanSpace.single 0 1)) ≠ 0 := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he2_mem : e2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
  let p0 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨e2, he2_mem⟩; intro hzero
  have hp0 := congrArg (fun X : Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2),
      (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _)⟯ ↦
    mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p0 (X p0)) hzero
  simp only [sphereNomizuLieYamaguti_def, nomizuLieYamaguti_triple_apply,
    ContMDiffSection.coe_zero, Pi.zero_apply, TauCeti.curvatureTensor_sphere,
    sphereHeightField_apply, neg_sub, map_sub, map_smul, map_zero] at hp0
  have hd0 := TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (n := 2) e0 p0
  have hd1 := TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (n := 2) e1 p0
  have h02 : inner ℝ e0 (p0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [e0, p0, e2, EuclideanSpace.inner_single_left]
  have h12 : inner ℝ e1 (p0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [e1, p0, e2, EuclideanSpace.inner_single_left]
  rw [h02, zero_smul, sub_zero] at hd0; rw [h12, zero_smul, sub_zero] at hd1
  have hin00 : inner ℝ (sphereHeightField e0 p0) (sphereHeightField e0 p0) = 1 := by
    simp only [TauCeti.inner_tangentSpace_sphere, sphereHeightField_apply, hd0]; simp [e0]
  have hin10 : inner ℝ (sphereHeightField e1 p0) (sphereHeightField e0 p0) = 0 := by
    simp only [TauCeti.inner_tangentSpace_sphere, sphereHeightField_apply, hd0, hd1]
    simp [e0, e1, EuclideanSpace.inner_single_left]
  simp only [sphereHeightField_apply] at hin00 hin10
  rw [hin00, hin10, hd0, hd1, one_smul, zero_smul, sub_zero] at hp0
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hp0; simp [e1] at hc1

end SphereNomizuWitness

end Papers.arxiv_2304_06324
