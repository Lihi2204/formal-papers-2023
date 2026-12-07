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

public import PaperLib.Algebra.NonAssociative.LieYamaguti.Bridges
public import PaperLib.Algebra.NonAssociative.LieYamaguti.Cohomology
public import PaperLib.Algebra.NonAssociative.LieYamaguti.PostLieYamaguti
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Compiled-Source Counterexamples for arXiv:2304.06324v1

This module formalizes seven concrete counterexamples over characteristic-zero base fields (`ℝ` or
`ℚ`) refuting literal statements and formulas in the compiled source of arXiv:2304.06324v1:

1. **Nomizu connection without parallel torsion/curvature**: on the compact boundaryless smooth
   3-sphere `S³`, a smooth affine connection perturbing the Levi-Civita connection violates `(LY1)`
   for the bracket `-T(X, Y)` and triple `-R(X, Y) Z`.
2. **Center with union (`∪`) instead of intersection (`∩`)**: on a 4-dimensional Lie triple system
   over `ℚ`, the union-defined center contains an element with nonzero left ternary bracket, and a
   representation landing in that set breaks `(LY2)` on the semidirect product.
3. **Derived algebra intersection, omitted `g^1 ⊆ t`, and four-dimensional example**: on the
   3-dimensional Heisenberg Lie algebra over `ℚ`, `[g, g] ∩ ⟪g, g, g⟫ = ⊥` even though `g` is
   non-abelian; on `LieYamaguti.FourDimNonLie ℚ`, a skewed complement of `span {e₁}` gives a
   projection failing the relative Rota–Baxter identity, and `span {e₁, e₂}` is neither abelian nor
   a subalgebra and its coordinate projection is not a relative Rota–Baxter operator.
4. **Block-matrix Nijenhuis lift sign**: on the 2-dimensional non-abelian Lie algebra over `ℚ`, the
   identity is a weight-`1` relative Rota–Baxter operator for the trivial action, yet the positive
   block operator `(x, u) ↦ (x + T u, 0)` fails the Nijenhuis binary bracket identity.
5. **Post-Lie–Yamaguti axioms**: the literal right-slot sub-adjacent ternary axiom fails on a
   weight-`1` relative Rota–Baxter post-Lie–Yamaguti algebra over `ℚ`, and omitting centrality of
   `{x, y, z}` breaks both the sub-adjacent Lie–Yamaguti axiom `(LY3)` and the induced action.
6. **Linear deformation cohomology degree**: on the 1-dimensional abelian Lie–Yamaguti algebra over
   `ℚ`, `H_T^2 = 0` (`Subsingleton`), yet `0` and `id` generate inequivalent linear deformations of
   `T = 0` representing distinct degree-`1` cohomology classes.
7. **Higher-order obstruction index range**: restricting the ternary obstruction sum to
   `i, j, k ≥ 1` makes the literal obstruction cochain vanish identically at order `n = 1` on an
   explicit unextendable order-`1` deformation over `ℚ`.
-/

public section

namespace Papers.arxiv_2304_06324

open scoped LieYamaguti Manifold ContDiff

/-! ### 1. Nomizu connection on `S³` failing `(LY1)` -/

section NomizuErratum

open Bundle

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Unit 3-sphere `S³ ⊂ ℝ⁴`, a compact boundaryless smooth 3-manifold. -/
abbrev Sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space of globally smooth vector fields on `S³`. -/
abbrev VectorFieldSphere3 : Type :=
  Cₛ^∞⟮𝓡 3; EuclideanSpace ℝ (Fin 3), (TangentSpace (𝓡 3) : Sphere3 → Type _)⟯

/-- Nomizu binary bracket `[X, Y]_Nomizu := -T(X, Y)` on smooth vector fields of `S³`. -/
noncomputable def nomizuBracket
    (cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Sphere3 → Type _))
    [cov.ContMDiffCovariantDerivative ∞] (X Y : VectorFieldSphere3) : VectorFieldSphere3 where
  toFun p := -(cov Y p (X p) - cov X p (Y p) - VectorField.mlieBracket (𝓡 3) X Y p)
  contMDiff_toFun :=
    (((cov.contMDiff_apply X.contMDiff Y.contMDiff).sub_section
      (cov.contMDiff_apply Y.contMDiff X.contMDiff)).sub_section
      (VectorField.contMDiff_mlieBracket X.contMDiff Y.contMDiff)).neg_section

@[simp]
theorem nomizuBracket_apply
    (cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Sphere3 → Type _))
    [cov.ContMDiffCovariantDerivative ∞] (X Y : VectorFieldSphere3) (p : Sphere3) :
    nomizuBracket cov X Y p = -cov.torsion p (X p) (Y p) := by
  have hX : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q : Sphere3 ↦ (⟨q, X q⟩ : TangentBundle (𝓡 3) Sphere3)) p :=
    (X.contMDiff p).mdifferentiableAt (by simp)
  have hY : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (fun q : Sphere3 ↦ (⟨q, Y q⟩ : TangentBundle (𝓡 3) Sphere3)) p :=
    (Y.contMDiff p).mdifferentiableAt (by simp)
  change -(cov Y p (X p) - cov X p (Y p) - VectorField.mlieBracket (𝓡 3) X Y p) =
    -cov.torsion p (X p) (Y p)
  rw [cov.torsion_apply hX hY]

/-- Nomizu ternary bracket `⟪X, Y, Z⟫_Nomizu := -R(X, Y) Z` on smooth vector fields of `S³`. -/
noncomputable def nomizuTriple
    (cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Sphere3 → Type _))
    [cov.ContMDiffCovariantDerivative ∞] (X Y Z : VectorFieldSphere3) : VectorFieldSphere3 where
  toFun p := -cov.curvatureOperator X Y Z p
  contMDiff_toFun :=
    (cov.contMDiff_curvatureOperator X.contMDiff Y.contMDiff Z.contMDiff).neg_section

@[simp]
theorem nomizuTriple_apply
    (cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Sphere3 → Type _))
    [cov.ContMDiffCovariantDerivative ∞] (X Y Z : VectorFieldSphere3) (p : Sphere3) :
    nomizuTriple cov X Y Z p = -cov.curvatureTensor p (X p) (Y p) (Z p) := by
  change -cov.curvatureOperator X Y Z p = -cov.curvatureTensor p (X p) (Y p) (Z p)
  rw [cov.curvatureTensor_apply p X.contMDiff Y.contMDiff Z.contMDiff]

private noncomputable def heightSphere3 (i : Fin 4) (p : Sphere3) : ℝ :=
  inner ℝ (EuclideanSpace.single i (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4))

private theorem contMDiff_heightSphere3 (i : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (heightSphere3 i) := by
  have h : heightSphere3 i =
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) ∘
        ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) :=
    funext fun p ↦ (innerSL_apply_apply ℝ _ (p : EuclideanSpace ℝ (Fin 4))).symm
  rw [h]
  exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.of_le le_top).comp
    (contMDiff_coe_sphere (m := ∞) (n := 3))

private noncomputable def gradHeightSphere3 (i : Fin 4) : VectorFieldSphere3 where
  toFun p := TauCeti.Manifold.mgradient (𝓡 3) (heightSphere3 i) p
  contMDiff_toFun :=
    TauCeti.Manifold.contMDiff_mgradient (I := 𝓡 3) (n := ∞) (contMDiff_heightSphere3 i)

private noncomputable def sphere3PerturbForm (p : Sphere3) :
    TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p :=
  ContinuousLinearMap.smulRightL ℝ (TangentSpace (𝓡 3) p) (TangentSpace (𝓡 3) p)
    (heightSphere3 1 p • mvfderiv (𝓡 3) (heightSphere3 2) p)

private theorem sphere3PerturbForm_apply (p : Sphere3) (u w : TangentSpace (𝓡 3) p) :
    sphere3PerturbForm p u w =
      (heightSphere3 1 p * mvfderiv (𝓡 3) (heightSphere3 2) p w) • u := by
  change ((heightSphere3 1 p • mvfderiv (𝓡 3) (heightSphere3 2) p) w) • u = _
  rw [smul_apply, smul_eq_mul]

/-- Smooth affine connection on `S³` perturbing the Levi-Civita connection by a non-parallel
endomorphism-valued 1-form `A_p(u, w) = (x₁(p) dx₂(w)) • u`. -/
noncomputable def nonParallelSphere3Conn :
    CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : Sphere3 → Type _) :=
  (CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3).addOneForm sphere3PerturbForm

private theorem contMDiff_mvfderiv_heightSphere3_apply (i : Fin 4)
    {X : Π p : Sphere3, TangentSpace (𝓡 3) p}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Sphere3 ↦ (⟨p, X p⟩ : TangentBundle (𝓡 3) Sphere3))) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : Sphere3 ↦ mvfderiv (𝓡 3) (heightSphere3 i) p (X p)) := by
  have heq : (fun p : Sphere3 ↦ mvfderiv (𝓡 3) (heightSphere3 i) p (X p)) =
      fun p : Sphere3 ↦ inner ℝ (gradHeightSphere3 i p) (X p) :=
    funext fun p ↦ (TauCeti.Manifold.inner_mgradient (X p)).symm
  rw [heq]
  exact ContMDiff.inner_bundle (IB := 𝓡 3) (F := EuclideanSpace ℝ (Fin 3))
    (E := fun p : Sphere3 ↦ TangentSpace (𝓡 3) p) (b := id) (gradHeightSphere3 i).contMDiff hX

private theorem contMDiff_sphere3PerturbForm_apply
    {σ X : Π p : Sphere3, TangentSpace (𝓡 3) p}
    (hσ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Sphere3 ↦ (⟨p, σ p⟩ : TangentBundle (𝓡 3) Sphere3)))
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Sphere3 ↦ (⟨p, X p⟩ : TangentBundle (𝓡 3) Sphere3))) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Sphere3 ↦ (⟨p, sphere3PerturbForm p (σ p) (X p)⟩ :
        TangentBundle (𝓡 3) Sphere3)) := by
  have hcoeff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun p : Sphere3 ↦ heightSphere3 1 p * mvfderiv (𝓡 3) (heightSphere3 2) p (X p)) :=
    (contMDiff_heightSphere3 1).mul (contMDiff_mvfderiv_heightSphere3_apply 2 hX)
  refine (hcoeff.smul_section hσ).congr fun p ↦ ?_
  exact TotalSpace.ext rfl (by simpa using sphere3PerturbForm_apply p (σ p) (X p))

/-- `nonParallelSphere3Conn` is a globally smooth (`C^∞`) affine connection on `S³`. -/
instance instContMDiffNonParallelSphere3Conn :
    nonParallelSphere3Conn.ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Sphere3 ↦ (⟨p, σ p⟩ : TangentBundle (𝓡 3) Sphere3)) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun p ↦ nonParallelSphere3Conn σ p)).2 fun X hX ↦ ?_
  have hLC := (CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3).contMDiff_apply hX
    (by simpa using hσ')
  exact (hLC.add_section (contMDiff_sphere3PerturbForm_apply hσ' hX)).congr fun p ↦
    TotalSpace.ext rfl (by simp [nonParallelSphere3Conn])

private noncomputable def northPoleS3 : Sphere3 :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; exact EuclideanSpace.orthonormal_single.1 0⟩

private theorem heightSphere3_northPole (i : Fin 4) (hi : i ≠ 0) :
    heightSphere3 i northPoleS3 = 0 := by
  simp [heightSphere3, northPoleS3, EuclideanSpace.inner_single_left, hi]

private theorem mvfderiv_heightSphere3_gradHeightSphere3_northPole (i j : Fin 4) (hj : j ≠ 0) :
    mvfderiv (𝓡 3) (heightSphere3 i) northPoleS3 (gradHeightSphere3 j northPoleS3) =
      if i = j then 1 else 0 := by
  have h1 := TauCeti.mvfderiv_inner_coe_sphere (n := 3) (EuclideanSpace.single i (1 : ℝ))
    northPoleS3 (gradHeightSphere3 j northPoleS3)
  have h2 := TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere (n := 3)
    (EuclideanSpace.single j (1 : ℝ)) northPoleS3
  change mvfderiv (𝓡 3) (fun p : Sphere3 ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (p : EuclideanSpace ℝ (Fin 4))) northPoleS3 (gradHeightSphere3 j northPoleS3) = _
  rw [h1]
  change inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) northPoleS3
        (TauCeti.Manifold.mgradient (𝓡 3) (fun p : Sphere3 ↦
          inner ℝ (EuclideanSpace.single j (1 : ℝ)) (p : EuclideanSpace ℝ (Fin 4)))
          northPoleS3)) = _
  rw [h2, show inner ℝ (EuclideanSpace.single j (1 : ℝ))
      (northPoleS3 : EuclideanSpace ℝ (Fin 4)) = heightSphere3 j northPoleS3 from rfl,
    heightSphere3_northPole j hj, zero_smul, sub_zero,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, eq_comm]

private theorem sphere3PerturbForm_northPole : sphere3PerturbForm northPoleS3 = 0 := by
  ext u w; rw [sphere3PerturbForm_apply, heightSphere3_northPole 1 (by decide), zero_mul, zero_smul]
  rfl

private theorem nonParallelSphere3Conn_torsion_northPole :
    nonParallelSphere3Conn.torsion northPoleS3 = 0 := by
  let lc := CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3
  have hlcT : lc.torsion = 0 :=
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).torsion
  ext u v; rw [nonParallelSphere3Conn.torsion_apply_eq_extend]
  change (lc (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v) northPoleS3
      (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) u northPoleS3) +
      sphere3PerturbForm northPoleS3 _ _) -
    (lc (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) u) northPoleS3
      (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v northPoleS3) +
      sphere3PerturbForm northPoleS3 _ _) -
    VectorField.mlieBracket (𝓡 3) (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) u)
      (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v) northPoleS3 = 0
  rw [sphere3PerturbForm_northPole]; simp only [zero_apply, add_zero]
  have h0 := congrArg (fun T ↦ T northPoleS3 u v) hlcT
  rwa [lc.torsion_apply_eq_extend] at h0

private theorem curvatureOperator_nonParallelSphere3Conn_northPole (U V W : VectorFieldSphere3) :
    nonParallelSphere3Conn.curvatureOperator U V W northPoleS3 =
      (CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3).curvatureOperator U V W northPoleS3 +
        (mvfderiv (𝓡 3) (heightSphere3 1) northPoleS3 (U northPoleS3) *
            mvfderiv (𝓡 3) (heightSphere3 2) northPoleS3 (V northPoleS3) -
          mvfderiv (𝓡 3) (heightSphere3 1) northPoleS3 (V northPoleS3) *
            mvfderiv (𝓡 3) (heightSphere3 2) northPoleS3 (U northPoleS3)) • W northPoleS3 := by
  let lc := CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3
  have hcurv := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero lc
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).torsion
    sphere3PerturbForm
    ((U.contMDiff northPoleS3).mdifferentiableAt (by simp))
    ((V.contMDiff northPoleS3).mdifferentiableAt (by simp))
    (((lc.contMDiff_apply U.contMDiff W.contMDiff) northPoleS3).mdifferentiableAt (by simp))
    (((lc.contMDiff_apply V.contMDiff W.contMDiff) northPoleS3).mdifferentiableAt (by simp))
    (((contMDiff_sphere3PerturbForm_apply W.contMDiff U.contMDiff) northPoleS3).mdifferentiableAt
      (by simp))
    (((contMDiff_sphere3PerturbForm_apply W.contMDiff V.contMDiff) northPoleS3).mdifferentiableAt
      (by simp))
  have hderiv (Z Y : VectorFieldSphere3) :
      lc (fun p ↦ sphere3PerturbForm p (W p) (Y p)) northPoleS3 (Z northPoleS3) =
        (mvfderiv (𝓡 3) (heightSphere3 1) northPoleS3 (Z northPoleS3) *
          mvfderiv (𝓡 3) (heightSphere3 2) northPoleS3 (Y northPoleS3)) • W northPoleS3 := by
    let gY : Sphere3 → ℝ := fun p ↦ mvfderiv (𝓡 3) (heightSphere3 2) p (Y p)
    have hfun : (fun p ↦ sphere3PerturbForm p (W p) (Y p)) =
        (heightSphere3 1 * gY) • (W : Π p : Sphere3, TangentSpace (𝓡 3) p) :=
      funext fun p ↦ sphere3PerturbForm_apply p (W p) (Y p)
    have h1d : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (heightSphere3 1) northPoleS3 :=
      (contMDiff_heightSphere3 1 northPoleS3).mdifferentiableAt (by simp)
    have hgYd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) gY northPoleS3 :=
      ((contMDiff_mvfderiv_heightSphere3_apply 2 Y.contMDiff) northPoleS3).mdifferentiableAt
        (by simp)
    rw [hfun, lc.covariantDerivative_smul_section_apply (h1d.mul hgYd)
      ((W.contMDiff northPoleS3).mdifferentiableAt (by simp))]
    change (heightSphere3 1 northPoleS3 * gY northPoleS3) • lc W northPoleS3 (Z northPoleS3) +
        mvfderiv (𝓡 3) (heightSphere3 1 * gY) northPoleS3 (Z northPoleS3) • W northPoleS3 = _
    rw [heightSphere3_northPole 1 (by decide), zero_mul, zero_smul, zero_add]
    have hmul := congrArg (fun L ↦ L (Z northPoleS3)) (mvfderiv_mul h1d hgYd)
    simp only [add_apply, smul_apply, smul_eq_mul,
      heightSphere3_northPole 1 (by decide), zero_mul, zero_add] at hmul
    rw [hmul, mul_comm]
  rw [nonParallelSphere3Conn, hcurv, sphere3PerturbForm_northPole]
  simp only [zero_apply, sub_zero, add_zero]
  rw [hderiv U V, hderiv V U, sub_smul, add_sub_assoc]

/-- **Erratum 1** (`main.tex:445–453`, Nomizu affine connection): on the compact boundaryless
smooth 3-sphere `S³`, a smooth affine connection without parallel torsion and curvature fails the
Lie–Yamaguti Jacobi identity `(LY1)` for `[X, Y] = -T(X, Y)` and `⟪X, Y, Z⟫ = -R(X, Y) Z`. -/
theorem erratum_nomizu_closed_manifold_not_ly_one :
    CompactSpace Sphere3 ∧ BoundarylessManifold (𝓡 3) Sphere3 ∧
      ∃ (cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
          (TangentSpace (𝓡 3) : Sphere3 → Type _))
        (_ : cov.ContMDiffCovariantDerivative ∞) (X Y Z : VectorFieldSphere3),
        nomizuBracket cov (nomizuBracket cov X Y) Z +
          nomizuBracket cov (nomizuBracket cov Y Z) X +
          nomizuBracket cov (nomizuBracket cov Z X) Y +
          nomizuTriple cov X Y Z + nomizuTriple cov Y Z X + nomizuTriple cov Z X Y ≠ 0 := by
  refine ⟨inferInstance, inferInstance, nonParallelSphere3Conn, inferInstance,
    gradHeightSphere3 1, gradHeightSphere3 2, gradHeightSphere3 3, fun hzero ↦ ?_⟩
  have hp0 := congrArg (fun S : VectorFieldSphere3 ↦ S northPoleS3) hzero
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_zero, Pi.add_apply, Pi.zero_apply,
    nomizuBracket_apply, nomizuTriple_apply, nonParallelSphere3Conn_torsion_northPole,
    zero_apply, neg_zero, zero_add] at hp0
  have g1c := (gradHeightSphere3 1).contMDiff
  have g2c := (gradHeightSphere3 2).contMDiff
  have g3c := (gradHeightSphere3 3).contMDiff
  rw [nonParallelSphere3Conn.curvatureTensor_apply northPoleS3 g1c g2c g3c,
    nonParallelSphere3Conn.curvatureTensor_apply northPoleS3 g2c g3c g1c,
    nonParallelSphere3Conn.curvatureTensor_apply northPoleS3 g3c g1c g2c,
    curvatureOperator_nonParallelSphere3Conn_northPole
      (gradHeightSphere3 1) (gradHeightSphere3 2) (gradHeightSphere3 3),
    curvatureOperator_nonParallelSphere3Conn_northPole
      (gradHeightSphere3 2) (gradHeightSphere3 3) (gradHeightSphere3 1),
    curvatureOperator_nonParallelSphere3Conn_northPole
      (gradHeightSphere3 3) (gradHeightSphere3 1) (gradHeightSphere3 2)] at hp0
  let lc := CovariantDerivative.leviCivitaConnection (𝓡 3) Sphere3
  have hlc_free : lc.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero lc).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 3)).torsion
  have hbianchi := CovariantDerivative.curvatureOperator_cyclic_eq_zero (cov := lc)
    hlc_free g1c g2c g3c northPoleS3
  simp only [mvfderiv_heightSphere3_gradHeightSphere3_northPole 1 1 (by decide),
    mvfderiv_heightSphere3_gradHeightSphere3_northPole 1 2 (by decide),
    mvfderiv_heightSphere3_gradHeightSphere3_northPole 1 3 (by decide),
    mvfderiv_heightSphere3_gradHeightSphere3_northPole 2 1 (by decide),
    mvfderiv_heightSphere3_gradHeightSphere3_northPole 2 2 (by decide),
    mvfderiv_heightSphere3_gradHeightSphere3_northPole 2 3 (by decide)] at hp0
  norm_num at hp0
  have hsimp : gradHeightSphere3 3 northPoleS3 = 0 := by
    have hsum0 : gradHeightSphere3 3 northPoleS3 +
        (lc.curvatureOperator (gradHeightSphere3 1) (gradHeightSphere3 2)
          (gradHeightSphere3 3) northPoleS3 +
        lc.curvatureOperator (gradHeightSphere3 2) (gradHeightSphere3 3)
          (gradHeightSphere3 1) northPoleS3 +
        lc.curvatureOperator (gradHeightSphere3 3) (gradHeightSphere3 1)
          (gradHeightSphere3 2) northPoleS3) = 0 := by
      rw [← neg_eq_zero]; convert hp0 using 1; abel
    rwa [hbianchi, add_zero] at hsum0
  have hval := congrArg (mvfderiv (𝓡 3) (heightSphere3 3) northPoleS3) hsimp
  rw [map_zero, mvfderiv_heightSphere3_gradHeightSphere3_northPole 3 3 (by decide)] at hval
  norm_num at hval

end NomizuErratum

universe u v w

/-! ### 2. Union-center formula at `main.tex:592` and semidirect `(LY2)` -/

section CenterUnionErratum

/-- Literal union-center set from `main.tex:592`: elements annihilating the binary bracket and
either the left or the right ternary slot. -/
def centerUnionSet {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) : Set G :=
  {x | ∀ y, LY.bracket x y = 0} ∩
    ({x | ∀ y z, LY.triple x y z = 0} ∪ {x | ∀ y z, LY.triple y z x = 0})

theorem centerUnionSet_def {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) (x : G) :
    x ∈ centerUnionSet LY ↔ (∀ y, LY.bracket x y = 0) ∧
      ((∀ y z, LY.triple x y z = 0) ∨ (∀ y z, LY.triple y z x = 0)) := by rfl

@[simp]
theorem mem_centerUnionSet_iff {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) (x : G) :
    x ∈ centerUnionSet LY ↔ (∀ y, LY.bracket x y = 0) ∧
      ((∀ y z, LY.triple x y z = 0) ∨ (∀ y z, LY.triple y z x = 0)) := by rfl

private def asymPlaneTrilin (n : ℕ) :
    (Fin (n + 3) → ℚ) →ₗ[ℚ] (Fin (n + 3) → ℚ) →ₗ[ℚ]
      (Fin (n + 3) → ℚ) →ₗ[ℚ] (Fin (n + 3) → ℚ) where
  toFun x := LinearMap.mk₂ ℚ
    (fun y z i ↦ if i = ⟨2, by omega⟩ then (x 0 * y 1 - x 1 * y 0) * z 1 else 0)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp [smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp [smul_eq_mul]; split_ifs <;> ring)
  map_add' _ _ :=
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by
    dsimp [smul_eq_mul]; split_ifs <;> ring

@[simp] private theorem asymPlaneTrilin_apply (n : ℕ) (x y z : Fin (n + 3) → ℚ) (i : Fin (n + 3)) :
    asymPlaneTrilin n x y z i =
      if i = ⟨2, by omega⟩ then (x 0 * y 1 - x 1 * y 0) * z 1 else 0 := rfl

private theorem isLieTripleSystem_asymPlane (n : ℕ) :
    LinearMap.IsLieTripleSystem (asymPlaneTrilin n) := by
  have h02 : (0 : Fin (n + 3)) ≠ ⟨2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; norm_num at this
  have h12 : (1 : Fin (n + 3)) ≠ ⟨2, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; norm_num at this
  refine ⟨fun _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩ <;> ext _
  · simp only [asymPlaneTrilin_apply, Pi.zero_apply]; split_ifs <;> ring
  · simp only [asymPlaneTrilin_apply, Pi.add_apply, Pi.zero_apply]; split_ifs <;> ring
  · simp only [asymPlaneTrilin_apply, Pi.add_apply, h02, h12, ↓reduceIte,
      zero_mul, mul_zero, sub_zero]; split_ifs <;> ring

/-- Four-dimensional Lie triple system over `ℚ` with `⟪x, y, z⟫ = (x₀ y₁ - x₁ y₀) z₁ e₂`, whose
basis vector `e₀` annihilates the right ternary slot without annihilating the left slot. -/
def asymmetricCenterLY : LieYamaguti.Algebra ℚ (Fin 4 → ℚ) :=
  LieYamaguti.Algebra.ofLieTripleSystem (asymPlaneTrilin 1) (isLieTripleSystem_asymPlane 1)

@[simp] private theorem asymmetricCenterLY_bracket (x y : Fin 4 → ℚ) :
    asymmetricCenterLY.bracket x y = 0 := by
  rw [asymmetricCenterLY, LieYamaguti.Algebra.ofLieTripleSystem_bracket_apply]

@[simp] private theorem asymmetricCenterLY_triple (x y z : Fin 4 → ℚ) (i : Fin 4) :
    asymmetricCenterLY.triple x y z i =
      if i = 2 then (x 0 * y 1 - x 1 * y 0) * z 1 else 0 := by
  rw [asymmetricCenterLY, LieYamaguti.Algebra.ofLieTripleSystem_triple_apply]; rfl

/-- Standard `k`-th basis vector of `Fin 4 → ℚ`. -/
def asymE (k : Fin 4) : Fin 4 → ℚ := fun i ↦ if i = k then 1 else 0

theorem asymE_def (k : Fin 4) : asymE k = fun i ↦ if i = k then 1 else 0 := by rfl

@[simp]
theorem asymE_apply (k i : Fin 4) : asymE k i = if i = k then 1 else 0 := by rfl

private def unionCenterRho : ℚ →ₗ[ℚ] Module.End ℚ (Fin 4 → ℚ) where
  toFun t :=
    { toFun := fun x i ↦ if i = 0 then t * x 3 else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by
    dsimp [smul_eq_mul]; split_ifs <;> ring

@[simp] private theorem unionCenterRho_apply (t : ℚ) (x : Fin 4 → ℚ) (i : Fin 4) :
    unionCenterRho t x i = if i = 0 then t * x 3 else 0 := rfl

private def unionCenterRep :
    LieYamaguti.Representation (LieYamaguti.Algebra.trivial ℚ ℚ) (Fin 4 → ℚ) where
  rho := unionCenterRho
  theta := 0
  derivOp := 0
  r1 x y := LinearMap.ext fun v ↦ funext fun i ↦ by simp [unionCenterRho]
  r2 _ _ _ := by simp
  r3 _ _ _ := by simp
  r4 _ _ _ := by simp
  r5 _ _ _ := by simp
  r6 _ _ _ _ := by simp
  r7 _ _ _ _ := by simp

@[simp] private theorem unionCenterRep_rho : unionCenterRep.rho = unionCenterRho := rfl
@[simp] private theorem unionCenterRep_theta : unionCenterRep.theta = 0 := rfl
@[simp] private theorem unionCenterRep_derivOp : unionCenterRep.derivOp = 0 := rfl

/-- **Erratum 2** (`main.tex:592`, `L666–673`): the literal `∪`-center contains `asymE 0` even
though `⟪asymE 0, asymE 1, asymE 1⟫ ≠ 0`, and a representation whose image lands in the `∪`-center
while annihilating all brackets fails `(LY2)` on the semidirect product formula. -/
theorem erratum_center_union_not_central_and_semidirect_not_ly_two :
    (asymE 0 ∈ centerUnionSet asymmetricCenterLY ∧
      asymE 0 ∉ asymmetricCenterLY.center ∧
      asymmetricCenterLY.triple (asymE 0) (asymE 1) (asymE 1) ≠ 0) ∧
    (∃ rep : LieYamaguti.Representation (LieYamaguti.Algebra.trivial ℚ ℚ) (Fin 4 → ℚ),
      (∀ x u, rep.rho x u ∈ centerUnionSet asymmetricCenterLY) ∧
      (∀ x y u, rep.theta x y u ∈ centerUnionSet asymmetricCenterLY) ∧
      (∀ x u v, rep.rho x (asymmetricCenterLY.bracket u v) = 0) ∧
      (∀ x y u v, rep.theta x y (asymmetricCenterLY.bracket u v) = 0) ∧
      (∀ x u v w, rep.rho x (asymmetricCenterLY.triple u v w) = 0) ∧
      (∀ x y u v w, rep.theta x y (asymmetricCenterLY.triple u v w) = 0) ∧
      let br : (ℚ × (Fin 4 → ℚ)) → (ℚ × (Fin 4 → ℚ)) → (ℚ × (Fin 4 → ℚ)) :=
        fun p q ↦
          ((LieYamaguti.Algebra.trivial ℚ ℚ).bracket p.1 q.1,
            rep.rho p.1 q.2 - rep.rho q.1 p.2 + asymmetricCenterLY.bracket p.2 q.2)
      let tr : (ℚ × (Fin 4 → ℚ)) → (ℚ × (Fin 4 → ℚ)) → (ℚ × (Fin 4 → ℚ)) →
          (ℚ × (Fin 4 → ℚ)) :=
        fun p q r ↦
          ((LieYamaguti.Algebra.trivial ℚ ℚ).triple p.1 q.1 r.1,
            rep.derivOp p.1 q.1 r.2 + rep.theta q.1 r.1 p.2 - rep.theta p.1 r.1 q.2 +
              asymmetricCenterLY.triple p.2 q.2 r.2)
      ∃ p q r s, tr (br p q) r s + tr (br q r) p s + tr (br r p) q s ≠ 0) := by
  have he0_right : ∀ y z : Fin 4 → ℚ, asymmetricCenterLY.triple y z (asymE 0) = 0 :=
    fun y z ↦ funext fun i ↦ by simp
  have he0_ne : asymmetricCenterLY.triple (asymE 0) (asymE 1) (asymE 1) ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun x : Fin 4 → ℚ ↦ x 2) h; simp at h2
  refine ⟨⟨⟨fun _ ↦ by simp, Or.inr he0_right⟩,
    fun hc ↦ he0_ne ((asymmetricCenterLY.mem_center_iff.mp hc).2.1 (asymE 1) (asymE 1)), he0_ne⟩,
    unionCenterRep,
    fun x u ↦ ⟨fun _ ↦ by simp, Or.inr fun y z ↦ funext fun i ↦ by simp⟩,
    fun x y u ↦ ⟨fun _ ↦ by simp, Or.inl fun _ _ ↦ by simp⟩,
    fun x u v ↦ by simp, fun x y u v ↦ by simp,
    fun x u v w ↦ funext fun i ↦ by simp, fun x y u v w ↦ by simp,
    ⟨((1 : ℚ), 0), (0, asymE 3), (0, asymE 1), (0, asymE 1), fun h ↦ ?_⟩⟩
  have h2 := congrArg (fun p : ℚ × (Fin 4 → ℚ) ↦ p.2 2) h; simp at h2

end CenterUnionErratum

/-! ### 3. Derived algebra intersection, omitted `g^1 ⊆ t`, and four-dimensional example -/

section DerivedAndProjectionErrata

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Literal intersection formula `[g, g] ∩ ⟪g, g, g⟫` from `main.tex:593`. -/
def derivedIntersection {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) : Submodule R G :=
  Submodule.span R (Set.range fun p : G × G ↦ LY.bracket p.1 p.2) ⊓
    Submodule.span R (Set.range fun p : G × G × G ↦ LY.triple p.1 p.2.1 p.2.2)

theorem derivedIntersection_def {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (LY : LieYamaguti.Algebra R G) :
    derivedIntersection LY =
      Submodule.span R (Set.range fun p : G × G ↦ LY.bracket p.1 p.2) ⊓
        Submodule.span R (Set.range fun p : G × G × G ↦ LY.triple p.1 p.2.1 p.2.2) := by
  rfl

/-- Strictly upper-triangular `3 × 3` matrices over `ℚ` (the 3D Heisenberg Lie algebra). -/
def heisenbergSubalgebra : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {M | ∀ i j : Fin 3, ¬ i < j → M i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' i j _ := rfl
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]
  lie_mem' {A B} hA hB i j hij := by
    rw [LieRing.of_associative_ring_bracket]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all (config := { decide := true })

/-- Three-dimensional Heisenberg Lie algebra over `ℚ` viewed as a Lie–Yamaguti algebra. -/
def heisenbergLY : LieYamaguti.Algebra ℚ ↥heisenbergSubalgebra :=
  LieYamaguti.Algebra.ofLieAlgebraNested ℚ ↥heisenbergSubalgebra

theorem heisenbergLY_def :
    heisenbergLY = LieYamaguti.Algebra.ofLieAlgebraNested ℚ ↥heisenbergSubalgebra := by rfl

@[simp] private theorem heisenbergLY_bracket (x y : ↥heisenbergSubalgebra) :
    heisenbergLY.bracket x y = ⁅x, y⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply x y

@[simp] private theorem heisenbergLY_triple (x y z : ↥heisenbergSubalgebra) :
    heisenbergLY.triple x y z = ⁅⁅x, y⁆, z⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply x y z

private theorem heisenberg_triple_eq_zero (x y z : ↥heisenbergSubalgebra) :
    heisenbergLY.triple x y z = 0 := by
  rw [heisenbergLY_triple]; apply Subtype.ext; ext i j
  change ⁅⁅x.1, y.1⁆, z.1⁆ i j = 0
  have hx := x.2; have hy := y.2; have hz := z.2
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [hx 0 0 (by decide), hx 1 0 (by decide), hx 1 1 (by decide), hx 2 0 (by decide),
      hx 2 1 (by decide), hx 2 2 (by decide), hy 0 0 (by decide), hy 1 0 (by decide),
      hy 1 1 (by decide), hy 2 0 (by decide), hy 2 1 (by decide), hy 2 2 (by decide),
      hz 0 0 (by decide), hz 1 0 (by decide), hz 1 1 (by decide), hz 2 0 (by decide),
      hz 2 1 (by decide), hz 2 2 (by decide)]

/-- **Erratum 3a** (`main.tex:593`): on the 3-dimensional Heisenberg Lie algebra over `ℚ`, the
intersection `[g, g] ∩ ⟪g, g, g⟫` is `⊥` even though `g` is non-abelian and its true derived ideal
`[g, g] ⊔ ⟪g, g, g⟫` is nonzero. -/
theorem erratum_derived_intersection_eq_bot_of_heisenberg :
    ¬ heisenbergLY.IsAbelian ∧
      derivedIntersection heisenbergLY = ⊥ ∧
      derivedIntersection heisenbergLY ≠ heisenbergLY.derived.toSubmodule := by
  let x : ↥heisenbergSubalgebra := ⟨Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  let y : ↥heisenbergSubalgebra := ⟨Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  have hxy : heisenbergLY.bracket x y ≠ 0 := fun h ↦ by
    have h02 := congrArg (fun a : ↥heisenbergSubalgebra ↦ a.1 0 2) h
    rw [heisenbergLY_bracket] at h02; change ⁅x.1, y.1⁆ 0 2 = 0 at h02
    rw [LieRing.of_associative_ring_bracket] at h02; simp [x, y] at h02
  have htri_bot : Submodule.span ℚ
      (Set.range fun p : ↥heisenbergSubalgebra × ↥heisenbergSubalgebra × ↥heisenbergSubalgebra ↦
        heisenbergLY.triple p.1 p.2.1 p.2.2) = ⊥ :=
    eq_bot_iff.mpr (Submodule.span_le.mpr <| by
      rintro _ ⟨⟨a, b, c⟩, rfl⟩; exact (Submodule.mem_bot ℚ).mpr (heisenberg_triple_eq_zero a b c))
  have hint_bot : derivedIntersection heisenbergLY = ⊥ := by
    rw [derivedIntersection_def, htri_bot, inf_bot_eq]
  refine ⟨fun hab ↦ hxy (hab.bracket_eq_zero x y), hint_bot, fun heq ↦ ?_⟩
  rw [hint_bot] at heq
  exact hxy ((Submodule.mem_bot ℚ).mp <| by
    rw [heq, LieYamaguti.Ideal.mem_toSubmodule]; exact heisenbergLY.bracket_mem_derived x y)

/-- One-dimensional abelian subalgebra `span {e₁}` of `LieYamaguti.FourDimNonLie.algebra ℚ`. -/
def spanE1Subalgebra : LieYamaguti.Subalgebra (LieYamaguti.FourDimNonLie.algebra ℚ) where
  toSubmodule :=
    Submodule.span ℚ {(LieYamaguti.FourDimNonLie.e₁ : LieYamaguti.FourDimNonLie ℚ)}
  bracket_mem' {x y} hx hy := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rw [show (LieYamaguti.FourDimNonLie.algebra ℚ).bracket
        (a • LieYamaguti.FourDimNonLie.e₁) (b • LieYamaguti.FourDimNonLie.e₁) = 0 from by
      ext <;> simp]
    exact Submodule.zero_mem _
  triple_mem' {x y z} hx hy hz := by
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rw [show (LieYamaguti.FourDimNonLie.algebra ℚ).triple
        (a • LieYamaguti.FourDimNonLie.e₁) (b • LieYamaguti.FourDimNonLie.e₁)
        (c • LieYamaguti.FourDimNonLie.e₁) = 0 from by
      ext <;> simp]
    exact Submodule.zero_mem _

/-- Skewed complement `{x | x.c₁ = x.c₄}` of `span {e₁}` in `LieYamaguti.FourDimNonLie ℚ`, which
does not contain `e₄ ∈ g^1`. -/
def skewedComplSubmodule : Submodule ℚ (LieYamaguti.FourDimNonLie ℚ) where
  carrier := {x | x.c₁ = x.c₄}
  add_mem' {x y} hx hy := by change x.c₁ + y.c₁ = x.c₄ + y.c₄; rw [hx, hy]
  zero_mem' := rfl
  smul_mem' r {x} hx := by change r * x.c₁ = r * x.c₄; rw [hx]

/-- Linear projection onto `span {e₁}` along `skewedComplSubmodule`. -/
def skewedProj : Module.End ℚ (LieYamaguti.FourDimNonLie ℚ) where
  toFun x := ⟨x.c₁ - x.c₄, 0, 0, 0⟩
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp [smul_eq_mul]; ring

@[simp]
private theorem skewedProj_apply (x : LieYamaguti.FourDimNonLie ℚ) :
    skewedProj x = ⟨x.c₁ - x.c₄, 0, 0, 0⟩ := rfl

/-- **Erratum 3b** (`main.tex:749–751`, omitted `g^1 ⊆ t`): on `LieYamaguti.FourDimNonLie ℚ`,
`span {e₁}` is an abelian subalgebra disjoint from `g^1`, and `skewedComplSubmodule = {c₁ = c₄}` is
a linear complement of `span {e₁}`, yet the projection onto `span {e₁}` along
`skewedComplSubmodule` fails to be a weight-`1` relative Rota–Baxter operator for the adjoint
action. -/
theorem erratum_projection_not_rbo_without_derived_le_complement :
    spanE1Subalgebra.IsAbelian ∧
      (LieYamaguti.FourDimNonLie.algebra ℚ).derived.toSubmodule ⊓
        spanE1Subalgebra.toSubmodule = ⊥ ∧
      IsCompl skewedComplSubmodule spanE1Subalgebra.toSubmodule ∧
      (∀ x : LieYamaguti.FourDimNonLie ℚ, skewedProj x ∈ spanE1Subalgebra.toSubmodule) ∧
      (∀ x ∈ spanE1Subalgebra.toSubmodule, skewedProj x = x) ∧
      (∀ x ∈ skewedComplSubmodule, skewedProj x = 0) ∧
      ¬ LieYamaguti.IsRelativeRotaBaxterOp
        (LieYamaguti.Action.adjointAction
          (LieYamaguti.FourDimNonLie.derived_le_center (R := ℚ)))
        (1 : ℚ) skewedProj := by
  have hab : spanE1Subalgebra.IsAbelian := (spanE1Subalgebra.isAbelian_iff).mpr
    ⟨fun x hx y hy ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩; ext <;> simp,
     fun x hx y hy z hz ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩; ext <;> simp⟩
  have hdisj_der : (LieYamaguti.FourDimNonLie.algebra ℚ).derived.toSubmodule ⊓
      spanE1Subalgebra.toSubmodule = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rcases Submodule.mem_span_singleton.mp hx.2 with ⟨a, ha⟩
    have ha0 : a = 0 := by
      have hc1 := ((LieYamaguti.FourDimNonLie.mem_center_iff (fun r hr ↦ by linarith) x).mp
        (LieYamaguti.FourDimNonLie.derived_le_center hx.1)).1
      rw [← ha] at hc1; simpa using hc1
    rw [Submodule.mem_bot, ← ha, ha0, zero_smul]
  have hcompl : IsCompl skewedComplSubmodule spanE1Subalgebra.toSubmodule := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]; intro x hx; rcases Submodule.mem_span_singleton.mp hx.2 with ⟨a, ha⟩
      have ha0 : a = 0 := by have h14 : x.c₁ = x.c₄ := hx.1; rw [← ha] at h14; simpa using h14
      rw [Submodule.mem_bot, ← ha, ha0, zero_smul]
    · rw [eq_top_iff]; intro x _
      rw [show x = ⟨x.c₄, x.c₂, x.c₃, x.c₄⟩ + (x.c₁ - x.c₄) • LieYamaguti.FourDimNonLie.e₁ from
        by ext <;> simp]
      exact Submodule.add_mem_sup (show (⟨x.c₄, x.c₂, x.c₃, x.c₄⟩ :
          LieYamaguti.FourDimNonLie ℚ).c₁ = x.c₄ from rfl)
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  refine ⟨hab, hdisj_der, hcompl,
    fun x ↦ Submodule.mem_span_singleton.mpr ⟨x.c₁ - x.c₄, by ext <;> simp⟩,
    fun x hx ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩; ext <;> simp,
    fun x hx ↦ by have h14 : x.c₁ = x.c₄ := hx; ext <;> simp [h14],
    fun hrbo ↦ ?_⟩
  have hc1 := congrArg LieYamaguti.FourDimNonLie.c₁
    (((LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mp hrbo).1
      LieYamaguti.FourDimNonLie.e₁ LieYamaguti.FourDimNonLie.e₂)
  simp at hc1; norm_num at hc1

/-- Subspace `span {e₁, e₂}` claimed to be an abelian subalgebra at `main.tex:772`. -/
def exampleSpanE1E2 : Submodule ℚ (LieYamaguti.FourDimNonLie ℚ) :=
  Submodule.span ℚ
    {(LieYamaguti.FourDimNonLie.e₁ : LieYamaguti.FourDimNonLie ℚ), LieYamaguti.FourDimNonLie.e₂}

/-- Coordinate projection `(c₁, c₂, c₃, c₄) ↦ (c₁, c₂, 0, 0)` from `main.tex:773–780`. -/
def exampleCoordProj : Module.End ℚ (LieYamaguti.FourDimNonLie ℚ) where
  toFun x := ⟨x.c₁, x.c₂, 0, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] private theorem exampleCoordProj_apply (x : LieYamaguti.FourDimNonLie ℚ) :
    exampleCoordProj x = ⟨x.c₁, x.c₂, 0, 0⟩ := rfl

/-- **Erratum 3c** (`main.tex:769–782`, four-dimensional example): in `LieYamaguti.FourDimNonLie ℚ`,
`span {e₁, e₂}` is neither abelian nor closed under the binary bracket, and the coordinate
projection `(c₁, c₂, c₃, c₄) ↦ (c₁, c₂, 0, 0)` is not a weight-`1` relative Rota–Baxter operator
for the adjoint action. -/
theorem erratum_example_four_dim_span_e1_e2_not_abelian_not_rbo :
    LieYamaguti.FourDimNonLie.e₁ ∈ exampleSpanE1E2 ∧
      LieYamaguti.FourDimNonLie.e₂ ∈ exampleSpanE1E2 ∧
      (LieYamaguti.FourDimNonLie.algebra ℚ).bracket
        LieYamaguti.FourDimNonLie.e₁ LieYamaguti.FourDimNonLie.e₂ ≠ 0 ∧
      (LieYamaguti.FourDimNonLie.algebra ℚ).bracket
        LieYamaguti.FourDimNonLie.e₁ LieYamaguti.FourDimNonLie.e₂ ∉ exampleSpanE1E2 ∧
      ¬ LieYamaguti.IsRelativeRotaBaxterOp
        (LieYamaguti.Action.adjointAction
          (LieYamaguti.FourDimNonLie.derived_le_center (R := ℚ)))
        (1 : ℚ) exampleCoordProj := by
  have hmem_c4 : ∀ x ∈ exampleSpanE1E2, x.c₄ = 0 := fun x hx ↦ by
    refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hx
    rintro y (rfl | rfl) <;> simp
  refine ⟨Submodule.subset_span (Set.mem_insert _ _),
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl),
    fun h ↦ by have hc4 := congrArg LieYamaguti.FourDimNonLie.c₄ h; simp at hc4,
    fun hmem ↦ by have hc4 := hmem_c4 _ hmem; simp at hc4, fun hrbo ↦ ?_⟩
  have hc4 := congrArg LieYamaguti.FourDimNonLie.c₄
    (((LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mp hrbo).1
      LieYamaguti.FourDimNonLie.e₁ LieYamaguti.FourDimNonLie.e₂)
  simp at hc4

end DerivedAndProjectionErrata

/-! ### 4. Block-matrix Nijenhuis lift sign at `main.tex:710–747` -/

section NijenhuisSignErratum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Trivial action (`ρ = 0`, `θ = 0`, `D = 0`) of any Lie–Yamaguti algebra `LYG` on `LYH`. -/
def zeroAction {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G] [Module R G]
    [AddCommGroup H] [Module R H] (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) :
    LieYamaguti.Action LYG LYH where
  toRepresentation := LieYamaguti.Representation.trivial LYG H
  rho_mem_center' _ _ := by simp
  theta_mem_center' _ _ _ := by simp
  rho_bracket_eq_zero' _ _ _ := by simp
  theta_bracket_eq_zero' _ _ _ _ := by simp
  rho_triple_eq_zero' _ _ _ _ := by simp
  theta_triple_eq_zero' _ _ _ _ _ := by simp

@[simp] theorem zeroAction_rho {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) :
    (zeroAction LYG LYH).rho = 0 := LieYamaguti.Representation.trivial_rho LYG (V := H)

@[simp] theorem zeroAction_theta {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) :
    (zeroAction LYG LYH).theta = 0 := LieYamaguti.Representation.trivial_theta LYG (V := H)

@[simp] theorem zeroAction_derivOp {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) :
    (zeroAction LYG LYH).derivOp = 0 := LieYamaguti.Representation.trivial_derivOp LYG (V := H)

/-- Two-dimensional non-abelian Lie subalgebra `aff(1, ℚ)` of `2 × 2` matrices over `ℚ`. -/
def affine2DSubalgebra : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0 ∧ M 1 1 = 0}
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩
  lie_mem' {A B} hA hB := by
    rw [LieRing.of_associative_ring_bracket]
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

/-- Two-dimensional non-abelian Lie algebra `aff(1, ℚ)` viewed as a Lie–Yamaguti algebra. -/
def affine2DLY : LieYamaguti.Algebra ℚ ↥affine2DSubalgebra :=
  LieYamaguti.Algebra.ofLieAlgebraNested ℚ ↥affine2DSubalgebra

theorem affine2DLY_def :
    affine2DLY = LieYamaguti.Algebra.ofLieAlgebraNested ℚ ↥affine2DSubalgebra := by rfl

@[simp] private theorem affine2DLY_bracket (x y : ↥affine2DSubalgebra) :
    affine2DLY.bracket x y = ⁅x, y⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_bracket_apply x y

@[simp] private theorem affine2DLY_triple (x y z : ↥affine2DSubalgebra) :
    affine2DLY.triple x y z = ⁅⁅x, y⁆, z⁆ :=
  LieYamaguti.Algebra.ofLieAlgebraNested_triple_apply x y z

/-- **Erratum 4** (`main.tex:710–747`): on `aff(1, ℚ)` with the trivial action, `T = id` is a
weight-`1` relative Rota–Baxter operator, yet the literal block matrix `[[Id, T], [0, 0]]` fails
the Nijenhuis binary bracket identity. -/
theorem erratum_positive_nijenhuis_lift_not_nijenhuis :
    let act := zeroAction affine2DLY affine2DLY
    LieYamaguti.IsRelativeRotaBaxterOp act (1 : ℚ)
        (LinearMap.id : ↥affine2DSubalgebra →ₗ[ℚ] ↥affine2DSubalgebra) ∧
      ¬ LieYamaguti.IsNijenhuisOp act.semidirect
        (act.positiveNijenhuisLift
          (LinearMap.id : ↥affine2DSubalgebra →ₗ[ℚ] ↥affine2DSubalgebra)) := by
  intro act
  refine ⟨(LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mpr
    ⟨fun _ _ ↦ by simp [act], fun _ _ _ ↦ by simp [act]⟩, fun hnij ↦ ?_⟩
  let e00 : ↥affine2DSubalgebra := ⟨Matrix.of ![![1, 0], ![0, 0]], ⟨rfl, rfl⟩⟩
  let e01 : ↥affine2DSubalgebra := ⟨Matrix.of ![![0, 1], ![0, 0]], ⟨rfl, rfl⟩⟩
  have hfst : affine2DLY.bracket e00 e01 = -affine2DLY.bracket e00 e01 := by
    simpa [act] using congrArg Prod.fst
      (((LieYamaguti.isNijenhuisOp_iff _ _).mp hnij).1
        ((0 : ↥affine2DSubalgebra), e00) (0, e01))
  have h01 := congrArg (fun x : ↥affine2DSubalgebra ↦ x.1 0 1) hfst
  rw [affine2DLY_bracket] at h01; change ⁅e00.1, e01.1⁆ 0 1 = -⁅e00.1, e01.1⁆ 0 1 at h01
  rw [LieRing.of_associative_ring_bracket] at h01; simp [e00, e01] at h01; norm_num at h01

end NijenhuisSignErratum

/-! ### 5. Post-Lie–Yamaguti axioms `(PLY4)` and `(PLY6)` at `main.tex:793–795` -/

section PostLieYamagutiErrata

attribute [local instance 100] LieRing.ofAssociativeRing

private def symMuTheta : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] Module.End ℚ ℚ where
  toFun x := LinearMap.mk₂ ℚ
    (fun y u ↦ (x * y) * u)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring

@[simp] private theorem symMuTheta_apply (x y u : ℚ) : symMuTheta x y u = (x * y) * u := rfl

/-- Action of the 1D abelian Lie–Yamaguti algebra `LieYamaguti.Algebra.trivial ℚ ℚ` on itself
with `ρ = 0` and symmetric `θ(x, y)(u) = (x y) u`. -/
def symMuAction :
    LieYamaguti.Action (LieYamaguti.Algebra.trivial ℚ ℚ) (LieYamaguti.Algebra.trivial ℚ ℚ) where
  rho := 0
  theta := symMuTheta
  derivOp := 0
  r1 x y := LinearMap.ext fun u ↦ by simp [mul_comm]
  r2 _ _ _ := by simp
  r3 _ _ _ := by simp
  r4 _ _ _ := by simp
  r5 _ _ _ := by simp
  r6 _ _ _ _ := by simp
  r7 u x y z := LinearMap.ext fun v ↦ by simp; ring
  rho_mem_center' _ _ := Submodule.zero_mem _
  theta_mem_center' _ _ _ :=
    (LieYamaguti.Algebra.trivial ℚ ℚ).mem_center_iff.mpr
      ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  rho_bracket_eq_zero' _ _ _ := by simp
  theta_bracket_eq_zero' _ _ _ _ := by simp
  rho_triple_eq_zero' _ _ _ _ := by simp
  theta_triple_eq_zero' _ _ _ _ _ := by simp

@[simp] private theorem symMuAction_rho : symMuAction.rho = 0 := by rfl
@[simp] private theorem symMuAction_theta : symMuAction.theta = symMuTheta := by rfl
@[simp] private theorem symMuAction_derivOp : symMuAction.derivOp = 0 := by rfl

/-- `id` is a weight-`1` relative Rota–Baxter operator with respect to `symMuAction`. -/
theorem rboSymMuId :
    LieYamaguti.IsRelativeRotaBaxterOp symMuAction (1 : ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) := by
  rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
  refine ⟨fun u v ↦ by simp, fun u v w ↦ ?_⟩; simp; ring

/-- **Erratum 5a** (`main.tex:793`, `(PLY4)`): the literal equation
`{x, y, ⟪z, w, t⟫_C} = {{x, w, z}, w, t} - {{x, y, w}, z, t} + {z, w, {x, y, t}_D}` fails on the
weight-`1` relative Rota–Baxter post-Lie–Yamaguti algebra
`symMuAction.rboPostAlgebra LinearMap.id rboSymMuId`. -/
theorem erratum_rbo_post_lie_yamaguti_not_literal_ply4 :
    let P := symMuAction.rboPostAlgebra (LinearMap.id : ℚ →ₗ[ℚ] ℚ) rboSymMuId
    ∃ x y z w t : ℚ,
      P.postTriple x y (P.subTriple z w t) ≠
        P.postTriple (P.postTriple x w z) w t -
          P.postTriple (P.postTriple x y w) z t +
          P.postTriple z w (P.postD x y t) := by
  intro P; refine ⟨1, 0, 1, 1, 1, fun h ↦ ?_⟩
  have hsub1 : P.subTriple 1 1 1 = 0 := by simp [P, LieYamaguti.PostAlgebra.subTriple_apply]
  have hpostD : P.postD 1 0 1 = 0 := by simp [P]
  rw [hsub1, hpostD] at h; simp [P] at h

/-- Four-dimensional Lie algebra `ℚ² ⊕ aff(1, ℚ)` realized as `semidirect` for the trivial
action of `LieYamaguti.Algebra.trivial ℚ (Fin 2 → ℚ)` on `affine2DLY`, used to test omitting
`{x, y, z} ∈ C(A)` in `(PLY6)`. -/
def missingCentralityLY : LieYamaguti.Algebra ℚ ((Fin 2 → ℚ) × ↥affine2DSubalgebra) :=
  (zeroAction (LieYamaguti.Algebra.trivial ℚ (Fin 2 → ℚ)) affine2DLY).semidirect

theorem missingCentralityLY_def :
    missingCentralityLY =
      (zeroAction (LieYamaguti.Algebra.trivial ℚ (Fin 2 → ℚ)) affine2DLY).semidirect := by
  rfl

@[simp] private theorem missingCentralityLY_bracket (p q : (Fin 2 → ℚ) × ↥affine2DSubalgebra) :
    missingCentralityLY.bracket p q = (0, ⁅p.2, q.2⁆) := by
  rw [missingCentralityLY_def, LieYamaguti.Action.semidirect_bracket_apply]; simp

@[simp] private theorem missingCentralityLY_triple (p q r : (Fin 2 → ℚ) × ↥affine2DSubalgebra) :
    missingCentralityLY.triple p q r = (0, ⁅⁅p.2, q.2⁆, r.2⁆) := by
  rw [missingCentralityLY_def, LieYamaguti.Action.semidirect_triple_apply]; simp

/-- Non-central ternary operation `{x, y, z} = (0, x₀ y₁ z₁ E₀₀)` on
`(Fin 2 → ℚ) × ↥affine2DSubalgebra`. -/
def nonCentralPostTriple (x y z : (Fin 2 → ℚ) × ↥affine2DSubalgebra) :
    (Fin 2 → ℚ) × ↥affine2DSubalgebra :=
  ((0 : Fin 2 → ℚ), (⟨Matrix.of ![![x.1 0 * y.1 1 * z.1 1, 0], ![0, 0]], ⟨rfl, rfl⟩⟩ :
    ↥affine2DSubalgebra))

@[simp] private theorem nonCentralPostTriple_fst (x y z : (Fin 2 → ℚ) × ↥affine2DSubalgebra) :
    (nonCentralPostTriple x y z).1 = 0 := rfl

/-- **Erratum 5b** (`main.tex:795`, omitted `{x, y, z} ∈ C(A)` in `(PLY6)`): on `ℚ² ⊕ aff(1, ℚ)`
with `x * y = 0` and `{x, y, z} = (0, x₀ y₁ z₁ E₀₀)`, all literal equations `(PLY1)–(PLY8)` of
`main.tex:790–797` hold, yet `{x, y, z} ∉ C(A)`, breaking the action condition `(*1)` and causing
the sub-adjacent brackets to violate `(LY3)`. -/
theorem erratum_missing_postTriple_central_breaks_subadjacent_and_action :
    let LY := missingCentralityLY
    let pm : ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) →
        ((Fin 2 → ℚ) × ↥affine2DSubalgebra) := fun _ _ ↦ 0
    let pt := nonCentralPostTriple
    let d : ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) →
        ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) :=
      fun x y z ↦ pt z y x - pt z x y +
        (pm (pm y x) z - pm y (pm x z)) - (pm (pm x y) z - pm x (pm y z)) - pm (LY.bracket x y) z
    let sb : ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) →
        ((Fin 2 → ℚ) × ↥affine2DSubalgebra) :=
      fun x y ↦ pm x y - pm y x + LY.bracket x y
    let st : ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) →
        ((Fin 2 → ℚ) × ↥affine2DSubalgebra) → ((Fin 2 → ℚ) × ↥affine2DSubalgebra) :=
      fun x y z ↦ d x y z + pt x y z - pt y x z + LY.triple x y z
    (∀ x y z w, pt z (sb x y) w = pt (pm y z) x w - pt (pm x z) y w) ∧
    (∀ x y z w, pt x y (sb z w) = pm z (pt x y w) - pm w (pt x y z)) ∧
    (∀ x y z w, pm (st x y z) w = d x y (pm z w) - pm z (d x y w)) ∧
    (∀ x y z w t, pt x y (st z w t) =
      pt (pt x y z) w t - pt (pt x y w) z t + d z w (pt x y t)) ∧
    (∀ x y z w t, d x y (pt z w t) =
      pt (d x y z) w t + pt z (st x y w) t + pt z w (st x y t)) ∧
    (∀ x y z w, LY.bracket (pm x y) z = 0 ∧ LY.triple (pm x y) z w = 0 ∧
      LY.triple z w (pm x y) = 0) ∧
    (∀ x y z w, pm x (LY.bracket y z) = 0 ∧ pt (LY.bracket x y) z w = 0) ∧
    (∀ x y z w t, pm x (LY.triple z w t) = 0 ∧ pt (LY.triple z w t) x y = 0) ∧
    (∃ x y z, pt x y z ∉ LY.center) ∧
    (∃ x y z w, st x y (sb z w) ≠ sb (st x y z) w + sb z (st x y w)) := by
  intro LY pm pt d sb st
  have hd_zero : ∀ x y z, d x y z = 0 := fun x y z ↦ by
    refine Prod.ext (by simp [d, pm, pt, nonCentralPostTriple]) (Subtype.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, pt, pm, nonCentralPostTriple]; ring
  have hsb_eq : ∀ x y, sb x y = LY.bracket x y := fun x y ↦ by simp [sb, pm]
  have hpt_z : ∀ x y z, x.1 = 0 ∨ y.1 = 0 ∨ z.1 = 0 → pt x y z = 0 := by
    rintro x y z (h | h | h) <;> refine Prod.ext rfl (Subtype.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pt, nonCentralPostTriple, h])
  have hst_fst : ∀ x y z, (st x y z).1 = 0 := fun x y z ↦ by simp [st, pt, LY, hd_zero]
  let e1 : (Fin 2 → ℚ) × ↥affine2DSubalgebra := (fun i ↦ if i = 0 then 1 else 0, 0)
  let e2 : (Fin 2 → ℚ) × ↥affine2DSubalgebra := (fun i ↦ if i = 1 then 1 else 0, 0)
  let e4 : (Fin 2 → ℚ) × ↥affine2DSubalgebra := (0, ⟨Matrix.of ![![0, 1], ![0, 0]], ⟨rfl, rfl⟩⟩)
  refine ⟨fun x y z w ↦ by
      rw [hsb_eq, hpt_z _ _ _ (Or.inr <| Or.inl <| by simp [LY])]; simp only [pm]
      rw [hpt_z _ _ _ (Or.inl rfl), hpt_z _ _ _ (Or.inl rfl), sub_self],
    fun x y z w ↦ by rw [hsb_eq, hpt_z _ _ _ (Or.inr <| Or.inr <| by simp [LY])]; simp [pm],
    fun x y z w ↦ by simp [pm, hd_zero],
    fun x y z w t ↦ by
      rw [hpt_z _ _ _ (Or.inr <| Or.inr <| hst_fst z w t), hpt_z _ _ _ (Or.inl rfl),
        hpt_z _ _ _ (Or.inl rfl), hd_zero]; simp,
    fun x y z w t ↦ by
      rw [hd_zero, hd_zero, hpt_z _ _ _ (Or.inl rfl),
        hpt_z _ _ _ (Or.inr <| Or.inl <| hst_fst x y w),
        hpt_z _ _ _ (Or.inr <| Or.inr <| hst_fst x y t)]; simp,
    fun x y z w ↦ by simp [LY, pm],
    fun x y z w ↦ ⟨rfl, hpt_z _ _ _ (Or.inl <| by simp [LY])⟩,
    fun x y z w t ↦ ⟨rfl, hpt_z _ _ _ (Or.inl <| by simp [LY])⟩,
    ⟨e1, e2, e2, fun hc ↦ ?_⟩, ⟨e1, e2, e2, e4, fun heq ↦ ?_⟩⟩
  · have h01 := congrArg (fun p : (Fin 2 → ℚ) × ↥affine2DSubalgebra ↦ p.2.1 0 1)
      ((LY.mem_center_iff.mp hc).1 e4)
    simp only [LY, missingCentralityLY_bracket, Prod.snd_zero, LieSubalgebra.coe_bracket] at h01
    rw [LieRing.of_associative_ring_bracket] at h01
    simp [pt, nonCentralPostTriple, e1, e2, e4] at h01
  · have htr_zero : ∀ a b c : (Fin 2 → ℚ) × ↥affine2DSubalgebra,
        a.2 = 0 ∨ b.2 = 0 → LY.triple a b c = 0 := by
      rintro a b c (h | h) <;> exact Prod.ext (by simp [LY]) (by simp [LY, h])
    have hst_0 : ∀ z : (Fin 2 → ℚ) × ↥affine2DSubalgebra, z.1 = 0 → st e1 e2 z = 0 := fun z hz ↦ by
      dsimp only [st]; rw [hd_zero, hpt_z _ _ _ (Or.inr <| Or.inr hz),
        hpt_z _ _ _ (Or.inr <| Or.inr hz), htr_zero _ _ _ (Or.inl rfl)]; simp
    have hsb_e2e4 : sb e2 e4 = 0 := by
      rw [hsb_eq]; exact Prod.ext (by simp [LY]) (by simp [LY, e2])
    have hst_e1e2e2 : st e1 e2 e2 = pt e1 e2 e2 := by
      dsimp only [st]; rw [hd_zero, zero_add, htr_zero _ _ _ (Or.inl rfl), add_zero]
      rw [show pt e2 e1 e2 = 0 from Prod.ext rfl (Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pt, nonCentralPostTriple, e1, e2]), sub_zero]
    have h01 := congrArg (fun p : (Fin 2 → ℚ) × ↥affine2DSubalgebra ↦ p.2.1 0 1) heq
    rw [hsb_e2e4, hst_0 0 rfl, hst_0 e4 rfl, hst_e1e2e2, hsb_eq, hsb_eq] at h01
    simp only [LY, map_zero, add_zero, missingCentralityLY_bracket, Prod.snd_zero,
      LieSubalgebra.coe_bracket] at h01
    rw [LieRing.of_associative_ring_bracket] at h01
    simp [pt, nonCentralPostTriple, e1, e2, e4] at h01

end PostLieYamagutiErrata

/-! ### 6. Linear deformation cohomology degree `H_T^2` vs `H_T^1` (`main.tex:1190, 1225`) -/

section LinearDeformationDegreeErratum

private def zeroActionRhoT {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) :
    H →ₗ[R] Module.End R G where
  toFun u := LYG.bracket (T u)
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp

@[simp] private theorem zeroActionRhoT_apply {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) (u : H) (x : G) :
    zeroActionRhoT LYG T u x = LYG.bracket (T u) x := rfl

private def zeroActionThetaT {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] Module.End R G :=
  LinearMap.mk₂ R
    (fun u v ↦ { toFun := fun x ↦ LYG.triple x (T u) (T v)
                 map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

@[simp] private theorem zeroActionThetaT_apply {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) (u v : H) (x : G) :
    zeroActionThetaT LYG T u v x = LYG.triple x (T u) (T v) := rfl

private def zeroActionDerivOpT {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] Module.End R G :=
  LinearMap.mk₂ R (fun u v ↦ LYG.triple (T u) (T v))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

@[simp] private theorem zeroActionDerivOpT_apply {R : Type u} {G : Type v} {H : Type w}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (T : H →ₗ[R] G) (u v : H) (x : G) :
    zeroActionDerivOpT LYG T u v x = LYG.triple (T u) (T v) x := rfl

/-- Induced representation `(G; ρ_T, θ_T)` of the descent algebra
`(zeroAction LYG LYH).descentAlgebra T hT` on `G` (`main.tex:947–948`) when the action is trivial
and `LYH` is abelian. -/
def zeroActionInducedRep {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] (LYG : LieYamaguti.Algebra R G)
    (LYH : LieYamaguti.Algebra R H) (hH : LYH.IsAbelian) (T : H →ₗ[R] G)
    (hT : LieYamaguti.IsRelativeRotaBaxterOp (zeroAction LYG LYH) 1 T) :
    LieYamaguti.Representation ((zeroAction LYG LYH).descentAlgebra T hT) G :=
  let dAlg := (zeroAction LYG LYH).descentAlgebra T hT
  have hdb : ∀ u v : H, dAlg.bracket u v = 0 := fun u v ↦ by simp [dAlg, hH.bracket_eq_zero]
  have hdt : ∀ u v w : H, dAlg.triple u v w = 0 := fun u v w ↦ by simp [dAlg, hH.triple_eq_zero]
  have hrb : ∀ u v : H, LYG.bracket (T u) (T v) = 0 :=
    fun u v ↦ by simpa [hH.bracket_eq_zero] using hT.map_bracket u v
  have hrt : ∀ u v w : H, LYG.triple (T u) (T v) (T w) = 0 :=
    fun u v w ↦ by simpa [hH.triple_eq_zero] using hT.map_triple u v w
  have hend0 : ∀ z : G, (0 : Module.End R G) z = 0 := fun _ ↦ rfl
  { rho := zeroActionRhoT LYG T
    theta := zeroActionThetaT LYG T
    derivOp := zeroActionDerivOpT LYG T
    r1 u v := LinearMap.ext fun x ↦ by
      rw [hdb u v]; simp only [map_zero, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.zero_apply, LinearMap.comp_apply, zeroActionDerivOpT_apply,
        zeroActionThetaT_apply, zeroActionRhoT_apply]
      have hly1 := LYG.jacobi_add_triple (T u) (T v) x
      rw [hrb u v, map_zero, LinearMap.zero_apply, zero_add,
        LYG.bracket_skew (LYG.bracket (T v) x) (T u),
        LYG.bracket_skew (LYG.bracket x (T u)) (T v), LYG.bracket_skew x (T u), map_neg,
        LYG.triple_skew_left (T v) x (T u)] at hly1
      convert hly1 using 1; abel
    r2 u v w := by simp [hH.bracket_eq_zero]
    r3 u v w := LinearMap.ext fun x ↦ by
      rw [hdb u v]; simp only [map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, zeroActionThetaT_apply, zeroActionRhoT_apply]
      have hly2 := LYG.triple_bracket_cycle (T u) (T v) x (T w)
      rw [hrb u v, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, zero_add,
        LYG.bracket_skew x (T u), map_neg, LinearMap.neg_apply, LinearMap.neg_apply] at hly2
      symm; apply eq_of_sub_eq_zero; convert hly2 using 1; abel
    r4 u v w := LinearMap.ext fun x ↦ by
      rw [hdt u v w]; simp only [map_zero, LinearMap.sub_apply, LinearMap.comp_apply,
        zeroActionDerivOpT_apply, zeroActionRhoT_apply]
      have hly3 := LYG.triple_bracket_right (T u) (T v) (T w) x
      rw [hrt u v w, map_zero, LinearMap.zero_apply, zero_add] at hly3
      exact sub_eq_zero.mpr hly3
    r5 u v w := LinearMap.ext fun x ↦ by
      rw [hdb v w]; have hly3 := LYG.triple_bracket_right x (T u) (T v) (T w)
      rw [hrb v w, map_zero, LYG.bracket_skew (LYG.triple x (T u) (T v)) (T w)] at hly3
      simp only [map_zero, hend0, LinearMap.sub_apply, LinearMap.comp_apply,
        zeroActionThetaT_apply, zeroActionRhoT_apply]
      symm; convert hly3.symm using 1; abel
    r6 u v w t := LinearMap.ext fun x ↦ by
      rw [hdt u v w, hdt u v t]
      simp only [map_zero, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        zeroActionDerivOpT_apply, zeroActionThetaT_apply, add_zero]
      have hly4 := LYG.triple_triple (T u) (T v) x (T w) (T t)
      rw [hrt u v w, hrt u v t] at hly4
      simp only [map_zero, LinearMap.zero_apply, add_zero] at hly4
      exact sub_eq_zero.mpr hly4
    r7 u v w t := LinearMap.ext fun x ↦ by
      rw [hdt v w t]; have hly4 := LYG.triple_triple x (T u) (T v) (T w) (T t)
      rw [hrt v w t, map_zero, LYG.triple_skew_left (T v) (LYG.triple x (T u) (T w)) (T t)] at hly4
      simp only [map_zero, hend0, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        zeroActionThetaT_apply, zeroActionDerivOpT_apply]
      rw [← sub_eq_zero]; convert sub_eq_zero.mpr hly4 using 1; abel }

@[simp] private theorem zeroActionInducedRep_rho_apply {R : Type u} {G : Type v} {H : Type w}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) (hH : LYH.IsAbelian)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp (zeroAction LYG LYH) 1 T) (u : H)
    (x : G) : (zeroActionInducedRep LYG LYH hH T hT).rho u x = LYG.bracket (T u) x := rfl

@[simp] private theorem zeroActionInducedRep_theta_apply {R : Type u} {G : Type v} {H : Type w}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) (hH : LYH.IsAbelian)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp (zeroAction LYG LYH) 1 T) (u v : H)
    (x : G) :
    (zeroActionInducedRep LYG LYH hH T hT).theta u v x = LYG.triple x (T u) (T v) := rfl

@[simp] private theorem zeroActionInducedRep_derivOp_apply {R : Type u} {G : Type v} {H : Type w}
    [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    (LYG : LieYamaguti.Algebra R G) (LYH : LieYamaguti.Algebra R H) (hH : LYH.IsAbelian)
    (T : H →ₗ[R] G) (hT : LieYamaguti.IsRelativeRotaBaxterOp (zeroAction LYG LYH) 1 T) (u v : H)
    (x : G) :
    (zeroActionInducedRep LYG LYH hH T hT).derivOp u v x = LYG.triple (T u) (T v) x := rfl

/-- Degree-`0` coboundary `∂ : LeftLeibnizWedge LYG →ₗ Hom(H, G)` (`main.tex:1032`). -/
noncomputable def errataRBOZeroCoboundary {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    LieYamaguti.LeftLeibnizWedge LYG →ₗ[R] (H →ₗ[R] G) where
  toFun X := T.comp (act.toRepresentation.liftDerivOp X) - (LYG.liftLeftDeriv X).comp T
  map_add' _ _ := by simp only [map_add, LinearMap.comp_add, LinearMap.add_comp]; abel
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_sub]

@[simp] theorem errata_rboZeroCoboundary_apply {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (X : LieYamaguti.LeftLeibnizWedge LYG)
    (v : H) :
    errataRBOZeroCoboundary act T X v =
      T (act.toRepresentation.liftDerivOp X v) - LYG.liftLeftDeriv X (T v) := by rfl

/-- Linear deformation predicate `T + t • 𝔗` (`main.tex:1187`). -/
def generatesLinearDeformation {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T 𝔗 : H →ₗ[R] G) :
    Prop :=
  ∀ t : R, LieYamaguti.IsRelativeRotaBaxterOp act 1 (T + t • 𝔗)

/-- Equivalence of linear deformations `T + t • 𝔗₁` and `T + t • 𝔗₂` (`main.tex:1195`). -/
def areEquivalentLinearDeformations {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (T 𝔗₁ 𝔗₂ : H →ₗ[R] G) : Prop :=
  ∃ X : LieYamaguti.LeftLeibnizWedge LYG,
    ∀ t : R, ∃ φ : LieYamaguti.RBOHom act (T + t • 𝔗₂) (T + t • 𝔗₁),
      (φ.psiG : G →ₗ[R] G) = LinearMap.id + t • LYG.liftLeftDeriv X ∧
      (φ.psiH : H →ₗ[R] H) = LinearMap.id + t • act.toRepresentation.liftDerivOp X

/-- The zero operator is a weight-`1` relative Rota–Baxter operator for the trivial action. -/
theorem rboZeroOp {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] (LYG : LieYamaguti.Algebra R G)
    (LYH : LieYamaguti.Algebra R H) :
    LieYamaguti.IsRelativeRotaBaxterOp (zeroAction LYG LYH) 1 (0 : H →ₗ[R] G) :=
  (LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mpr ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private theorem rat_wedge_subsingleton (LY : LieYamaguti.Algebra ℚ ℚ) :
    Subsingleton (LieYamaguti.LeftLeibnizWedge LY) := ⟨fun X Y ↦ by
  have hz : ∀ Z : LieYamaguti.LeftLeibnizWedge LY, Z = 0 := fun Z ↦ DFunLike.congr_fun
    (LieYamaguti.LeftLeibnizWedge.linearMap_ext_mkPair (f := LinearMap.id) (g := 0) fun x y ↦ by
      simp only [LinearMap.id_apply, LinearMap.zero_apply]
      rw [show x = x • (1 : ℚ) by simp, show y = y • (1 : ℚ) by simp,
        LieYamaguti.LeftLeibnizWedge.mkPair_smul_left,
        LieYamaguti.LeftLeibnizWedge.mkPair_smul_right,
        LieYamaguti.LeftLeibnizWedge.mkPair_self, smul_zero, smul_zero]) Z
  exact (hz X).trans (hz Y).symm⟩

/-- **Erratum 6** (`main.tex:1190, 1225–1227`): on `G = H = LieYamaguti.Algebra.trivial ℚ ℚ` with
the trivial action and `T = 0`, `H_T^2` vanishes (`Subsingleton`), yet `0` and `id` generate
inequivalent linear deformations representing distinct degree-`1` cohomology classes. -/
theorem erratum_linear_deformations_inequivalent_with_zero_second_cohomology :
    let LY := LieYamaguti.Algebra.trivial ℚ ℚ
    let act := zeroAction LY LY
    let T : ℚ →ₗ[ℚ] ℚ := 0
    let hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T := rboZeroOp LY LY
    let rep := zeroActionInducedRep LY LY LieYamaguti.Algebra.isAbelian_trivial T hT
    Subsingleton (rep.cohomology 2) ∧
      generatesLinearDeformation act T 0 ∧
      generatesLinearDeformation act T LinearMap.id ∧
      ¬ areEquivalentLinearDeformations act T 0 LinearMap.id ∧
      (LieYamaguti.Cochain.oneEquiv ℚ ℚ ℚ).symm LinearMap.id ∈ rep.cocycles 1 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) - 0 ∉ LinearMap.range (errataRBOZeroCoboundary act T) := by
  intro LY act T hT rep
  have hwedge_G := rat_wedge_subsingleton LY
  have hext_sub : Subsingleton (⋀[ℚ]^2 ℚ) :=
    (LieYamaguti.LeftLeibnizWedge.linearEquiv LY).symm.injective.subsingleton
  have hfin1_sub : Subsingleton (Fin 1 → ⋀[ℚ]^2 ℚ) := ⟨fun _ _ ↦ funext fun _ ↦ hext_sub.elim _ _⟩
  have hprod_sub : Subsingleton
      (((Fin 1 → ⋀[ℚ]^2 ℚ) →ₘₗ[ℚ] ℚ) × ((Fin 1 → ⋀[ℚ]^2 ℚ) →ₘₗ[ℚ] ℚ →ₗ[ℚ] ℚ)) :=
    ⟨fun a b ↦ Prod.ext
      (MultilinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0]; simp)
      (MultilinearMap.ext fun v ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim v 0]; simp)⟩
  have hcochain2_sub : Subsingleton (LieYamaguti.Cochain ℚ ℚ ℚ 2) :=
    (LieYamaguti.Cochain.succSuccEquiv ℚ ℚ ℚ 0).injective.subsingleton
  have hH2_sub : Subsingleton (rep.cohomology 2) := ⟨fun a b ↦ by
    obtain ⟨za, rfl⟩ := rep.mkCohomology_surjective 2 a
    obtain ⟨zb, rfl⟩ := rep.mkCohomology_surjective 2 b
    exact congrArg (rep.mkCohomology 2) (Subtype.ext (Subsingleton.elim za.1 zb.1))⟩
  have hderivG_zero : LY.liftLeftDeriv = 0 :=
    LinearMap.ext fun X ↦ LinearMap.ext fun _ ↦ by rw [Subsingleton.elim X 0, map_zero]; rfl
  have hrepD_zero : act.toRepresentation.liftDerivOp = 0 :=
    LinearMap.ext fun X ↦ LinearMap.ext fun _ ↦ by rw [Subsingleton.elim X 0, map_zero]; rfl
  refine ⟨hH2_sub,
    fun _ ↦ (LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mpr
      ⟨fun _ _ ↦ by simp [act, LY], fun _ _ _ ↦ by simp [act, LY]⟩,
    fun _ ↦ (LieYamaguti.isRelativeRotaBaxterOp_iff _ _ _).mpr
      ⟨fun _ _ ↦ by simp [act, LY], fun _ _ _ ↦ by simp [act, LY]⟩, ?_, ?_, ?_⟩
  · rintro ⟨X, hX⟩; rcases hX 1 with ⟨φ, hG, _⟩
    have hcomm := φ.comm_op_apply (1 : ℚ)
    rw [show φ.psiG ((T + (1 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (1 : ℚ)) = 1 from by
          simpa [hderivG_zero, T] using
            DFunLike.congr_fun hG ((T + (1 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (1 : ℚ)),
        show (T + (1 : ℚ) • (0 : ℚ →ₗ[ℚ] ℚ)) (φ.psiH (1 : ℚ)) = 0 from by simp [T]] at hcomm
    norm_num at hcomm
  · rw [rep.mem_cocycles_one_iff]
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;>
      simp [rep, act, T, LY, LieYamaguti.Algebra.isAbelian_trivial.bracket_eq_zero,
        LieYamaguti.Algebra.isAbelian_trivial.triple_eq_zero]
  · rintro ⟨X, hX⟩
    have h0 : errataRBOZeroCoboundary act T X = 0 :=
      LinearMap.ext fun v ↦ by simp [hderivG_zero, hrepD_zero]
    rw [h0, sub_zero] at hX
    have h1 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f 1) hX; norm_num at h1

end LinearDeformationDegreeErratum

/-! ### 7. Higher-order obstruction index range (`main.tex:1250–1257`) -/

section HigherOrderObstructionErratum

/-- Order-`n` deformation of a weight-`1` relative Rota–Baxter operator `T`
(`main.tex:1233–1238`). -/
def isOrderNDeformation {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) : Prop :=
  𝔗 0 = T ∧
  (∀ s ≤ n, ∀ u v : H,
    ∑ p ∈ Finset.antidiagonal s,
      (LYG.bracket (𝔗 p.1 u) (𝔗 p.2 v) -
        𝔗 p.1 (act.rho (𝔗 p.2 u) v - act.rho (𝔗 p.2 v) u)) =
      𝔗 s (LYH.bracket u v)) ∧
  (∀ s ≤ n, ∀ u v w : H,
    ∑ p ∈ Finset.antidiagonal s, ∑ q ∈ Finset.antidiagonal p.2,
      (LYG.triple (𝔗 p.1 u) (𝔗 q.1 v) (𝔗 q.2 w) -
        𝔗 p.1 (act.derivOp (𝔗 q.1 u) (𝔗 q.2 v) w +
          act.theta (𝔗 q.1 v) (𝔗 q.2 w) u - act.theta (𝔗 q.1 u) (𝔗 q.2 w) v)) =
      𝔗 s (LYH.triple u v w))

/-- Extendability of an order-`n` deformation `𝔗` to order `n + 1` (`main.tex:1245–1247`). -/
def isExtendableDeformation {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G]
    [Module R G] [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) : Prop :=
  ∃ 𝔗' : ℕ → H →ₗ[R] G, (∀ i ≤ n, 𝔗' i = 𝔗 i) ∧ isOrderNDeformation act T (n + 1) 𝔗'

/-- Literal binary obstruction map `Ob_I^T` (`main.tex:1253`, `i + j = n + 1`, `i, j ≥ 1`). -/
def literalObI {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G] [Module R G]
    [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) : H →ₗ[R] H →ₗ[R] G :=
  ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
    LinearMap.mk₂ R
      (fun u v ↦ LYG.bracket (𝔗 p.1 u) (𝔗 p.2 v) -
        𝔗 p.1 (act.rho (𝔗 p.2 u) v - act.rho (𝔗 p.2 v) u))
      (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, map_sub, LinearMap.smul_apply, smul_sub])
      (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, map_sub, LinearMap.smul_apply, smul_sub])

@[simp] theorem literalObI_apply {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u v : H) :
    literalObI act n 𝔗 u v =
      ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
        (LYG.bracket (𝔗 p.1 u) (𝔗 p.2 v) -
          𝔗 p.1 (act.rho (𝔗 p.2 u) v - act.rho (𝔗 p.2 v) u)) := by simp [literalObI]

/-- Literal ternary obstruction map `Ob_II^T` (`main.tex:1254–1255`, `i + j + k = n + 1`,
`i, j, k ≥ 1`). -/
def literalObII {R : Type u} {G : Type v} {H : Type w} [CommRing R] [AddCommGroup G] [Module R G]
    [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}
    (act : LieYamaguti.Action LYG LYH) (n : ℕ) (𝔗 : ℕ → H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] G :=
  ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p ↦ 1 ≤ p.1),
    ∑ q ∈ (Finset.antidiagonal p.2).filter (fun q ↦ 1 ≤ q.1 ∧ 1 ≤ q.2),
      { toFun := fun u ↦ LinearMap.mk₂ R
          (fun v w ↦ LYG.triple (𝔗 p.1 u) (𝔗 q.1 v) (𝔗 q.2 w) -
            𝔗 p.1 (act.derivOp (𝔗 q.1 u) (𝔗 q.2 v) w +
              act.theta (𝔗 q.1 v) (𝔗 q.2 w) u - act.theta (𝔗 q.1 u) (𝔗 q.2 w) v))
          (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by
            simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, smul_add, smul_sub])
          (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
          (fun _ _ _ ↦ by
            simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, smul_add, smul_sub])
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.mk₂_apply, map_add, map_sub, LinearMap.add_apply]; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.mk₂_apply, RingHom.id_apply, map_smul, map_add, map_sub,
            LinearMap.smul_apply, smul_add, smul_sub] }

@[simp] theorem literalObII_apply {R : Type u} {G : Type v} {H : Type w} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H] {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH) (n : ℕ)
    (𝔗 : ℕ → H →ₗ[R] G) (u v w : H) :
    literalObII act n 𝔗 u v w =
      ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p ↦ 1 ≤ p.1),
        ∑ q ∈ (Finset.antidiagonal p.2).filter (fun q ↦ 1 ≤ q.1 ∧ 1 ≤ q.2),
          (LYG.triple (𝔗 p.1 u) (𝔗 q.1 v) (𝔗 q.2 w) -
            𝔗 p.1 (act.derivOp (𝔗 q.1 u) (𝔗 q.2 v) w +
              act.theta (𝔗 q.1 v) (𝔗 q.2 w) u - act.theta (𝔗 q.1 u) (𝔗 q.2 w) v)) := by
  simp [literalObII]

/-- Three-dimensional Lie triple system over `ℚ` with `⟪x, y, z⟫ = (x₀ y₁ - x₁ y₀) z₁ e₂`. -/
def obstructionLTS3LY : LieYamaguti.Algebra ℚ (Fin 3 → ℚ) :=
  LieYamaguti.Algebra.ofLieTripleSystem (asymPlaneTrilin 0) (isLieTripleSystem_asymPlane 0)

@[simp] private theorem obstructionLTS3LY_bracket (x y : Fin 3 → ℚ) :
    obstructionLTS3LY.bracket x y = 0 := by
  rw [obstructionLTS3LY, LieYamaguti.Algebra.ofLieTripleSystem_bracket_apply]

@[simp] private theorem obstructionLTS3LY_triple (x y z : Fin 3 → ℚ) (i : Fin 3) :
    obstructionLTS3LY.triple x y z i =
      if i = 2 then (x 0 * y 1 - x 1 * y 0) * z 1 else 0 := by
  rw [obstructionLTS3LY, LieYamaguti.Algebra.ofLieTripleSystem_triple_apply]; rfl

/-- Base weight-`1` relative Rota–Baxter operator `u ↦ (u₀, 0, 0)` into `Fin 3 → ℚ`. -/
def obsT0 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun u i := if i = 0 then u 0 else 0
  map_add' _ _ := funext fun _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp]
theorem obsT0_apply (u : Fin 2 → ℚ) (i : Fin 3) : obsT0 u i = if i = 0 then u 0 else 0 := by rfl

/-- First-order deformation term `u ↦ (0, u₁, 0)` from `ℚ²` to `Fin 3 → ℚ`. -/
def obsT1 : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun u i := if i = 1 then u 1 else 0
  map_add' _ _ := funext fun _ ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

@[simp]
theorem obsT1_apply (u : Fin 2 → ℚ) (i : Fin 3) : obsT1 u i = if i = 1 then u 1 else 0 := by rfl

/-- Order-`1` deformation coefficient sequence `𝔗₀ = obsT0`, `𝔗₁ = obsT1`, `𝔗_{k+2} = 0`. -/
def obsDeformSeq : ℕ → ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
  | 0 => obsT0 | 1 => obsT1 | _ + 2 => 0

/-- `obsT0` is a weight-`1` relative Rota–Baxter operator for the trivial action. -/
theorem rboObsT0 :
    LieYamaguti.IsRelativeRotaBaxterOp
      (zeroAction obstructionLTS3LY (LieYamaguti.Algebra.trivial ℚ (Fin 2 → ℚ))) 1 obsT0 := by
  rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
  refine ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ funext fun _ ↦ by simp⟩

private theorem sum_antidiag_three_eq {M : Type*} [AddCommMonoid M] (s : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.antidiagonal s, (∑ q ∈ Finset.antidiagonal p.2, f p.1 q.1 q.2) =
      ∑ p ∈ (Finset.range (s + 1) ×ˢ Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter
        (fun t ↦ t.1 + t.2.1 + t.2.2 = s), f p.1 p.2.1 p.2.2 := by
  rw [Finset.sum_sigma' (Finset.antidiagonal s) (fun p ↦ Finset.antidiagonal p.2)
    (fun p q ↦ f p.1 q.1 q.2)]
  refine Finset.sum_bij (fun p _ ↦ (p.1.1, p.2.1, p.2.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩⟩, ?_⟩ <;>
      dsimp only at h ⊢ <;> omega
  · rintro ⟨⟨a₁, bc₁⟩, ⟨b₁, c₁⟩⟩ h₁ ⟨⟨a₂, bc₂⟩, ⟨b₂, c₂⟩⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h₁ h₂; dsimp only at h₁ h₂ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    have hbc : bc₁ = bc₂ := by omega
    subst hbc; rfl
  · rintro ⟨a, b, c⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    exact ⟨⟨(a, b + c), (b, c)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_antidiagonal.mpr (by dsimp only; omega), Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩

/-- **Erratum 7** (`main.tex:1250–1257`, `Ob_II^T` index range): at order `n = 1`,
`(Ob_I^T, Ob_II^T)` with `i, j, k ≥ 1` vanishes identically (hence is `0` in `H_T^2`) on an
order-`1` deformation over `ℚ` that admits no order-`2` extension. -/
theorem erratum_literal_obstruction_vanishes_on_unextendable_order_one :
    let H_ly := LieYamaguti.Algebra.trivial ℚ (Fin 2 → ℚ)
    let act := zeroAction obstructionLTS3LY H_ly
    let hT0 : LieYamaguti.IsRelativeRotaBaxterOp act 1 obsT0 := rboObsT0
    let rep := zeroActionInducedRep obstructionLTS3LY H_ly
      LieYamaguti.Algebra.isAbelian_trivial obsT0 hT0
    LieYamaguti.IsRelativeRotaBaxterOp act 1 obsT0 ∧
      isOrderNDeformation act obsT0 1 obsDeformSeq ∧
      literalObI act 1 obsDeformSeq = 0 ∧
      literalObII act 1 obsDeformSeq = 0 ∧
      rep.mkCohomology 2 ⟨0, Submodule.zero_mem _⟩ = 0 ∧
      ¬ isExtendableDeformation act obsT0 1 obsDeformSeq := by
  intro H_ly act hT0 rep
  have hord1 : isOrderNDeformation act obsT0 1 obsDeformSeq := by
    refine ⟨rfl, fun s hs u v ↦ ?_, fun s hs u v w ↦ ?_⟩
    · simp [act, H_ly]
    · simp only [act, H_ly, zeroAction_derivOp, zeroAction_theta, LinearMap.zero_apply,
        add_zero, sub_zero, map_zero, LieYamaguti.Algebra.trivial_triple_apply]
      rw [sum_antidiag_three_eq s (fun i j k ↦ obstructionLTS3LY.triple
        (obsDeformSeq i u) (obsDeformSeq j v) (obsDeformSeq k w))]
      ext i; interval_cases s
      · simp [Finset.sum_filter, obsDeformSeq]
      · simp [Finset.sum_filter, Finset.sum_product, Finset.sum_range_succ, obsDeformSeq]
  have hobI : literalObI act 1 obsDeformSeq = 0 := by ext u v; simp [act]
  have hobII : literalObII act 1 obsDeformSeq = 0 := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rw [literalObII_apply]; change _ = (0 : Fin 3 → ℚ)
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.filter_eq_empty_iff.mpr fun q hq ⟨hq1, hq2⟩ ↦ by
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have := (Finset.mem_filter.mp hp).2
      have := Finset.mem_antidiagonal.mp hq; omega, Finset.sum_empty]
  have hnotext : ¬ isExtendableDeformation act obsT0 1 obsDeformSeq := by
    rintro ⟨𝔗', hagree, ⟨_, _, htr⟩⟩
    let u1 : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
    let u2 : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
    have h2 := htr 2 (le_refl 2) u1 u2 u2
    simp only [act, H_ly, zeroAction_derivOp, zeroAction_theta, LinearMap.zero_apply,
      add_zero, sub_zero, map_zero, LieYamaguti.Algebra.trivial_triple_apply] at h2
    rw [sum_antidiag_three_eq 2 (fun i j k ↦ obstructionLTS3LY.triple
      (𝔗' i u1) (𝔗' j u2) (𝔗' k u2))] at h2
    have hval := congrArg (fun x : Fin 3 → ℚ ↦ x 2) h2
    simp only [Finset.sum_apply, Finset.sum_filter, Finset.sum_product, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, hagree 0 (by decide), hagree 1 (by decide),
      Pi.zero_apply] at hval
    simp [obsDeformSeq, u1, u2] at hval
  exact ⟨hT0, hord1, hobI, hobII, map_zero _, hnotext⟩

end HigherOrderObstructionErratum

end Papers.arxiv_2304_06324
