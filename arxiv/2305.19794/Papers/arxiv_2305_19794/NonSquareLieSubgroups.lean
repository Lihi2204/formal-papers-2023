module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794,
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ImmersedSubgroup
public import Papers.arxiv_2305_19794.GeneralLinearAlgebra
public import Papers.arxiv_2305_19794.NonSquareGL
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Lie Algebra and Connected Lie Subgroups of GL(m × n, ℝ)

Formalizes Section 9.3 and the connected subgroup theory of Section 9.4 (compiled
`DKSTP-2.tex` lines 2585–2696, including Figure `Fig. 9.1`) of Daizhan Cheng, *From DK-STP to
Non-square General Linear Algebras and General Linear Groups*, `arXiv:2305.19794v2`, under standard
Lean axioms.

## Main declarations

* `NonSquareGL.groupLieAlgebraEquiv`, `NonSquareGL.lieAlgebraEquiv`,
  `NonSquareGL.lieExp_eq_Exp`, `NonSquareGL.closure_range_Exp_eq_top`,
  `NonSquareGL.mfderiv_coord_mulInvariantVectorField`, `mlieBracket_leftDkAffineVF`:
  identification of the Lie algebra of `\mathrm{GL}(m \times n, \mathbb{R})` with
  `\mathfrak{gl}(m \times n, \mathbb{R})`, exponential correspondence, and the chart
  vector-field Lie bracket formula (`\label{t9.11}`, `(9.110)`–`(9.120)`).
* `NonSquareGL.immersedSubgroup`, `NonSquareGL.exists_immersedSubgroupData`,
  `NonSquareGL.immersedSubgroup_fig9_1`, `NonSquareGL.kronIdHom`,
  `NonSquareGL.kronIdImmersedData`, `not_lcm_dvd_both_of_ne`,
  `cor_9_13_lcm_erratum_witness`: connected immersed Lie subgroup
  correspondence (`\label{t9.12}`, `Fig. 9.1`), repaired Kronecker-identity subgroup theorem for
  `s \mid \gcd(m, n)`, and `lcm` erratum disproofs.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix
open scoped ContDiff Manifold Topology

/-! ### 1. Lie algebra of `NonSquareGL m n` (`t9.11`, `(9.110)`–`(9.120)`) -/

section LieAlgebraCorrespondence

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

/-- Real linear equivalence between `GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)`
and `NonSquareLieAlgebra m n ℝ`. -/
def NonSquareGL.tangentEquivLinear {m n : ℕ} :
    GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n) ≃ₗ[ℝ]
      NonSquareLieAlgebra m n ℝ where
  toFun v := ⟨Matrix.of fun i j ↦ (v : Fin m → Fin n → ℝ) i j⟩
  invFun A := (fun i j ↦ A.toMatrix i j :
    GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n))
  left_inv _ := rfl
  right_inv _ := NonSquareLieAlgebra.ext (Matrix.ext fun _ _ ↦ rfl)
  map_add' _ _ := NonSquareLieAlgebra.ext (Matrix.ext fun _ _ ↦ rfl)
  map_smul' _ _ := NonSquareLieAlgebra.ext (Matrix.ext fun _ _ ↦ rfl)

@[simp, grind =] theorem NonSquareGL.toMatrix_tangentEquivLinear {m n : ℕ}
    (v : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    (NonSquareGL.tangentEquivLinear v).toMatrix =
      Matrix.of (v : Fin m → Fin n → ℝ) := by rfl

@[simp, grind =] theorem NonSquareGL.tangentEquivLinear_symm_apply {m n : ℕ}
    (A : NonSquareLieAlgebra m n ℝ) :
    (NonSquareGL.tangentEquivLinear.symm A : Fin m → Fin n → ℝ) =
      fun i j ↦ A.toMatrix i j := by rfl

/-- One-parameter subgroup `t ↦ \mathrm{Exp}(t A)` in `NonSquareGL m n`. -/
noncomputable def NonSquareGL.expOneParamHom {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousMonoidHom (Multiplicative ℝ) (NonSquareGL m n) where
  toFun t := NonSquareGL.Exp (Multiplicative.toAdd t • A)
  map_one' := by simp
  map_mul' s t := by
    change NonSquareGL.Exp ((Multiplicative.toAdd s + Multiplicative.toAdd t) • A) =
      NonSquareGL.Exp (Multiplicative.toAdd s • A) * NonSquareGL.Exp (Multiplicative.toAdd t • A)
    exact NonSquareGL.Exp_add_smul A _ _
  continuous_toFun := by
    have hlin : Continuous fun t : Multiplicative ℝ ↦
        (fun i j ↦ (Multiplicative.toAdd t • A) i j) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      change Continuous fun t : Multiplicative ℝ ↦ Multiplicative.toAdd t * A i j
      exact continuous_toAdd.mul continuous_const
    have hfun : (fun t : Multiplicative ℝ ↦ NonSquareGL.Exp (Multiplicative.toAdd t • A)) =
        (fun M : Fin m → Fin n → ℝ ↦ NonSquareGL.Exp (Matrix.of M)) ∘
          (fun t : Multiplicative ℝ ↦ fun i j ↦ (Multiplicative.toAdd t • A) i j) := by
      funext t
      have hm : Matrix.of (fun i j ↦ (Multiplicative.toAdd t • A) i j) =
          Multiplicative.toAdd t • A := Matrix.ext fun _ _ ↦ rfl
      rw [Function.comp_apply, hm]
    rw [hfun]
    exact (NonSquareGL.contMDiff_Exp m n).continuous.comp hlin

@[simp, grind =] theorem NonSquareGL.expOneParamHom_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    NonSquareGL.expOneParamHom A (Multiplicative.ofAdd t) =
      NonSquareGL.Exp (t • A) := by rfl

theorem NonSquareGL.mulInvariantExp_eq_Exp {m n : ℕ}
    (v : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) v =
      NonSquareGL.Exp (Matrix.of (v : Fin m → Fin n → ℝ)) := by
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of (v : Fin m → Fin n → ℝ)
  obtain ⟨w, hw, _⟩ := existsUnique_eq_mulInvariantOneParameterSubgroup
    (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (NonSquareGL.expOneParamHom A)
  have hcur : ∀ t : ℝ, NonSquareGL.Exp (t • A) =
      mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (t • w) := by
    intro t
    have h := congrFun (congrArg DFunLike.coe hw) (Multiplicative.ofAdd t)
    rw [NonSquareGL.expOneParamHom_apply, mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul]
      at h
    exact h
  have hd_lhs : HasDerivAt (fun t : ℝ ↦
      (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (t • w)).coord) (v : Fin m → Fin n → ℝ) 0 := by
    have hfun : (fun t : ℝ ↦
        (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
          (t • w)).coord) = fun t : ℝ ↦ (NonSquareGL.Exp (t • A)).coord :=
      funext fun t ↦ congrArg NonSquareGL.coord (hcur t).symm
    rw [hfun]
    have hv : (fun i j ↦ A i j) = (v : Fin m → Fin n → ℝ) := rfl
    rw [← hv]
    exact NonSquareGL.hasDerivAt_coord_Exp_smul_zero A
  have hd_rhs : HasDerivAt (fun t : ℝ ↦
      (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (t • w)).coord) (w : Fin m → Fin n → ℝ) 0 :=
    (NonSquareGL.hasMFDerivAt_coord
      (1 : NonSquareGL m n)).hasDerivAt_comp_mulInvariantExp_smul_zero w
  have hvw : (v : Fin m → Fin n → ℝ) = w := hd_lhs.unique hd_rhs
  have h1 := hcur 1
  rw [one_smul, one_smul, ← hvw] at h1
  exact h1.symm

theorem NonSquareGL.Exp_eq_mulInvariantExp {m n : ℕ} (A : NonSquareLieAlgebra m n ℝ) :
    NonSquareGL.Exp A.toMatrix =
      mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (NonSquareGL.tangentEquivLinear.symm A) := by
  rw [NonSquareGL.mulInvariantExp_eq_Exp]
  have hm : Matrix.of ((NonSquareGL.tangentEquivLinear.symm A :
      GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) : Fin m → Fin n → ℝ) =
      A.toMatrix :=
    Matrix.ext fun i j ↦ congrFun (congrFun (NonSquareGL.tangentEquivLinear_symm_apply A) i) j
  rw [hm]

private noncomputable def NonSquareGL.conjCLM {m n : ℕ} (g : NonSquareGL m n) :
    (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z i j ↦ (((1 + sqRestrict g.coordMatrix) * Matrix.of Z *
        (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) : Matrix (Fin m) (Fin n) ℝ) i j)
      map_add' := fun X Y ↦ by
        ext i j
        have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
        simp only [Pi.add_apply, h, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        ring
      map_smul' := fun c X ↦ by
        ext i j
        have h : Matrix.of (c • X) = c • Matrix.of X := rfl
        rw [h, Matrix.mul_smul, Matrix.smul_mul]; rfl }

/-- Explicit matrix formula for the adjoint representation `tangentAd` on `NonSquareGL m n`. -/
theorem NonSquareGL.tangentAd_apply {m n : ℕ} (g : NonSquareGL m n)
    (Y : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    (NonSquareGL.tangentEquivLinear (TauCeti.Lie.tangentAd
        (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).toMatrix =
      (1 + sqRestrict g.coordMatrix) * (NonSquareGL.tangentEquivLinear Y).toMatrix *
        (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) := by
  let A : Matrix (Fin m) (Fin n) ℝ := (NonSquareGL.tangentEquivLinear Y).toMatrix
  have hcurve : ∀ t : ℝ,
      (NonSquareGL.conjCLM g) (NonSquareGL.Exp (t • A)).coord =
        (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
          (t • TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).coord := by
    intro t
    have hsmul : NonSquareGL.Exp (t • A) =
        mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (t • Y) := by
      have hA : t • A = (t • NonSquareGL.tangentEquivLinear Y).toMatrix := rfl
      rw [hA, NonSquareGL.Exp_eq_mulInvariantExp, map_smul, LinearEquiv.symm_apply_apply]
    have hconj := TauCeti.Lie.conj_mulInvariantExp
      (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) g (t • Y)
    rw [map_smul] at hconj
    rw [← hconj, ← hsmul]
    ext i j
    have hmat : Matrix.of (NonSquareGL.Exp (t • A)).coord = (NonSquareGL.Exp (t • A)).coordMatrix :=
      Matrix.ext fun r c ↦ NonSquareGL.coord_apply _ r c
    have hm := congrFun (congrFun (NonSquareGL.conj_coordMatrix g (NonSquareGL.Exp (t • A))) i) j
    change (((1 + sqRestrict g.coordMatrix) * Matrix.of (NonSquareGL.Exp (t • A)).coord *
      (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) : Matrix (Fin m) (Fin n) ℝ) i j) =
      (g * NonSquareGL.Exp (t • A) * g⁻¹).coord i j
    rw [hmat, ← hm, NonSquareGL.coord_apply]
  have hd_lhs : HasDerivAt
      (fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (t • TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).coord)
      ((NonSquareGL.conjCLM g) (fun i j ↦ A i j)) 0 := by
    have hfun : (fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
        (G := NonSquareGL m n)
        (t • TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).coord) =
        fun t : ℝ ↦ (NonSquareGL.conjCLM g) (NonSquareGL.Exp (t • A)).coord :=
      funext fun t ↦ (hcurve t).symm
    rw [hfun]
    exact (NonSquareGL.conjCLM g).hasFDerivAt.comp_hasDerivAt 0
      (NonSquareGL.hasDerivAt_coord_Exp_smul_zero A)
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
        (G := NonSquareGL m n)
        (t • TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).coord)
      (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y) 0 := by
    let Z : NonSquareLieAlgebra m n ℝ :=
      NonSquareGL.tangentEquivLinear (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)
    have heq : (fun t : ℝ ↦ (NonSquareGL.Exp (t • Z.toMatrix)).coord) =
        fun t : ℝ ↦ (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
          (G := NonSquareGL m n)
          (t • TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) g Y)).coord := by
      funext t
      have hsm : t • Z.toMatrix = (t • Z).toMatrix := rfl
      rw [hsm, NonSquareGL.Exp_eq_mulInvariantExp, map_smul, LinearEquiv.symm_apply_apply]
    have h1 := NonSquareGL.hasDerivAt_coord_Exp_smul_zero Z.toMatrix
    rw [heq] at h1
    exact h1
  have heq := hd_lhs.unique hd_rhs
  ext i j
  have hij := congrFun (congrFun heq i) j
  have hA : Matrix.of (fun r c ↦ A r c) = A := Matrix.ext fun _ _ ↦ rfl
  change _ = ((1 + sqRestrict g.coordMatrix) * A *
    (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) : Matrix (Fin m) (Fin n) ℝ) i j
  rw [← hA]
  exact hij.symm

private lemma hasDerivAt_leftOneAddSqExp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i k : Fin m) :
    HasDerivAt (fun t : ℝ ↦ ((1 + sqRestrict (circleExp (t • A)) : Matrix (Fin m) (Fin m) ℝ) i k))
      (sqRestrict A i k) 0 := by
  let L : (Fin m → Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ sqRestrict (Matrix.of Z) i k
      map_add' := fun X Y ↦ by
        have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
        rw [h, sqRestrict_add, Matrix.add_apply]
      map_smul' := fun c X ↦ by
        have h : Matrix.of (c • X) = c • Matrix.of X := rfl
        rw [h, sqRestrict_smul, Matrix.smul_apply, smul_eq_mul]; rfl }
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_circleExp_smul_zero A)
  have hd_add := (hasDerivAt_const 0 ((1 : Matrix (Fin m) (Fin m) ℝ) i k)).add hd
  have hfun : ((fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i k) +
      (L ∘ fun t r c ↦ circleExp (t • A) r c)) =
      fun t : ℝ ↦ ((1 + sqRestrict (circleExp (t • A)) : Matrix (Fin m) (Fin m) ℝ) i k) := by
    funext t
    have hm : Matrix.of (fun r c ↦ circleExp (t • A) r c) = circleExp (t • A) :=
      Matrix.ext fun _ _ ↦ rfl
    simp only [Pi.add_apply, Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hm, Matrix.add_apply]
  have hzero : 0 + L (fun r c ↦ A r c) = sqRestrict A i k := by
    have hm : Matrix.of (fun r c ↦ A r c) = A := Matrix.ext fun _ _ ↦ rfl
    rw [zero_add]
    change sqRestrict (Matrix.of fun r c ↦ A r c) i k = sqRestrict A i k
    rw [hm]
  rw [hfun, hzero] at hd_add
  exact hd_add

private lemma hasDerivAt_rightOneAddBridgeExpNeg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l j : Fin n) :
    HasDerivAt (fun t : ℝ ↦
        ((1 + bridgeLeft n m ℝ * circleExp ((-t) • A) : Matrix (Fin n) (Fin n) ℝ) l j))
      (-(bridgeLeft n m ℝ * A) l j) 0 := by
  let L : (Fin m → Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ (bridgeLeft n m ℝ * Matrix.of Z) l j
      map_add' := fun X Y ↦ by
        have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
        rw [h, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun c X ↦ by
        have h : Matrix.of (c • X) = c • Matrix.of X := rfl
        rw [h, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; rfl }
  have hexp : HasDerivAt (fun t : ℝ ↦ fun r c ↦ circleExp ((-t) • A) r c)
      (fun r c ↦ (-A) r c) 0 := by
    have hfun : (fun t : ℝ ↦ fun r c ↦ circleExp ((-t) • A) r c) =
        fun t r c ↦ circleExp (t • (-A)) r c := by
      funext t; simp only [neg_smul, smul_neg]
    rw [hfun]
    exact hasDerivAt_circleExp_smul_zero (-A)
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 hexp
  have hd_add := (hasDerivAt_const 0 ((1 : Matrix (Fin n) (Fin n) ℝ) l j)).add hd
  have hfun : ((fun _ : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) l j) +
      (L ∘ fun t r c ↦ circleExp ((-t) • A) r c)) =
      fun t : ℝ ↦
        ((1 + bridgeLeft n m ℝ * circleExp ((-t) • A) : Matrix (Fin n) (Fin n) ℝ) l j) := by
    funext t
    have hm : Matrix.of (fun r c ↦ circleExp ((-t) • A) r c) = circleExp ((-t) • A) :=
      Matrix.ext fun _ _ ↦ rfl
    simp only [Pi.add_apply, Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, hm, Matrix.add_apply]
  have hzero : 0 + L (fun r c ↦ (-A) r c) = -(bridgeLeft n m ℝ * A) l j := by
    have hm : Matrix.of (fun r c ↦ (-A) r c) = -A := Matrix.ext fun _ _ ↦ rfl
    rw [zero_add]
    change (bridgeLeft n m ℝ * Matrix.of fun r c ↦ (-A) r c) l j = -(bridgeLeft n m ℝ * A) l j
    rw [hm, Matrix.mul_neg, Matrix.neg_apply]
  rw [hfun, hzero] at hd_add
  exact hd_add

theorem NonSquareGL.tangentEquivLinear_lie {m n : ℕ}
    (X Y : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    NonSquareGL.tangentEquivLinear ⁅X, Y⁆ =
      ⁅NonSquareGL.tangentEquivLinear X, NonSquareGL.tangentEquivLinear Y⁆ := by
  have hd_tau := TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero
    (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) X Y
  let A : Matrix (Fin m) (Fin n) ℝ := (NonSquareGL.tangentEquivLinear X).toMatrix
  let B : Matrix (Fin m) (Fin n) ℝ := (NonSquareGL.tangentEquivLinear Y).toMatrix
  have hcurve_eq : ∀ t : ℝ, ∀ i j,
      ((TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
        (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
          (G := NonSquareGL m n) (t • X)) Y :
          GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
        Fin m → Fin n → ℝ) i j =
      (((1 + sqRestrict (circleExp (t • A))) * B *
        (1 + bridgeLeft n m ℝ * circleExp ((-t) • A)) : Matrix (Fin m) (Fin n) ℝ) i j) := by
    intro t i j
    have hexp : mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
        (G := NonSquareGL m n) (t • X) = NonSquareGL.Exp (t • A) := by
      rw [NonSquareGL.mulInvariantExp_eq_Exp]
      rfl
    have hinv : (NonSquareGL.Exp (t • A))⁻¹ = NonSquareGL.Exp ((-t) • A) := by
      rw [← NonSquareGL.Exp_neg, neg_smul]
    have hsq : (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (t • X)).coordMatrix = circleExp (t • A) := by
      rw [hexp, NonSquareGL.coordMatrix_Exp]
    have hsq_inv : (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        (t • X))⁻¹.coordMatrix = circleExp ((-t) • A) := by
      rw [hexp, hinv, NonSquareGL.coordMatrix_Exp]
    have ht := NonSquareGL.tangentAd_apply
      (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (t • X)) Y
    have ht_ij := congrFun (congrFun ht i) j
    rw [NonSquareGL.toMatrix_tangentEquivLinear, hsq, hsq_inv] at ht_ij
    exact ht_ij
  apply NonSquareLieAlgebra.ext
  ext i j
  let proj : (Fin m → Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin n → ℝ) i)
  have hd_lhs : HasDerivAt
      (fun t : ℝ ↦ (((1 + sqRestrict (circleExp (t • A))) * B *
        (1 + bridgeLeft n m ℝ * circleExp ((-t) • A)) : Matrix (Fin m) (Fin n) ℝ) i j))
      ((⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) i j) 0 := by
    have hd1 := proj.hasFDerivAt.comp_hasDerivAt 0 hd_tau
    rw [LieAlgebra.ad_apply] at hd1
    have hfun : (proj ∘ fun t : ℝ ↦
        TauCeti.Lie.tangentAd (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
          (mulInvariantExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (t • X)) Y) =
        fun t : ℝ ↦ (((1 + sqRestrict (circleExp (t • A))) * B *
          (1 + bridgeLeft n m ℝ * circleExp ((-t) • A)) : Matrix (Fin m) (Fin n) ℝ) i j) :=
      funext fun t ↦ hcurve_eq t i j
    rw [hfun] at hd1
    exact hd1
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ (((1 + sqRestrict (circleExp (t • A))) * B *
        (1 + bridgeLeft n m ℝ * circleExp ((-t) • A)) : Matrix (Fin m) (Fin n) ℝ) i j))
      ((dkStp A B - dkStp B A) i j) 0 := by
    have hsum : (fun t : ℝ ↦ (((1 + sqRestrict (circleExp (t • A))) * B *
        (1 + bridgeLeft n m ℝ * circleExp ((-t) • A)) : Matrix (Fin m) (Fin n) ℝ) i j)) =
        fun t : ℝ ↦ ∑ k : Fin m, ∑ l : Fin n,
          (((1 + sqRestrict (circleExp (t • A)) : Matrix (Fin m) (Fin m) ℝ) i k) * B k l) *
            ((1 + bridgeLeft n m ℝ * circleExp ((-t) • A) : Matrix (Fin n) (Fin n) ℝ) l j) := by
      ext t
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    have hd_kl : ∀ k : Fin m, ∀ l : Fin n, HasDerivAt
        (fun t : ℝ ↦
          (((1 + sqRestrict (circleExp (t • A)) : Matrix (Fin m) (Fin m) ℝ) i k) * B k l) *
            ((1 + bridgeLeft n m ℝ * circleExp ((-t) • A) : Matrix (Fin n) (Fin n) ℝ) l j))
        ((sqRestrict A i k * B k l) * (1 : Matrix (Fin n) (Fin n) ℝ) l j +
          ((1 : Matrix (Fin m) (Fin m) ℝ) i k * B k l) * (-(bridgeLeft n m ℝ * A) l j)) 0 := by
      intro k l
      have hL := (hasDerivAt_leftOneAddSqExp A i k).mul_const (B k l)
      have hR := hasDerivAt_rightOneAddBridgeExpNeg A l j
      have hm := hL.mul hR
      have hz1 : ((1 + sqRestrict (circleExp ((0 : ℝ) • A)) : Matrix (Fin m) (Fin m) ℝ) i k) *
          B k l = (1 : Matrix (Fin m) (Fin m) ℝ) i k * B k l := by
        simp [circleExp_zero, sqRestrict_zero]
      have hz2 : ((1 + bridgeLeft n m ℝ * circleExp ((-0 : ℝ) • A) :
          Matrix (Fin n) (Fin n) ℝ) l j) = (1 : Matrix (Fin n) (Fin n) ℝ) l j := by
        simp [circleExp_zero]
      rw [hz1, hz2] at hm
      exact hm
    have hd_all := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ hd_kl k l
    refine hd_all.congr_deriv ?_
    simp only [dkStp_eq_mul_bridgeLeft_mul, sqRestrict_def, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    rw [neg_inj, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hres := hd_lhs.unique hd_rhs
  change (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) i j =
    (dkStp A B - dkStp B A) i j at hres
  rw [NonSquareGL.toMatrix_tangentEquivLinear]
  change (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) i j =
    (dkStp A B - dkStp B A) i j
  exact hres

/-- Lie algebra isomorphism
`GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n) ≃ₗ⁅ℝ⁆ \gl(m \times n, \mathbb{R})`. -/
noncomputable def NonSquareGL.groupLieAlgebraEquiv (m n : ℕ) :
    GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n) ≃ₗ⁅ℝ⁆
      NonSquareLieAlgebra m n ℝ where
  __ := NonSquareGL.tangentEquivLinear
  map_lie' := NonSquareGL.tangentEquivLinear_lie _ _

@[simp, grind =] theorem NonSquareGL.groupLieAlgebraEquiv_apply (m n : ℕ)
    (v : GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    NonSquareGL.groupLieAlgebraEquiv m n v = NonSquareGL.tangentEquivLinear v := by rfl

@[simp, grind =] theorem NonSquareGL.groupLieAlgebraEquiv_symm_apply (m n : ℕ)
    (A : NonSquareLieAlgebra m n ℝ) :
    (NonSquareGL.groupLieAlgebraEquiv m n).symm A = NonSquareGL.tangentEquivLinear.symm A := by
  apply (NonSquareGL.groupLieAlgebraEquiv m n).injective
  rw [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, NonSquareGL.groupLieAlgebraEquiv_apply,
    LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem NonSquareGL.groupLieAlgebraEquiv_toLinearEquiv (m n : ℕ) :
    (NonSquareGL.groupLieAlgebraEquiv m n).toLinearEquiv = NonSquareGL.tangentEquivLinear := by
  ext v i j; rfl

/-- Theorem `\label{t9.11}` (`(9.110)`): the Lie algebra of `\mathrm{GL}(m \times n, \mathbb{R})`
is canonically isomorphic to `\gl(m \times n, \mathbb{R})`. -/
noncomputable def NonSquareGL.lieAlgebraEquiv (m n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n) ≃ₗ⁅ℝ⁆
      NonSquareLieAlgebra m n ℝ :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
      (G := NonSquareGL m n)
      (ContMDiffMul.isInteriorPoint (n := ∞) (by simp) 1)).trans
    (NonSquareGL.groupLieAlgebraEquiv m n)

theorem NonSquareGL.lieExp_eq_Exp {m n : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :
    lieExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) X =
      NonSquareGL.Exp (NonSquareGL.lieAlgebraEquiv m n X).toMatrix := by
  rw [lieExp_eq_mulInvariantExp, NonSquareGL.mulInvariantExp_eq_Exp]
  congr 1
  ext i j
  rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (n := ∞) (by simp) 1)]
  rfl

theorem NonSquareGL.Exp_eq_lieExp {m n : ℕ} (A : NonSquareLieAlgebra m n ℝ) :
    NonSquareGL.Exp A.toMatrix =
      lieExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
        ((NonSquareGL.lieAlgebraEquiv m n).symm A) := by
  rw [NonSquareGL.lieExp_eq_Exp, LieEquiv.apply_symm_apply]

theorem NonSquareGL.closure_range_Exp_eq_top (m n : ℕ) :
    Subgroup.closure (Set.range (NonSquareGL.Exp (m := m) (n := n))) = ⊤ := by
  have hgen := TauCeti.closure_range_lieExp_eq_top
    (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n)
  have hrange : Set.range (lieExp (I := 𝓘(ℝ, Fin m → Fin n → ℝ))
      (G := NonSquareGL m n)) = Set.range (NonSquareGL.Exp (m := m) (n := n)) := by
    ext g
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨(NonSquareGL.lieAlgebraEquiv m n X).toMatrix, (NonSquareGL.lieExp_eq_Exp X).symm⟩
    · rintro ⟨A, rfl⟩
      exact ⟨(NonSquareGL.lieAlgebraEquiv m n).symm ⟨A⟩,
        (NonSquareGL.Exp_eq_lieExp ⟨A⟩).symm⟩
  rwa [← hrange]

section VectorFieldBracket9120

/-- Linear coordinate vector field `x ↦ x ⋉ A` on `Fin m → Fin n → ℝ` (`(9.120)`). -/
noncomputable def leftDkLinearCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i j ↦ dkStp (Matrix.of x) A i j
      map_add' := fun x y ↦ by
        ext i j
        have h : Matrix.of (x + y) = Matrix.of x + Matrix.of y := rfl
        rw [h, dkStp_add_left, Matrix.add_apply]; rfl
      map_smul' := fun c x ↦ by
        ext i j
        have h : Matrix.of (c • x) = c • Matrix.of x := rfl
        rw [h, smul_dkStp, Matrix.smul_apply, smul_eq_mul]; rfl }

/-- Affine chart left-invariant vector field `(L_x)_*(A) = A + x ⋉ A` (`(9.120)`). -/
def leftDkAffineVF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j ↦ (A + dkStp (Matrix.of x) A) i j

/-- Chart pushforward of a left-invariant vector field on `NonSquareGL m n` equals
`leftDkAffineVF A.toMatrix x.coord` (`DKSTP-2.tex:2591–2595`). -/
theorem NonSquareGL.mfderiv_coord_mulInvariantVectorField {m n : ℕ}
    (A : NonSquareLieAlgebra m n ℝ) (x : NonSquareGL m n) :
    mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) x
      (mulInvariantVectorField ((NonSquareGL.groupLieAlgebraEquiv m n).symm A) x) =
      leftDkAffineVF A.toMatrix x.coord := by
  let L : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ) +
      LinearMap.toContinuousLinearMap
        { toFun := fun z i j ↦ dkStp x.coordMatrix (Matrix.of z) i j
          map_add' := fun u v ↦ by
            ext i j
            have h : Matrix.of (u + v) = Matrix.of u + Matrix.of v := rfl
            rw [h, dkStp_add_right, Matrix.add_apply]; rfl
          map_smul' := fun c u ↦ by
            ext i j
            have h : Matrix.of (c • u) = c • Matrix.of u := rfl
            rw [h, dkStp_smul, Matrix.smul_apply, smul_eq_mul]; rfl }
  have hmul : (fun y : NonSquareGL m n ↦ (x * y).coord) =
      (fun z ↦ x.coord + L z) ∘ (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) := by
    ext y i j
    simp [L, circleMul_def, NonSquareGL.coord_apply, add_assoc]
  have hmd_L : HasMFDerivAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun z ↦ x.coord + L z) (1 : NonSquareGL m n).coord L := by
    have hf : HasFDerivAt (fun z ↦ x.coord + L z) L (1 : NonSquareGL m n).coord := by
      convert (hasFDerivAt_const x.coord (1 : NonSquareGL m n).coord).add L.hasFDerivAt using 1
      simp
    exact hf.hasMFDerivAt
  have h1 : mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y : NonSquareGL m n ↦ (x * y).coord) 1 =
      L.comp (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) := by
    have h := (hmd_L.comp 1 (NonSquareGL.hasMFDerivAt_coord 1)).mfderiv
    rw [← hmul] at h
    exact h
  have hdiff_mul : MDifferentiableAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y : NonSquareGL m n ↦ x * y) 1 :=
    ((contMDiff_const (c := x)).mul contMDiff_id :
      ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ _).mdifferentiable
      (by simp) 1
  have h2 : mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y : NonSquareGL m n ↦ (x * y).coord) 1 =
      (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)).comp
        (mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
          (fun y : NonSquareGL m n ↦ x * y) 1) :=
    ((NonSquareGL.hasMFDerivAt_coord (x * 1)).comp 1 hdiff_mul.hasMFDerivAt).mfderiv
  have hv := congrArg (fun f ↦ f ((NonSquareGL.groupLieAlgebraEquiv m n).symm A))
    (h2.symm.trans h1)
  rw [GroupLieAlgebra.mulInvariantVectorField_apply, (NonSquareGL.hasMFDerivAt_coord x).mfderiv]
  funext i j
  have hv_ij := congrFun (congrFun hv i) j
  change ((mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y : NonSquareGL m n ↦ x * y) 1)
      ((NonSquareGL.groupLieAlgebraEquiv m n).symm A)) i j =
    L ((NonSquareGL.groupLieAlgebraEquiv m n).symm A) i j at hv_ij
  change ((mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y : NonSquareGL m n ↦ x * y) 1)
      ((NonSquareGL.groupLieAlgebraEquiv m n).symm A)) i j =
    leftDkAffineVF A.toMatrix x.coord i j
  rw [hv_ij]
  rw [NonSquareGL.groupLieAlgebraEquiv_symm_apply]
  have hmx : Matrix.of x.coord = x.coordMatrix := Matrix.ext fun i j ↦ x.coord_apply i j
  simp [L, leftDkAffineVF, hmx]

/-- Exact coordinate Lie bracket `(9.120)`:
`[(L_x)_* A, (L_x)_* B]_F = (L_x)_* [A, B]_{\ttimes}`. -/
theorem mlieBracket_leftDkAffineVF {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → Fin n → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin m → Fin n → ℝ)
        (leftDkAffineVF A) (leftDkAffineVF B) x =
      leftDkAffineVF (dkStp A B - dkStp B A) x := by
  have hbr : VectorField.mlieBracket 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y ↦ (leftDkAffineVF A y : TangentSpace 𝓘(ℝ, Fin m → Fin n → ℝ) y))
      (fun y ↦ (leftDkAffineVF B y : TangentSpace 𝓘(ℝ, Fin m → Fin n → ℝ) y)) =
      VectorField.lieBracket ℝ (leftDkAffineVF A) (leftDkAffineVF B) :=
    VectorField.mlieBracket_eq_lieBracket
  change VectorField.mlieBracket 𝓘(ℝ, Fin m → Fin n → ℝ)
      (fun y ↦ (leftDkAffineVF A y : TangentSpace 𝓘(ℝ, Fin m → Fin n → ℝ) y))
      (fun y ↦ (leftDkAffineVF B y : TangentSpace 𝓘(ℝ, Fin m → Fin n → ℝ) y)) x = _
  rw [hbr, VectorField.lieBracket]
  have hfA : HasFDerivAt (leftDkAffineVF A) (leftDkLinearCLM A) x := by
    have hfun : leftDkAffineVF A = fun y ↦ (fun i j ↦ A i j) + leftDkLinearCLM A y := by
      ext y i j; rfl
    rw [hfun]
    convert (hasFDerivAt_const (fun i j ↦ A i j) x).add (leftDkLinearCLM A).hasFDerivAt using 1
    simp
  have hfB : HasFDerivAt (leftDkAffineVF B) (leftDkLinearCLM B) x := by
    have hfun : leftDkAffineVF B = fun y ↦ (fun i j ↦ B i j) + leftDkLinearCLM B y := by
      ext y i j; rfl
    rw [hfun]
    convert (hasFDerivAt_const (fun i j ↦ B i j) x).add (leftDkLinearCLM B).hasFDerivAt using 1
    simp
  rw [hfB.fderiv, hfA.fderiv]
  funext i j
  have h1 : Matrix.of (leftDkAffineVF A x) = A + dkStp (Matrix.of x) A :=
    Matrix.ext fun _ _ ↦ rfl
  have h2 : Matrix.of (leftDkAffineVF B x) = B + dkStp (Matrix.of x) B :=
    Matrix.ext fun _ _ ↦ rfl
  simp only [Pi.sub_apply, leftDkLinearCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, h1, h2, dkStp_add_left, sub_eq_add_neg, dkStp_add_right,
    dkStp_neg_right, dkStp_assoc, leftDkAffineVF, Matrix.add_apply, Matrix.neg_apply]
  ring

/-- Column-stacked commutator verification (`DKSTP-2.tex:2616–2633`) via
`VectorField.mlieBracket_continuousLinearMap_model_space` and `colStackEquiv_mul_right`. -/
theorem colStack_mlieBracket_leftDkLinear {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → Fin n → ℝ) :
    colStackEquiv m n ℝ (Matrix.of
      (VectorField.mlieBracket 𝓘(ℝ, Fin m → Fin n → ℝ)
        (fun y ↦ leftDkLinearCLM A y) (fun y ↦ leftDkLinearCLM B y) x)) =
      kroneckerReindex
          ((Bᵀ * bridgeLeft m n ℝ) * (Aᵀ * bridgeLeft m n ℝ) -
            (Aᵀ * bridgeLeft m n ℝ) * (Bᵀ * bridgeLeft m n ℝ))
          (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        colStackEquiv m n ℝ (Matrix.of x) := by
  rw [VectorField.mlieBracket_continuousLinearMap_model_space]
  have hmat : Matrix.of (leftDkLinearCLM B (leftDkLinearCLM A x) -
      leftDkLinearCLM A (leftDkLinearCLM B x)) =
      Matrix.of x * ((bridgeLeft n m ℝ * A) * (bridgeLeft n m ℝ * B)) -
        Matrix.of x * ((bridgeLeft n m ℝ * B) * (bridgeLeft n m ℝ * A)) := by
    ext i j
    change dkStp (Matrix.of (fun r c ↦ dkStp (Matrix.of x) A r c)) B i j -
        dkStp (Matrix.of (fun r c ↦ dkStp (Matrix.of x) B r c)) A i j = _
    have hxA : Matrix.of (fun r c ↦ dkStp (Matrix.of x) A r c) = dkStp (Matrix.of x) A := rfl
    have hxB : Matrix.of (fun r c ↦ dkStp (Matrix.of x) B r c) = dkStp (Matrix.of x) B := rfl
    rw [hxA, hxB, dkStp_eq_mul_bridgeLeft_mul, dkStp_eq_mul_bridgeLeft_mul,
      dkStp_eq_mul_bridgeLeft_mul, dkStp_eq_mul_bridgeLeft_mul]
    simp only [Matrix.mul_assoc, Matrix.sub_apply]
  rw [hmat, map_sub, colStackEquiv_mul_right, colStackEquiv_mul_right, ← Matrix.sub_mulVec]
  simp only [Matrix.transpose_mul, transpose_bridgeLeft]
  congr 1
  ext i j
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.sub_apply, kroneckerReindex_apply_finProdFinEquiv]
  ring

end VectorFieldBracket9120

end LieAlgebraCorrespondence

/-! ### 2. Connected Lie subgroups (`t9.12`, `Fig. 9.1`) and `c9.13` + erratum -/

section SubgroupsAndCor913

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold
  TauCeti.Lie.ImmersedLieSubgroupData.group
  TauCeti.Lie.ImmersedLieSubgroupData.topologicalSpace
  TauCeti.Lie.ImmersedLieSubgroupData.normedAddCommGroup
  TauCeti.Lie.ImmersedLieSubgroupData.normedSpace
  TauCeti.Lie.ImmersedLieSubgroupData.finiteDimensional
  TauCeti.Lie.ImmersedLieSubgroupData.modelTopology
  TauCeti.Lie.ImmersedLieSubgroupData.chartedSpace
  TauCeti.Lie.ImmersedLieSubgroupData.lieGroup
  TauCeti.Lie.ImmersedLieSubgroupData.connectedSpace

/-- Transport a Lie subalgebra of `\gl(m \times n, \mathbb{R})` to a Lie subalgebra of
left-invariant derivations on `NonSquareGL m n`. -/
noncomputable def NonSquareGL.liftSubalgebra {m n : ℕ}
    (h : LieSubalgebra ℝ (NonSquareLieAlgebra m n ℝ)) :
    LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) :=
  h.map (NonSquareGL.lieAlgebraEquiv m n).symm.toLieHom

/-- The unique connected immersed Lie subgroup of `\mathrm{GL}(m \times n, \mathbb{R})`
integrating `h \le \gl(m \times n, \mathbb{R})`. -/
noncomputable def NonSquareGL.immersedSubgroup {m n : ℕ}
    (h : LieSubalgebra ℝ (NonSquareLieAlgebra m n ℝ)) : Subgroup (NonSquareGL m n) :=
  (NonSquareGL.liftSubalgebra h).immersedSubgroup (I := 𝓘(ℝ, Fin m → Fin n → ℝ))

/-- Canonical immersed Lie subgroup presentation of `NonSquareGL.immersedSubgroup h`. -/
noncomputable def NonSquareGL.immersedLieSubgroupData {m n : ℕ}
    (h : LieSubalgebra ℝ (NonSquareLieAlgebra m n ℝ)) :
    TauCeti.Lie.ImmersedLieSubgroupData 𝓘(ℝ, Fin m → Fin n → ℝ)
      (NonSquareGL.immersedSubgroup h) :=
  (NonSquareGL.liftSubalgebra h).immersedLieSubgroupData (I := 𝓘(ℝ, Fin m → Fin n → ℝ))

/-- Theorem `\label{t9.12}` for `\mathrm{GL}(m \times n, \mathbb{R})`: existence and uniqueness of
the connected immersed Lie subgroup `H \le \mathrm{GL}(m \times n, \mathbb{R})` integrating
`h \le \gl(m \times n, \mathbb{R})`. -/
theorem NonSquareGL.exists_immersedSubgroupData {m n : ℕ}
    (h : LieSubalgebra ℝ (NonSquareLieAlgebra m n ℝ)) :
    ∃ (K : Subgroup (NonSquareGL m n))
      (d : TauCeti.Lie.ImmersedLieSubgroupData 𝓘(ℝ, Fin m → Fin n → ℝ) K),
      d.lieMapToHom.range = NonSquareGL.liftSubalgebra h ∧
      ∀ {L : Subgroup (NonSquareGL m n)}
        (e : TauCeti.Lie.ImmersedLieSubgroupData 𝓘(ℝ, Fin m → Fin n → ℝ) L),
        e.lieMapToHom.range = NonSquareGL.liftSubalgebra h → L = K := by
  refine ⟨NonSquareGL.immersedSubgroup h, NonSquareGL.immersedLieSubgroupData h,
    (NonSquareGL.liftSubalgebra h).range_lieMapToHom_immersedLieSubgroupData
      (I := 𝓘(ℝ, Fin m → Fin n → ℝ)), ?_⟩
  intro L e he
  exact e.eq_of_range_lieMapToHom_eq (NonSquareGL.immersedLieSubgroupData h)
    (he.trans ((NonSquareGL.liftSubalgebra h).range_lieMapToHom_immersedLieSubgroupData
      (I := 𝓘(ℝ, Fin m → Fin n → ℝ))).symm)

/-- Commutative exponential square `Fig. 9.1` for
`h \le \gl(m \times n, \mathbb{R})`. -/
theorem NonSquareGL.immersedSubgroup_fig9_1 {m n : ℕ}
    (h : LieSubalgebra ℝ (NonSquareLieAlgebra m n ℝ)) {A : NonSquareLieAlgebra m n ℝ}
    (hA : A ∈ h)
    (X : LeftInvariantDerivation (NonSquareGL.immersedLieSubgroupData h).I'
      (NonSquareGL.immersedLieSubgroupData h).X)
    (hX : (NonSquareGL.immersedLieSubgroupData h).lieMapToHom X =
      (NonSquareGL.lieAlgebraEquiv m n).symm A) :
    let _ : T2Space (NonSquareGL.immersedLieSubgroupData h).X :=
      (NonSquareGL.immersedLieSubgroupData h).I'.t2Space_of_lieGroup ∞
    NonSquareGL.Exp A.toMatrix ∈ NonSquareGL.immersedSubgroup h ∧
      (NonSquareGL.immersedLieSubgroupData h).toHom (lieExp X) =
        NonSquareGL.Exp A.toMatrix := by
  let _ : T2Space (NonSquareGL.immersedLieSubgroupData h).X :=
    (NonSquareGL.immersedLieSubgroupData h).I'.t2Space_of_lieGroup ∞
  have hmem : (NonSquareGL.lieAlgebraEquiv m n).symm A ∈ NonSquareGL.liftSubalgebra h :=
    ⟨A, hA, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [NonSquareGL.immersedSubgroup, NonSquareGL.Exp_eq_lieExp] using
      (NonSquareGL.liftSubalgebra h).lieExp_mem_immersedSubgroup
        (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) hmem
  · let d := NonSquareGL.immersedLieSubgroupData h
    have ht : d.toHom (lieExp X) = lieExp (d.lieMapToHom X) := by
      simp [TauCeti.Lie.ImmersedLieSubgroupData.lieMapToHom_apply]
    rw [ht, hX, ← NonSquareGL.Exp_eq_lieExp]

/-- Erratum disproof for `\label{c9.13}` (`DKSTP-2.tex:2692`): whenever `m ≠ n` with `0 < m, n`,
`k = \mathrm{lcm}(m, n)` fails to divide both `m` and `n`, so `m/k` and `n/k` are not both exact
quotients supporting
`I_k \otimes \gl((m/k) \times (n/k), \mathbb{R}) \le \gl(m \times n, \mathbb{R})`. -/
theorem not_lcm_dvd_both_of_ne {m n : ℕ} (hmn : m ≠ n) (hm : 0 < m) (hn : 0 < n) :
    ¬ (Nat.lcm m n ∣ m ∧ Nat.lcm m n ∣ n) := by
  intro ⟨h1, h2⟩
  have hle1 : Nat.lcm m n ≤ m := Nat.le_of_dvd hm h1
  have hle2 : Nat.lcm m n ≤ n := Nat.le_of_dvd hn h2
  have hm_le : m ≤ Nat.lcm m n := Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_left m n)
  have hn_le : n ≤ Nat.lcm m n := Nat.le_of_dvd (Nat.lcm_pos hm hn) (Nat.dvd_lcm_right m n)
  exact hmn (le_antisymm (hm_le.trans hle2) (hn_le.trans hle1))

/-- Dimension-cast group isomorphism `NonSquareGL m n ≃* NonSquareGL m' n'` along `m = m'`,
`n = n'`. -/
noncomputable def NonSquareGL.congr {m n m' n' : ℕ} (hm : m = m') (hn : n = n') :
    NonSquareGL m n ≃* NonSquareGL m' n' where
  toFun g := ⟨Matrix.reindex (finCongr hm) (finCongr hn) g.coordMatrix, by
    subst hm hn; simpa using g.det_pos⟩
  invFun g := ⟨Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) g.coordMatrix, by
    subst hm hn; simpa using g.det_pos⟩
  left_inv g := by subst hm hn; ext i j; simp
  right_inv g := by subst hm hn; ext i j; simp
  map_mul' g h := by subst hm hn; ext i j; simp

@[simp, grind =] theorem NonSquareGL.coordMatrix_congr {m n m' n' : ℕ}
    (hm : m = m') (hn : n = n') (g : NonSquareGL m n) :
    (NonSquareGL.congr hm hn g).coordMatrix =
      Matrix.reindex (finCongr hm) (finCongr hn) g.coordMatrix := by rfl

private lemma NonSquareGL.contMDiff_congr {m n m' n' : ℕ} (hm : m = m') (hn : n = n') :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m' → Fin n' → ℝ) ∞
      (NonSquareGL.congr hm hn) := by
  apply ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m' n')
  let L : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m' → Fin n' → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A i j ↦ A ((finCongr hm).symm i) ((finCongr hn).symm j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomp : (NonSquareGL.coord : NonSquareGL m' n' → Fin m' → Fin n' → ℝ) ∘
      (NonSquareGL.congr hm hn) = L ∘ NonSquareGL.coord := by
    ext g i j
    simp [L, NonSquareGL.coord_apply]
  rw [hcomp]
  exact L.contMDiff.comp (NonSquareGL.contMDiff_coord m n)

private lemma kroneckerReindex_one_add {s a : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin a) (Fin a) R) :
    1 + kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) M =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (1 + M) := by
  ext i j
  obtain ⟨⟨u₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.add_apply, Matrix.one_apply, kroneckerReindex_apply_finProdFinEquiv,
    finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hu : u₁ = u₂ <;> by_cases hr : r₁ = r₂ <;> simp [hu, hr]

private lemma sqRestrict_kroneckerReindex_one {s a b : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin a) (Fin b) R) :
    sqRestrict (kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) B) =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (sqRestrict B) := by
  rw [sqRestrict_def, bridgeLeft_mul_left, Matrix.mul_kroneckerReindex_one, sqRestrict_def]

/-- Kronecker-identity embedding `B ↦ I_s \otimes B` on `NonSquareGL` for uncast dimensions. -/
noncomputable def NonSquareGL.kronIdRawHom (s a b : ℕ) :
    NonSquareGL a b →* NonSquareGL (s * a) (s * b) where
  toFun g := ⟨kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) g.coordMatrix, by
    rw [sqRestrict_kroneckerReindex_one, kroneckerReindex_one_add, Matrix.det_kroneckerReindex,
      Matrix.det_one, one_pow, one_mul]
    exact pow_pos g.det_pos s⟩
  map_one' := by
    apply NonSquareGL.ext; ext i j
    simp [kroneckerReindex_apply]
  map_mul' g h := by
    apply NonSquareGL.ext
    change kroneckerReindex 1 (circleMul g.coordMatrix h.coordMatrix) =
      circleMul (kroneckerReindex 1 g.coordMatrix) (kroneckerReindex 1 h.coordMatrix)
    rw [circleMul_def, circleMul_def, dkStp_eq_sqRestrict_mul, dkStp_eq_sqRestrict_mul,
      sqRestrict_kroneckerReindex_one, Matrix.mul_kroneckerReindex_one]
    ext i j
    simp [Matrix.add_apply, kroneckerReindex_apply, mul_add]

@[simp, grind =] theorem NonSquareGL.coordMatrix_kronIdRawHom (s a b : ℕ) (g : NonSquareGL a b) :
    (NonSquareGL.kronIdRawHom s a b g).coordMatrix =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) g.coordMatrix := by rfl

private lemma NonSquareGL.kronIdRawHom_injective (s a b : ℕ) [NeZero s] :
    Function.Injective (NonSquareGL.kronIdRawHom s a b) := by
  intro g h hgh
  apply NonSquareGL.ext; ext i j
  have hij := congrFun (congrFun (congrArg NonSquareGL.coordMatrix hgh)
    (finProdFinEquiv (0, i))) (finProdFinEquiv (0, j))
  rw [NonSquareGL.coordMatrix_kronIdRawHom, NonSquareGL.coordMatrix_kronIdRawHom,
    kroneckerReindex_apply_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv] at hij
  simpa using hij

private noncomputable def kronIdCLM (s a b : ℕ) :
    (Fin a → Fin b → ℝ) →L[ℝ] (Fin (s * a) → Fin (s * b) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j ↦ kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) (Matrix.of A) i j
      map_add' := fun X Y ↦ by
        ext i j
        have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
        rw [Pi.add_apply, Pi.add_apply, h, kroneckerReindex_apply, kroneckerReindex_apply,
          kroneckerReindex_apply, Matrix.add_apply]
        ring
      map_smul' := fun c X ↦ by
        ext i j
        have h : Matrix.of (c • X) = c • Matrix.of X := rfl
        rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, h,
          kroneckerReindex_apply, kroneckerReindex_apply, Matrix.smul_apply, smul_eq_mul]
        ring }

private lemma NonSquareGL.contMDiff_kronIdRawHom (s a b : ℕ) :
    ContMDiff 𝓘(ℝ, Fin a → Fin b → ℝ) 𝓘(ℝ, Fin (s * a) → Fin (s * b) → ℝ) ∞
      (NonSquareGL.kronIdRawHom s a b) := by
  apply ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord (s * a) (s * b))
  have hcomp : (NonSquareGL.coord : NonSquareGL (s * a) (s * b) →
      Fin (s * a) → Fin (s * b) → ℝ) ∘ (NonSquareGL.kronIdRawHom s a b) =
      kronIdCLM s a b ∘ NonSquareGL.coord := by
    ext g i j
    have hmat : Matrix.of g.coord = g.coordMatrix :=
      Matrix.ext fun r c ↦ NonSquareGL.coord_apply g r c
    rw [Function.comp_apply, Function.comp_apply, NonSquareGL.coord_apply,
      NonSquareGL.coordMatrix_kronIdRawHom]
    change _ = kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) (Matrix.of g.coord) i j
    rw [hmat]
  rw [hcomp]
  exact (kronIdCLM s a b).contMDiff.comp (NonSquareGL.contMDiff_coord a b)

/-- Kronecker-identity group homomorphism `\mathrm{GL}((m/s) \times (n/s), \mathbb{R}) \to*
\mathrm{GL}(m \times n, \mathbb{R})` when `s \mid m` and `s \mid n` (`\label{c9.13}` repaired). -/
noncomputable def NonSquareGL.kronIdHom {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n) :
    NonSquareGL (m / s) (n / s) →* NonSquareGL m n :=
  (NonSquareGL.congr (Nat.mul_div_cancel' hm) (Nat.mul_div_cancel' hn)).toMonoidHom.comp
    (NonSquareGL.kronIdRawHom s (m / s) (n / s))

@[simp, grind =] theorem NonSquareGL.coordMatrix_kronIdHom {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (g : NonSquareGL (m / s) (n / s)) :
    (NonSquareGL.kronIdHom hm hn g).coordMatrix =
      Matrix.reindex (finCongr (Nat.mul_div_cancel' hm)) (finCongr (Nat.mul_div_cancel' hn))
        (kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) g.coordMatrix) := by rfl

theorem NonSquareGL.kronIdHom_injective {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) : Function.Injective (NonSquareGL.kronIdHom hm hn) :=
  (NonSquareGL.congr _ _).injective.comp (NonSquareGL.kronIdRawHom_injective s _ _)

/-- Smooth Lie group homomorphism realizing `NonSquareGL.kronIdHom`. -/
noncomputable def NonSquareGL.kronIdMorphism {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n) :
    ContMDiffMonoidMorphism 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (NonSquareGL (m / s) (n / s)) (NonSquareGL m n) where
  toFun := NonSquareGL.kronIdHom hm hn
  map_one' := (NonSquareGL.kronIdHom hm hn).map_one
  map_mul' := (NonSquareGL.kronIdHom hm hn).map_mul
  contMDiff_toFun :=
    (NonSquareGL.contMDiff_congr _ _).comp (NonSquareGL.contMDiff_kronIdRawHom _ _ _)

private lemma NonSquareGL.isImmersion_kronIdHom {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) :
    Manifold.IsImmersion 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (NonSquareGL.kronIdHom hm hn) := by
  have hm_congr := (NonSquareGL.contMDiff_congr (Nat.mul_div_cancel' hm)
    (Nat.mul_div_cancel' hn)).comp (NonSquareGL.contMDiff_kronIdRawHom s (m / s) (n / s))
  refine ContMDiff.isImmersion_of_injective_mfderiv hm_congr
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) fun x ↦ ?_
  let L : (Fin (m / s) → Fin (n / s) → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A i j ↦ kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) (Matrix.of A)
          ((finCongr (Nat.mul_div_cancel' hm)).symm i)
          ((finCongr (Nat.mul_div_cancel' hn)).symm j)
        map_add' := fun X Y ↦ by
          ext i j
          have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
          rw [Pi.add_apply, Pi.add_apply, h, kroneckerReindex_apply, kroneckerReindex_apply,
            kroneckerReindex_apply, Matrix.add_apply]
          ring
        map_smul' := fun c X ↦ by
          ext i j
          have h : Matrix.of (c • X) = c • Matrix.of X := rfl
          rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, h,
            kroneckerReindex_apply, kroneckerReindex_apply, Matrix.smul_apply, smul_eq_mul]
          ring }
  have hcomp : (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘
      (NonSquareGL.kronIdHom hm hn) = L ∘ NonSquareGL.coord := by
    ext g i j
    have hmat : Matrix.of g.coord = g.coordMatrix :=
      Matrix.ext fun r c ↦ NonSquareGL.coord_apply g r c
    rw [Function.comp_apply, Function.comp_apply, NonSquareGL.coord_apply,
      NonSquareGL.coordMatrix_kronIdHom, Matrix.reindex_apply, Matrix.submatrix_apply]
    change _ = kroneckerReindex (1 : Matrix (Fin s) (Fin s) ℝ) (Matrix.of g.coord)
      ((finCongr (Nat.mul_div_cancel' hm)).symm i)
      ((finCongr (Nat.mul_div_cancel' hn)).symm j)
    rw [hmat]
  have hmd1 : HasMFDerivAt 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      𝓘(ℝ, Fin m → Fin n → ℝ)
      ((NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘
        NonSquareGL.kronIdHom hm hn) x
      ((ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)).comp
        (mfderiv 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
          (NonSquareGL.kronIdHom hm hn) x)) := by
    have hdc : HasMFDerivAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
        (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ)
        (NonSquareGL.kronIdHom hm hn x)
        (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) :=
      NonSquareGL.hasMFDerivAt_coord _
    have hdf : HasMFDerivAt 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
        𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL.kronIdHom hm hn) x _ :=
      (hm_congr.mdifferentiable (by simp) x).hasMFDerivAt
    exact hdc.comp x hdf
  have hmd2 : HasMFDerivAt 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      𝓘(ℝ, Fin m → Fin n → ℝ)
      (L ∘ (NonSquareGL.coord : NonSquareGL (m / s) (n / s) →
        Fin (m / s) → Fin (n / s) → ℝ)) x
      (L.comp (ContinuousLinearMap.id ℝ (Fin (m / s) → Fin (n / s) → ℝ))) :=
    (L.hasFDerivAt (x := x.coord)).hasMFDerivAt.comp x (NonSquareGL.hasMFDerivAt_coord x)
  have h1 := hmd1.mfderiv
  have h2 := hmd2.mfderiv
  rw [hcomp] at h1
  have hmf : ∀ u : Fin (m / s) → Fin (n / s) → ℝ,
      (mfderiv 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
        (NonSquareGL.kronIdHom hm hn) x :
        (Fin (m / s) → Fin (n / s) → ℝ) →L[ℝ] (Fin m → Fin n → ℝ)) u = L u := by
    intro u
    have h12 : (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ) ∘SL
        mfderiv 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
          (NonSquareGL.kronIdHom hm hn) x) u =
        (L ∘SL ContinuousLinearMap.id ℝ (Fin (m / s) → Fin (n / s) → ℝ)) u :=
      congrArg (fun f ↦ f u) (h1.symm.trans h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h12
    exact h12
  intro u v huv
  funext i j
  have huv' : L u = L v := by
    rw [← hmf u, ← hmf v, huv]
  have hij := congrFun (congrFun huv'
    (finCongr (Nat.mul_div_cancel' hm) (finProdFinEquiv (0, i))))
    (finCongr (Nat.mul_div_cancel' hn) (finProdFinEquiv (0, j)))
  change L u (finCongr (Nat.mul_div_cancel' hm) (finProdFinEquiv (0, i)))
      (finCongr (Nat.mul_div_cancel' hn) (finProdFinEquiv (0, j))) =
    L v (finCongr (Nat.mul_div_cancel' hm) (finProdFinEquiv (0, i)))
      (finCongr (Nat.mul_div_cancel' hn) (finProdFinEquiv (0, j))) at hij
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_eq,
    one_mul] at hij
  exact hij

/-- Immersed Lie subgroup presentation of `\mathrm{kronIdHom}.range` inside
`\mathrm{GL}(m \times n, \mathbb{R})` when `s \neq 0`, `s \mid m`, `s \mid n`
(`\label{c9.13}` repaired). -/
noncomputable def NonSquareGL.kronIdImmersedData {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) :
    TauCeti.Lie.ImmersedLieSubgroupData 𝓘(ℝ, Fin m → Fin n → ℝ)
      (NonSquareGL.kronIdHom hm hn).range where
  X := NonSquareGL (m / s) (n / s)
  E' := Fin (m / s) → Fin (n / s) → ℝ
  H' := Fin (m / s) → Fin (n / s) → ℝ
  I' := 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
  toHom := NonSquareGL.kronIdHom hm hn
  injective := NonSquareGL.kronIdHom_injective hm hn
  range_eq := rfl
  isImmersion := NonSquareGL.isImmersion_kronIdHom hm hn

theorem NonSquareGL.kronIdHom_Exp {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n)
    (B : NonSquareLieAlgebra (m / s) (n / s) ℝ) :
    NonSquareGL.kronIdHom hm hn (NonSquareGL.Exp B.toMatrix) =
      NonSquareGL.Exp ((NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm)
        (Nat.mul_div_cancel' hn) (kronIdLieHom ℝ s (m / s) (n / s) B)).toMatrix) := by
  let L : NonSquareLieAlgebra (m / s) (n / s) ℝ →ₗ⁅ℝ⁆ NonSquareLieAlgebra m n ℝ :=
    (NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm)
      (Nat.mul_div_cancel' hn)).toLieHom.comp (kronIdLieHom ℝ s (m / s) (n / s))
  let φ := NonSquareGL.kronIdMorphism hm hn
  have hmap : ∀ X : LeftInvariantDerivation 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      (NonSquareGL (m / s) (n / s)),
      NonSquareGL.lieAlgebraEquiv m n (lieMap φ X) =
        L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X) := by
    intro X
    apply NonSquareLieAlgebra.ext; ext i j
    let hG1 := ContMDiffMul.isInteriorPoint
      (I := 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)) (G := NonSquareGL (m / s) (n / s))
      (n := ∞) (by simp) 1
    let hG2 := ContMDiffMul.isInteriorPoint
      (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (n := ∞) (by simp) 1
    have hlie := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap φ X
    have hderiv : ∀ Y : NonSquareLieAlgebra (m / s) (n / s) ℝ,
        mfderiv 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
          φ 1 ((NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm Y) =
        ((NonSquareGL.groupLieAlgebraEquiv m n).symm (L Y) :
          GroupLieAlgebra 𝓘(ℝ, Fin m → Fin n → ℝ) (NonSquareGL m n)) := by
      intro Y
      have h1 : HasDerivAt (fun t : ℝ ↦ (φ (NonSquareGL.Exp (t • Y.toMatrix))).coord)
          ((NonSquareGL.groupLieAlgebraEquiv m n).symm (L Y) : Fin m → Fin n → ℝ) 0 := by
        let Mlin : (Fin (m / s) → Fin (n / s) → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun A r c ↦ (L ⟨Matrix.of A⟩).toMatrix r c
              map_add' := fun U V ↦ by
                ext r c
                have h : (⟨Matrix.of (U + V)⟩ : NonSquareLieAlgebra (m / s) (n / s) ℝ) =
                    ⟨Matrix.of U⟩ + ⟨Matrix.of V⟩ := rfl
                rw [h, map_add]; rfl
              map_smul' := fun c U ↦ by
                ext r c'
                have h : (⟨Matrix.of (c • U)⟩ : NonSquareLieAlgebra (m / s) (n / s) ℝ) =
                    c • ⟨Matrix.of U⟩ := rfl
                rw [h, map_smul]; rfl }
        have hcomp_t : (fun t : ℝ ↦ (φ (NonSquareGL.Exp (t • Y.toMatrix))).coord) =
            fun t : ℝ ↦ Mlin (NonSquareGL.Exp (t • Y.toMatrix)).coord := by
          ext t r c
          have hmat : Matrix.of (NonSquareGL.Exp (t • Y.toMatrix)).coord =
              circleExp (t • Y.toMatrix) :=
            Matrix.ext fun a b ↦ by
              rw [Matrix.of_apply, NonSquareGL.coord_apply, NonSquareGL.coordMatrix_Exp]
          have hφ : (φ (NonSquareGL.Exp (t • Y.toMatrix))).coordMatrix =
              (NonSquareGL.kronIdHom hm hn (NonSquareGL.Exp (t • Y.toMatrix))).coordMatrix := rfl
          rw [NonSquareGL.coord_apply, hφ, NonSquareGL.coordMatrix_kronIdHom,
            NonSquareGL.coordMatrix_Exp]
          change _ = (L ⟨Matrix.of (NonSquareGL.Exp (t • Y.toMatrix)).coord⟩).toMatrix r c
          rw [hmat]
          simp [L, Matrix.reindex_apply]
        rw [hcomp_t]
        have hd := Mlin.hasFDerivAt.comp_hasDerivAt 0
          (NonSquareGL.hasDerivAt_coord_Exp_smul_zero Y.toMatrix)
        refine hd.congr_deriv ?_
        rw [NonSquareGL.groupLieAlgebraEquiv_symm_apply, NonSquareGL.tangentEquivLinear_symm_apply]
        funext r c
        have hmY : (⟨Matrix.of fun a b ↦ Y.toMatrix a b⟩ :
            NonSquareLieAlgebra (m / s) (n / s) ℝ) = Y :=
          NonSquareLieAlgebra.ext (Matrix.ext fun _ _ ↦ rfl)
        change (L ⟨Matrix.of fun a b ↦ Y.toMatrix a b⟩).toMatrix r c = (L Y).toMatrix r c
        rw [hmY]
      have h2 : HasDerivAt (fun t : ℝ ↦ (φ (NonSquareGL.Exp (t • Y.toMatrix))).coord)
          (mfderiv 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
            φ 1 ((NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm Y)) 0 := by
        have hcur : (fun t : ℝ ↦ (φ (NonSquareGL.Exp (t • Y.toMatrix))).coord) =
            fun t : ℝ ↦ ((NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘ φ)
              (mulInvariantExp (I := 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ))
                (G := NonSquareGL (m / s) (n / s))
                (t • (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm Y)) := by
          ext t
          have hexp : NonSquareGL.Exp (t • Y.toMatrix) =
              mulInvariantExp (I := 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ))
                (G := NonSquareGL (m / s) (n / s))
                (t • (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm Y) := by
            rw [NonSquareGL.groupLieAlgebraEquiv_symm_apply, ← map_smul,
              ← NonSquareGL.Exp_eq_mulInvariantExp]
            rfl
          rw [Function.comp_apply, hexp]
        rw [hcur]
        have hdc : HasMFDerivAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
            (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) (φ 1)
            (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) :=
          NonSquareGL.hasMFDerivAt_coord _
        have hdf : HasMFDerivAt 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
            𝓘(ℝ, Fin m → Fin n → ℝ) φ 1 _ :=
          (φ.contMDiff_toFun.mdifferentiable (by simp) 1).hasMFDerivAt
        have hcomp := (hdc.comp 1 hdf).hasDerivAt_comp_mulInvariantExp_smul_zero
          ((NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm Y)
        exact hcomp.congr_deriv (ContinuousLinearMap.id_apply (R₁ := ℝ) _)
      exact h2.unique h1
    change (NonSquareGL.groupLieAlgebraEquiv m n
      (leftInvariantDerivationLieEquivGroupLieAlgebra hG2
        (lieMap φ X))).toMatrix i j =
      (L (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)
        (leftInvariantDerivationLieEquivGroupLieAlgebra hG1 X))).toMatrix i j
    rw [hlie]
    have hY := hderiv (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)
      (leftInvariantDerivationLieEquivGroupLieAlgebra hG1 X))
    have hinv : ((NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm
        (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)
          (leftInvariantDerivationLieEquivGroupLieAlgebra hG1 X))) =
        leftInvariantDerivationLieEquivGroupLieAlgebra hG1 X :=
      (NonSquareGL.groupLieAlgebraEquiv (m / s) (n / s)).symm_apply_apply _
    rw [hinv] at hY
    rw [hY, LieEquiv.apply_symm_apply]
  have hlexp := map_lieExp (φ := φ) ((NonSquareGL.lieAlgebraEquiv (m / s) (n / s)).symm B)
  rw [NonSquareGL.Exp_eq_lieExp B]
  change (φ : NonSquareGL (m / s) (n / s) → NonSquareGL m n)
    (lieExp ((NonSquareGL.lieAlgebraEquiv (m / s) (n / s)).symm B)) = _
  rw [hlexp, NonSquareGL.lieExp_eq_Exp, hmap, LieEquiv.apply_symm_apply]
  rfl

theorem NonSquareGL.range_lieMapToHom_kronIdImmersedData {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) :
    (NonSquareGL.kronIdImmersedData hm hn).lieMapToHom.range =
      NonSquareGL.liftSubalgebra (kronIdSubalgebraOfDvd ℝ hm hn) := by
  let d := NonSquareGL.kronIdImmersedData hm hn
  let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
  let φ := d.toContMDiffMonoidMorphism
  let L : NonSquareLieAlgebra (m / s) (n / s) ℝ →ₗ⁅ℝ⁆ NonSquareLieAlgebra m n ℝ :=
    (NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm)
      (Nat.mul_div_cancel' hn)).toLieHom.comp (kronIdLieHom ℝ s (m / s) (n / s))
  have hL : L.range = kronIdSubalgebraOfDvd ℝ hm hn := by
    ext A
    simp [L, LieHom.mem_range]
  have hφ_apply : ∀ x : NonSquareGL (m / s) (n / s), φ x = NonSquareGL.kronIdHom hm hn x :=
    fun x ↦ d.toContMDiffMonoidMorphism_apply x
  have hmap : ∀ X : LeftInvariantDerivation d.I' d.X,
      NonSquareGL.lieAlgebraEquiv m n (d.lieMapToHom X) =
        L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X) := by
    intro X
    let X₀ : LeftInvariantDerivation 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
        (NonSquareGL (m / s) (n / s)) := X
    rw [TauCeti.Lie.ImmersedLieSubgroupData.lieMapToHom_apply]
    apply NonSquareLieAlgebra.ext; ext i j
    have hcur : ∀ t : ℝ,
        NonSquareGL.Exp (t • (NonSquareGL.lieAlgebraEquiv m n (lieMap φ X)).toMatrix) =
          NonSquareGL.Exp (t • (L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀)).toMatrix) := by
      intro t
      have ht : NonSquareGL.Exp
            (t • (L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀)).toMatrix) =
          φ (NonSquareGL.Exp
            (t • (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀).toMatrix)) := by
        rw [hφ_apply]
        simpa [L, map_smul] using
          (NonSquareGL.kronIdHom_Exp hm hn
            (t • NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀)).symm
      rw [ht]
      have h1 : NonSquareGL.Exp
            (t • (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀).toMatrix) =
          lieExp (I := d.I') (G := d.X) (t • X) := by
        change NonSquareGL.Exp (t • (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀).toMatrix) =
          lieExp (I := 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)) (G := NonSquareGL (m / s) (n / s))
            (t • X₀)
        rw [NonSquareGL.lieExp_eq_Exp, map_smul, NonSquareLieAlgebra.toMatrix_smul]
      rw [h1]
      change _ = (φ : d.X → NonSquareGL m n) (lieExp (I := d.I') (G := d.X) (t • X))
      rw [map_lieExp (φ := φ), map_smul]
      rw [NonSquareGL.lieExp_eq_Exp, map_smul, NonSquareLieAlgebra.toMatrix_smul]
    have hd1 := NonSquareGL.hasDerivAt_coord_Exp_smul_zero
      (NonSquareGL.lieAlgebraEquiv m n (lieMap φ X)).toMatrix
    have hd2 := NonSquareGL.hasDerivAt_coord_Exp_smul_zero
      (L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀)).toMatrix
    have heq_f : (fun t : ℝ ↦ (NonSquareGL.Exp (t •
        (NonSquareGL.lieAlgebraEquiv m n (lieMap φ X)).toMatrix)).coord) =
        fun t : ℝ ↦ (NonSquareGL.Exp (t •
          (L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀)).toMatrix)).coord := by
      funext t; exact congrArg NonSquareGL.coord (hcur t)
    rw [heq_f] at hd1
    exact congrFun (congrFun (hd1.unique hd2) i) j
  ext Y
  rw [LieHom.mem_range, NonSquareGL.liftSubalgebra, LieSubalgebra.mem_map, ← hL]
  constructor
  · rintro ⟨X, rfl⟩
    let X₀ : LeftInvariantDerivation 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
        (NonSquareGL (m / s) (n / s)) := X
    refine ⟨L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀), ⟨_, rfl⟩, ?_⟩
    apply (NonSquareGL.lieAlgebraEquiv m n).injective
    change (NonSquareGL.lieAlgebraEquiv m n)
        ((NonSquareGL.lieAlgebraEquiv m n).symm
          (L (NonSquareGL.lieAlgebraEquiv (m / s) (n / s) X₀))) =
      NonSquareGL.lieAlgebraEquiv m n (d.lieMapToHom X)
    rw [LieEquiv.apply_symm_apply]
    exact (hmap X).symm
  · rintro ⟨_, ⟨B, rfl⟩, rfl⟩
    let X : LeftInvariantDerivation d.I' d.X :=
      (NonSquareGL.lieAlgebraEquiv (m / s) (n / s)).symm B
    refine ⟨X, ?_⟩
    apply (NonSquareGL.lieAlgebraEquiv m n).injective
    change NonSquareGL.lieAlgebraEquiv m n (d.lieMapToHom X) =
      (NonSquareGL.lieAlgebraEquiv m n) ((NonSquareGL.lieAlgebraEquiv m n).symm (L B))
    rw [hmap X, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

/-- Repaired Corollary `\label{c9.13}` (`s \mid \gcd(m, n)`, `s \neq 0`): the image of
`NonSquareGL.kronIdHom hm hn` equals the unique connected immersed Lie subgroup integrating
`kronIdSubalgebraOfDvd ℝ hm hn`, and `NonSquareGL (m / s) (n / s)` is smoothly diffeomorphic and
group-isomorphic onto it. -/
theorem NonSquareGL.kronIdHom_range_eq_immersedSubgroup {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) :
    (NonSquareGL.kronIdHom hm hn).range =
      NonSquareGL.immersedSubgroup (kronIdSubalgebraOfDvd ℝ hm hn) :=
  (NonSquareGL.kronIdImmersedData hm hn).eq_of_range_lieMapToHom_eq
    (NonSquareGL.immersedLieSubgroupData (kronIdSubalgebraOfDvd ℝ hm hn))
    ((NonSquareGL.range_lieMapToHom_kronIdImmersedData hm hn).trans
      ((NonSquareGL.liftSubalgebra
        (kronIdSubalgebraOfDvd ℝ hm hn)).range_lieMapToHom_immersedLieSubgroupData
        (I := 𝓘(ℝ, Fin m → Fin n → ℝ))).symm)

/-- Canonical smooth diffeomorphism (and group isomorphism) from
`\mathrm{GL}((m/s) \times (n/s), \mathbb{R})` onto `NonSquareGL.immersedSubgroup` of
`kronIdSubalgebraOfDvd ℝ hm hn`. -/
noncomputable def NonSquareGL.kronIdDiffeomorphImmersedSubgroup {m n s : ℕ} [NeZero s]
    (hm : s ∣ m) (hn : s ∣ n) :
    Diffeomorph 𝓘(ℝ, Fin (m / s) → Fin (n / s) → ℝ)
      (NonSquareGL.immersedLieSubgroupData (kronIdSubalgebraOfDvd ℝ hm hn)).I'
      (NonSquareGL (m / s) (n / s))
      (NonSquareGL.immersedLieSubgroupData (kronIdSubalgebraOfDvd ℝ hm hn)).X ∞ :=
  (NonSquareGL.kronIdImmersedData hm hn).diffeomorphOfRangeEq
    (NonSquareGL.immersedLieSubgroupData (kronIdSubalgebraOfDvd ℝ hm hn))
    ((NonSquareGL.range_lieMapToHom_kronIdImmersedData hm hn).trans
      ((NonSquareGL.liftSubalgebra
        (kronIdSubalgebraOfDvd ℝ hm hn)).range_lieMapToHom_immersedLieSubgroupData
        (I := 𝓘(ℝ, Fin m → Fin n → ℝ))).symm)

/-- Concrete numerical and subgroup witnesses for `\label{c9.13}`:
`(m, n) = (2, 3)` (`k = 6` divides neither `2` nor `3`) and `(m, n) = (4, 6)` (`s = 4 \mid 12`
fails `4 \mid 6`), while `s = 2 = \gcd(4, 6)` realizes `\mathrm{GL}(2 \times 3, \mathbb{R})`
inside `\mathrm{GL}(4 \times 6, \mathbb{R})` as the connected immersed subgroup integrating
`\mathcal{I}_2`. -/
theorem cor_9_13_lcm_erratum_witness :
    (Nat.lcm 2 3 = 6 ∧ ¬ (Nat.lcm 2 3 ∣ 2) ∧ ¬ (Nat.lcm 2 3 ∣ 3) ∧ Nat.gcd 2 3 = 1) ∧
    (Nat.lcm 4 6 = 12 ∧ (4 ∣ Nat.lcm 4 6) ∧ ¬ (4 ∣ 6) ∧ Nat.gcd 4 6 = 2) ∧
    (NonSquareGL.kronIdHom (by decide : 2 ∣ 4) (by decide : 2 ∣ 6)).range =
      NonSquareGL.immersedSubgroup
        (kronIdSubalgebraOfDvd ℝ (by decide : 2 ∣ 4) (by decide : 2 ∣ 6)) :=
  ⟨by decide, by decide,
    NonSquareGL.kronIdHom_range_eq_immersedSubgroup (by decide : 2 ∣ 4) (by decide : 2 ∣ 6)⟩

end SubgroupsAndCor913

end Papers.arxiv_2305_19794
