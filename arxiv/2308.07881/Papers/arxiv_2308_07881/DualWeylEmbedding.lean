/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Samuel A. Lopes,
   Eduardo M. Mendonça, "Representations of Smith algebras which are free over the Cartan
   subalgebra", arXiv:2308.07881, https://arxiv.org/abs/2308.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.030. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07881.WeylEmbedding

/-!
# Dual Weyl Homomorphism and Dual Exponential Modules for Smith Algebras

Formalization of the Weyl algebra symmetry $\tau$ and dual exponential modules
$\mathcal{E}(p, C, \lambda, X)^\vee$ from Section 3.2 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`). Composing `weylAlgHom` with the inverse Fourier automorphism
`weylTau : WeylAlgebra k Unit ≃ₐ[k] WeylAlgebra k Unit` (`t ↦ ∂`, `∂ ↦ -t`) yields
`dualWeylAlgHom : SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit` and the induced
`SmithAlgebra k g`-module `DualExpModule` on `ExpPoly k p`.

## Main declarations

* `weylTau`, `weylTau_def`, `weylTau_X`, `weylTau_D`, `weylTau_symm_X`, `weylTau_symm_D`,
  `dualWeylTheta`, `dualWeylTheta_def`, `weylTau_weylTheta`, `dualWeylTheta_eq_neg_X_mul_D_add`:
  Weyl symmetry $\tau$ and dual Euler operator $\tilde{\theta} = \tau(\theta) = -\partial t +
  (\lambda + 1)$.
* `dualWeylAlgHom`, `dualWeylAlgHom_def`, `dualWeylAlgHom_h`, `dualWeylAlgHom_cartanHom`,
  `dualWeylAlgHom_x`, `dualWeylAlgHom_y`, `dualWeylAlgHom_casimir`: dual Weyl algebra
  homomorphism $\tilde{\varphi}_{C, \lambda, X} = \tau \circ \varphi_{C, \lambda, X}$.
* `DualExpModule`, `DualExpModule.ofPoly`, `DualExpModule.toPoly`,
  `DualExpModule.instModuleSmith`, `DualExpModule.instModulePolynomial`,
  `DualExpModule.h_smul_ofPoly`, `DualExpModule.x_smul_ofPoly`, `DualExpModule.y_smul_ofPoly`,
  `DualExpModule.casimir_smul`: dual exponential module $\mathcal{E}(p, C, \lambda, X)^\vee$.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Section 3.2 (`\label{SS:sub:exp-rk-1}`, line 463): `weylTau`, `dualWeylTheta`,
  `dualWeylAlgHom`, `DualExpModule`, `DualExpModule.h_smul_ofPoly`, `DualExpModule.x_smul_ofPoly`,
  `DualExpModule.y_smul_ofPoly`, `DualExpModule.casimir_smul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial Algebra PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

/-! ### 1. Weyl symmetry $\tau$ and dual Euler operator $\tilde{\theta}$ -/

section DualWeyl

section TauSymmetry

variable (k : Type*) [Field k]

/-- The automorphism `τ : A₁ ≃ₐ[k] A₁` sending `t ↦ ∂` and `∂ ↦ -t`, defined as
`(WeylAlgebra.fourierAlgEquiv k Unit).symm`. -/
@[expose] def weylTau : WeylAlgebra k Unit ≃ₐ[k] WeylAlgebra k Unit :=
  (WeylAlgebra.fourierAlgEquiv k Unit).symm

/-- Definitional unfolding of `weylTau`. -/
theorem weylTau_def : weylTau k = (WeylAlgebra.fourierAlgEquiv k Unit).symm := rfl
@[simp, grind =] theorem weylTau_X : weylTau k (WeylAlgebra.X k ()) = WeylAlgebra.D k () :=
  WeylAlgebra.fourierAlgEquiv_symm_X ()
@[simp, grind =] theorem weylTau_D : weylTau k (WeylAlgebra.D k ()) = -WeylAlgebra.X k () :=
  WeylAlgebra.fourierAlgEquiv_symm_D ()
@[simp, grind =] theorem weylTau_symm_X :
    (weylTau k).symm (WeylAlgebra.X k ()) = -WeylAlgebra.D k () :=
  WeylAlgebra.fourierAlgEquiv_X ()
@[simp, grind =] theorem weylTau_symm_D :
    (weylTau k).symm (WeylAlgebra.D k ()) = WeylAlgebra.X k () :=
  WeylAlgebra.fourierAlgEquiv_D ()
/-- The dual Euler-shifted element `θ̃ = τ(θ) = -∂ t + (λ + 1)` in `WeylAlgebra k Unit`. -/
@[expose] def dualWeylTheta (lam : k) : WeylAlgebra k Unit :=
  -(WeylAlgebra.D k () * WeylAlgebra.X k ()) + algebraMap k (WeylAlgebra k Unit) (lam + 1)
/-- Definitional unfolding of `dualWeylTheta`. -/
theorem dualWeylTheta_def (lam : k) :
    dualWeylTheta k lam =
      -(WeylAlgebra.D k () * WeylAlgebra.X k ()) + algebraMap k (WeylAlgebra k Unit) (lam + 1) :=
  rfl
@[simp, grind =] theorem weylTau_weylTheta (lam : k) :
    weylTau k (weylTheta k lam) = dualWeylTheta k lam := by
  rw [weylTheta_def, dualWeylTheta_def, map_add, map_mul, weylTau_X, weylTau_D, AlgEquiv.commutes,
    mul_neg]
/-- Normal-ordered form `θ̃ = -t ∂ + λ` of `dualWeylTheta k lam`. -/
theorem dualWeylTheta_eq_neg_X_mul_D_add (lam : k) :
    dualWeylTheta k lam =
      -(WeylAlgebra.X k () * WeylAlgebra.D k ()) + algebraMap k (WeylAlgebra k Unit) lam := by
  rw [dualWeylTheta_def, WeylAlgebra.D_mul_X_self (), map_add, map_one]; abel

end TauSymmetry

/-! ### 2. Dual Weyl homomorphism $\tilde{\varphi}_{C, \lambda, X}$ -/

section DualAlgHom

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C lam : k)
  (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

include hu hg hlam hX

/-- The dual Weyl homomorphism `φ̃_{C, λ, X} = τ ∘ φ_{C, λ, X} : SmithAlgebra k g →ₐ[k] A₁`. -/
@[expose] def dualWeylAlgHom : SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit :=
  (weylTau k).toAlgHom.comp (weylAlgHom hu hg C lam hlam X hX)
/-- Definitional unfolding of `dualWeylAlgHom`. -/
theorem dualWeylAlgHom_def :
    dualWeylAlgHom hu hg C lam hlam X hX =
      (weylTau k).toAlgHom.comp (weylAlgHom hu hg C lam hlam X hX) := rfl
@[simp, grind =] theorem dualWeylAlgHom_h :
    dualWeylAlgHom hu hg C lam hlam X hX (h k g) = dualWeylTheta k lam := by
  rw [dualWeylAlgHom_def, AlgHom.comp_apply, weylAlgHom_h, AlgEquiv.coe_toAlgHom,
    weylTau_weylTheta]
@[simp, grind =] theorem dualWeylAlgHom_cartanHom (f : k[X]) :
    dualWeylAlgHom hu hg C lam hlam X hX (cartanHom k g f) =
      Polynomial.aeval (dualWeylTheta k lam) f := by
  rw [cartanHom_def, ← Polynomial.aeval_algHom_apply, dualWeylAlgHom_h]
@[simp, grind =] theorem dualWeylAlgHom_x :
    dualWeylAlgHom hu hg C lam hlam X hX (x k g) =
      -(Polynomial.aeval (dualWeylTheta k lam) (weylQ X) * WeylAlgebra.X k ()) := by
  rw [dualWeylAlgHom_def, AlgHom.comp_apply, weylAlgHom_x_eq_mul_D, map_mul,
    ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, weylTau_weylTheta, weylTau_D, mul_neg]
@[simp, grind =] theorem dualWeylAlgHom_y :
    dualWeylAlgHom hu hg C lam hlam X hX (y k g) =
      Polynomial.aeval (dualWeylTheta k lam) (weylP u C lam X) * WeylAlgebra.D k () := by
  rw [dualWeylAlgHom_def, AlgHom.comp_apply, weylAlgHom_y_eq_mul_X, map_mul,
    ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom, weylTau_weylTheta, weylTau_X]
/-- `dualWeylAlgHom` maps the Casimir element `casimir k g u` to the scalar `C`. -/
@[simp, grind =] theorem dualWeylAlgHom_casimir :
    dualWeylAlgHom hu hg C lam hlam X hX (casimir k g u) =
      algebraMap k (WeylAlgebra k Unit) C := by
  rw [dualWeylAlgHom_def, AlgHom.comp_apply, weylAlgHom_casimir, AlgHom.commutes]

end DualAlgHom

/-! ### 3. Dual exponential modules $\mathcal{E}(p, C, \lambda, X)^\vee$ -/

/-- The dual exponential `SmithAlgebra k g`-module `ℰ(p, C, λ, X)^∨` induced from `ExpPoly k p`
via `dualWeylAlgHom`. -/
@[expose, nolint unusedArguments]
def DualExpModule {k : Type*} [Field k] {g u : k[X]} (_hu : delta k u = g)
    (_hg : g ≠ 0) (p : k[X]) (_C _lam : k) (_hlam : _lam ∈ (u + Polynomial.C _C).roots)
    (_X : Multiset k) (_hX : _X ≤ rootsWithout u _C _lam) : Type _ :=
  ExpPoly k p

namespace DualExpModule

section BaseEquivs

variable {k : Type*} [Field k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
  (p : k[X]) (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

/-- Additive commutative group structure on `DualExpModule`. -/
instance instAddCommGroup : AddCommGroup (DualExpModule hu hg p C lam hlam X hX) :=
  inferInstanceAs (AddCommGroup (ExpPoly k p))
/-- Base `k`-vector space structure on `DualExpModule`. -/
instance instModuleBase : Module k (DualExpModule hu hg p C lam hlam X hX) :=
  inferInstanceAs (Module k (ExpPoly k p))
private def toExpPoly : DualExpModule hu hg p C lam hlam X hX ≃ₗ[k] ExpPoly k p :=
  LinearEquiv.refl k (ExpPoly k p)
/-- Canonical `k`-linear equivalence `k[X] ≃ₗ[k] DualExpModule ...`, sending `q` to `q e^p`. -/
@[expose] def ofPoly : k[X] ≃ₗ[k] DualExpModule hu hg p C lam hlam X hX := LinearEquiv.refl k k[X]
/-- Canonical `k`-linear equivalence `DualExpModule ... ≃ₗ[k] k[X]`. -/
@[expose] def toPoly : DualExpModule hu hg p C lam hlam X hX ≃ₗ[k] k[X] := LinearEquiv.refl k k[X]
@[simp, grind =] theorem toPoly_ofPoly (q : k[X]) :
    toPoly hu hg p C lam hlam X hX (ofPoly hu hg p C lam hlam X hX q) = q := rfl
@[simp, grind =] theorem ofPoly_toPoly (v : DualExpModule hu hg p C lam hlam X hX) :
    ofPoly hu hg p C lam hlam X hX (toPoly hu hg p C lam hlam X hX v) = v := rfl

end BaseEquivs

section SmithAction

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (p : k[X]) (C lam : k)
  (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

/-- Left `SmithAlgebra k g`-module structure on `DualExpModule`, restricted along `dualWeylAlgHom`.
-/
instance instModuleSmith : Module (SmithAlgebra k g) (DualExpModule hu hg p C lam hlam X hX) :=
  Module.compHom (ExpPoly k p) (dualWeylAlgHom hu hg C lam hlam X hX).toRingHom

/-- Scalar tower compatibility between `k`, `SmithAlgebra k g`, and `DualExpModule`. -/
instance instIsScalarTowerSmith :
    IsScalarTower k (SmithAlgebra k g) (DualExpModule hu hg p C lam hlam X hX) where
  smul_assoc c z v := by
    apply (toExpPoly hu hg p C lam hlam X hX).injective
    change dualWeylAlgHom hu hg C lam hlam X hX (c • z) • toExpPoly hu hg p C lam hlam X hX v =
      c • (dualWeylAlgHom hu hg C lam hlam X hX z • toExpPoly hu hg p C lam hlam X hX v)
    rw [map_smul, smul_assoc]

/-- Restricted `k[X]`-module structure on `DualExpModule` via `cartanHom k g`. -/
instance instModulePolynomial : Module k[X] (DualExpModule hu hg p C lam hlam X hX) :=
  Module.compHom (DualExpModule hu hg p C lam hlam X hX) (cartanHom k g).toRingHom

/-- Scalar tower compatibility between `k`, `k[X]`, and `DualExpModule`. -/
instance instIsScalarTowerPolynomial :
    IsScalarTower k k[X] (DualExpModule hu hg p C lam hlam X hX) where
  smul_assoc c f v := by
    change cartanHom k g (c • f) • v = c • (cartanHom k g f • v); rw [map_smul, smul_assoc]

private lemma toExpPoly_smul (z : SmithAlgebra k g) (v : DualExpModule hu hg p C lam hlam X hX) :
    toExpPoly hu hg p C lam hlam X hX (z • v) =
      dualWeylAlgHom hu hg C lam hlam X hX z • toExpPoly hu hg p C lam hlam X hX v := rfl

@[simp, grind =] theorem poly_smul_eq (f : k[X]) (v : DualExpModule hu hg p C lam hlam X hX) :
    f • v = cartanHom k g f • v := rfl

@[grind =] theorem algebraMap_smul (c : k) (v : DualExpModule hu hg p C lam hlam X hX) :
    algebraMap k (SmithAlgebra k g) c • v = c • v := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

@[simp, grind =] theorem h_smul_ofPoly (q : k[X]) :
    h k g • ofPoly hu hg p C lam hlam X hX q = ofPoly hu hg p C lam hlam X hX
      (-(Polynomial.X * (q.derivative + q * p.derivative)) + Polynomial.C lam * q) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, dualWeylAlgHom_h, dualWeylTheta_eq_neg_X_mul_D_add, add_smul, neg_smul,
    mul_smul]
  change -(WeylAlgebra.X k () • (WeylAlgebra.D k () • ExpPoly.ofPoly k p q)) +
      algebraMap k (WeylAlgebra k Unit) lam • ExpPoly.ofPoly k p q = _
  rw [ExpPoly.D_smul_ofPoly, ExpPoly.X_smul_ofPoly, ExpPoly.algebraMap_smul, ← map_neg,
    ← map_smul, ← map_add, Polynomial.smul_eq_C_mul]; rfl

@[simp, grind =] theorem x_smul_ofPoly (q : k[X]) :
    x k g • ofPoly hu hg p C lam hlam X hX q =
      -(cartanHom k g (weylQ X) • ofPoly hu hg p C lam hlam X hX (Polynomial.X * q)) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, map_neg, toExpPoly_smul, dualWeylAlgHom_x, dualWeylAlgHom_cartanHom,
    neg_smul, mul_smul]
  exact congrArg (fun v ↦ -(Polynomial.aeval (dualWeylTheta k lam) (weylQ X) • v))
    (ExpPoly.X_smul_ofPoly k p q)

@[simp, grind =] theorem y_smul_ofPoly (q : k[X]) :
    y k g • ofPoly hu hg p C lam hlam X hX q = cartanHom k g (weylP u C lam X) •
      ofPoly hu hg p C lam hlam X hX (q.derivative + q * p.derivative) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, toExpPoly_smul, dualWeylAlgHom_y, dualWeylAlgHom_cartanHom, mul_smul]
  exact congrArg _ (ExpPoly.D_smul_ofPoly k p q)

/-- The Casimir element `casimir k g u` acts on `DualExpModule` as the scalar `C`. -/
@[simp, grind =] theorem casimir_smul (v : DualExpModule hu hg p C lam hlam X hX) :
    casimir k g u • v = C • v := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, dualWeylAlgHom_casimir, ExpPoly.algebraMap_smul, map_smul]

end SmithAction

end DualExpModule

end DualWeyl

end Papers.arxiv_2308_07881
