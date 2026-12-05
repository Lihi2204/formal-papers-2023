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

public import PaperLib.Algebra.Algebra.SmithAlgebra.Center
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Weyl Algebra Homomorphisms and Exponential Modules for Smith Algebras

Over an algebraically closed field `k` of characteristic zero and `g : k[X]` with `g ≠ 0` and
`delta k u = g`, this module formalizes Section 2 of Futorny--Lopes--Mendon\c{c}a
(`arXiv:2308.07881`): the algebra homomorphism
`weylAlgHom : SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit`, the exponential modules `ExpPoly` and
`ExpModule`, their `k[h]`-freeness of rank `p.natDegree` (for `1 ≤ p.natDegree`) and simplicity
criterion (which holds for every `p : k[X]`, generalizing the `deg p ≥ 1` hypothesis in the paper),
and the $\mathfrak{sl}_2$ polynomial representation `Sl2PolyModule`.

## Main declarations

* `weylQ`, `rootsWithout`, `weylP`, `X_sub_C_mul_weylP_comp_mul_weylQ`,
  `weylP_mul_weylQ_comp_mul_X_sub_C`: root-product polynomials and factorizations.
* `weylTheta`, `weylAlgHom`, `weylAlgHom_x`, `weylAlgHom_x_eq_mul_D`, `weylAlgHom_y`,
  `weylAlgHom_y_eq_mul_X`, `weylAlgHom_h`, `weylAlgHom_cartanHom`, `weylAlgHom_casimir`:
  Weyl algebra homomorphism $\varphi_{C, \lambda, X}$.
* `ExpPoly`, `ExpPoly.ofPoly`, `ExpPoly.toPoly`, `ExpPoly.instModuleWeyl`,
  `ExpPoly.instIsScalarTowerWeyl`, `ExpModule`, `ExpModule.ofPoly`, `ExpModule.toPoly`,
  `ExpModule.instModuleSmith`, `ExpModule.instModulePolynomial`, `ExpModule.h_smul_ofPoly`,
  `ExpModule.x_smul_ofPoly`, `ExpModule.y_smul_ofPoly`, `ExpModule.casimir_smul`: exponential
  `A₁`- and `SmithAlgebra k g`-modules.
* `ExpModule.cartanBasis`, `ExpModule.moduleFree_polynomial`, `ExpModule.moduleFinite_polynomial`,
  `ExpModule.finrank_polynomial`, `ExpModule.isSimpleModule_of_eq`, `ExpModule.isSimpleModule`:
  Cartan basis, freeness, rank `p.natDegree`, and simplicity.
* `sl2ExampleU`, `Sl2PolyModule`, `Sl2PolyModule.ofPoly`, `Sl2PolyModule.h_smul_X_pow`,
  `Sl2PolyModule.y_smul_X_pow`, `Sl2PolyModule.x_smul_one`, `Sl2PolyModule.x_smul_X_pow`,
  `Sl2PolyModule.isSimpleModule`: $\mathfrak{sl}_2$ polynomial representation.

## Source correspondence

In `main.tex` (`arXiv:2308.07881`):
* Section 2 (lines 197–201): `weylQ`, `weylP`, `X_sub_C_mul_weylP_comp_mul_weylQ`,
  `weylP_mul_weylQ_comp_mul_X_sub_C`.
* `\label{lem:Su-in-A1}` (lines 202–219): `weylTheta`, `weylAlgHom`, `weylAlgHom_x`,
  `weylAlgHom_y`, `weylAlgHom_h`, `weylAlgHom_casimir`.
* Section 2 Example (lines 221–230): `sl2ExampleU`, `Sl2PolyModule`,
  `Sl2PolyModule.h_smul_X_pow`, `Sl2PolyModule.y_smul_X_pow`, `Sl2PolyModule.x_smul_one`,
  `Sl2PolyModule.x_smul_X_pow`, `Sl2PolyModule.isSimpleModule`.
* `\label{D:exp-mods}` (lines 233–235): `ExpPoly`, `ExpModule`.
* `\label{lem:class-h-free-mod}` (lines 237–265): `ExpModule.cartanBasis`,
  `ExpModule.moduleFree_polynomial`, `ExpModule.moduleFinite_polynomial`,
  `ExpModule.finrank_polynomial`, `ExpModule.isSimpleModule`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07881

open Polynomial Algebra PaperLib.Algebra PaperLib.Algebra.SmithAlgebra

/-! ### 1. Root-product polynomials `weylQ` and `weylP` -/

section WeylPolynomials

section FieldOnly

variable {k : Type*} [Field k]

/-- The monic polynomial `Q_X(h) = ∏_{a ∈ X} (h - a)` associated to a finite multiset `X`. -/
@[expose] def weylQ (X : Multiset k) : k[X] :=
  (X.map fun a ↦ Polynomial.X - Polynomial.C a).prod

/-- Definitional unfolding of `weylQ`. -/
theorem weylQ_def (X : Multiset k) :
    weylQ X = (X.map fun a ↦ Polynomial.X - Polynomial.C a).prod := rfl

@[simp, grind =] theorem weylQ_zero : weylQ (0 : Multiset k) = 1 := by simp [weylQ_def]
@[simp, grind =] theorem weylQ_cons (a : k) (X : Multiset k) :
    weylQ (a ::ₘ X) = (Polynomial.X - Polynomial.C a) * weylQ X := by simp [weylQ_def]
@[simp, grind =] theorem weylQ_add (X Y : Multiset k) :
    weylQ (X + Y) = weylQ X * weylQ Y := by simp [weylQ_def]
/-- Evaluation of `weylQ` on a singleton multiset `{a}`. -/
theorem weylQ_singleton (a : k) : weylQ ({a} : Multiset k) = Polynomial.X - Polynomial.C a := by
  simp [weylQ_def]
/-- `weylQ X` is monic. -/
theorem weylQ_monic (X : Multiset k) : (weylQ X).Monic := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [weylQ_cons]; exact (Polynomial.monic_X_sub_C a).mul ih
/-- `weylQ X` is nonzero. -/
theorem weylQ_ne_zero (X : Multiset k) : weylQ X ≠ 0 := (weylQ_monic X).ne_zero
/-- The degree of `weylQ X` equals `Multiset.card X`. -/
theorem natDegree_weylQ (X : Multiset k) : (weylQ X).natDegree = Multiset.card X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [weylQ_cons, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (weylQ_ne_zero s),
      Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons, add_comm]
/-- The multiset of roots of `weylQ X` is `X`. -/
@[simp, grind =] theorem roots_weylQ (X : Multiset k) : (weylQ X).roots = X := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [weylQ_cons, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.monic_X_sub_C a).ne_zero (weylQ_ne_zero s)),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add]

/-- The multiset of roots of `u + C` with one copy of `lam` removed, modelling `R_{u+C} \ {λ}`. -/
@[expose] def rootsWithout (u : k[X]) (C lam : k) : Multiset k :=
  @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
    (u + Polynomial.C C).roots {lam}

/-- Definitional unfolding of `rootsWithout`. -/
theorem rootsWithout_def (u : k[X]) (C lam : k) :
    rootsWithout u C lam =
      @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
        (u + Polynomial.C C).roots {lam} := rfl

/-- Re-inserting a root `lam ∈ (u + C).roots` into `rootsWithout u C lam` recovers `(u + C).roots`.
-/
theorem cons_rootsWithout {u : k[X]} {C lam : k} (hlam : lam ∈ (u + Polynomial.C C).roots) :
    lam ::ₘ rootsWithout u C lam = (u + Polynomial.C C).roots := by
  classical
  rw [rootsWithout_def, ← Multiset.singleton_add, add_comm,
    Multiset.sub_add_cancel (Multiset.singleton_le.mpr hlam)]

/-- `rootsWithout u C lam` is a submultiset of `(u + C).roots`. -/
theorem rootsWithout_le (u : k[X]) (C lam : k) :
    rootsWithout u C lam ≤ (u + Polynomial.C C).roots := by
  classical rw [rootsWithout_def]; exact Multiset.sub_le_self _ _

/-- For `lam ∈ (u + C).roots`, `lam ::ₘ X ≤ (u + C).roots` iff `X ≤ rootsWithout u C lam`. -/
theorem cons_le_roots_iff_le_rootsWithout {u : k[X]} {C lam : k}
    (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k) :
    lam ::ₘ X ≤ (u + Polynomial.C C).roots ↔ X ≤ rootsWithout u C lam := by
  rw [← cons_rootsWithout hlam, ← Multiset.singleton_add, ← Multiset.singleton_add,
    add_le_add_iff_left]

/-- The shifted complementary root-product polynomial
`P_X(h) = u.leadingCoeff * ∏_{a ∈ (u + C).roots - (lam ::ₘ X)} (h - (a + 1))`. -/
@[expose] def weylP (u : k[X]) (C lam : k) (X : Multiset k) : k[X] :=
  Polynomial.C u.leadingCoeff *
    ((@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
      (u + Polynomial.C C).roots (lam ::ₘ X)).map
      fun a ↦ Polynomial.X - Polynomial.C (a + 1)).prod

/-- Definitional unfolding of `weylP`. -/
theorem weylP_def (u : k[X]) (C lam : k) (X : Multiset k) :
    weylP u C lam X = Polynomial.C u.leadingCoeff *
      ((@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
        (u + Polynomial.C C).roots (lam ::ₘ X)).map
        fun a ↦ Polynomial.X - Polynomial.C (a + 1)).prod := rfl

/-- Shifting `weylP u C lam X` forward by `1` removes the root shift. -/
theorem weylP_comp_X_add_one (u : k[X]) (C lam : k) (X : Multiset k) :
    (weylP u C lam X).comp (Polynomial.X + 1) =
      Polynomial.C u.leadingCoeff *
        weylQ (@HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub _ (Classical.decEq k)))
          (u + Polynomial.C C).roots (lam ::ₘ X)) := by
  classical
  have hcomp : ∀ M : Multiset k,
      (M.map fun a ↦ Polynomial.X - Polynomial.C (a + 1)).prod.comp (Polynomial.X + 1) =
        weylQ M := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih, weylQ_cons]
      congr 1
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]; ring
  rw [weylP_def, Polynomial.mul_comp, Polynomial.C_comp, hcomp]

/-- For maximal `X = rootsWithout u C lam`, `weylP` equals `Polynomial.C u.leadingCoeff`. -/
@[grind =] theorem weylP_rootsWithout {u : k[X]} {C lam : k}
    (hlam : lam ∈ (u + Polynomial.C C).roots) :
    weylP u C lam (rootsWithout u C lam) = Polynomial.C u.leadingCoeff := by
  classical
  rw [weylP_def, cons_rootsWithout hlam, tsub_self, Multiset.map_zero, Multiset.prod_zero, mul_one]

private lemma degree_C_mul_le_self (a : k) (f : k[X]) : (Polynomial.C a * f).degree ≤ f.degree := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.degree_C_mul ha]

private lemma X_mul_derivative_X_pow (s : ℕ) :
    Polynomial.X * (Polynomial.X ^ s : k[X]).derivative =
      Polynomial.C (s : k) * Polynomial.X ^ s := by
  cases s with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_X_pow, Polynomial.C_eq_natCast, Nat.add_sub_cancel,
      mul_comm (Polynomial.X : k[X]), mul_assoc, ← pow_succ]

end FieldOnly

section Factorization

variable {k : Type*} [Field k] [CharZero k]

private lemma one_le_natDegree_of_delta_ne_zero {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) :
    1 ≤ u.natDegree :=
  (delta_ne_zero_iff_one_le_natDegree k u).mp (hu.symm ▸ hg)

variable [IsAlgClosed k]

/-- Factorization identity `(h - λ) P_X(h + 1) Q_X(h) = u(h) + C`. -/
theorem X_sub_C_mul_weylP_comp_mul_weylQ {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots)
    (X : Multiset k) (hX : X ≤ rootsWithout u C lam) :
    (Polynomial.X - Polynomial.C lam) * (weylP u C lam X).comp (Polynomial.X + 1) * weylQ X =
      u + Polynomial.C C := by
  classical
  have hdeg : 1 ≤ u.natDegree := one_le_natDegree_of_delta_ne_zero hu hg
  have hlc : (u + Polynomial.C C).leadingCoeff = u.leadingCoeff := by
    rw [add_comm]
    refine Polynomial.leadingCoeff_add_of_degree_lt (lt_of_le_of_lt Polynomial.degree_C_le ?_)
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg)]; exact_mod_cast hdeg
  have hle : lam ::ₘ X ≤ (u + Polynomial.C C).roots :=
    (cons_le_roots_iff_le_rootsWithout hlam X).mpr hX
  have hsplit : u + Polynomial.C C =
      Polynomial.C (u + Polynomial.C C).leadingCoeff * weylQ (u + Polynomial.C C).roots := by
    simpa only [weylQ_def] using (IsAlgClosed.splits (u + Polynomial.C C)).eq_prod_roots
  calc (Polynomial.X - Polynomial.C lam) * (weylP u C lam X).comp (Polynomial.X + 1) * weylQ X
      = Polynomial.C u.leadingCoeff * (weylQ ((u + Polynomial.C C).roots - (lam ::ₘ X)) *
          ((Polynomial.X - Polynomial.C lam) * weylQ X)) := by rw [weylP_comp_X_add_one]; ring
    _ = Polynomial.C (u + Polynomial.C C).leadingCoeff * weylQ (u + Polynomial.C C).roots := by
        rw [← weylQ_cons, ← weylQ_add, Multiset.sub_add_cancel hle, hlc]
    _ = u + Polynomial.C C := hsplit.symm

/-- Shifted factorization identity `P_X(h) Q_X(h - 1) (h - (λ + 1)) = u(h - 1) + C`. -/
theorem weylP_mul_weylQ_comp_mul_X_sub_C {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
    (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots)
    (X : Multiset k) (hX : X ≤ rootsWithout u C lam) :
    weylP u C lam X * (weylQ X).comp (Polynomial.X - 1) *
        (Polynomial.X - Polynomial.C (lam + 1)) =
      (u + Polynomial.C C).comp (Polynomial.X - 1) := by
  have hcomp := congrArg (fun f : k[X] ↦ f.comp (Polynomial.X - 1))
    (X_sub_C_mul_weylP_comp_mul_weylQ hu hg C lam hlam X hX)
  have h1 : (Polynomial.X - Polynomial.C lam : k[X]).comp (Polynomial.X - 1) =
      Polynomial.X - Polynomial.C (lam + 1) := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one]; ring
  have h2 : ((weylP u C lam X).comp (Polynomial.X + 1)).comp (Polynomial.X - 1) =
      weylP u C lam X := by
    rw [Polynomial.comp_assoc,
      show (Polynomial.X + 1 : k[X]).comp (Polynomial.X - 1) = Polynomial.X by simp,
      Polynomial.comp_X]
  simp only [Polynomial.mul_comp, h1, h2] at hcomp; rw [← hcomp]; ring

end Factorization

end WeylPolynomials

/-! ### 2. Homomorphism `SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit` -/

section WeylEmbedding

section ThetaCommutation

variable (k : Type*) [Field k]

/-- The Euler-shifted element `θ = t ∂ + (λ + 1)` in `WeylAlgebra k Unit`. -/
@[expose] def weylTheta (lam : k) : WeylAlgebra k Unit :=
  WeylAlgebra.X k () * WeylAlgebra.D k () + algebraMap k (WeylAlgebra k Unit) (lam + 1)

/-- Definitional unfolding of `weylTheta`. -/
theorem weylTheta_def (lam : k) :
    weylTheta k lam =
      WeylAlgebra.X k () * WeylAlgebra.D k () + algebraMap k (WeylAlgebra k Unit) (lam + 1) := rfl

/-- Commutation relation `θ t = t (θ + 1)` in `WeylAlgebra k Unit`. -/
theorem weylTheta_mul_X (lam : k) :
    weylTheta k lam * WeylAlgebra.X k () = WeylAlgebra.X k () * (weylTheta k lam + 1) := by
  rw [weylTheta_def, add_mul, mul_assoc, WeylAlgebra.D_mul_X_self (),
    Algebra.commutes (lam + 1) (WeylAlgebra.X k ()), mul_add, mul_add, mul_add, mul_one]; abel

private lemma D_mul_weylTheta (lam : k) :
    WeylAlgebra.D k () * weylTheta k lam = (weylTheta k lam + 1) * WeylAlgebra.D k () := by
  rw [weylTheta_def, mul_add, ← mul_assoc, WeylAlgebra.D_mul_X_self (),
    ← Algebra.commutes (lam + 1) (WeylAlgebra.D k ()), add_mul, add_mul, add_mul, one_mul]; abel

/-- Commutation relation `θ ∂ = ∂ (θ - 1)` in `WeylAlgebra k Unit`. -/
theorem weylTheta_mul_D (lam : k) :
    weylTheta k lam * WeylAlgebra.D k () = WeylAlgebra.D k () * (weylTheta k lam - 1) := by
  have h := D_mul_weylTheta k lam; rw [add_mul, one_mul] at h
  rw [mul_sub, mul_one, h, add_sub_cancel_right]

private lemma mul_aeval_eq_aeval_mul_of_semiconj {A : Type*} [Ring A] [Algebra k A]
    {a b z : A} (hz : a * z = z * b) (f : k[X]) :
    Polynomial.aeval a f * z = z * Polynomial.aeval b f := by
  have hpow : ∀ n : ℕ, a ^ n * z = z * b ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hz, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [mul_assoc, hpow n, ← mul_assoc, Algebra.commutes c z, mul_assoc]

/-- Polynomial shift identity `f(θ) t = t f(θ + 1)`. -/
theorem aeval_weylTheta_mul_X (lam : k) (f : k[X]) :
    Polynomial.aeval (weylTheta k lam) f * WeylAlgebra.X k () =
      WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) f :=
  mul_aeval_eq_aeval_mul_of_semiconj k (weylTheta_mul_X k lam) f

/-- Polynomial shift identity `f(θ) ∂ = ∂ f(θ - 1)`. -/
theorem aeval_weylTheta_mul_D (lam : k) (f : k[X]) :
    Polynomial.aeval (weylTheta k lam) f * WeylAlgebra.D k () =
      WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) f :=
  mul_aeval_eq_aeval_mul_of_semiconj k (weylTheta_mul_D k lam) f

private lemma aeval_shift_eq_aeval_comp {A : Type*} [Ring A] [Algebra k A] (a : A) (c : k)
    (f : k[X]) :
    Polynomial.aeval (a + algebraMap k A c) f =
      Polynomial.aeval a (f.comp (Polynomial.X + Polynomial.C c)) := by
  have h : (Polynomial.aeval a).comp
      (Polynomial.aeval (Polynomial.X + Polynomial.C c) : k[X] →ₐ[k] k[X]) =
      Polynomial.aeval (a + algebraMap k A c) := Polynomial.algHom_ext (by simp)
  simpa only [AlgHom.comp_apply, Polynomial.comp_eq_aeval] using (DFunLike.congr_fun h f).symm

end ThetaCommutation

section AlgebraHom

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (C lam : k)
  (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

include hu hg hlam hX

private lemma weyl_x_mul_y :
    (WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X)) *
        (WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X)) =
      Polynomial.aeval (weylTheta k lam) (u + Polynomial.C C) := by
  have hdt : WeylAlgebra.D k () * WeylAlgebra.X k () =
      Polynomial.aeval (weylTheta k lam) (Polynomial.X - Polynomial.C lam) := by
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, weylTheta_def,
      WeylAlgebra.D_mul_X_self (), map_add, map_one]; abel
  have hXθ : (weylTheta k lam - 1) * WeylAlgebra.X k () = WeylAlgebra.X k () * weylTheta k lam := by
    have h := weylTheta_mul_X k lam; rw [mul_add, mul_one] at h
    rw [sub_mul, one_mul, h, add_sub_cancel_right]
  have hshift := aeval_shift_eq_aeval_comp k (weylTheta k lam) 1 (weylP u C lam X)
  simp only [map_one] at hshift
  calc (WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X)) *
        (WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X))
      = (WeylAlgebra.D k () * WeylAlgebra.X k ()) * Polynomial.aeval (weylTheta k lam) (weylQ X) *
          Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X) := by
          rw [mul_assoc, ← mul_assoc (Polynomial.aeval _ _),
            mul_aeval_eq_aeval_mul_of_semiconj k hXθ, ← mul_assoc, ← mul_assoc]
    _ = Polynomial.aeval (weylTheta k lam) ((Polynomial.X - Polynomial.C lam) *
          (weylP u C lam X).comp (Polynomial.X + 1) * weylQ X) := by
          rw [hdt, hshift]; simp only [← map_mul]; congr 1; ring
    _ = Polynomial.aeval (weylTheta k lam) (u + Polynomial.C C) := by
          rw [X_sub_C_mul_weylP_comp_mul_weylQ hu hg C lam hlam X hX]

private lemma isSmithTriple_weyl :
    IsSmithTriple k g
      (WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X))
      (WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X))
      (weylTheta k lam) := by
  have hcomm : ∀ f : k[X],
      weylTheta k lam * Polynomial.aeval (weylTheta k lam) f =
        Polynomial.aeval (weylTheta k lam) f * weylTheta k lam := fun f ↦ by
    simpa only [map_mul, Polynomial.aeval_X] using
      congrArg (Polynomial.aeval (weylTheta k lam)) (mul_comm Polynomial.X f)
  have hs1 := aeval_shift_eq_aeval_comp k (weylTheta k lam) 1 (weylP u C lam X)
  have hs2 := aeval_shift_eq_aeval_comp k (weylTheta k lam) (-1) (weylQ X)
  simp only [map_one, map_neg, ← sub_eq_add_neg] at hs1 hs2
  refine ⟨?_, ?_, ?_⟩
  · rw [hs1, ← mul_assoc, weylTheta_mul_X, mul_assoc, add_mul, one_mul, hcomm, mul_add,
      ← mul_assoc]; abel
  · rw [hs2, ← mul_assoc, weylTheta_mul_D, mul_assoc, sub_mul, one_mul, hcomm, mul_sub,
      ← mul_assoc]; abel
  · have htd : WeylAlgebra.X k () * WeylAlgebra.D k () =
        Polynomial.aeval (weylTheta k lam) (Polynomial.X - Polynomial.C (lam + 1)) := by
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, weylTheta_def]; abel
    have hyx : (WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X)) *
        (WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X)) =
        Polynomial.aeval (weylTheta k lam) ((u + Polynomial.C C).comp (Polynomial.X - 1)) := by
      calc _ = (WeylAlgebra.X k () * WeylAlgebra.D k ()) *
              Polynomial.aeval (weylTheta k lam) (weylP u C lam X) *
              Polynomial.aeval (weylTheta k lam - 1) (weylQ X) := by
              rw [mul_assoc, ← mul_assoc (Polynomial.aeval _ _),
                mul_aeval_eq_aeval_mul_of_semiconj k (D_mul_weylTheta k lam).symm,
                ← mul_assoc, ← mul_assoc]
        _ = Polynomial.aeval (weylTheta k lam) (weylP u C lam X *
              (weylQ X).comp (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (lam + 1))) := by
              rw [htd, hs2]; simp only [← map_mul]; congr 1; ring
        _ = _ := by rw [weylP_mul_weylQ_comp_mul_X_sub_C hu hg C lam hlam X hX]
    rw [hyx, weyl_x_mul_y hu hg C lam hlam X hX, ← map_sub,
      show (u + Polynomial.C C).comp (Polynomial.X - 1) - (u + Polynomial.C C) = g by
        rw [Polynomial.add_comp, Polynomial.C_comp, ← hu, delta_apply]; abel]

/-- The `k`-algebra homomorphism `φ_{C, λ, X} : SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit`
mapping `x ↦ ∂ Q_X(θ - 1)`, `y ↦ t P_X(θ + 1)`, and `h ↦ θ = t ∂ + λ + 1`. -/
def weylAlgHom : SmithAlgebra k g →ₐ[k] WeylAlgebra k Unit :=
  liftAlgHom k g
    (WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X))
    (WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X))
    (weylTheta k lam) (isSmithTriple_weyl hu hg C lam hlam X hX)

@[simp, grind =] theorem weylAlgHom_x :
    weylAlgHom hu hg C lam hlam X hX (x k g) =
      WeylAlgebra.D k () * Polynomial.aeval (weylTheta k lam - 1) (weylQ X) :=
  liftAlgHom_x k g _ _ _ _

/-- Equivalent left-polynomial form `Q_X(θ) * ∂` of `weylAlgHom ... (x k g)`. -/
theorem weylAlgHom_x_eq_mul_D :
    weylAlgHom hu hg C lam hlam X hX (x k g) =
      Polynomial.aeval (weylTheta k lam) (weylQ X) * WeylAlgebra.D k () := by
  rw [weylAlgHom_x, aeval_weylTheta_mul_D]

@[simp, grind =] theorem weylAlgHom_y :
    weylAlgHom hu hg C lam hlam X hX (y k g) =
      WeylAlgebra.X k () * Polynomial.aeval (weylTheta k lam + 1) (weylP u C lam X) :=
  liftAlgHom_y k g _ _ _ _

/-- Equivalent left-polynomial form `P_X(θ) * t` of `weylAlgHom ... (y k g)`. -/
theorem weylAlgHom_y_eq_mul_X :
    weylAlgHom hu hg C lam hlam X hX (y k g) =
      Polynomial.aeval (weylTheta k lam) (weylP u C lam X) * WeylAlgebra.X k () := by
  rw [weylAlgHom_y, aeval_weylTheta_mul_X]

@[simp, grind =] theorem weylAlgHom_h :
    weylAlgHom hu hg C lam hlam X hX (h k g) = weylTheta k lam :=
  liftAlgHom_h k g _ _ _ _

@[simp, grind =] theorem weylAlgHom_cartanHom (f : k[X]) :
    weylAlgHom hu hg C lam hlam X hX (cartanHom k g f) = Polynomial.aeval (weylTheta k lam) f := by
  rw [cartanHom_def, ← Polynomial.aeval_algHom_apply, weylAlgHom_h]

/-- `weylAlgHom` maps the Casimir element `casimir k g u` to the scalar `C`. -/
@[simp, grind =] theorem weylAlgHom_casimir :
    weylAlgHom hu hg C lam hlam X hX (casimir k g u) = algebraMap k (WeylAlgebra k Unit) C := by
  rw [casimir_def, map_sub, map_mul, weylAlgHom_x, weylAlgHom_y, weylAlgHom_cartanHom,
    weyl_x_mul_y hu hg C lam hlam X hX, map_add, Polynomial.aeval_C, add_sub_cancel_left]

end AlgebraHom

end WeylEmbedding

/-! ### 3. Exponential `A₁`-modules `ExpPoly` and `SmithAlgebra`-modules `ExpModule` -/

section ExpPolySection

variable (k : Type*) [Field k] (p : k[X])

/-- The exponential `WeylAlgebra k Unit`-module `k[t] e^p`, carried by `k[X]` with `t` acting by
multiplication by `X` and `∂` acting by `q ↦ q' + q * p'`. -/
@[expose, nolint unusedArguments] def ExpPoly (_p : k[X]) : Type _ := k[X]

namespace ExpPoly

/-- Additive commutative group structure on `ExpPoly k p`. -/
instance instAddCommGroup : AddCommGroup (ExpPoly k p) := inferInstanceAs (AddCommGroup k[X])

/-- Base `k`-vector space structure on `ExpPoly k p`. -/
instance instModuleBase : Module k (ExpPoly k p) := inferInstanceAs (Module k k[X])

/-- Canonical `k`-linear equivalence `k[X] ≃ₗ[k] ExpPoly k p`, viewing `q` as `q e^p`. -/
@[expose] def ofPoly : k[X] ≃ₗ[k] ExpPoly k p := LinearEquiv.refl k k[X]

/-- Canonical `k`-linear equivalence `ExpPoly k p ≃ₗ[k] k[X]`. -/
@[expose] def toPoly : ExpPoly k p ≃ₗ[k] k[X] := LinearEquiv.refl k k[X]

@[simp, grind =] theorem toPoly_ofPoly (q : k[X]) : toPoly k p (ofPoly k p q) = q := rfl

@[simp, grind =] theorem ofPoly_toPoly (v : ExpPoly k p) : ofPoly k p (toPoly k p v) = v := rfl

private def mulXEnd : Module.End k (ExpPoly k p) where
  toFun v := ofPoly k p (Polynomial.X * toPoly k p v)
  map_add' _ _ := by simp [mul_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, map_smul, Polynomial.smul_eq_C_mul]
    rw [← map_smul, Polynomial.smul_eq_C_mul]; congr 1; ring

private def derivEnd : Module.End k (ExpPoly k p) where
  toFun v := ofPoly k p ((toPoly k p v).derivative + toPoly k p v * p.derivative)
  map_add' _ _ := by simp [add_mul]; abel
  map_smul' c v := by simp only [map_smul, RingHom.id_apply, smul_mul_assoc, ← smul_add]

private lemma isWeylPair_expPolyEnd :
    IsWeylPair (fun _ : Unit ↦ mulXEnd k p) (fun _ : Unit ↦ derivEnd k p) := by
  refine ⟨fun i j ↦ by rw [Subsingleton.elim i j], fun i j ↦ by rw [Subsingleton.elim i j],
    fun _ _ hij ↦ (hij (Subsingleton.elim _ _)).elim, fun _ ↦ ?_⟩
  ext v; set q := toPoly k p v
  change ofPoly k p ((Polynomial.X * q).derivative + Polynomial.X * q * p.derivative) =
    ofPoly k p (Polynomial.X * (q.derivative + q * p.derivative)) + ofPoly k p q
  rw [← map_add]; congr 1; rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]; ring

/-- The `k`-algebra homomorphism `WeylAlgebra k Unit →ₐ[k] Module.End k (ExpPoly k p)`. -/
def weylActionHom : WeylAlgebra k Unit →ₐ[k] Module.End k (ExpPoly k p) :=
  WeylAlgebra.lift k ⟨(fun _ ↦ mulXEnd k p, fun _ ↦ derivEnd k p), isWeylPair_expPolyEnd k p⟩

/-- Left `WeylAlgebra k Unit`-module structure on `ExpPoly k p`. -/
instance instModuleWeyl : Module (WeylAlgebra k Unit) (ExpPoly k p) :=
  Module.compHom (ExpPoly k p) (weylActionHom k p).toRingHom

/-- Scalar tower compatibility between `k`, `WeylAlgebra k Unit`, and `ExpPoly k p`. -/
instance instIsScalarTowerWeyl : IsScalarTower k (WeylAlgebra k Unit) (ExpPoly k p) where
  smul_assoc c w v := by
    change (weylActionHom k p (c • w)) v = c • (weylActionHom k p w) v
    rw [map_smul, LinearMap.smul_apply]

@[simp, grind =] theorem X_smul_ofPoly (q : k[X]) :
    WeylAlgebra.X k () • ofPoly k p q = ofPoly k p (Polynomial.X * q) := by
  change (weylActionHom k p (WeylAlgebra.X k ())) (ofPoly k p q) = _
  rw [weylActionHom, WeylAlgebra.lift_X]; rfl

@[simp, grind =] theorem D_smul_ofPoly (q : k[X]) :
    WeylAlgebra.D k () • ofPoly k p q = ofPoly k p (q.derivative + q * p.derivative) := by
  change (weylActionHom k p (WeylAlgebra.D k ())) (ofPoly k p q) = _
  rw [weylActionHom, WeylAlgebra.lift_D]; rfl

@[grind =] theorem algebraMap_smul (c : k) (v : ExpPoly k p) :
    algebraMap k (WeylAlgebra k Unit) c • v = c • v := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Action of `weylTheta k lam` on `ofPoly k p q`. -/
theorem weylTheta_smul_ofPoly (lam : k) (q : k[X]) :
    weylTheta k lam • ofPoly k p q = ofPoly k p
      (Polynomial.X * (q.derivative + q * p.derivative) + Polynomial.C (lam + 1) * q) := by
  rw [weylTheta_def, add_smul, mul_smul, D_smul_ofPoly, X_smul_ofPoly, algebraMap_smul,
    ← map_smul, ← map_add, Polynomial.smul_eq_C_mul]

/-- Action of `weylTheta k lam` on a monomial `ofPoly k p (X ^ s)`. -/
theorem weylTheta_smul_ofPoly_X_pow (lam : k) (s : ℕ) :
    weylTheta k lam • ofPoly k p (Polynomial.X ^ s) = ofPoly k p (Polynomial.X ^ (s + 1) *
      p.derivative + Polynomial.C (lam + 1 + (s : k)) * Polynomial.X ^ s) := by
  rw [weylTheta_smul_ofPoly]; congr 1
  simp only [mul_add, X_mul_derivative_X_pow, map_add, map_one, pow_succ']; ring

end ExpPoly

end ExpPolySection

section ExpModuleSection

/-- The exponential `SmithAlgebra k g`-module `ℰ(p, C, λ, X)` induced from `ExpPoly k p` via
`weylAlgHom`. -/
@[expose, nolint unusedArguments]
def ExpModule {k : Type*} [Field k] {g u : k[X]} (_hu : delta k u = g)
    (_hg : g ≠ 0) (p : k[X]) (_C _lam : k) (_hlam : _lam ∈ (u + Polynomial.C _C).roots)
    (_X : Multiset k) (_hX : _X ≤ rootsWithout u _C _lam) : Type _ :=
  ExpPoly k p

namespace ExpModule

section BaseEquivs

variable {k : Type*} [Field k] {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0)
  (p : k[X]) (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

/-- Additive commutative group structure on `ExpModule`. -/
instance instAddCommGroup : AddCommGroup (ExpModule hu hg p C lam hlam X hX) :=
  inferInstanceAs (AddCommGroup (ExpPoly k p))
/-- Base `k`-vector space structure on `ExpModule`. -/
instance instModuleBase : Module k (ExpModule hu hg p C lam hlam X hX) :=
  inferInstanceAs (Module k (ExpPoly k p))
private def toExpPoly : ExpModule hu hg p C lam hlam X hX ≃ₗ[k] ExpPoly k p :=
  LinearEquiv.refl k (ExpPoly k p)
/-- Canonical `k`-linear equivalence `k[X] ≃ₗ[k] ExpModule ...`, sending `q` to `q e^p`. -/
@[expose] def ofPoly : k[X] ≃ₗ[k] ExpModule hu hg p C lam hlam X hX := LinearEquiv.refl k k[X]
/-- Canonical `k`-linear equivalence `ExpModule ... ≃ₗ[k] k[X]`. -/
@[expose] def toPoly : ExpModule hu hg p C lam hlam X hX ≃ₗ[k] k[X] := LinearEquiv.refl k k[X]
@[simp, grind =] theorem toPoly_ofPoly (q : k[X]) :
    toPoly hu hg p C lam hlam X hX (ofPoly hu hg p C lam hlam X hX q) = q := rfl
@[simp, grind =] theorem ofPoly_toPoly (v : ExpModule hu hg p C lam hlam X hX) :
    ofPoly hu hg p C lam hlam X hX (toPoly hu hg p C lam hlam X hX v) = v := rfl

end BaseEquivs

section SmithAction

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g u : k[X]}
  (hu : delta k u = g) (hg : g ≠ 0) (p : k[X]) (C lam : k)
  (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

/-- Left `SmithAlgebra k g`-module structure on `ExpModule`, restricted along `weylAlgHom`. -/
instance instModuleSmith : Module (SmithAlgebra k g) (ExpModule hu hg p C lam hlam X hX) :=
  Module.compHom (ExpPoly k p) (weylAlgHom hu hg C lam hlam X hX).toRingHom

/-- Scalar tower compatibility between `k`, `SmithAlgebra k g`, and `ExpModule`. -/
instance instIsScalarTowerSmith :
    IsScalarTower k (SmithAlgebra k g) (ExpModule hu hg p C lam hlam X hX) where
  smul_assoc c z v := by
    apply (toExpPoly hu hg p C lam hlam X hX).injective
    change weylAlgHom hu hg C lam hlam X hX (c • z) • toExpPoly hu hg p C lam hlam X hX v =
      c • (weylAlgHom hu hg C lam hlam X hX z • toExpPoly hu hg p C lam hlam X hX v)
    rw [map_smul, smul_assoc]

/-- Restricted `k[X]`-module structure on `ExpModule` via `cartanHom k g`. -/
instance instModulePolynomial : Module k[X] (ExpModule hu hg p C lam hlam X hX) :=
  Module.compHom (ExpModule hu hg p C lam hlam X hX) (cartanHom k g).toRingHom

/-- Scalar tower compatibility between `k`, `k[X]`, and `ExpModule`. -/
instance instIsScalarTowerPolynomial :
    IsScalarTower k k[X] (ExpModule hu hg p C lam hlam X hX) where
  smul_assoc c f v := by
    change cartanHom k g (c • f) • v = c • (cartanHom k g f • v); rw [map_smul, smul_assoc]

private lemma toExpPoly_smul (z : SmithAlgebra k g) (v : ExpModule hu hg p C lam hlam X hX) :
    toExpPoly hu hg p C lam hlam X hX (z • v) =
      weylAlgHom hu hg C lam hlam X hX z • toExpPoly hu hg p C lam hlam X hX v := rfl

@[simp, grind =] theorem poly_smul_eq (f : k[X]) (v : ExpModule hu hg p C lam hlam X hX) :
    f • v = cartanHom k g f • v := rfl

@[grind =] theorem algebraMap_smul (c : k) (v : ExpModule hu hg p C lam hlam X hX) :
    algebraMap k (SmithAlgebra k g) c • v = c • v := by
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

@[simp, grind =] theorem h_smul_ofPoly (q : k[X]) :
    h k g • ofPoly hu hg p C lam hlam X hX q = ofPoly hu hg p C lam hlam X hX
      (Polynomial.X * (q.derivative + q * p.derivative) + Polynomial.C (lam + 1) * q) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  exact (toExpPoly_smul ..).trans (by rw [weylAlgHom_h]; exact ExpPoly.weylTheta_smul_ofPoly ..)

/-- Action of `h` on a monomial `ofPoly (X ^ s)`. -/
theorem h_smul_ofPoly_X_pow (s : ℕ) :
    h k g • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ s) = ofPoly hu hg p C lam hlam X hX
      (Polynomial.X ^ (s + 1) * p.derivative +
        Polynomial.C (lam + 1 + (s : k)) * Polynomial.X ^ s) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  exact (toExpPoly_smul ..).trans (by
    rw [weylAlgHom_h]; exact ExpPoly.weylTheta_smul_ofPoly_X_pow ..)

@[simp, grind =] theorem x_smul_ofPoly (q : k[X]) :
    x k g • ofPoly hu hg p C lam hlam X hX q = cartanHom k g (weylQ X) •
      ofPoly hu hg p C lam hlam X hX (q.derivative + q * p.derivative) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, toExpPoly_smul, weylAlgHom_x_eq_mul_D, weylAlgHom_cartanHom, mul_smul]
  exact congrArg _ (ExpPoly.D_smul_ofPoly k p q)

@[simp, grind =] theorem y_smul_ofPoly (q : k[X]) :
    y k g • ofPoly hu hg p C lam hlam X hX q =
      cartanHom k g (weylP u C lam X) • ofPoly hu hg p C lam hlam X hX (Polynomial.X * q) := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, toExpPoly_smul, weylAlgHom_y_eq_mul_X, weylAlgHom_cartanHom, mul_smul]
  exact congrArg _ (ExpPoly.X_smul_ofPoly k p q)

/-- The Casimir element `casimir k g u` acts on `ExpModule` as the scalar `C`. -/
@[simp, grind =] theorem casimir_smul (v : ExpModule hu hg p C lam hlam X hX) :
    casimir k g u • v = C • v := by
  apply (toExpPoly hu hg p C lam hlam X hX).injective
  rw [toExpPoly_smul, weylAlgHom_casimir, ExpPoly.algebraMap_smul, map_smul]

end SmithAction

end ExpModule

end ExpModuleSection

/-! ### 4. Theorem on `k[h]`-freeness, rank, and simplicity of `ExpModule` -/

section ExpModuleStructure

section DerivativeCharZero

variable {k : Type*} [Field k] [CharZero k]

private lemma derivative_coeff_pred_ne_zero {p : k[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
  have hcast : ((p.natDegree - 1 : ℕ) : k) + 1 = (p.natDegree : k) := by
    exact_mod_cast Nat.sub_add_cancel hp
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp, Polynomial.coeff_natDegree, hcast]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fun hp0 ↦ by simp [hp0] at hp)
    (Nat.cast_ne_zero.mpr (by omega))

private lemma derivative_ne_zero_of_one_le {p : k[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative ≠ 0 := fun h0 ↦
  derivative_coeff_pred_ne_zero hp (by rw [h0, Polynomial.coeff_zero])

private lemma natDegree_derivative_eq_sub_one {p : k[X]} (hp : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_derivative_le p)
    (derivative_coeff_pred_ne_zero hp)

end DerivativeCharZero

namespace ExpModule

section CartanFree

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) {p : k[X]} (hp : 1 ≤ p.natDegree)
  (C lam : k) (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

include hp

private lemma degree_h_smul {q : k[X]} (hq : q ≠ 0) :
    (toPoly hu hg p C lam hlam X hX (h k g • ofPoly hu hg p C lam hlam X hX q)).degree =
      ↑(q.natDegree + p.natDegree) := by
  rw [h_smul_ofPoly, toPoly_ofPoly]
  have hp' := derivative_ne_zero_of_one_le hp
  have hlead_ne : Polynomial.X * (q * p.derivative) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hq hp')
  have hlead_deg : (Polynomial.X * (q * p.derivative)).degree = ↑(q.natDegree + p.natDegree) := by
    rw [Polynomial.degree_eq_natDegree hlead_ne,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hq hp'), Polynomial.natDegree_X,
      Polynomial.natDegree_mul hq hp', natDegree_derivative_eq_sub_one hp]; congr 1; omega
  have h1 : (Polynomial.X * q.derivative).degree < ↑(q.natDegree + p.natDegree) := by
    by_cases hqd : q.derivative = 0
    · rw [hqd, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hqdeg : 1 ≤ q.natDegree := by
        by_contra hlt; have hq0 : q.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C] at hqd; exact hqd rfl
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hqd),
        Polynomial.natDegree_mul Polynomial.X_ne_zero hqd, Polynomial.natDegree_X]
      have := Polynomial.natDegree_derivative_le q
      exact_mod_cast (by omega : 1 + q.derivative.natDegree < q.natDegree + p.natDegree)
  have h2 : (Polynomial.C (lam + 1) * q).degree < ↑(q.natDegree + p.natDegree) :=
    lt_of_le_of_lt (degree_C_mul_le_self _ _) <| by
      rw [Polynomial.degree_eq_natDegree hq]; exact_mod_cast (by omega : q.natDegree < _)
  rw [show Polynomial.X * (q.derivative + q * p.derivative) + Polynomial.C (lam + 1) * q =
      Polynomial.X * (q * p.derivative) + (Polynomial.X * q.derivative + Polynomial.C (lam + 1) * q)
      by ring, Polynomial.degree_add_eq_left_of_degree_lt
    (hlead_deg.symm ▸ lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)), hlead_deg]

private lemma degree_h_pow_smul (d : ℕ) {q : k[X]} (hq : q ≠ 0) :
    (toPoly hu hg p C lam hlam X hX (h k g ^ d • ofPoly hu hg p C lam hlam X hX q)).degree =
      ↑(d * p.natDegree + q.natDegree) := by
  induction d with
  | zero => simp [Polynomial.degree_eq_natDegree hq]
  | succ d ih =>
    rw [pow_succ', mul_smul, ← ofPoly_toPoly hu hg p C lam hlam X hX (h k g ^ d • _)]
    have hne : toPoly hu hg p C lam hlam X hX (h k g ^ d • ofPoly hu hg p C lam hlam X hX q) ≠ 0 :=
      fun h0 ↦ by rw [h0, Polynomial.degree_zero] at ih; exact WithBot.bot_ne_coe ih
    rw [degree_h_smul hu hg hp C lam hlam X hX hne, Polynomial.natDegree_eq_of_degree_eq_some ih]
    congr 1; ring

private lemma degree_poly_smul {r q : k[X]} (hr : r ≠ 0) (hq : q ≠ 0) :
    (toPoly hu hg p C lam hlam X hX (r • ofPoly hu hg p C lam hlam X hX q)).degree =
      ↑(r.natDegree * p.natDegree + q.natDegree) := by
  have hexp : r • ofPoly hu hg p C lam hlam X hX q =
      r.leadingCoeff • (h k g ^ r.natDegree • ofPoly hu hg p C lam hlam X hX q) +
        r.eraseLead • ofPoly hu hg p C lam hlam X hX q := by
    conv_lhs => rw [← r.eraseLead_add_C_mul_X_pow, add_comm]
    rw [add_smul, poly_smul_eq, map_mul, map_pow, cartanHom_C, cartanHom_X, mul_smul,
      algebraMap_smul]
  have hlead_deg : (r.leadingCoeff • toPoly hu hg p C lam hlam X hX
      (h k g ^ r.natDegree • ofPoly hu hg p C lam hlam X hX q)).degree =
      ↑(r.natDegree * p.natDegree + q.natDegree) := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hr),
      degree_h_pow_smul hu hg hp C lam hlam X hX r.natDegree hq]
  have htail_lt : (toPoly hu hg p C lam hlam X hX
      (r.eraseLead • ofPoly hu hg p C lam hlam X hX q)).degree <
      ↑(r.natDegree * p.natDegree + q.natDegree) := by
    conv_lhs => rw [r.eraseLead.as_sum_support_C_mul_X_pow]
    rw [poly_smul_eq, map_sum, Finset.sum_smul, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_)
    rw [map_mul, map_pow, cartanHom_C, cartanHom_X, mul_smul, algebraMap_smul, map_smul,
      Polynomial.smul_eq_C_mul]
    refine lt_of_le_of_lt (degree_C_mul_le_self _ _) ?_
    rw [degree_h_pow_smul hu hg hp C lam hlam X hX j hq]
    have hjlt : j < r.natDegree := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj)
      ((Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r).resolve_right
        fun h0 ↦ by simp [h0] at hj)
    have hmul : j * p.natDegree < r.natDegree * p.natDegree :=
      Nat.mul_lt_mul_of_pos_right hjlt (by omega)
    exact_mod_cast (by omega : j * p.natDegree + q.natDegree <
      r.natDegree * p.natDegree + q.natDegree)
  rw [hexp, map_add, map_smul,
    Polynomial.degree_add_eq_left_of_degree_lt (hlead_deg.symm ▸ htail_lt), hlead_deg]

private lemma linearIndependent_cartanBasis :
    LinearIndependent k[X]
      (fun i : Fin p.natDegree ↦ ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro r hsum; by_contra hne; push Not at hne
  let s : Finset (Fin p.natDegree) := Finset.univ.filter fun i ↦ r i ≠ 0
  have hs : s.Nonempty := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let degFn : Fin p.natDegree → ℕ := fun i ↦ (r i).natDegree * p.natDegree + (i : ℕ)
  obtain ⟨i₀, hi₀s, hi₀max⟩ := Finset.exists_max_image s degFn hs
  have hri₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀s).2
  have hterm : ∀ i : Fin p.natDegree, r i ≠ 0 →
      (toPoly hu hg p C lam hlam X hX
        (r i • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ)))).degree = ↑(degFn i) :=
    fun i hri ↦ by simpa only [Polynomial.natDegree_X_pow] using
      degree_poly_smul hu hg hp C lam hlam X hX hri (pow_ne_zero (i : ℕ) Polynomial.X_ne_zero)
  have hdeg_inj : Function.Injective degFn := fun i j hij ↦ by
    have hmod := congrArg (· % p.natDegree) hij
    simp only [degFn, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hmod; exact Fin.ext hmod
  have hcoeff0 : (toPoly hu hg p C lam hlam X hX (∑ i : Fin p.natDegree,
      r i • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ)))).coeff (degFn i₀) = 0 := by
    rw [hsum, map_zero, Polynomial.coeff_zero]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at hcoeff0
  · have hd := hterm i₀ hri₀
    have hne0 : toPoly hu hg p C lam hlam X hX
        (r i₀ • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i₀ : ℕ))) ≠ 0 :=
      fun h0 ↦ by rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd
    rw [← Polynomial.natDegree_eq_of_degree_eq_some hd, Polynomial.coeff_natDegree] at hcoeff0
    exact Polynomial.leadingCoeff_ne_zero.mpr hne0 hcoeff0
  · intro j _ hji₀
    by_cases hrj : r j = 0
    · simp [hrj]
    · have hlt : degFn j < degFn i₀ := lt_of_le_of_ne
        (hi₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩)) fun h ↦ hji₀ (hdeg_inj h)
      exact Polynomial.coeff_eq_zero_of_degree_lt (by rw [hterm j hrj]; exact_mod_cast hlt)
  · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

private lemma span_cartanBasis_eq_top :
    Submodule.span k[X]
      (Set.range (fun i : Fin p.natDegree ↦
        ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ)))) = ⊤ := by
  set S : Submodule k[X] (ExpModule hu hg p C lam hlam X hX) := Submodule.span k[X]
    (Set.range (fun i : Fin p.natDegree ↦ ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ))))
  have hsmul_k : ∀ (c : k) {v}, v ∈ S → c • v ∈ S := fun c v hv ↦ by
    rw [show c • v = (Polynomial.C c : k[X]) • v by rw [poly_smul_eq, cartanHom_C, algebraMap_smul]]
    exact S.smul_mem _ hv
  have hmono : ∀ s : ℕ, ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ s) ∈ S := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      by_cases hslt : s < p.natDegree
      · exact Submodule.subset_span ⟨⟨s, hslt⟩, rfl⟩
      · set m := s - p.natDegree
        have hv_mem : (Polynomial.X - Polynomial.C (lam + 1 + (m : k))) •
            ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) ∈ S := S.smul_mem _ (ih m (by omega))
        have hv_eq : (Polynomial.X - Polynomial.C (lam + 1 + (m : k))) •
            ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) =
            ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1) * p.derivative) := by
          rw [sub_smul, poly_smul_eq, poly_smul_eq, cartanHom_X, cartanHom_C, algebraMap_smul,
            h_smul_ofPoly_X_pow, ← map_smul, ← map_sub, Polynomial.smul_eq_C_mul,
            add_sub_cancel_right]
        rw [hv_eq] at hv_mem
        have hp' := derivative_ne_zero_of_one_le hp
        have hdegp' := natDegree_derivative_eq_sub_one hp
        have h1 : p.derivative = p.derivative.eraseLead +
            Polynomial.C p.derivative.leadingCoeff * Polynomial.X ^ (p.natDegree - 1) := by
          rw [← hdegp', Polynomial.eraseLead_add_C_mul_X_pow]
        have hsplit : Polynomial.X ^ (m + 1) * p.derivative =
            Polynomial.X ^ (m + 1) * p.derivative.eraseLead +
              Polynomial.C p.derivative.leadingCoeff * Polynomial.X ^ s := by
          conv_lhs => rw [h1]
          rw [mul_add]; congr 1
          rw [← mul_assoc, mul_comm (Polynomial.X ^ (m + 1)), mul_assoc, ← pow_add,
            show m + 1 + (p.natDegree - 1) = s by omega]
        have hlow_mem :
            ofPoly hu hg p C lam hlam X hX
              (Polynomial.X ^ (m + 1) * p.derivative.eraseLead) ∈ S := by
          set qlow : k[X] := Polynomial.X ^ (m + 1) * p.derivative.eraseLead
          rw [qlow.as_sum_support_C_mul_X_pow, map_sum]
          refine S.sum_mem fun j hj ↦ ?_
          rw [← Polynomial.smul_eq_C_mul, map_smul]; refine hsmul_k _ (ih j ?_)
          have hne0 : p.derivative.eraseLead ≠ 0 := fun h0 ↦ by simp [qlow, h0] at hj
          have hlt := hdegp' ▸
            (Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero p.derivative).resolve_right hne0
          have hj_le := Polynomial.le_natDegree_of_mem_supp j hj
          rw [show qlow.natDegree = (m + 1) + p.derivative.eraseLead.natDegree by
            rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne0,
              Polynomial.natDegree_X_pow]] at hj_le
          omega
        rw [hsplit, map_add, ← Polynomial.smul_eq_C_mul, map_smul] at hv_mem
        have hlc_mem : p.derivative.leadingCoeff •
            ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ s) ∈ S := by
          simpa only [add_sub_cancel_left] using S.sub_mem hv_mem hlow_mem
        have hinv := hsmul_k p.derivative.leadingCoeff⁻¹ hlc_mem
        rwa [smul_smul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp'), one_smul] at hinv
  refine eq_top_iff.mpr fun v _ ↦ ?_
  rw [← ofPoly_toPoly hu hg p C lam hlam X hX v,
    (toPoly hu hg p C lam hlam X hX v).as_sum_support_C_mul_X_pow, map_sum]
  refine S.sum_mem fun s _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul]; exact hsmul_k _ (hmono s)

/-- Explicit `k[X]`-module basis `{t^i e^p | i : Fin p.natDegree}` of `ExpModule` whenever
`1 ≤ p.natDegree`. -/
def cartanBasis : Module.Basis (Fin p.natDegree) k[X] (ExpModule hu hg p C lam hlam X hX) :=
  Module.Basis.mk (linearIndependent_cartanBasis hu hg hp C lam hlam X hX)
    (by rw [span_cartanBasis_eq_top hu hg hp C lam hlam X hX])

@[simp, grind =] theorem cartanBasis_apply (i : Fin p.natDegree) :
    cartanBasis hu hg hp C lam hlam X hX i =
      ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (i : ℕ)) := by simp [cartanBasis]

/-- Whenever `1 ≤ p.natDegree`, `ExpModule` is free over `k[X]`. -/
theorem moduleFree_polynomial : Module.Free k[X] (ExpModule hu hg p C lam hlam X hX) :=
  Module.Free.of_basis (cartanBasis hu hg hp C lam hlam X hX)

/-- Whenever `1 ≤ p.natDegree`, `ExpModule` is finitely generated over `k[X]`. -/
theorem moduleFinite_polynomial : Module.Finite k[X] (ExpModule hu hg p C lam hlam X hX) :=
  Module.Finite.of_basis (cartanBasis hu hg hp C lam hlam X hX)

/-- Whenever `1 ≤ p.natDegree`, the rank of `ExpModule` over `k[X]` equals `p.natDegree`. -/
theorem finrank_polynomial :
    Module.finrank k[X] (ExpModule hu hg p C lam hlam X hX) = p.natDegree := by
  rw [Module.finrank_eq_card_basis (cartanBasis hu hg hp C lam hlam X hX), Fintype.card_fin]

end CartanFree

section Simplicity

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (p : k[X]) (C lam : k)
  (hlam : lam ∈ (u + Polynomial.C C).roots) (X : Multiset k)
  (hX : X ≤ rootsWithout u C lam)

private lemma h_sub_smul_X_mul_pow (μ : k) (r : k[X]) (j : ℕ) :
    ∃ r' : k[X], (h k g - algebraMap k (SmithAlgebra k g) μ) •
        ofPoly hu hg p C lam hlam X hX (Polynomial.X * r * Polynomial.X ^ j) =
      ofPoly hu hg p C lam hlam X hX (Polynomial.X * r' * Polynomial.X ^ j) := by
  refine ⟨Polynomial.X * r.derivative + Polynomial.C ((j + 1 : ℕ) : k) * r +
      Polynomial.X * r * p.derivative + Polynomial.C (lam + 1 - μ) * r, ?_⟩
  rw [sub_smul, h_smul_ofPoly, algebraMap_smul, ← map_smul, ← map_sub]; congr 1
  have hderiv : (Polynomial.X * r * Polynomial.X ^ j).derivative =
      (Polynomial.X * r.derivative + Polynomial.C ((j + 1 : ℕ) : k) * r) * Polynomial.X ^ j := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      show Polynomial.X * r * (Polynomial.X ^ j).derivative =
        r * (Polynomial.X * (Polynomial.X ^ j).derivative) by ring,
      X_mul_derivative_X_pow, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  rw [hderiv, Polynomial.smul_eq_C_mul, map_sub]; ring

private lemma cartanHom_weylQ_smul_X_pow (Y : Multiset k) (j : ℕ) :
    ∃ r : k[X], cartanHom k g (weylQ Y) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) =
      ofPoly hu hg p C lam hlam X hX
        ((Polynomial.C ((Y.map fun μ ↦ lam + 1 + (j : k) - μ).prod) + Polynomial.X * r) *
          Polynomial.X ^ j) := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons μ s ih =>
    rcases ih with ⟨r, hr⟩; set c : k := (s.map fun a ↦ lam + 1 + (j : k) - a).prod
    obtain ⟨r', hr'⟩ := h_sub_smul_X_mul_pow hu hg p C lam hlam X hX μ r j
    refine ⟨Polynomial.C c * p.derivative + r', ?_⟩
    rw [weylQ_cons, map_mul, mul_smul, hr, add_mul, map_add, smul_add,
      show cartanHom k g (Polynomial.X - Polynomial.C μ) =
        h k g - algebraMap k (SmithAlgebra k g) μ by rw [map_sub, cartanHom_X, cartanHom_C], hr']
    have hlead : (h k g - algebraMap k (SmithAlgebra k g) μ) •
        ofPoly hu hg p C lam hlam X hX (Polynomial.C c * Polynomial.X ^ j) =
        ofPoly hu hg p C lam hlam X hX ((Polynomial.C ((lam + 1 + (j : k) - μ) * c) +
          Polynomial.X * (Polynomial.C c * p.derivative)) * Polynomial.X ^ j) := by
      rw [← Polynomial.smul_eq_C_mul, map_smul, smul_comm, sub_smul, h_smul_ofPoly_X_pow,
        algebraMap_smul, ← map_smul, ← map_sub, ← map_smul]
      congr 1; simp only [Polynomial.smul_eq_C_mul, map_mul, map_sub, pow_succ']; ring
    rw [hlead, ← map_add]; congr 1; simp only [Multiset.map_cons, Multiset.prod_cons, c]; ring

private lemma aeval_scaled_y_smul (hXeq : X = rootsWithout u C lam) (f q : k[X]) :
    Polynomial.aeval (u.leadingCoeff⁻¹ • y k g) f • ofPoly hu hg p C lam hlam X hX q =
      ofPoly hu hg p C lam hlam X hX (f * q) := by
  have hu_ne : u ≠ 0 := by
    have hdeg := one_le_natDegree_of_delta_ne_zero hu hg; intro h0; simp [h0] at hdeg
  have hP : weylP u C lam X = Polynomial.C u.leadingCoeff := by
    rw [hXeq, weylP_rootsWithout hlam]
  have hy1 : ∀ q' : k[X], (u.leadingCoeff⁻¹ • y k g) • ofPoly hu hg p C lam hlam X hX q' =
      ofPoly hu hg p C lam hlam X hX (Polynomial.X * q') := fun q' ↦ by
    rw [smul_assoc, y_smul_ofPoly, hP, cartanHom_C, algebraMap_smul, smul_smul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hu_ne), one_smul]
  have hypow : ∀ (m : ℕ) (q' : k[X]),
      (u.leadingCoeff⁻¹ • y k g) ^ m • ofPoly hu hg p C lam hlam X hX q' =
        ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m * q') := fun m ↦ by
    induction m with
    | zero => intro q'; simp
    | succ m ih => intro q'; rw [pow_succ', mul_smul, ih, hy1, ← mul_assoc, ← pow_succ']
  induction f using Polynomial.induction_on' generalizing q with
  | add f₁ f₂ hf₁ hf₂ => rw [map_add, add_smul, hf₁, hf₂, ← map_add, add_mul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_smul, algebraMap_smul, hypow, ← map_smul, Polynomial.smul_eq_C_mul,
      mul_assoc]

private lemma exists_X_pow_mem_of_ne_bot (hXeq : X = rootsWithout u C lam)
    {V : Submodule (SmithAlgebra k g) (ExpModule hu hg p C lam hlam X hX)} (hVbot : V ≠ ⊥) :
    ∃ i : ℕ, ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ i) ∈ V := by
  set y' : SmithAlgebra k g := u.leadingCoeff⁻¹ • y k g
  set E : SmithAlgebra k g :=
    h k g - algebraMap k (SmithAlgebra k g) (lam + 1) - y' * Polynomial.aeval y' p.derivative
  have hE1 : ∀ j : ℕ, E • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) =
      (j : k) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) := fun j ↦ by
    have hy' : ∀ q', y' • ofPoly hu hg p C lam hlam X hX q' =
        ofPoly hu hg p C lam hlam X hX (Polynomial.X * q') := fun q' ↦ by
      simpa only [Polynomial.aeval_X] using
        aeval_scaled_y_smul hu hg p C lam hlam X hX hXeq Polynomial.X q'
    rw [show E = h k g - algebraMap k (SmithAlgebra k g) (lam + 1) -
        y' * Polynomial.aeval y' p.derivative from rfl,
      sub_smul, sub_smul, h_smul_ofPoly_X_pow, algebraMap_smul, mul_smul,
      aeval_scaled_y_smul hu hg p C lam hlam X hX hXeq, hy', ← map_smul, ← map_sub, ← map_sub,
      ← map_smul]
    congr 1; simp only [Polynomial.smul_eq_C_mul, map_add, map_one, pow_succ']; ring
  have hE : ∀ (f : k[X]) (j : ℕ),
      Polynomial.aeval E f • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) =
        f.eval (j : k) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) := fun f j ↦ by
    induction f using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_smul, h₁, h₂, Polynomial.eval_add, add_smul]
    | monomial n c =>
      have hpow : ∀ m : ℕ, E ^ m • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) =
          (j : k) ^ m • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ j) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_smul, ih, smul_comm, hE1, smul_smul, mul_comm ((j : k) ^ m),
            ← pow_succ']
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, mul_smul, algebraMap_smul, hpow, smul_smul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVbot
  set q := toPoly hu hg p C lam hlam X hX v
  have hq0 : q ≠ 0 := fun h0 ↦ hv0 ((toPoly hu hg p C lam hlam X hX).injective (by simpa [q]))
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hq0
  let L : k[X] := ∏ j ∈ q.support.erase i, (Polynomial.X - Polynomial.C (j : k))
  have hLV : Polynomial.aeval E L • ofPoly hu hg p C lam hlam X hX q ∈ V := by
    rw [ofPoly_toPoly]; exact V.smul_mem _ hvV
  have hLval : Polynomial.aeval E L • ofPoly hu hg p C lam hlam X hX q =
      (q.coeff i * L.eval (i : k)) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ i) := by
    conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.smul_sum, Finset.sum_eq_single i]
    · rw [← Polynomial.smul_eq_C_mul, map_smul, smul_comm, hE, smul_smul, mul_comm]
    · intro j hj hji
      rw [← Polynomial.smul_eq_C_mul, map_smul, smul_comm, hE]
      have hz : L.eval (j : k) = 0 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hj⟩) (sub_self _)
      simp [hz]
    · intro hni; exact (hni hi).elim
  rw [hLval] at hLV
  have hLi : L.eval (i : k) ≠ 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun hcast ↦ (Finset.mem_erase.mp hj).1 (Nat.cast_injective hcast).symm
  have hne : q.coeff i * L.eval (i : k) ≠ 0 := mul_ne_zero (Polynomial.mem_support_iff.mp hi) hLi
  have hscaled := V.smul_mem (algebraMap k (SmithAlgebra k g) (q.coeff i * L.eval (i : k))⁻¹) hLV
  rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hscaled
  exact ⟨i, hscaled⟩

private lemma X_pow_mem_of_succ_mem (hXeq : X = rootsWithout u C lam)
    (hno : ∀ μ ∈ rootsWithout u C lam, ∀ n : ℕ, 1 ≤ n → μ - lam ≠ (n : k))
    {V : Submodule (SmithAlgebra k g) (ExpModule hu hg p C lam hlam X hX)} {m : ℕ}
    (hsucc_mem : ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) ∈ V) :
    ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) ∈ V := by
  set y' : SmithAlgebra k g := u.leadingCoeff⁻¹ • y k g
  obtain ⟨r, hr⟩ := cartanHom_weylQ_smul_X_pow hu hg p C lam hlam X hX X m
  set c_m : k := (X.map fun μ ↦ lam + 1 + (m : k) - μ).prod
  set z_tail : SmithAlgebra k g :=
    ((m + 1 : ℕ) : k) • Polynomial.aeval y' r +
      cartanHom k g (weylQ X) * Polynomial.aeval y' p.derivative
  have hx_eq : x k g • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) =
      (((m + 1 : ℕ) : k) * c_m) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) +
        z_tail • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) := by
    have ht1 : cartanHom k g (weylQ X) •
        ofPoly hu hg p C lam hlam X hX ((Polynomial.X ^ (m + 1)).derivative) =
        (((m + 1 : ℕ) : k) * c_m) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) +
          (((m + 1 : ℕ) : k) • Polynomial.aeval y' r) •
            ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) := by
      rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.C_eq_natCast,
        show ((m + 1 : ℕ) : k[X]) * Polynomial.X ^ m = ((m + 1 : ℕ) : k) • Polynomial.X ^ m by
          rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast],
        map_smul, smul_comm, hr, add_mul, map_add, smul_add, ← Polynomial.smul_eq_C_mul,
        map_smul, smul_smul, smul_assoc, aeval_scaled_y_smul hu hg p C lam hlam X hX hXeq,
        show Polynomial.X * r * Polynomial.X ^ m = r * Polynomial.X ^ (m + 1) by
          rw [pow_succ']; ring]
    have ht2 : cartanHom k g (weylQ X) •
        ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1) * p.derivative) =
        (cartanHom k g (weylQ X) * Polynomial.aeval y' p.derivative) •
          ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) := by
      rw [mul_smul, aeval_scaled_y_smul hu hg p C lam hlam X hX hXeq, mul_comm]
    rw [x_smul_ofPoly, map_add, smul_add, ht1, ht2, add_smul, add_assoc]
  have hx_mem : x k g • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) ∈ V :=
    V.smul_mem _ hsucc_mem
  rw [hx_eq] at hx_mem
  have htail_mem : z_tail • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1)) ∈ V :=
    V.smul_mem z_tail hsucc_mem
  have hlead_mem :
      (((m + 1 : ℕ) : k) * c_m) • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ m) ∈ V := by
    have hneg : -(z_tail • ofPoly hu hg p C lam hlam X hX (Polynomial.X ^ (m + 1))) ∈ V := by
      have hsm := V.smul_mem (algebraMap k (SmithAlgebra k g) (-1)) htail_mem
      rwa [algebraMap_smul, neg_one_smul] at hsm
    have hsub := V.add_mem hx_mem hneg
    rwa [← sub_eq_add_neg, add_sub_cancel_right] at hsub
  have hc_ne : c_m ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
    rcases Multiset.mem_map.mp h0 with ⟨μ, hμX, hμ0⟩
    refine hno μ (hXeq ▸ hμX) (m + 1) (Nat.succ_pos m) ?_
    rw [Nat.cast_add, Nat.cast_one]; linear_combination -hμ0
  have hne := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hc_ne
  have hscaled := V.smul_mem (algebraMap k (SmithAlgebra k g) (((m + 1 : ℕ) : k) * c_m)⁻¹) hlead_mem
  rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hscaled

/-- Simplicity criterion for `ExpModule` when `X = rootsWithout u C lam`: if no `μ ∈ X`
satisfies `μ - lam ∈ ℤ_{≥ 1}`, then `ExpModule` is a simple `SmithAlgebra k g`-module. -/
theorem isSimpleModule_of_eq (hXeq : X = rootsWithout u C lam)
    (hno : ∀ μ ∈ rootsWithout u C lam, ∀ n : ℕ, 1 ≤ n → μ - lam ≠ (n : k)) :
    IsSimpleModule (SmithAlgebra k g) (ExpModule hu hg p C lam hlam X hX) := by
  have : Nontrivial (ExpModule hu hg p C lam hlam X hX) :=
    ⟨⟨ofPoly hu hg p C lam hlam X hX 0, ofPoly hu hg p C lam hlam X hX 1,
      fun h01 ↦ zero_ne_one ((ofPoly hu hg p C lam hlam X hX).injective h01)⟩⟩
  rw [isSimpleModule_iff]; refine ⟨fun V ↦ ?_⟩
  by_cases hVbot : V = ⊥
  · exact Or.inl hVbot
  right
  obtain ⟨i, hi⟩ := exists_X_pow_mem_of_ne_bot hu hg p C lam hlam X hX hXeq hVbot
  have h1 : ofPoly hu hg p C lam hlam X hX 1 ∈ V := by
    induction i with
    | zero => simpa only [pow_zero] using hi
    | succ m ih => exact ih (X_pow_mem_of_succ_mem hu hg p C lam hlam X hX hXeq hno hi)
  refine eq_top_iff.mpr fun v _ ↦ ?_
  rw [← ofPoly_toPoly hu hg p C lam hlam X hX v,
    show ofPoly hu hg p C lam hlam X hX (toPoly hu hg p C lam hlam X hX v) =
      Polynomial.aeval (u.leadingCoeff⁻¹ • y k g) (toPoly hu hg p C lam hlam X hX v) •
        ofPoly hu hg p C lam hlam X hX 1 by
      rw [aeval_scaled_y_smul hu hg p C lam hlam X hX hXeq, mul_one]]
  exact V.smul_mem _ h1

end Simplicity

/-- Simplicity criterion for `ExpModule hu hg p C lam hlam (rootsWithout u C lam) le_rfl`: if no
`μ ∈ rootsWithout u C lam` satisfies `μ - lam ∈ ℤ_{≥ 1}`, then the module is simple. -/
theorem isSimpleModule {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {g u : k[X]} (hu : delta k u = g) (hg : g ≠ 0) (p : k[X]) (C lam : k)
    (hlam : lam ∈ (u + Polynomial.C C).roots)
    (hno : ∀ μ ∈ rootsWithout u C lam, ∀ n : ℕ, 1 ≤ n → μ - lam ≠ (n : k)) :
    IsSimpleModule (SmithAlgebra k g)
      (ExpModule hu hg p C lam hlam (rootsWithout u C lam) le_rfl) :=
  isSimpleModule_of_eq hu hg p C lam hlam (rootsWithout u C lam) le_rfl rfl hno

end ExpModule

end ExpModuleStructure

/-! ### 5. Example: the $\mathfrak{sl}_2$ polynomial representation -/

section Sl2Example

section Sl2Field

variable (k : Type*) [Field k]

/-- The potential `u(h) = -(1/2) h (h + 1)` associated to `g(h) = h`. -/
@[expose] def sl2ExampleU : k[X] := (-(1 / 2 : k)) • (Polynomial.X * (Polynomial.X + 1))

/-- Definitional unfolding of `sl2ExampleU`. -/
theorem sl2ExampleU_def :
    sl2ExampleU k = (-(1 / 2 : k)) • (Polynomial.X * (Polynomial.X + 1)) := rfl

/-- For the $\mathfrak{sl}_2$ example, `Q_{-1}(h) = h + 1`. -/
theorem weylQ_sl2Example : weylQ ({(-1 : k)} : Multiset k) = Polynomial.X + 1 := by
  rw [weylQ_singleton, map_neg, map_one, sub_neg_eq_add]

end Sl2Field

section Sl2CharZero

variable (k : Type*) [Field k] [CharZero k]

/-- The backward difference of `sl2ExampleU k` equals `Polynomial.X`. -/
theorem delta_sl2ExampleU : delta k (sl2ExampleU k) = Polynomial.X := by
  rw [sl2ExampleU_def, delta_apply, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp, sub_add_cancel]
  have hhalf : Polynomial.C (-(1 / 2 : k)) * Polynomial.C (-2 : k) = 1 := by
    rw [← map_mul]; norm_num
  have hneg2 : Polynomial.C (-2 : k) = -(2 : k[X]) := by rw [map_neg, map_ofNat]
  calc Polynomial.C (-(1 / 2 : k)) * ((Polynomial.X - 1) * Polynomial.X) -
        Polynomial.C (-(1 / 2 : k)) * (Polynomial.X * (Polynomial.X + 1))
      = Polynomial.C (-(1 / 2 : k)) * Polynomial.C (-2 : k) * Polynomial.X := by rw [hneg2]; ring
    _ = Polynomial.X := by rw [hhalf, one_mul]

/-- The multiset of roots of `sl2ExampleU k + 0` is `{0, -1}`. -/
theorem roots_sl2ExampleU_add_zero :
    (sl2ExampleU k + Polynomial.C 0).roots = (0 : k) ::ₘ {(-1 : k)} := by
  have hhalf : (-(1 / 2 : k)) ≠ 0 := by norm_num
  have hfact : sl2ExampleU k + Polynomial.C 0 = Polynomial.C (-(1 / 2 : k)) *
      ((Polynomial.X - Polynomial.C (0 : k)) * (Polynomial.X - Polynomial.C (-1 : k))) := by
    simp only [sl2ExampleU_def, Polynomial.C_0, add_zero, Polynomial.smul_eq_C_mul, sub_zero,
      map_neg, map_one, sub_neg_eq_add]
  have hprod_ne :
      (Polynomial.X - Polynomial.C (0 : k)) * (Polynomial.X - Polynomial.C (-1 : k)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [hfact, Polynomial.roots_C_mul _ hhalf, Polynomial.roots_mul hprod_ne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.singleton_add]

/-- `0` is a root of `sl2ExampleU k + C 0`. -/
theorem sl2Example_zero_mem_roots : (0 : k) ∈ (sl2ExampleU k + Polynomial.C 0).roots := by
  rw [roots_sl2ExampleU_add_zero]; exact Multiset.mem_cons_self 0 _

/-- The remaining roots of `sl2ExampleU k + C 0` after removing `{0}` equal `{-1}`. -/
theorem sl2Example_rootsWithout :
    rootsWithout (sl2ExampleU k) 0 0 = {(-1 : k)} := by
  classical
  rw [rootsWithout_def, roots_sl2ExampleU_add_zero, ← Multiset.singleton_add, add_tsub_cancel_left]

/-- For the $\mathfrak{sl}_2$ example, `P_{-1}(h) = -(1/2)`. -/
theorem weylP_sl2Example :
    weylP (sl2ExampleU k) 0 0 {(-1 : k)} = Polynomial.C (-(1 / 2 : k)) := by
  have hlc : (sl2ExampleU k).leadingCoeff = -(1 / 2 : k) := by
    have hmonic : (Polynomial.X * (Polynomial.X + 1 : k[X])).Monic :=
      Polynomial.monic_X.mul (Polynomial.monic_X_add_C 1)
    rw [sl2ExampleU_def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
  rw [← sl2Example_rootsWithout k, weylP_rootsWithout (sl2Example_zero_mem_roots k), hlc]

variable [IsAlgClosed k]

/-- The polynomial representation `k[t]` of `SmithAlgebra k Polynomial.X` obtained by specializing
`ExpModule` to `u = -(1/2) h (h + 1)`, `p = 0`, `C = 0`, `λ = 0`, `X = {-1}`. -/
abbrev Sl2PolyModule : Type _ :=
  ExpModule (delta_sl2ExampleU k) Polynomial.X_ne_zero (0 : k[X]) 0 0
    (sl2Example_zero_mem_roots k) {(-1 : k)} (sl2Example_rootsWithout k).ge

namespace Sl2PolyModule

/-- Canonical `k`-linear equivalence `k[X] ≃ₗ[k] Sl2PolyModule k`. -/
@[expose] def ofPoly : k[X] ≃ₗ[k] Sl2PolyModule k :=
  ExpModule.ofPoly (delta_sl2ExampleU k) Polynomial.X_ne_zero (0 : k[X]) 0 0
    (sl2Example_zero_mem_roots k) {(-1 : k)} (sl2Example_rootsWithout k).ge

/-- Explicit action `h • t^n = (n + 1) • t^n` on `Sl2PolyModule k`. -/
theorem h_smul_X_pow (n : ℕ) :
    h k Polynomial.X • ofPoly k (Polynomial.X ^ n) =
      ((n + 1 : ℕ) : k) • ofPoly k (Polynomial.X ^ n) := by
  rw [ofPoly, ExpModule.h_smul_ofPoly_X_pow, Polynomial.derivative_zero, mul_zero, zero_add,
    zero_add, ← map_smul, Polynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, add_comm (1 : k)]

/-- Explicit action `y • t^n = -(1/2) • t^(n + 1)` on `Sl2PolyModule k`. -/
theorem y_smul_X_pow (n : ℕ) :
    y k Polynomial.X • ofPoly k (Polynomial.X ^ n) =
      (-(1 / 2 : k)) • ofPoly k (Polynomial.X ^ (n + 1)) := by
  rw [ofPoly, ExpModule.y_smul_ofPoly, weylP_sl2Example, cartanHom_C, ExpModule.algebraMap_smul,
    ← pow_succ']

/-- Explicit action `x • 1 = 0` on `Sl2PolyModule k`. -/
theorem x_smul_one : x k Polynomial.X • ofPoly k 1 = 0 := by
  rw [ofPoly, ExpModule.x_smul_ofPoly, Polynomial.derivative_one, Polynomial.derivative_zero,
    mul_zero, add_zero, map_zero, smul_zero]

/-- Explicit action `x • t^n = (n * (n + 1)) • t^(n - 1)` on `Sl2PolyModule k`. -/
theorem x_smul_X_pow (n : ℕ) :
    x k Polynomial.X • ofPoly k (Polynomial.X ^ n) =
      ((n : k) * ((n : k) + 1)) • ofPoly k (Polynomial.X ^ (n - 1)) := by
  cases n with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul, zero_smul] using x_smul_one k
  | succ m =>
    have hadd : ((m + 1 : ℕ) : k) • ofPoly k (Polynomial.X ^ m) + ofPoly k (Polynomial.X ^ m) =
        (((m + 1 : ℕ) : k) + 1) • ofPoly k (Polynomial.X ^ m) := by rw [add_smul, one_smul]
    rw [ofPoly, ExpModule.x_smul_ofPoly, weylQ_sl2Example, Polynomial.derivative_X_pow,
      Polynomial.derivative_zero, mul_zero, add_zero, Nat.add_sub_cancel, Polynomial.C_eq_natCast,
      show ((m + 1 : ℕ) : k[X]) * Polynomial.X ^ m = ((m + 1 : ℕ) : k) • Polynomial.X ^ m by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast],
      map_smul, smul_comm, map_add, cartanHom_X, map_one, add_smul, one_smul, ← ofPoly,
      h_smul_X_pow, hadd, smul_smul]

/-- The polynomial $\mathfrak{sl}_2$-representation `Sl2PolyModule k` is simple. -/
theorem isSimpleModule : IsSimpleModule (SmithAlgebra k Polynomial.X) (Sl2PolyModule k) := by
  refine ExpModule.isSimpleModule_of_eq (delta_sl2ExampleU k) Polynomial.X_ne_zero (0 : k[X]) 0 0
    (sl2Example_zero_mem_roots k) {(-1 : k)} (sl2Example_rootsWithout k).ge
    (sl2Example_rootsWithout k).symm fun μ hμ n _ heq ↦ ?_
  rw [sl2Example_rootsWithout, Multiset.mem_singleton] at hμ; rw [hμ, sub_zero] at heq
  have h0 : ((n.succ : ℕ) : k) = 0 := by rw [Nat.cast_succ, ← heq]; ring
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) h0

end Sl2PolyModule

end Sl2CharZero

end Sl2Example

end Papers.arxiv_2308_07881
