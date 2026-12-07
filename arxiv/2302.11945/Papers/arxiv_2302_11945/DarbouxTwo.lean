module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2302_11945.Commutator

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cubic Symmetry Algebra of the 2D Darboux Space $D_{\mathrm{II}}$ (`arXiv:2302.11945`)

Formalization of Section 3.2 (2D Darboux space $D_{\mathrm{II}}$) of `arXiv:2302.11945v2`:
universal algebra `DarbouxTwoAlgebra`, Casimir centrality, `\eqref{eq:19}`, tangent-polynomial
calculus (`tanCoeffA`, `tanCoeffB`), Proposition 3.3, Remark 3.4, cyclic theorem $V_{m,n} = W$,
concrete `ℕ →₀ k` polynomial representations, and Section 3.2 errata counterexamples.
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxTwo

open Finset

private lemma comm_sq_right {A : Type*} [Ring A] {a b c : A} (h : a * b - b * a = c) :
    a * b ^ 2 - b ^ 2 * a = c * b + b * c := by rw [← h]; noncomm_ring

/-- Generator evaluation map `Fin 3 → A` sending `0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ f`. -/
@[expose] def tripleFn {A : Type*} (x₁ x₂ f : A) : Fin 3 → A | 0 => x₁ | 1 => x₂ | 2 => f
@[simp] theorem tripleFn_zero {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 0 = x₁ := rfl
@[simp] theorem tripleFn_one {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 1 = x₂ := rfl
@[simp] theorem tripleFn_two {A : Type*} (x₁ x₂ f : A) : tripleFn x₁ x₂ f 2 = f := rfl

section UniversalAlgebra

/-- Repaired scalar parameter `a = -2 * (a₁ * E + c₂)` in `[F, X₁] = a + b X₁²`. -/
@[expose] def darbouxTwoA {k : Type*} [CommRing k] (a₁ c₂ E : k) : k := -2 * (a₁ * E + c₂)
theorem darbouxTwoA_def {k : Type*} [CommRing k] (a₁ c₂ E : k) :
    darbouxTwoA a₁ c₂ E = -2 * (a₁ * E + c₂) := rfl

/-- Defining commutator relations `\eqref{eq:b}` for $D_{\mathrm{II}}$ at energy `E`. -/
@[expose] def IsDarbouxTwoTriple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (a₁ a₂ c₂ E : k) (x₁ x₂ f : A) : Prop :=
  x₁ * x₂ - x₂ * x₁ = f ∧
    x₁ * f - f * x₁ = (2 * (a₁ * E + c₂)) • (1 : A) + (2 : k) • x₁ ^ 2 ∧
    x₂ * f - f * x₂ = (-2 : k) • (x₁ * x₂ + x₂ * x₁) + (1 - 4 * a₂ * E) • x₁

theorem isDarbouxTwoTriple_def {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (a₁ a₂ c₂ E : k) (x₁ x₂ f : A) : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f =
      (x₁ * x₂ - x₂ * x₁ = f ∧ x₁ * f - f * x₁ = (2 * (a₁ * E + c₂)) • (1 : A) +
        (2 : k) • x₁ ^ 2 ∧ x₂ * f - f * x₂ = (-2 : k) • (x₁ * x₂ + x₂ * x₁) +
        (1 - 4 * a₂ * E) • x₁) := rfl
@[grind =] theorem isDarbouxTwoTriple_iff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {a₁ a₂ c₂ E : k} {x₁ x₂ f : A} : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f ↔ x₁ * x₂ - x₂ * x₁ = f ∧
      x₁ * f - f * x₁ = (2 * (a₁ * E + c₂)) • (1 : A) + (2 : k) • x₁ ^ 2 ∧
      x₂ * f - f * x₂ = (-2 : k) • (x₁ * x₂ + x₂ * x₁) + (1 - 4 * a₂ * E) • x₁ := Iff.rfl

theorem IsDarbouxTwoTriple.map {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (φ : A →ₐ[k] B) {a₁ a₂ c₂ E : k} {x₁ x₂ f : A}
    (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) :
    IsDarbouxTwoTriple a₁ a₂ c₂ E (φ x₁) (φ x₂) (φ f) :=
  ⟨by simpa only [map_sub, map_mul] using congrArg φ h.1,
   by simpa only [map_sub, map_mul, map_add, map_smul, map_one, map_pow] using congrArg φ h.2.1,
   by simpa only [map_sub, map_mul, map_add, map_smul] using congrArg φ h.2.2⟩

namespace DarbouxTwoAlgebra

/-- Generating relations on `FreeAlgebra k (Fin 3)` defining `DarbouxTwoAlgebra`. -/
inductive Rel (k : Type*) [CommRing k] (a₁ a₂ c₂ E : k) :
    FreeAlgebra k (Fin 3) → FreeAlgebra k (Fin 3) → Prop
  | x₁_x₂ : Rel k a₁ a₂ c₂ E (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 -
      FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) (FreeAlgebra.ι k 2)
  | x₁_f : Rel k a₁ a₂ c₂ E (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 -
      FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0) ((2 * (a₁ * E + c₂)) •
      (1 : FreeAlgebra k (Fin 3)) + (2 : k) • FreeAlgebra.ι k 0 ^ 2)
  | x₂_f : Rel k a₁ a₂ c₂ E (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 -
      FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1) ((-2 : k) • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 +
      FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) + (1 - 4 * a₂ * E) • FreeAlgebra.ι k 0)

end DarbouxTwoAlgebra

/-- Universal cubic symmetry algebra of $D_{\mathrm{II}}$ over `[CommRing k]`. -/
abbrev DarbouxTwoAlgebra (k : Type*) [CommRing k] (a₁ a₂ c₂ E : k) : Type _ :=
  RingQuot (DarbouxTwoAlgebra.Rel k a₁ a₂ c₂ E)

namespace DarbouxTwoAlgebra

section Presentation

variable {k : Type*} [CommRing k] {a₁ a₂ c₂ E : k}

/-- Generator `X₁` of `DarbouxTwoAlgebra`. -/
@[expose] def X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E :=
  RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 0)
/-- Generator `X₂` of `DarbouxTwoAlgebra`. -/
@[expose] def X₂ : DarbouxTwoAlgebra k a₁ a₂ c₂ E :=
  RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 1)
/-- Generator `F = [X₁, X₂]` of `DarbouxTwoAlgebra`. -/
@[expose] def F : DarbouxTwoAlgebra k a₁ a₂ c₂ E :=
  RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 2)
theorem X₁_def : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
    RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 0) := rfl
theorem X₂_def : (X₂ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
    RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 1) := rfl
theorem F_def : (F : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
    RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) (FreeAlgebra.ι k 2) := rfl

theorem isDarbouxTwoTriple_generators :
    IsDarbouxTwoTriple a₁ a₂ c₂ E (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) X₂ F :=
  ⟨by simpa [X₁_def, X₂_def, F_def, map_sub, map_mul] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_x₂ (k := k) (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E)),
   by simpa [X₁_def, F_def, map_sub, map_mul, map_add, map_smul, map_one, map_pow] using
      RingQuot.mkAlgHom_rel k (Rel.x₁_f (k := k) (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E)),
   by simpa [X₁_def, X₂_def, F_def, map_sub, map_mul, map_add, map_smul] using
      RingQuot.mkAlgHom_rel k (Rel.x₂_f (k := k) (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E))⟩
theorem X₁_mul_X₂_sub : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) * X₂ - X₂ * X₁ = F :=
  isDarbouxTwoTriple_generators.1
theorem X₁_mul_F_sub : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) * F - F * X₁ =
    (2 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) + (2 : k) • X₁ ^ 2 :=
  isDarbouxTwoTriple_generators.2.1
theorem X₂_mul_F_sub : (X₂ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) * F - F * X₂ =
    (-2 : k) • (X₁ * X₂ + X₂ * X₁) + (1 - 4 * a₂ * E) • X₁ := isDarbouxTwoTriple_generators.2.2

/-- Polynomial-derivation form `[f, x₁] = p(x₁)` for any `IsDarbouxTwoTriple`. -/
theorem comm_f_x₁_of_triple {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) :
    comm f x₁ = Polynomial.aeval x₁ (Polynomial.C (darbouxTwoA a₁ c₂ E) +
      Polynomial.C (-2 : k) * Polynomial.X ^ 2) := by
  rw [comm_def, show f * x₁ - x₁ * f = -(x₁ * f - f * x₁) by abel, h.2.1, map_add, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, darbouxTwoA_def,
    Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]; module

lemma lift_freeAlgebra_rel {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) {u v : FreeAlgebra k (Fin 3)}
    (hrel : Rel k a₁ a₂ c₂ E u v) :
    FreeAlgebra.lift k (tripleFn x₁ x₂ f) u = FreeAlgebra.lift k (tripleFn x₁ x₂ f) v := by
  cases hrel <;> simp [h.1, h.2.1, h.2.2]
lemma lift_mk_apply {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) (u : FreeAlgebra k (Fin 3)) :
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn x₁ x₂ f),
        fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel⟩
        (RingQuot.mkAlgHom k (Rel k a₁ a₂ c₂ E) u) = FreeAlgebra.lift k (tripleFn x₁ x₂ f) u :=
  RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k a₁ a₂ c₂ E)
    (FreeAlgebra.lift k (tripleFn x₁ x₂ f)) (fun _ _ hrel ↦ lift_freeAlgebra_rel h hrel) u

/-- Universal property of `DarbouxTwoAlgebra k a₁ a₂ c₂ E`. -/
@[expose] def lift {A : Type*} [Ring A] [Algebra k A] :
    {p : A × A × A // IsDarbouxTwoTriple a₁ a₂ c₂ E p.1 p.2.1 p.2.2} ≃
      (DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] A) where
  toFun p := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn p.1.1 p.1.2.1 p.1.2.2),
    fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ := ⟨(φ X₁, φ X₂, φ F), isDarbouxTwoTriple_generators.map φ⟩
  left_inv p := by ext <;> exact (lift_mk_apply p.2 _).trans (by simp)
  right_inv φ := by
    let φ' : RingQuot (Rel k a₁ a₂ c₂ E) →ₐ[k] A := φ
    change RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (tripleFn (φ X₁) (φ X₂) (φ F)),
      fun _ _ hrel ↦ lift_freeAlgebra_rel (isDarbouxTwoTriple_generators.map φ) hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k; apply FreeAlgebra.hom_ext; ext i
    fin_cases i <;> exact (lift_mk_apply (isDarbouxTwoTriple_generators.map φ) _).trans
      (by simp [φ', X₁_def, X₂_def, F_def])

@[simp, grind =] theorem lift_X₁ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxTwoTriple a₁ a₂ c₂ E p.1 p.2.1 p.2.2}) : lift p X₁ = p.1.1 :=
  (lift_mk_apply p.2 (FreeAlgebra.ι k 0)).trans (by simp)
@[simp, grind =] theorem lift_X₂ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxTwoTriple a₁ a₂ c₂ E p.1 p.2.1 p.2.2}) :
    lift p X₂ = p.1.2.1 := (lift_mk_apply p.2 (FreeAlgebra.ι k 1)).trans (by simp)
@[simp, grind =] theorem lift_F {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A // IsDarbouxTwoTriple a₁ a₂ c₂ E p.1 p.2.1 p.2.2}) : lift p F = p.1.2.2 :=
  (lift_mk_apply p.2 (FreeAlgebra.ι k 2)).trans (by simp)
@[simp, grind =] theorem lift_symm_apply {A : Type*} [Ring A] [Algebra k A]
    (φ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] A) :
    (lift.symm φ : A × A × A) = (φ X₁, φ X₂, φ F) := rfl
@[ext (iff := false)] theorem algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {φ ψ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] A}
    (h₁ : φ X₁ = ψ X₁) (h₂ : φ X₂ = ψ X₂) (hF : φ F = ψ F) : φ = ψ :=
  lift.symm.injective (by ext <;> assumption)

theorem induction_on {motive : DarbouxTwoAlgebra k a₁ a₂ c₂ E → Prop}
    (w : DarbouxTwoAlgebra k a₁ a₂ c₂ E)
    (halg : ∀ r : k, motive (algebraMap k (DarbouxTwoAlgebra k a₁ a₂ c₂ E) r))
    (hX₁ : motive X₁) (hX₂ : motive X₂) (hF : motive F)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k a₁ a₂ c₂ E) w
  induction u with
  | grade0 r => rw [AlgHom.commutes]; exact halg r | grade1 i => fin_cases i <;> assumption
  | mul _ _ ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem mem_center_of_commute_generators {z : DarbouxTwoAlgebra k a₁ a₂ c₂ E}
    (h₁ : X₁ * z = z * X₁) (h₂ : X₂ * z = z * X₂) (hF : F * z = z * F) :
    z ∈ Subalgebra.center k (DarbouxTwoAlgebra k a₁ a₂ c₂ E) := by
  rw [Subalgebra.mem_center_iff]; intro w; induction w using induction_on with
  | halg r => exact Algebra.commutes r z | hX₁ => exact h₁ | hX₂ => exact h₂ | hF => exact hF
  | hadd _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | hmul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end Presentation

section CasimirAndEq19

variable {k : Type*} [CommRing k] {a₁ a₂ c₂ E : k}

/-- Central Casimir $K_2 = F^2 - 2 (X_1^2 X_2 + X_2 X_1^2) + (5 - 4 a_2 E) X_1^2 -
4(a_1 E + c_2) X_2$. -/
@[expose] def casimir : DarbouxTwoAlgebra k a₁ a₂ c₂ E :=
  F ^ 2 - (2 : k) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) + (5 - 4 * a₂ * E) • X₁ ^ 2 -
    (4 * (a₁ * E + c₂)) • X₂
theorem casimir_def : (casimir : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
    F ^ 2 - (2 : k) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) + (5 - 4 * a₂ * E) • X₁ ^ 2 -
      (4 * (a₁ * E + c₂)) • X₂ := rfl

private lemma casimir_center_aux {A : Type*} [Ring A] [Algebra k A] {x₁ x₂ f : A}
    {α β : k} (h12 : x₁ * x₂ - x₂ * x₁ = f)
    (h1f : x₁ * f - f * x₁ = (2 * α) • (1 : A) + (2 : k) • x₁ ^ 2)
    (h2f : x₂ * f - f * x₂ = (-2 : k) • (x₁ * x₂ + x₂ * x₁) + β • x₁) :
    let K : A := f ^ 2 - (2 : k) • (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) + (β + 4) • x₁ ^ 2 - (4 * α) • x₂
    x₁ * K = K * x₁ ∧ x₂ * K = K * x₂ ∧ f * K = K * f := by
  intro K
  have hf1 : f * x₁ - x₁ * f = -((2 * α) • (1 : A) + (2 : k) • x₁ ^ 2) := by rw [← h1f]; abel
  have hf2 : f * x₂ - x₂ * f = -((-2 : k) • (x₁ * x₂ + x₂ * x₁) + β • x₁) := by rw [← h2f]; abel
  have hK1 : x₁ * K = K * x₁ := by
    have hF2 : x₁ * f ^ 2 - f ^ 2 * x₁ = (4 * α) • f + (2 : k) • (x₁ ^ 2 * f + f * x₁ ^ 2) := by
      rw [comm_sq_right h1f]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]; module
    have h0 : x₁ * (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * x₁ =
        x₁ ^ 2 * f + f * x₁ ^ 2 := by rw [← h12]; noncomm_ring
    apply sub_eq_zero.mp
    rw [show x₁ * K - K * x₁ = (x₁ * f ^ 2 - f ^ 2 * x₁) - (2 : k) • (x₁ * (x₁ ^ 2 * x₂ +
          x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * x₁) + (β + 4) • (x₁ * x₁ ^ 2 - x₁ ^ 2 * x₁) -
          (4 * α) • (x₁ * x₂ - x₂ * x₁) by
        simp only [K, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
      hF2, h0, show x₁ * x₁ ^ 2 - x₁ ^ 2 * x₁ = 0 by noncomm_ring, h12]; module
  have hK2 : x₂ * K = K * x₂ := by
    have hF2 : x₂ * f ^ 2 - f ^ 2 * x₂ = (-2 : k) • ((x₁ * x₂ + x₂ * x₁) * f +
        f * (x₁ * x₂ + x₂ * x₁)) + β • (x₁ * f + f * x₁) := by
      rw [comm_sq_right h2f]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
    have h112 : x₂ * (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * x₂ =
        -(f * x₁ * x₂ + x₁ * f * x₂ + x₂ * f * x₁ + x₂ * x₁ * f) := by rw [← h12]; noncomm_ring
    have hx1sq : x₂ * x₁ ^ 2 - x₁ ^ 2 * x₂ = -(x₁ * f + f * x₁) := by rw [← h12]; noncomm_ring
    have hcomb : (-2 : k) • ((x₁ * x₂ + x₂ * x₁) * f + f * (x₁ * x₂ + x₂ * x₁)) +
        (2 : k) • (f * x₁ * x₂ + x₁ * f * x₂ + x₂ * f * x₁ + x₂ * x₁ * f) =
        (4 : k) • (x₁ * f + f * x₁) := by
      have hid : ((x₁ * x₂ + x₂ * x₁) * f + f * (x₁ * x₂ + x₂ * x₁)) -
          (f * x₁ * x₂ + x₁ * f * x₂ + x₂ * f * x₁ + x₂ * x₁ * f) =
          x₁ * (x₂ * f - f * x₂) - (x₂ * f - f * x₂) * x₁ := by noncomm_ring
      rw [h2f, show x₁ * ((-2 : k) • (x₁ * x₂ + x₂ * x₁) + β • x₁) - ((-2 : k) •
          (x₁ * x₂ + x₂ * x₁) + β • x₁) * x₁ = (-2 : k) • (x₁ * (x₁ * x₂ + x₂ * x₁) -
          (x₁ * x₂ + x₂ * x₁) * x₁) by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
        show x₁ * (x₁ * x₂ + x₂ * x₁) - (x₁ * x₂ + x₂ * x₁) * x₁ = x₁ * f + f * x₁ by
          rw [← h12]; noncomm_ring] at hid
      have h := congrArg ((-2 : k) • ·) hid
      rw [smul_sub, smul_smul, show (-2 : k) * -2 = 4 by ring] at h
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at h; rw [← h]; module)
    apply sub_eq_zero.mp
    rw [show x₂ * K - K * x₂ = (x₂ * f ^ 2 - f ^ 2 * x₂) - (2 : k) • (x₂ * (x₁ ^ 2 * x₂ +
          x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * x₂) + (β + 4) • (x₂ * x₁ ^ 2 - x₁ ^ 2 * x₂)
        by simp only [K, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
      hF2, h112, hx1sq, show (-2 : k) • ((x₁ * x₂ + x₂ * x₁) * f + f * (x₁ * x₂ + x₂ * x₁)) +
          β • (x₁ * f + f * x₁) - (2 : k) • -(f * x₁ * x₂ + x₁ * f * x₂ + x₂ * f * x₁ +
          x₂ * x₁ * f) + (β + 4) • -(x₁ * f + f * x₁) = ((-2 : k) • ((x₁ * x₂ + x₂ * x₁) * f +
          f * (x₁ * x₂ + x₂ * x₁)) + (2 : k) • (f * x₁ * x₂ + x₁ * f * x₂ + x₂ * f * x₁ +
          x₂ * x₁ * f)) - (4 : k) • (x₁ * f + f * x₁) by module, hcomb, sub_self]
  have hKf : f * K = K * f := by
    have hf1sq : f * x₁ ^ 2 - x₁ ^ 2 * f = -(4 * α) • x₁ - (4 : k) • x₁ ^ 3 := by
      rw [comm_sq_right hf1]; simp only [neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, ← pow_succ, ← pow_succ']; module
    have hT : x₁ ^ 2 * (x₁ * x₂ + x₂ * x₁) + (x₁ * x₂ + x₂ * x₁) * x₁ ^ 2 =
        (2 : k) • (x₁ ^ 3 * x₂ + x₂ * x₁ ^ 3) + (f * x₁ ^ 2 - x₁ ^ 2 * f) := by
      rw [← h12, two_smul]; noncomm_ring
    have h112 : f * (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * f =
        -(4 * α) • (x₁ * x₂ + x₂ * x₁) - (2 * β) • x₁ ^ 3 +
          (2 : k) • (f * x₁ ^ 2 - x₁ ^ 2 * f) := by
      calc f * (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) - (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * f
          = (f * x₁ ^ 2 - x₁ ^ 2 * f) * x₂ + x₂ * (f * x₁ ^ 2 - x₁ ^ 2 * f) -
              (x₁ ^ 2 * (x₂ * f - f * x₂) + (x₂ * f - f * x₂) * x₁ ^ 2) := by noncomm_ring
        _ = -(4 * α) • (x₁ * x₂ + x₂ * x₁) - (4 : k) • (x₁ ^ 3 * x₂ + x₂ * x₁ ^ 3) + (2 : k) •
              (x₁ ^ 2 * (x₁ * x₂ + x₂ * x₁) + (x₁ * x₂ + x₂ * x₁) * x₁ ^ 2) - (2 * β) • x₁ ^ 3 := by
            rw [hf1sq, h2f]; simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
              mul_smul_comm, ← mul_assoc, show x₁ ^ 2 * x₁ = x₁ ^ 3 by rw [← pow_succ],
              show x₁ * x₁ ^ 2 = x₁ ^ 3 by rw [← pow_succ']]; module
        _ = _ := by rw [hT]; module
    apply sub_eq_zero.mp
    rw [show f * K - K * f = -(2 : k) • (f * (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) -
          (x₁ ^ 2 * x₂ + x₂ * x₁ ^ 2) * f) + (β + 4) • (f * x₁ ^ 2 - x₁ ^ 2 * f) -
          (4 * α) • (f * x₂ - x₂ * f) by
        simp only [K, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        rw [show f * f ^ 2 = f ^ 2 * f by noncomm_ring]; module, h112, hf1sq, hf2]; module
  exact ⟨hK1, hK2, hKf⟩

/-- Over any `[CommRing k]`, `casimir` lies in `Subalgebra.center k`. -/
theorem casimir_mem_center :
    (casimir : DarbouxTwoAlgebra k a₁ a₂ c₂ E) ∈
      Subalgebra.center k (DarbouxTwoAlgebra k a₁ a₂ c₂ E) := by
  have h := casimir_center_aux (k := k) (α := a₁ * E + c₂) (β := 1 - 4 * a₂ * E)
    X₁_mul_X₂_sub X₁_mul_F_sub X₂_mul_F_sub
  rw [casimir_def, show (5 - 4 * a₂ * E : k) = 1 - 4 * a₂ * E + 4 by ring]
  exact mem_center_of_commute_generators h.1 h.2.1 h.2.2

/-- Scaled left-hand side of `\eqref{eq:19}` cleared of the denominator `3` over `[CommRing k]`. -/
@[expose] def eq19LHS : DarbouxTwoAlgebra k a₁ a₂ c₂ E :=
  (3 : k) • F ^ 2 - (4 : k) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) - (4 : k) • (X₁ * X₂ * X₁) +
    (11 - 12 * a₂ * E) • X₁ ^ 2 - (12 * (a₁ * E + c₂)) • X₂ +
    (2 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E)
theorem eq19LHS_def : (eq19LHS : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
    (3 : k) • F ^ 2 - (4 : k) • (X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2) - (4 : k) • (X₁ * X₂ * X₁) +
      (11 - 12 * a₂ * E) • X₁ ^ 2 - (12 * (a₁ * E + c₂)) • X₂ +
      (2 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) := rfl

/-- Exact algebraic relation `eq19LHS = 3 • casimir + (6 * (a₁ * E + c₂)) • 1`. -/
theorem eq19LHS_eq_casimir :
    (eq19LHS : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
      (3 : k) • casimir + (6 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) := by
  have hd : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) ^ 2 * X₂ + X₂ * X₁ ^ 2 -
      (2 : k) • (X₁ * X₂ * X₁) = (2 * (a₁ * E + c₂)) • 1 + (2 : k) • X₁ ^ 2 := by
    rw [show X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2 - (2 : k) • (X₁ * X₂ * X₁) =
      X₁ * (X₁ * X₂ - X₂ * X₁) - (X₁ * X₂ - X₂ * X₁) * X₁ by rw [two_smul]; noncomm_ring,
      X₁_mul_X₂_sub, X₁_mul_F_sub]
  have hsum : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) ^ 2 * X₂ + X₂ * X₁ ^ 2 =
      (2 : k) • (X₁ * X₂ * X₁) + (2 * (a₁ * E + c₂)) • 1 + (2 : k) • X₁ ^ 2 :=
    eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hd; rw [← hd]; module)
  rw [eq19LHS_def, casimir_def, hsum]; module

/-- Fundamental identity for the `X₂` recurrence in Proposition 3.3. -/
theorem four_mul_X₂_mul_X₁_sq_add :
    (4 : k) • ((X₂ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) * (X₁ ^ 2 + (a₁ * E + c₂) • 1)) =
      F ^ 2 - (4 : k) • (F * X₁) + (1 - 4 * a₂ * E) • X₁ ^ 2 -
        (4 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) - casimir := by
  have h2 : (X₁ : DarbouxTwoAlgebra k a₁ a₂ c₂ E) ^ 2 * X₂ + X₂ * X₁ ^ 2 = (2 : k) • (X₂ * X₁ ^ 2) +
      (2 : k) • (F * X₁) + (2 * (a₁ * E + c₂)) • 1 + (2 : k) • X₁ ^ 2 := by
    rw [show X₁ ^ 2 * X₂ + X₂ * X₁ ^ 2 = 2 • (X₂ * X₁ ^ 2) + (X₁ * (X₁ * X₂ - X₂ * X₁) +
      (X₁ * X₂ - X₂ * X₁) * X₁) by noncomm_ring, X₁_mul_X₂_sub,
      show X₁ * F + F * X₁ = (2 : k) • (F * X₁) + (X₁ * F - F * X₁) by rw [two_smul]; noncomm_ring,
      X₁_mul_F_sub, two_smul]; module
  rw [casimir_def, h2]; simp only [mul_add, mul_smul_comm, mul_one]; module

end CasimirAndEq19

section FieldEq19
variable {k : Type*} [Field k] {a₁ a₂ c₂ E : k}
/-- Over `[Field k]`, the literal left-hand side of `\eqref{eq:19}`. -/
@[expose] def eq19 : DarbouxTwoAlgebra k a₁ a₂ c₂ E := (1 / 3 : k) • eq19LHS
theorem eq19_def : (eq19 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) = (1 / 3 : k) • eq19LHS := rfl
theorem eq19_eq_zero_iff_casimir [CharZero k] :
    (eq19 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) = 0 ↔ (casimir : DarbouxTwoAlgebra k a₁ a₂ c₂ E) =
      (-2 * (a₁ * E + c₂)) • (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) := by
  rw [show (eq19 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) = casimir + (2 * (a₁ * E + c₂)) •
    (1 : DarbouxTwoAlgebra k a₁ a₂ c₂ E) by rw [eq19_def, eq19LHS_eq_casimir]; module,
    add_eq_zero_iff_eq_neg, ← neg_smul, neg_mul]
end FieldEq19

end DarbouxTwoAlgebra

end UniversalAlgebra

section TangentCalculus

/-- Repaired even-order tangent-polynomial coefficient sequence `a^{(k)}(p)`. -/
@[expose] def tanCoeffA : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, _ + 1 => 0
  | p + 1, 0 => 2 * tanCoeffA p 0 + 6 * tanCoeffA p 1
  | p + 1, k + 1 => 2 * (k + 1) * (2 * k + 1) * tanCoeffA p k +
      2 * (2 * (k + 1) + 1) ^ 2 * tanCoeffA p (k + 1) +
      (2 * (k + 1) + 2) * (2 * (k + 1) + 3) * tanCoeffA p (k + 2)
/-- Repaired odd-order tangent-polynomial coefficient sequence `b^{(k)}(p)`. -/
@[expose] def tanCoeffB (p : ℕ) : ℕ → ℕ
  | 0 => tanCoeffA p 0
  | k + 1 => (2 * k + 1) * tanCoeffA p k + (2 * k + 3) * tanCoeffA p (k + 1)
@[simp] theorem tanCoeffA_zero_zero : tanCoeffA 0 0 = 1 := rfl
@[simp] theorem tanCoeffA_zero_succ (k : ℕ) : tanCoeffA 0 (k + 1) = 0 := rfl
@[simp] theorem tanCoeffB_zero (p : ℕ) : tanCoeffB p 0 = tanCoeffA p 0 := rfl
theorem tanCoeffA_succ_zero (p : ℕ) :
    tanCoeffA (p + 1) 0 = 2 * tanCoeffA p 0 + 6 * tanCoeffA p 1 := rfl
theorem tanCoeffA_succ_succ (p k : ℕ) :
    tanCoeffA (p + 1) (k + 1) = 2 * (k + 1) * (2 * k + 1) * tanCoeffA p k +
      2 * (2 * (k + 1) + 1) ^ 2 * tanCoeffA p (k + 1) +
      (2 * (k + 1) + 2) * (2 * (k + 1) + 3) * tanCoeffA p (k + 2) := rfl
theorem tanCoeffB_succ (p k : ℕ) :
    tanCoeffB p (k + 1) = (2 * k + 1) * tanCoeffA p k + (2 * k + 3) * tanCoeffA p (k + 1) := rfl
theorem tanCoeffA_values_zero :
    tanCoeffA 1 0 = 2 ∧ tanCoeffA 2 0 = 16 ∧ tanCoeffA 3 0 = 272 := by decide
theorem tanCoeffA_eq_zero_of_lt {p k : ℕ} (hk : p < k) : tanCoeffA p k = 0 := by
  induction p generalizing k with
  | zero => cases k with | zero => omega | succ k => simp
  | succ p ih => cases k with | zero => omega | succ k =>
      rw [tanCoeffA_succ_succ, ih (by omega), ih (by omega), ih (by omega)]; ring
theorem tanCoeffB_eq_zero_of_lt {p k : ℕ} (hk : p + 1 < k) : tanCoeffB p k = 0 := by
  cases k with | zero => omega | succ k =>
    rw [tanCoeffB_succ, tanCoeffA_eq_zero_of_lt (by omega),
      tanCoeffA_eq_zero_of_lt (by omega)]; ring
theorem tanCoeffA_succ_eq_tanCoeffB (p k : ℕ) :
    tanCoeffA (p + 1) k = 2 * k * tanCoeffB p k + (2 * k + 2) * tanCoeffB p (k + 1) := by
  rcases k with _ | k
  · rw [tanCoeffA_succ_zero, tanCoeffB_succ]; ring
  · rw [tanCoeffA_succ_succ, tanCoeffB_succ, tanCoeffB_succ]; ring

private lemma polyDerive_quad_succ {R : Type*} [CommRing R] (a b c : R) (i j m : ℕ) :
    polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2)
      (c • (Polynomial.C a ^ i * Polynomial.C b ^ j * Polynomial.X ^ (m + 1))) =
      (c * ((m + 1 : ℕ) : R)) • (Polynomial.C a ^ (i + 1) * Polynomial.C b ^ j * Polynomial.X ^ m) +
        (c * ((m + 1 : ℕ) : R)) •
          (Polynomial.C a ^ i * Polynomial.C b ^ (j + 1) * Polynomial.X ^ (m + 2)) := by
  rw [polyDerive_apply, Polynomial.derivative_smul]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_pow,
    Polynomial.derivative_X, zero_mul, mul_zero, add_zero, zero_add, mul_one, Nat.add_sub_cancel,
    Algebra.smul_def, map_mul, map_natCast, pow_succ (Polynomial.C a) i,
    pow_succ (Polynomial.C b) j]
  rw [show (Polynomial.X : Polynomial R) ^ (m + 2) = Polynomial.X ^ m * Polynomial.X ^ 2 by
    rw [← pow_add]]; ring

/-- Exact polynomial formulas for `(polyDerive (C a + C b * X^2))^[n] X` for `n = 2p, 2p+1`. -/
theorem iterate_polyDerive_even_odd {R : Type*} [CommRing R] (a b : R) (p : ℕ) :
    ((polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2))^[2 * p] Polynomial.X =
        ∑ k ∈ range (p + 1), (tanCoeffA p k : R) •
          (Polynomial.C a ^ (p - k) * Polynomial.C b ^ (p + k) * Polynomial.X ^ (2 * k + 1))) ∧
      ((polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2))^[2 * p + 1] Polynomial.X =
        ∑ k ∈ range (p + 2), (tanCoeffB p k : R) •
          (Polynomial.C a ^ (p + 1 - k) * Polynomial.C b ^ (p + k) * Polynomial.X ^ (2 * k))) := by
  let D := polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2)
  let mE (q k : ℕ) : Polynomial R :=
    Polynomial.C a ^ (q - k) * Polynomial.C b ^ (q + k) * Polynomial.X ^ (2 * k + 1)
  let mO (q k : ℕ) : Polynomial R :=
    Polynomial.C a ^ (q + 1 - k) * Polynomial.C b ^ (q + k) * Polynomial.X ^ (2 * k)
  have hstep1 (q : ℕ) : D (∑ k ∈ range (q + 1), (tanCoeffA q k : R) • mE q k) =
      ∑ k ∈ range (q + 2), (tanCoeffB q k : R) • mO q k := by
    rw [map_sum, show ∑ k ∈ range (q + 1), D ((tanCoeffA q k : R) • mE q k) =
        ∑ k ∈ range (q + 1), ((tanCoeffA q k : R) * (2 * k + 1 : ℕ)) • mO q k +
          ∑ k ∈ range (q + 1), ((tanCoeffA q k : R) * (2 * k + 1 : ℕ)) • mO q (k + 1) from by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_; dsimp only [D, mE, mO]
      rw [polyDerive_quad_succ, Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk)),
        Nat.add_sub_add_right, show q + k + 1 = q + (k + 1) by omega,
        show 2 * k + 2 = 2 * (k + 1) by omega]]
    have hz : ((tanCoeffA q (q + 1) : R) * (2 * (q + 1 : ℕ) + 1 : ℕ)) • mO q (q + 1) = 0 := by
      rw [tanCoeffA_eq_zero_of_lt (Nat.lt_succ_self q)]; simp
    conv_lhs => arg 1; rw [← add_zero (∑ k ∈ range (q + 1), _), ← hz,
      ← sum_range_succ (fun k ↦ ((tanCoeffA q k : R) * (2 * k + 1 : ℕ)) • mO q k) (q + 1)]
    rw [sum_range_succ' (fun k ↦ ((tanCoeffA q k : R) * (2 * k + 1 : ℕ)) • mO q k) (q + 1),
      sum_range_succ' (fun k ↦ (tanCoeffB q k : R) • mO q k) (q + 1),
      add_right_comm _ _ (∑ k ∈ range (q + 1), _)]
    refine congrArg₂ (· + ·) ?_ (by simp [tanCoeffB_zero])
    rw [add_comm, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [tanCoeffB_succ, ← add_smul]; congr 1; push_cast; ring
  have hstep2 (q : ℕ) : D (∑ k ∈ range (q + 2), (tanCoeffB q k : R) • mO q k) =
      ∑ k ∈ range (q + 2), (tanCoeffA (q + 1) k : R) • mE (q + 1) k := by
    rw [map_sum, sum_range_succ', show D ((tanCoeffB q 0 : R) • mO q 0) = 0 by
        simp [D, mO, polyDerive_apply, Polynomial.derivative_pow], add_zero,
      show ∑ k ∈ range (q + 1), D ((tanCoeffB q (k + 1) : R) • mO q (k + 1)) =
        ∑ k ∈ range (q + 1), ((tanCoeffB q (k + 1) : R) * (2 * k + 2 : ℕ)) • mE (q + 1) k +
          ∑ k ∈ range (q + 1), ((tanCoeffB q (k + 1) : R) * (2 * (k + 1) : ℕ)) •
            mE (q + 1) (k + 1) from by
        rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_; dsimp only [D, mO, mE]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, polyDerive_quad_succ,
          Nat.add_sub_add_right, Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hk)),
          show q + (k + 1) = q + 1 + k by omega, show q + 1 + k + 1 = q + 1 + (k + 1) by omega,
          show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]]
    have hz : ((tanCoeffB q (q + 1 + 1) : R) * (2 * (q + 1) + 2 : ℕ)) • mE (q + 1) (q + 1) = 0 := by
      rw [tanCoeffB_eq_zero_of_lt (by omega)]; simp
    have h0' : ((tanCoeffB q 0 : R) * ((2 * 0 : ℕ) : R)) • mE (q + 1) 0 = 0 := by simp
    conv_lhs => arg 1; rw [← add_zero (∑ k ∈ range (q + 1), _), ← hz, ← sum_range_succ
      (fun k ↦ ((tanCoeffB q (k + 1) : R) * (2 * k + 2 : ℕ)) • mE (q + 1) k) (q + 1)]
    conv_lhs => arg 2; rw [← add_zero (∑ k ∈ range (q + 1), _), ← h0', ← sum_range_succ'
      (fun k ↦ ((tanCoeffB q k : R) * ((2 * k : ℕ) : R)) • mE (q + 1) k) (q + 1)]
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by
      rw [tanCoeffA_succ_eq_tanCoeffB, add_comm, ← add_smul]; congr 1; push_cast; ring
  induction p with
  | zero =>
    have he0 : ∑ k ∈ range 1, (tanCoeffA 0 k : R) • mE 0 k = Polynomial.X := by simp [mE]
    refine ⟨he0.symm, ?_⟩; change D Polynomial.X = _; conv_lhs => rw [← he0]; exact hstep1 0
  | succ p ih =>
    have he : D^[2 * (p + 1)] Polynomial.X =
        ∑ k ∈ range (p + 2), (tanCoeffA (p + 1) k : R) • mE (p + 1) k := by
      rw [show 2 * (p + 1) = (2 * p + 1) + 1 by ring, Function.iterate_succ_apply', ih.2]
      exact hstep2 p
    exact ⟨he, by rw [Function.iterate_succ_apply', he]; exact hstep1 (p + 1)⟩

theorem iterate_polyDerive_even {R : Type*} [CommRing R] (a b : R) (p : ℕ) :
    (polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2))^[2 * p] Polynomial.X =
      ∑ k ∈ range (p + 1), (tanCoeffA p k : R) •
        (Polynomial.C a ^ (p - k) * Polynomial.C b ^ (p + k) * Polynomial.X ^ (2 * k + 1)) :=
  (iterate_polyDerive_even_odd a b p).1
theorem iterate_polyDerive_odd {R : Type*} [CommRing R] (a b : R) (p : ℕ) :
    (polyDerive (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2))^[2 * p + 1] Polynomial.X =
      ∑ k ∈ range (p + 2), (tanCoeffB p k : R) •
        (Polynomial.C a ^ (p + 1 - k) * Polynomial.C b ^ (p + k) * Polynomial.X ^ (2 * k)) :=
  (iterate_polyDerive_even_odd a b p).2
theorem adIter_f_even_of_triple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {a₁ a₂ c₂ E : k} {x₁ x₂ f : A} (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p) x₁ = ∑ j ∈ range (p + 1), ((tanCoeffA p j : k) *
      darbouxTwoA a₁ c₂ E ^ (p - j) * (-2 : k) ^ (p + j)) • x₁ ^ (2 * j + 1) := by
  rw [adIter_eq_iterate_polyDerive (DarbouxTwoAlgebra.comm_f_x₁_of_triple h),
    iterate_polyDerive_even, map_sum]
  exact sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def, mul_assoc]
theorem adIter_f_odd_of_triple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {a₁ a₂ c₂ E : k} {x₁ x₂ f : A} (h : IsDarbouxTwoTriple a₁ a₂ c₂ E x₁ x₂ f) (p : ℕ) :
    adIter f (2 * p + 1) x₁ = ∑ j ∈ range (p + 2), ((tanCoeffB p j : k) *
      darbouxTwoA a₁ c₂ E ^ (p + 1 - j) * (-2 : k) ^ (p + j)) • x₁ ^ (2 * j) := by
  rw [adIter_eq_iterate_polyDerive (DarbouxTwoAlgebra.comm_f_x₁_of_triple h),
    iterate_polyDerive_odd, map_sum]
  exact sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def, mul_assoc]

end TangentCalculus

section RepAndCyclic

open DarbouxTwoAlgebra

/-- Quadratic tangent polynomial `a + (-2) X^2` for $D_{\mathrm{II}}$. -/
@[expose] noncomputable def darbouxTwoPoly {k : Type*} [CommRing k] (a₁ c₂ E : k) : Polynomial k :=
  Polynomial.C (darbouxTwoA a₁ c₂ E) + Polynomial.C (-2 : k) * Polynomial.X ^ 2
/-- Coefficient `c_{m,l}` in Proposition 3.3 `\eqref{eq:x1}`. -/
@[expose] noncomputable def prop33C {k : Type*} [CommRing k] (a₁ c₂ E st : k) (m l : ℕ) : k :=
  ((-1 : ℤ) ^ (m - l - 1) * (m.choose l : ℤ) : k) *
    Polynomial.eval st ((polyDerive (darbouxTwoPoly a₁ c₂ E))^[m - l] Polynomial.X)
/-- Coefficient `d_{m,l}` in the `X₁^2 + a₁ E + c₂` expansion. -/
@[expose] noncomputable def prop33D {k : Type*} [CommRing k] (a₁ c₂ E st : k) (m l : ℕ) : k :=
  -(2 * st * prop33C a₁ c₂ E st m l) +
    ∑ j ∈ Ico (l + 1) m, prop33C a₁ c₂ E st m j * prop33C a₁ c₂ E st j l

/-- Repaired Proposition 3.3: action of `ρ X₁` on `(ρ F ^ m) Ψ`. -/
theorem prop33_X₁ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (m : ℕ) : ρ X₁ ((ρ F ^ m) Ψ) = st • ((ρ F ^ m) Ψ) -
      ∑ l ∈ range m, (((-1 : ℤ) ^ (m - l - 1) * (m.choose l : ℤ) : k)) •
        (Polynomial.eval st ((polyDerive (darbouxTwoPoly a₁ c₂ E))^[m - l] Polynomial.X) •
          (ρ F ^ l) Ψ) := by
  simpa only [darbouxTwoPoly] using apply_pow_of_comm_aeval hΨ
    (comm_f_x₁_of_triple (isDarbouxTwoTriple_generators.map ρ)) m
theorem prop33_X₁_eq {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (m : ℕ) : ρ X₁ ((ρ F ^ m) Ψ) =
      st • ((ρ F ^ m) Ψ) - ∑ l ∈ range m, prop33C a₁ c₂ E st m l • ((ρ F ^ l) Ψ) := by
  rw [prop33_X₁ ρ hΨ m]; congr 1; exact sum_congr rfl fun l _ ↦ by rw [prop33C, smul_smul]

private lemma sum_range_sum_range_swap {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (m : ℕ) :
    ∑ l ∈ range m, ∑ i ∈ range l, f l i = ∑ i ∈ range m, ∑ l ∈ Ico (i + 1) m, f l i := by
  induction m with | zero => simp | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Ico_self, sum_empty, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ (sum_Ico_succ_top (mem_range.mp hi) _).symm

/-- Action of `ρ X₁ ^ 2 + (a₁ * E + c₂) • 1` on `(ρ F ^ m) Ψ`. -/
theorem prop33_X₁_sq_add {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (m : ℕ) :
    (ρ X₁ ^ 2 + (a₁ * E + c₂) • (1 : Module.End k V)) ((ρ F ^ m) Ψ) =
      (st ^ 2 + a₁ * E + c₂) • ((ρ F ^ m) Ψ) +
        ∑ l ∈ range m, prop33D a₁ c₂ E st m l • ((ρ F ^ l) Ψ) := by
  let c := prop33C a₁ c₂ E st; let v (j : ℕ) := (ρ F ^ j) Ψ
  have h1 : ρ X₁ (ρ X₁ (v m)) = st • (ρ X₁ (v m)) - ∑ l ∈ range m, c m l • (ρ X₁ (v l)) := by
    conv_lhs => rw [prop33_X₁_eq ρ hΨ m, map_sub, map_smul, map_sum]
    congr 1; exact sum_congr rfl fun l _ ↦ map_smul (ρ X₁) _ _
  have h2 : ∑ l ∈ range m, c m l • (ρ X₁ (v l)) = ∑ l ∈ range m, (st * c m l) • (v l) -
      ∑ i ∈ range m, (∑ l ∈ Ico (i + 1) m, c m l * c l i) • (v i) := by
    rw [show ∑ l ∈ range m, c m l • ρ X₁ (v l) =
        ∑ l ∈ range m, ((st * c m l) • v l - ∑ i ∈ range l, (c m l * c l i) • v i) from
      sum_congr rfl fun l _ ↦ by
        rw [prop33_X₁_eq ρ hΨ l, smul_sub, smul_smul, mul_comm (c m l) st, smul_sum]
        congr 1; exact sum_congr rfl fun i _ ↦ smul_smul _ _ _,
      sum_sub_distrib, sum_range_sum_range_swap]
    congr 1; exact sum_congr rfl fun i _ ↦ (sum_smul (s := Ico (i + 1) m)).symm
  rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, sq, mul_apply_eq_comp]
  change ρ X₁ (ρ X₁ (v m)) + (a₁ * E + c₂) • v m = _; rw [h1, h2]
  conv_lhs => arg 1; arg 1; rw [prop33_X₁_eq ρ hΨ m, smul_sub, smul_smul, ← sq, smul_sum]
  rw [show st ^ 2 • v m - ∑ x ∈ range m, st • c m x • v x - (∑ l ∈ range m, (st * c m l) • v l -
      ∑ i ∈ range m, (∑ l ∈ Ico (i + 1) m, c m l * c l i) • v i) =
      st ^ 2 • v m + ∑ l ∈ range m, prop33D a₁ c₂ E st m l • v l by
    simp only [sub_eq_add_neg, neg_add, neg_neg, ← sum_neg_distrib, add_assoc]
    congr 1; rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by rw [prop33D]; module]; module

/-- Repaired Proposition 3.3: triangular recurrence for `ρ X₂ ((ρ F ^ m) Ψ)`. -/
theorem prop33_X₂_recurrence {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st k₂ : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (hK : ρ casimir Ψ = k₂ • Ψ) (m : ℕ) :
    (4 * (st ^ 2 + a₁ * E + c₂)) • ρ X₂ ((ρ F ^ m) Ψ) +
        ∑ l ∈ range m, (4 * prop33D a₁ c₂ E st m l) • ρ X₂ ((ρ F ^ l) Ψ) =
      (ρ F ^ (m + 2)) Ψ - (4 * st) • ((ρ F ^ (m + 1)) Ψ) +
        ((1 - 4 * a₂ * E) * st ^ 2 - 4 * (a₁ * E + c₂) - k₂) • ((ρ F ^ m) Ψ) +
        ∑ l ∈ range m, ((4 * prop33C a₁ c₂ E st m l) • ((ρ F ^ (l + 1)) Ψ) +
          ((1 - 4 * a₂ * E) * prop33D a₁ c₂ E st m l) • ((ρ F ^ l) Ψ)) := by
  have hid := congrArg (fun op : Module.End k V ↦ op ((ρ F ^ m) Ψ))
    (congrArg ρ (four_mul_X₂_mul_X₁_sq_add (k := k) (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E)))
  have hcas_m : ρ casimir ((ρ F ^ m) Ψ) = k₂ • ((ρ F ^ m) Ψ) := by
    have h1 := congrArg (fun op : Module.End k V ↦ op Ψ)
      (congrArg ρ (Subalgebra.mem_center_iff.mp casimir_mem_center (F ^ m)))
    simp only [map_mul, map_pow, mul_apply_eq_comp] at h1; rw [← h1, hK, map_smul]
  have hsq : (ρ X₁ ^ 2) ((ρ F ^ m) Ψ) =
      st ^ 2 • ((ρ F ^ m) Ψ) + ∑ l ∈ range m, prop33D a₁ c₂ E st m l • ((ρ F ^ l) Ψ) := by
    have h := prop33_X₁_sq_add ρ hΨ m
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at h; rw [← h]; module)
  have hlhs : (4 : k) • ρ (X₂ * (X₁ ^ 2 + (a₁ * E + c₂) • 1)) ((ρ F ^ m) Ψ) =
      (4 * (st ^ 2 + a₁ * E + c₂)) • ρ X₂ ((ρ F ^ m) Ψ) +
        ∑ l ∈ range m, (4 * prop33D a₁ c₂ E st m l) • ρ X₂ ((ρ F ^ l) Ψ) := by
    rw [map_mul, map_add, map_pow, map_smul, map_one, mul_apply_eq_comp,
      prop33_X₁_sq_add ρ hΨ m, map_add, map_smul, map_sum, smul_add, smul_smul, smul_sum]
    congr 1; exact sum_congr rfl fun l _ ↦ by rw [map_smul, smul_smul]
  have hfx1 : (4 : k) • ρ (F * X₁) ((ρ F ^ m) Ψ) = (4 * st) • ((ρ F ^ (m + 1)) Ψ) -
      ∑ l ∈ range m, (4 * prop33C a₁ c₂ E st m l) • ((ρ F ^ (l + 1)) Ψ) := by
    have hFp (n : ℕ) : ρ F ((ρ F ^ n) Ψ) = (ρ F ^ (n + 1)) Ψ := by rw [pow_succ', mul_apply_eq_comp]
    rw [map_mul, mul_apply_eq_comp, prop33_X₁_eq ρ hΨ m, map_sub, map_smul, map_sum, smul_sub,
      smul_smul, smul_sum, hFp m]; congr 1; exact sum_congr rfl fun l _ ↦ by
      rw [map_smul, hFp l, smul_smul]
  simp only [map_sub, map_add, map_pow, map_smul, map_one, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self] at hid
  rw [hlhs, show (ρ F ^ 2) ((ρ F ^ m) Ψ) = (ρ F ^ (m + 2)) Ψ by
    rw [← mul_apply_eq_comp, ← pow_add, add_comm 2 m]] at hid
  rw [hid, hfx1, hsq, hcas_m, smul_add, smul_smul, smul_sum,
    show ∑ x ∈ range m, (1 - 4 * a₂ * E) • prop33D a₁ c₂ E st m x • (ρ F ^ x) Ψ =
      ∑ l ∈ range m, ((1 - 4 * a₂ * E) * prop33D a₁ c₂ E st m l) • (ρ F ^ l) Ψ from
      sum_congr rfl fun _ _ ↦ smul_smul _ _ _, sum_add_distrib]; module

/-- Cyclic `F`-submodule `W` generated by `Ψ`. -/
@[expose] def cyclicSpan {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V) (Ψ : V) :
    Submodule k V := Submodule.span k {w | ∃ j : ℕ, w = (ρ F ^ j) Ψ}
/-- Monomial `X₂^n F^m`-submodule `V_{m,n}` generated by `Ψ`. -/
@[expose] def monomialSpan {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V) (Ψ : V) :
    Submodule k V := Submodule.span k {w | ∃ n m : ℕ, w = (ρ X₂ ^ n * ρ F ^ m) Ψ}

/-- Repaired Remark 3.4: `ρ X₂ ((ρ F ^ m) Ψ)` lies in `γ⁻¹ • ψ_{m+3}` plus the
span of `{ψ_1, ..., ψ_{m+2}}`. -/
theorem remark34_X₂_eq_add_span {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st k₂ : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (hK : ρ casimir Ψ = k₂ • Ψ)
    {u : kˣ} (hu : (u : k) = 4 * (st ^ 2 + a₁ * E + c₂)) (m : ℕ) :
    ∃ w ∈ Submodule.span k {v | ∃ j ≤ m + 1, v = (ρ F ^ j) Ψ},
      ρ X₂ ((ρ F ^ m) Ψ) = (↑u⁻¹ : k) • ((ρ F ^ (m + 2)) Ψ) + w := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let S := Submodule.span k {v | ∃ j ≤ m + 1, v = (ρ F ^ j) Ψ}
    have hm : ∀ j ≤ m + 1, (ρ F ^ j) Ψ ∈ S := fun j hj ↦ Submodule.subset_span ⟨j, hj, rfl⟩
    have hX2_lt : ∀ l ∈ range m, ρ X₂ ((ρ F ^ l) Ψ) ∈ S := fun l hl ↦ by
      have hlm : l < m := mem_range.mp hl; obtain ⟨wl, hwl, heq⟩ := ih l hlm
      have hsub : Submodule.span k {v | ∃ j ≤ l + 1, v = (ρ F ^ j) Ψ} ≤ S :=
        Submodule.span_mono fun v ⟨j, hj, hv⟩ ↦ ⟨j, by omega, hv⟩
      rw [heq]; exact S.add_mem (S.smul_mem _ (hm (l + 2) (by omega))) (hsub hwl)
    set w0 := -(4 * st) • ((ρ F ^ (m + 1)) Ψ) +
      ((1 - 4 * a₂ * E) * st ^ 2 - 4 * (a₁ * E + c₂) - k₂) • ((ρ F ^ m) Ψ) +
      ∑ l ∈ range m, ((4 * prop33C a₁ c₂ E st m l) • ((ρ F ^ (l + 1)) Ψ) +
        ((1 - 4 * a₂ * E) * prop33D a₁ c₂ E st m l) • ((ρ F ^ l) Ψ)) -
      ∑ l ∈ range m, (4 * prop33D a₁ c₂ E st m l) • ρ X₂ ((ρ F ^ l) Ψ)
    have h1 : (4 * (st ^ 2 + a₁ * E + c₂)) • ρ X₂ ((ρ F ^ m) Ψ) = (ρ F ^ (m + 2)) Ψ + w0 := by
      have hrec := prop33_X₂_recurrence ρ hΨ hK m
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hrec; dsimp [w0]; rw [← hrec]; module)
    have hw : w0 ∈ S := S.sub_mem (S.add_mem (S.add_mem (S.smul_mem _ (hm (m + 1) le_rfl))
      (S.smul_mem _ (hm m (Nat.le_succ m)))) (S.sum_mem fun l hl ↦ S.add_mem
        (S.smul_mem _ (hm (l + 1) (Nat.le_succ_of_le (mem_range.mp hl))))
        (S.smul_mem _ (hm l (le_trans (mem_range.mp hl).le (Nat.le_succ m))))))
      (S.sum_mem fun l hl ↦ S.smul_mem _ (hX2_lt l hl))
    refine ⟨(↑u⁻¹ : k) • w0, S.smul_mem _ hw, ?_⟩
    have hmul := congrArg (fun v : V ↦ (↑u⁻¹ : k) • v) h1
    rwa [← hu, smul_smul, Units.inv_mul, one_smul, smul_add] at hmul

/-- When `4 * (st^2 + a₁ E + c₂)` is a unit and `ρ casimir Ψ = k₂ • Ψ`, `V_{m,n} = W`. -/
theorem submodule_monomials_eq_cyclic {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {a₁ a₂ c₂ E st k₂ : k} (ρ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k V)
    {Ψ : V} (hΨ : ρ X₁ Ψ = st • Ψ) (hK : ρ casimir Ψ = k₂ • Ψ)
    (hγ : IsUnit (4 * (st ^ 2 + a₁ * E + c₂))) : monomialSpan ρ Ψ = cyclicSpan ρ Ψ := by
  obtain ⟨u, hu⟩ := hγ
  have hX2_F (m : ℕ) : ρ X₂ ((ρ F ^ m) Ψ) ∈ cyclicSpan ρ Ψ := by
    obtain ⟨w, hw, heq⟩ := remark34_X₂_eq_add_span ρ hΨ hK hu m
    have hle : Submodule.span k {v | ∃ j ≤ m + 1, v = (ρ F ^ j) Ψ} ≤ cyclicSpan ρ Ψ :=
      Submodule.span_mono fun v ⟨j, _, hv⟩ ↦ ⟨j, hv⟩
    rw [heq]; exact (cyclicSpan ρ Ψ).add_mem
      ((cyclicSpan ρ Ψ).smul_mem _ (Submodule.subset_span ⟨m + 2, rfl⟩)) (hle hw)
  have hX2_inv (w : V) (hw : w ∈ cyclicSpan ρ Ψ) : ρ X₂ w ∈ cyclicSpan ρ Ψ := by
    induction hw using Submodule.span_induction with
    | mem v hv => rcases hv with ⟨j, rfl⟩; exact hX2_F j | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact (cyclicSpan ρ Ψ).add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact (cyclicSpan ρ Ψ).smul_mem c hx
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr fun w ⟨j, hw⟩ ↦ Submodule.subset_span ⟨0, j, by simp [hw]⟩)
  rintro w ⟨n, m, rfl⟩; induction n with
  | zero => simp only [pow_zero, one_mul]; exact Submodule.subset_span ⟨m, rfl⟩
  | succ n ih => rw [pow_succ', mul_assoc, mul_apply_eq_comp]; exact hX2_inv _ ih

end RepAndCyclic

section ConcretePolyRep

/-- Polynomial multiplication operator `t` on `ℕ →₀ k`. -/
@[expose] noncomputable def polyMulT (k : Type*) [CommRing k] : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun n : ℕ ↦ Finsupp.single (n + 1) 1
/-- Polynomial differentiation operator `∂_t` on `ℕ →₀ k`. -/
@[expose] noncomputable def polyDiffT (k : Type*) [CommRing k] : Module.End k (ℕ →₀ k) :=
  Finsupp.linearCombination k fun n : ℕ ↦
    match n with | 0 => 0 | n + 1 => ((n + 1 : ℕ) : k) • Finsupp.single n 1
@[simp] theorem polyMulT_single {k : Type*} [CommRing k] (n : ℕ) :
    polyMulT k (Finsupp.single n 1) = Finsupp.single (n + 1) 1 := by simp [polyMulT]
@[simp] theorem polyDiffT_zero {k : Type*} [CommRing k] :
    polyDiffT k (Finsupp.single 0 1) = 0 := by simp [polyDiffT]
@[simp] theorem polyDiffT_succ {k : Type*} [CommRing k] (n : ℕ) :
    polyDiffT k (Finsupp.single (n + 1) 1) = ((n + 1 : ℕ) : k) • Finsupp.single n 1 := by
  simp [polyDiffT]

/-- Canonical Weyl commutator `[∂_t, t] = 1` on `ℕ →₀ k`. -/
theorem polyDiffT_mul_polyMulT_sub (k : Type*) [CommRing k] :
    polyDiffT k * polyMulT k - polyMulT k * polyDiffT k = 1 := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, LinearMap.comp_apply,
    Finsupp.lsingle_apply]
  rcases n with _ | m
  · simp
  · rw [polyMulT_single, polyDiffT_succ, polyDiffT_succ, map_smul, polyMulT_single,
      ← sub_smul, show ((m + 2 : ℕ) : k) - ((m + 1 : ℕ) : k) = 1 by push_cast; ring, one_smul]

/-- Universal Weyl construction: `v * u - u * v = 1` yields `IsDarbouxTwoTriple`. -/
theorem isDarbouxTwoTriple_of_weyl {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (a₁ a₂ c₂ E : k) {u v : A} (hvu : v * u - u * v = 1) :
    IsDarbouxTwoTriple a₁ a₂ c₂ E u
      ((u ^ 2 + (a₁ * E + c₂) • (1 : A)) * v ^ 2 + ((1 - 4 * a₂ * E) / 4) • (1 : A))
      ((-2 : k) • ((u ^ 2 + (a₁ * E + c₂) • (1 : A)) * v)) := by
  set α : k := a₁ * E + c₂; set γ : k := (1 - 4 * a₂ * E) / 4; set q : A := u ^ 2 + α • (1 : A)
  have huv : u * v - v * u = -1 := by rw [← hvu]; abel
  have hqu : u * q = q * u := by simp only [q, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, ← pow_succ, ← pow_succ']
  refine ⟨?_, ?_, ?_⟩
  · have huv2 : u * v ^ 2 - v ^ 2 * u = (-2 : k) • v := by
      rw [comm_sq_right huv, neg_mul, mul_neg, one_mul, mul_one]; module
    rw [show u * (q * v ^ 2 + γ • 1) - (q * v ^ 2 + γ • 1) * u = q * (u * v ^ 2 - v ^ 2 * u) by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
          ← mul_assoc u q, hqu]; noncomm_ring, huv2, mul_smul_comm]
  · rw [show u * ((-2 : k) • (q * v)) - ((-2 : k) • (q * v)) * u = (-2 : k) • (q * (u * v - v * u))
      by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← mul_assoc u q, hqu]; noncomm_ring,
      huv, mul_neg, mul_one, smul_neg]; simp only [q]; module
  · have hvq : v * q - q * v = (2 : k) • u := by
      rw [← show v * u ^ 2 - u ^ 2 * v = (2 : k) • u by
        rw [comm_sq_right hvu, one_mul, mul_one, two_smul]]
      simp only [q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    have hvuv : (2 : k) • (v * u * v) = u * v ^ 2 + v ^ 2 * u := by
      have h0 := show (v * u * v - u * v ^ 2) - (v ^ 2 * u - v * u * v) = 0 by
        rw [show (v * u * v - u * v ^ 2) - (v ^ 2 * u - v * u * v) = (v * u - u * v) * v -
          v * (v * u - u * v) by noncomm_ring, hvu, one_mul, mul_one, sub_self]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at h0; rw [← h0]; module)
    have hqv : q * v ^ 2 * (q * v) - q * v * (q * v ^ 2) = q * (u * v ^ 2 + v ^ 2 * u) := by
      rw [show q * v ^ 2 * (q * v) - q * v * (q * v ^ 2) = q * (v * (v * q - q * v) * v) by
        noncomm_ring, hvq, mul_smul_comm, smul_mul_assoc, hvuv]
    rw [show (q * v ^ 2 + γ • 1) * ((-2 : k) • (q * v)) - ((-2 : k) • (q * v)) * (q * v ^ 2 + γ • 1)
      = (-2 : k) • (q * v ^ 2 * (q * v) - q * v * (q * v ^ 2)) by
        simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]; module,
      hqv, mul_add, ← mul_assoc q u, ← hqu, mul_assoc u q, ← mul_assoc q (v ^ 2) u,
      show (1 - 4 * a₂ * E : k) = 4 * γ by dsimp [γ]; ring]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]; module

/-- Concrete 1D polynomial representation of `DarbouxTwoAlgebra` on `ℕ →₀ k`. -/
@[expose] noncomputable def darbouxTwoRep {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k) :
    DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k (ℕ →₀ k) :=
  DarbouxTwoAlgebra.lift ⟨(polyMulT k,
      (polyMulT k ^ 2 + (a₁ * E + c₂) • (1 : Module.End k (ℕ →₀ k))) * polyDiffT k ^ 2 +
        ((1 - 4 * a₂ * E) / 4) • 1,
      (-2 : k) • ((polyMulT k ^ 2 + (a₁ * E + c₂) • 1) * polyDiffT k)),
    isDarbouxTwoTriple_of_weyl a₁ a₂ c₂ E (polyDiffT_mul_polyMulT_sub k)⟩
@[simp] theorem darbouxTwoRep_X₁_single {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k)
    (n : ℕ) : darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.X₁ (Finsupp.single n 1) =
      Finsupp.single (n + 1) 1 := by simp [darbouxTwoRep]
theorem darbouxTwoRep_X₁_pow_single {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k) (n : ℕ) :
    (darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.X₁ ^ n) (Finsupp.single 0 1) =
      Finsupp.single n 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, darbouxTwoRep_X₁_single]
theorem darbouxTwoRep_F_single_zero {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k) :
    darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.F (Finsupp.single 0 1) = 0 := by
  simp [darbouxTwoRep, mul_apply_eq_comp]
theorem darbouxTwoRep_F_single_succ {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k) (n : ℕ) :
    darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.F (Finsupp.single (n + 1) 1) =
      (-2 * ((n + 1 : ℕ) : k)) • Finsupp.single (n + 2) 1 +
        (-2 * ((n + 1 : ℕ) : k) * (a₁ * E + c₂)) • Finsupp.single n 1 := by
  simp only [darbouxTwoRep, DarbouxTwoAlgebra.lift_F, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.add_apply, one_apply_eq_self, polyDiffT_succ, map_smul, sq, polyMulT_single,
    smul_add, smul_smul]; congr 1; congr 1; ring
theorem darbouxTwoRep_nontrivial {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k) :
    darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.X₁ (Finsupp.single 0 1) = Finsupp.single 1 1 ∧
      Finsupp.single 1 (1 : k) ≠ 0 := ⟨darbouxTwoRep_X₁_single a₁ a₂ c₂ E 0, by simp⟩

/-- Dual Weyl representation on `ℕ →₀ k` where `Finsupp.single 0 1` is an `X₁`-eigenvector. -/
@[expose] noncomputable def darbouxTwoEigRep {k : Type*} [Field k] [CharZero k]
    (a₁ a₂ c₂ E s₀ : k) : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] Module.End k (ℕ →₀ k) :=
  DarbouxTwoAlgebra.lift ⟨(polyDiffT k + s₀ • 1,
      ((polyDiffT k + s₀ • 1) ^ 2 + (a₁ * E + c₂) • 1) * (-polyMulT k) ^ 2 +
        ((1 - 4 * a₂ * E) / 4) • 1,
      (-2 : k) • (((polyDiffT k + s₀ • 1) ^ 2 + (a₁ * E + c₂) • 1) * (-polyMulT k))),
    isDarbouxTwoTriple_of_weyl a₁ a₂ c₂ E (by
      rw [show (-polyMulT k) * (polyDiffT k + s₀ • 1) - (polyDiffT k + s₀ • 1) * (-polyMulT k) =
        polyDiffT k * polyMulT k - polyMulT k * polyDiffT k by
        simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul,
          mul_one, smul_neg]; abel, polyDiffT_mul_polyMulT_sub])⟩
theorem darbouxTwoEigRep_X₁_base {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E s₀ : k) :
    darbouxTwoEigRep a₁ a₂ c₂ E s₀ DarbouxTwoAlgebra.X₁ (Finsupp.single 0 1) =
      s₀ • Finsupp.single 0 1 := by simp [darbouxTwoEigRep]

private lemma casimir_of_weyl {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (a₁ a₂ c₂ E : k) {u v : A} (hvu : v * u - u * v = 1) :
    let α : k := a₁ * E + c₂; let γ : k := (1 - 4 * a₂ * E) / 4; let q : A := u ^ 2 + α • (1 : A)
    let x₂ : A := q * v ^ 2 + γ • (1 : A); let f : A := (-2 : k) • (q * v)
    f ^ 2 - (2 : k) • (u ^ 2 * x₂ + x₂ * u ^ 2) + (5 - 4 * a₂ * E) • u ^ 2 - (4 * α) • x₂ =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • (1 : A) := by
  intro α γ q x₂ f
  let φ : DarbouxTwoAlgebra k a₁ a₂ c₂ E →ₐ[k] A :=
    DarbouxTwoAlgebra.lift ⟨(u, x₂, f), isDarbouxTwoTriple_of_weyl a₁ a₂ c₂ E hvu⟩
  have hrel := congrArg φ (DarbouxTwoAlgebra.four_mul_X₂_mul_X₁_sq_add (k := k)
    (a₁ := a₁) (a₂ := a₂) (c₂ := c₂) (E := E))
  simp only [φ, map_sub, map_add, map_smul, map_mul, map_pow, map_one,
    DarbouxTwoAlgebra.lift_X₁, DarbouxTwoAlgebra.lift_X₂, DarbouxTwoAlgebra.lift_F,
    DarbouxTwoAlgebra.casimir_def] at hrel
  have hvq : v * q = q * v + (2 : k) • u := by
    have hv1 : v * u = u * v + 1 := by rw [← hvu]; abel
    have hvu2 : v * u ^ 2 = u ^ 2 * v + (2 : k) • u := by
      calc v * u ^ 2 = (v * u) * u := by rw [sq, ← mul_assoc]
        _ = (u * v + 1) * u := by rw [hv1]
        _ = u * (v * u) + u := by noncomm_ring
        _ = u * (u * v + 1) + u := by rw [hv1]
        _ = u ^ 2 * v + (2 : k) • u := by rw [sq, two_smul]; noncomm_ring
    simp only [q, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hvu2]; abel
  have hvu1 : v * u = u * v + 1 := by rw [← hvu]; abel
  have hqu : q * u = u * q := by
    simp only [q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← pow_succ,
      ← pow_succ']
  have hf_part : f ^ 2 - (4 : k) • (f * u) =
      (4 : k) • (q ^ 2 * v ^ 2) + (16 : k) • (q * u * v) + (8 : k) • q := by
    have hf2 : f ^ 2 = (4 : k) • (q ^ 2 * v ^ 2) + (8 : k) • (q * u * v) := by
      calc f ^ 2 = (4 : k) • (q * (v * q) * v) := by
            simp only [f, sq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; congr 1; ring
        _ = (4 : k) • (q * (q * v + (2 : k) • u) * v) := by rw [hvq]
        _ = (4 : k) • (q ^ 2 * v ^ 2) + (8 : k) • (q * u * v) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, sq,
              mul_assoc]; congr 1; congr 1; ring
    have h4fu : -(4 : k) • (f * u) = (8 : k) • (q * (v * u)) := by
      dsimp only [f]
      rw [smul_mul_assoc, smul_smul, mul_assoc]
      congr 1; ring
    have h4fu' : -(4 : k) • (f * u) = (8 : k) • (q * u * v) + (8 : k) • q := by
      calc -(4 : k) • (f * u) = (8 : k) • (q * (v * u)) := h4fu
        _ = (8 : k) • (q * (u * v + 1)) := by rw [hvu1]
        _ = (8 : k) • (q * u * v) + (8 : k) • q := by
          simp only [mul_add, mul_one, smul_add, mul_assoc]
    rw [sub_eq_add_neg, hf2, ← neg_smul, h4fu']; module
  have hv2q : v ^ 2 * q = q * v ^ 2 + (4 : k) • (u * v) + (2 : k) • (1 : A) := by
    calc v ^ 2 * q = v * (v * q) := by rw [sq, mul_assoc]
      _ = v * (q * v + (2 : k) • u) := by rw [hvq]
      _ = (v * q) * v + (2 : k) • (v * u) := by
          simp only [mul_add, mul_smul_comm, mul_assoc]
      _ = (q * v + (2 : k) • u) * v + (2 : k) • (u * v + 1) := by rw [hvq, hvu1]
      _ = q * v ^ 2 + (4 : k) • (u * v) + (2 : k) • (1 : A) := by
          simp only [add_mul, smul_mul_assoc, smul_add, sq, mul_assoc]; module
  have hx2q : (4 : k) • (x₂ * q) =
      (4 : k) • (q ^ 2 * v ^ 2) + (16 : k) • (q * u * v) + (8 : k) • q + (4 * γ) • q := by
    calc (4 : k) • (x₂ * q) = (4 : k) • (q * (v ^ 2 * q)) + (4 * γ) • q := by
          simp only [x₂, add_mul, smul_mul_assoc, one_mul, smul_add, smul_smul, mul_assoc]
      _ = (4 : k) • (q * (q * v ^ 2 + (4 : k) • (u * v) + (2 : k) • (1 : A))) + (4 * γ) • q := by
          rw [hv2q]
      _ = (4 : k) • (q ^ 2 * v ^ 2) + (16 : k) • (q * u * v) + (8 : k) • q + (4 * γ) • q := by
          simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, sq, mul_assoc]
          rw [show (4 : k) * 4 = 16 by ring, show (4 : k) * 2 = 8 by ring]
  have hcas : φ DarbouxTwoAlgebra.casimir =
      (f ^ 2 - (4 : k) • (f * u)) + (1 - 4 * a₂ * E) • u ^ 2 - (4 * α) • (1 : A) -
        (4 : k) • (x₂ * q) := by
    have hcas0 : (4 : k) • (x₂ * q) =
        f ^ 2 - (4 : k) • (f * u) + (1 - 4 * a₂ * E) • u ^ 2 - (4 * α) • (1 : A) -
          φ DarbouxTwoAlgebra.casimir := by
      simp only [φ, map_sub, map_add, map_smul, map_mul, map_pow,
        DarbouxTwoAlgebra.lift_X₁, DarbouxTwoAlgebra.lift_X₂, DarbouxTwoAlgebra.lift_F,
        DarbouxTwoAlgebra.casimir_def]
      exact hrel
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hcas0; rw [← hcas0]; abel)
  have hq_simp : (φ DarbouxTwoAlgebra.casimir) =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • (1 : A) := by
    rw [hcas, hf_part, hx2q]
    have hq4 : (4 * γ) • q = (1 - 4 * a₂ * E) • u ^ 2 + ((1 - 4 * a₂ * E) * α) • (1 : A) := by
      simp only [q, γ, smul_add, smul_smul]
      congr 1; · congr 1; field_simp
      · congr 1; field_simp
    rw [hq4]
    have hcoeff : -(4 * α) - (1 - 4 * a₂ * E) * α = -(a₁ * E + c₂) * (5 - 4 * a₂ * E) := by
      dsimp only [α]; ring
    rw [← hcoeff]
    module
  simpa only [φ, DarbouxTwoAlgebra.casimir_def, map_sub, map_add, map_smul, map_mul, map_pow,
    DarbouxTwoAlgebra.lift_X₁, DarbouxTwoAlgebra.lift_X₂, DarbouxTwoAlgebra.lift_F] using hq_simp

/-- Over any `[Field k] [CharZero k]`, `DarbouxTwoAlgebra.casimir` acts in `darbouxTwoRep` as
multiplication by the scalar `-(a₁ * E + c₂) * (5 - 4 * a₂ * E)`. -/
theorem darbouxTwoRep_casimir {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E : k)
    (v : ℕ →₀ k) :
    darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.casimir v =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • v := by
  have h := casimir_of_weyl a₁ a₂ c₂ E (polyDiffT_mul_polyMulT_sub k)
  have hcas : darbouxTwoRep a₁ a₂ c₂ E DarbouxTwoAlgebra.casimir =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • (1 : Module.End k (ℕ →₀ k)) := by
    simpa only [darbouxTwoRep, DarbouxTwoAlgebra.casimir_def, map_sub, map_add, map_smul,
      map_mul, map_pow, DarbouxTwoAlgebra.lift_X₁, DarbouxTwoAlgebra.lift_X₂,
      DarbouxTwoAlgebra.lift_F] using h
  simp [hcas]

/-- Over any `[Field k] [CharZero k]`, `DarbouxTwoAlgebra.casimir` acts in `darbouxTwoEigRep` as
multiplication by the scalar `-(a₁ * E + c₂) * (5 - 4 * a₂ * E)`. -/
theorem darbouxTwoEigRep_casimir {k : Type*} [Field k] [CharZero k] (a₁ a₂ c₂ E s₀ : k)
    (v : ℕ →₀ k) :
    darbouxTwoEigRep a₁ a₂ c₂ E s₀ DarbouxTwoAlgebra.casimir v =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • v := by
  have hvu : (-polyMulT k) * (polyDiffT k + s₀ • 1) -
      (polyDiffT k + s₀ • 1) * (-polyMulT k) = 1 := by
    rw [show (-polyMulT k) * (polyDiffT k + s₀ • 1) - (polyDiffT k + s₀ • 1) * (-polyMulT k) =
        polyDiffT k * polyMulT k - polyMulT k * polyDiffT k by
      simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, smul_neg]; abel, polyDiffT_mul_polyMulT_sub]
  have h := casimir_of_weyl a₁ a₂ c₂ E hvu
  have hcas : darbouxTwoEigRep a₁ a₂ c₂ E s₀ DarbouxTwoAlgebra.casimir =
      (-(a₁ * E + c₂) * (5 - 4 * a₂ * E)) • (1 : Module.End k (ℕ →₀ k)) := by
    simpa only [darbouxTwoEigRep, DarbouxTwoAlgebra.casimir_def, map_sub, map_add, map_smul,
      map_mul, map_pow, DarbouxTwoAlgebra.lift_X₁, DarbouxTwoAlgebra.lift_X₂,
      DarbouxTwoAlgebra.lift_F] using h
  simp [hcas]

/-- Non-vacuity witness at `(a₁ = 1, a₂ = 3 / 4, c₂ = 0, E = 1, s₀ = 1 : ℚ)` (`k₂ = -2`):
`darbouxTwoEigRep` satisfies every hypothesis of `prop33_X₁_eq`, `prop33_X₂_recurrence`,
`remark34_X₂_eq_add_span`, and `submodule_monomials_eq_cyclic` simultaneously. -/
theorem darbouxTwoEigRep_nonvacuity :
    let ρ := darbouxTwoEigRep (1 : ℚ) (3 / 4) 0 1 1
    let Ψ : ℕ →₀ ℚ := Finsupp.single 0 1
    Ψ ≠ 0 ∧ ρ DarbouxTwoAlgebra.X₁ Ψ = (1 : ℚ) • Ψ ∧
      ρ DarbouxTwoAlgebra.casimir Ψ = (-2 : ℚ) • Ψ ∧
      monomialSpan ρ Ψ = cyclicSpan ρ Ψ ∧
      (∀ m : ℕ, ρ DarbouxTwoAlgebra.X₁ ((ρ DarbouxTwoAlgebra.F ^ m) Ψ) =
        (1 : ℚ) • ((ρ DarbouxTwoAlgebra.F ^ m) Ψ) -
          ∑ l ∈ range m, prop33C (1 : ℚ) 0 1 1 m l • ((ρ DarbouxTwoAlgebra.F ^ l) Ψ)) ∧
      (∀ m : ℕ, ∃ w ∈ Submodule.span ℚ {v | ∃ j ≤ m + 1, v = (ρ DarbouxTwoAlgebra.F ^ j) Ψ},
        ρ DarbouxTwoAlgebra.X₂ ((ρ DarbouxTwoAlgebra.F ^ m) Ψ) =
          (8 : ℚ)⁻¹ • ((ρ DarbouxTwoAlgebra.F ^ (m + 2)) Ψ) + w) := by
  intro ρ Ψ
  have hΨ : Ψ ≠ 0 := by simp [Ψ]
  have hX₁ : ρ DarbouxTwoAlgebra.X₁ Ψ = (1 : ℚ) • Ψ := darbouxTwoEigRep_X₁_base 1 (3 / 4) 0 1 1
  have hK : ρ DarbouxTwoAlgebra.casimir Ψ = (-2 : ℚ) • Ψ := by
    rw [darbouxTwoEigRep_casimir]; norm_num
  have hγ : IsUnit (4 * ((1 : ℚ) ^ 2 + 1 * 1 + 0)) := by
    rw [show 4 * ((1 : ℚ) ^ 2 + 1 * 1 + 0) = 8 by norm_num]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have ⟨u, hu⟩ := hγ
  have h8 : (u : ℚ) = 8 := by rw [hu]; norm_num
  refine ⟨hΨ, hX₁, hK, submodule_monomials_eq_cyclic ρ hX₁ hK hγ,
    fun m ↦ prop33_X₁_eq ρ hX₁ m, fun m ↦ ?_⟩
  obtain ⟨w, hw, heq⟩ := remark34_X₂_eq_add_span ρ hX₁ hK hu m
  exact ⟨w, hw, by simpa [h8] using heq⟩

end ConcretePolyRep

section Errata

open DarbouxTwoAlgebra

/-- Erratum (Section 3.2, line 452): `a = -2(a₂ H₂ + c₂)` misprints `a₂` for `a₁`. -/
theorem erratum_darbouxTwo_a_param :
    let ρ := darbouxTwoRep (1 : ℚ) 0 0 1
    comm (ρ F) (ρ X₁) ≠
      (-2 * ((0 : ℚ) * 1 + 0)) • (1 : Module.End ℚ (ℕ →₀ ℚ)) + (-2 : ℚ) • (ρ X₁) ^ 2 := by
  intro ρ h
  have h0 := congrArg (fun op : Module.End ℚ (ℕ →₀ ℚ) ↦ (op (Finsupp.single 0 1)) 0) h
  rw [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    darbouxTwoRep_F_single_zero, map_zero (ρ X₁), sub_zero, darbouxTwoRep_X₁_single,
    darbouxTwoRep_F_single_succ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, darbouxTwoRep_X₁_pow_single 1 0 0 1 2] at h0
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply] at h0; norm_num at h0

/-- Erratum (Section 3.2, lines 455/474/509): `a^{(0)}(p)` is `2, 16, 272`, not `2^(2p)`. -/
theorem erratum_darbouxTwo_a0_formula :
    tanCoeffA 1 0 = 2 ∧ tanCoeffA 1 0 ≠ 2 ^ (2 * 1) ∧ tanCoeffA 2 0 = 16 ∧
      tanCoeffA 2 0 ≠ 2 ^ (2 * 1 + 1) ∧ tanCoeffA 3 0 = 272 ∧ tanCoeffA 3 0 ≠ 2 ^ (2 * 3) := by
  decide

/-- Erratum (Section 3.2, lines 455 & 508): missing factor `(2k + 2)` gives `10 ≠ 16`. -/
theorem erratum_darbouxTwo_rec_missing_factor :
    tanCoeffA (1 + 1) 0 = 16 ∧
      2 * (2 * 0 + 1) ^ 2 * tanCoeffA 1 0 + (2 * 0 + 3) * tanCoeffA 1 1 = 10 ∧
      tanCoeffA (1 + 1) 0 ≠
        2 * (2 * 0 + 1) ^ 2 * tanCoeffA 1 0 + (2 * 0 + 3) * tanCoeffA 1 1 := by decide

/-- Erratum (Section 3.2, line 475): `ad_F^{2p}(X₁)` has leading monomial `X₁^{2p+1}`,
not `X₁^{2p}`. -/
theorem erratum_darbouxTwo_leading_deg :
    let ρ := darbouxTwoRep (0 : ℚ) 0 0 0
    adIter (ρ F) 2 (ρ X₁) = (2 : ℚ) • (-2 : ℚ) ^ 2 • (ρ X₁) ^ 3 ∧
      adIter (ρ F) 2 (ρ X₁) ≠ ((Nat.factorial 2 : ℚ) * (-2 : ℚ) ^ 2) • (ρ X₁) ^ 2 := by
  intro ρ
  have hev := adIter_f_even_of_triple (isDarbouxTwoTriple_generators.map ρ) 1
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    show tanCoeffA 1 0 = 2 by decide, show tanCoeffA 1 1 = 2 by decide,
    show darbouxTwoA (0 : ℚ) 0 0 = 0 by simp [darbouxTwoA], pow_zero,
    zero_pow (Nat.succ_ne_zero 0), mul_zero, zero_mul, zero_smul] at hev
  have hev' : adIter (ρ F) 2 (ρ X₁) = (2 : ℚ) • (-2 : ℚ) ^ 2 • (ρ X₁) ^ 3 := by
    rw [show (2 : ℕ) * 1 = 2 by rfl, show (2 : ℕ) * 1 + 1 = 3 by rfl] at hev
    rw [hev, smul_smul]; norm_num
  refine ⟨hev', fun h ↦ ?_⟩; rw [hev'] at h
  have h2 := congrArg (fun op : Module.End ℚ (ℕ →₀ ℚ) ↦ (op (Finsupp.single 0 1)) 3) h
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    darbouxTwoRep_X₁_pow_single (0 : ℚ) 0 0 0 3,
    darbouxTwoRep_X₁_pow_single (0 : ℚ) 0 0 0 2] at h2
  simp at h2

/-- Erratum (Section 3.2, line 447): Proposition 3.3 `\eqref{eq:x1}` wrote `t • ψ_{m+1}` instead
of `√t • ψ_{m+1}`, failing for `st = 2, t = st^2 = 4` at `m = 0` and `m = 1`. -/
theorem erratum_darbouxTwo_prop33_sqrt_t :
    let ρ := darbouxTwoEigRep (0 : ℚ) 0 0 0 2
    let Ψ : ℕ →₀ ℚ := Finsupp.single 0 1; let t : ℚ := (2 : ℚ) ^ 2
    ρ X₁ Ψ = (2 : ℚ) • Ψ ∧ ρ X₁ Ψ ≠ t • Ψ ∧
      ∀ c : ℚ, ρ X₁ (ρ F Ψ) ≠ t • (ρ F Ψ) - c • Ψ := by
  intro ρ Ψ t
  have hbase : ρ X₁ Ψ = (2 : ℚ) • Ψ := darbouxTwoEigRep_X₁_base 0 0 0 0 2
  refine ⟨hbase, fun h0 ↦ ?_, fun c hm ↦ ?_⟩
  · have hc := congrArg (fun f : ℕ →₀ ℚ ↦ f 0) (hbase.symm.trans h0)
    simp [Ψ, t] at hc; norm_num at hc
  · have hF : ρ F Ψ = (8 : ℚ) • Finsupp.single 0 1 + (8 : ℚ) • Finsupp.single 1 1 := by
      simp only [ρ, darbouxTwoEigRep, lift_F, LinearMap.smul_apply, mul_apply_eq_comp,
        LinearMap.neg_apply, LinearMap.add_apply, one_apply_eq_self, sq, zero_mul, zero_add,
        polyMulT_single, map_add, map_smul, Ψ]; ext n; rcases n with _ | _ | n <;> simp <;> ring
    have hX1F : ρ X₁ (ρ F Ψ) = (24 : ℚ) • Finsupp.single 0 1 + (16 : ℚ) • Finsupp.single 1 1 := by
      rw [hF]; simp only [ρ, darbouxTwoEigRep, lift_X₁, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, polyDiffT_zero, polyDiffT_succ, zero_add,
        Nat.cast_one, one_smul]; ext n; rcases n with _ | _ | n <;> simp <;> ring
    have hc := congrArg (fun f : ℕ →₀ ℚ ↦ f 1) hm; rw [hX1F, hF] at hc
    simp only [Ψ, t, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_add, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finsupp.single_eq_same] at hc; norm_num at hc

end Errata

end Papers.arxiv_2302_11945.DarbouxTwo
