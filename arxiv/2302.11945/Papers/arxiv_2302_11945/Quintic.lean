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
public import Papers.arxiv_2302_11945.Commutator

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Universal Quintic Algebra $\mathfrak{Q}(5)$, Casimir, and Proposition 4.1 (`arXiv:2302.11945`)

Formalization of the universal quintic algebra $\mathfrak{Q}(5)$ from Section 4 of
`arXiv:2302.11945v2`: central element `H`, generators `Y₁`, `Y₂`, `K`, exact central Casimir
`casimir`, functional identity `two_mul_Y₂_mul_cubic_eq`, repaired Proposition 4.1,
and Corollary 4.2 (`submodule_monomials_eq_cyclic`, $V_{m,n} = W$).
-/

public section

namespace Papers.arxiv_2302_11945.Quintic

open Finset

private lemma comm_sq_right {A : Type*} [Ring A] {a b c : A} (h : a * b - b * a = c) :
    a * b ^ 2 - b ^ 2 * a = c * b + b * c := by rw [← h]; noncomm_ring

private lemma sub_eq_add {A : Type*} [Ring A] {a b c : A} (h : a - b = c) : a = b + c := by
  rw [← h]; abel

/-- Generator evaluation map `Fin 4 → A` sending `0 ↦ y₁`, `1 ↦ y₂`, `2 ↦ q`, `3 ↦ h`. -/
def quadFn {A : Type*} (y₁ y₂ q h : A) : Fin 4 → A | 0 => y₁ | 1 => y₂ | 2 => q | 3 => h

@[simp] theorem quadFn_zero {A : Type*} (y₁ y₂ q h : A) : quadFn y₁ y₂ q h 0 = y₁ := by rfl
@[simp] theorem quadFn_one {A : Type*} (y₁ y₂ q h : A) : quadFn y₁ y₂ q h 1 = y₂ := by rfl
@[simp] theorem quadFn_two {A : Type*} (y₁ y₂ q h : A) : quadFn y₁ y₂ q h 2 = q := by rfl
@[simp] theorem quadFn_three {A : Type*} (y₁ y₂ q h : A) : quadFn y₁ y₂ q h 3 = h := by rfl

/-- Quintic PDE parameter `r₅ = 3 c₂²`. -/
def quinticParamR5 {k : Type*} [CommRing k] (c₂ : k) : k := 3 * c₂ ^ 2
theorem quinticParamR5_def {k : Type*} [CommRing k] (c₂ : k) :
    quinticParamR5 c₂ = 3 * c₂ ^ 2 := by rfl

/-- Quintic PDE parameter `d₁ = (c₀³ c₂² - 2 c₁³) / (c₀ c₁²)`. -/
def quinticParamD1 {k : Type*} [Field k] (c₀ c₁ c₂ : k) : k :=
  (c₀ ^ 3 * c₂ ^ 2 - 2 * c₁ ^ 3) / (c₀ * c₁ ^ 2)
theorem quinticParamD1_def {k : Type*} [Field k] (c₀ c₁ c₂ : k) :
    quinticParamD1 c₀ c₁ c₂ = (c₀ ^ 3 * c₂ ^ 2 - 2 * c₁ ^ 3) / (c₀ * c₁ ^ 2) := by rfl

/-- Quintic PDE parameter `d₂ = 2 (2 c₀³ c₂² - c₁³) / (c₀² c₁)`. -/
def quinticParamD2 {k : Type*} [Field k] (c₀ c₁ c₂ : k) : k :=
  2 * (2 * c₀ ^ 3 * c₂ ^ 2 - c₁ ^ 3) / (c₀ ^ 2 * c₁)
theorem quinticParamD2_def {k : Type*} [Field k] (c₀ c₁ c₂ : k) :
    quinticParamD2 c₀ c₁ c₂ = 2 * (2 * c₀ ^ 3 * c₂ ^ 2 - c₁ ^ 3) / (c₀ ^ 2 * c₁) := by rfl

section UniversalAlgebra

/-- Defining centrality and commutator relations for the universal quintic algebra. -/
def IsQuinticTuple {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (c₀ c₁ r₅ d₁ d₂ : k) (y₁ y₂ q h : A) : Prop :=
  h * y₁ = y₁ * h ∧ h * y₂ = y₂ * h ∧ h * q = q * h ∧ y₁ * y₂ - y₂ * y₁ = q ∧
    y₁ * q - q * y₁ = c₁ • y₁ ^ 3 + c₀ • (h * y₁) ∧
    y₂ * q - q * y₂ = r₅ • y₁ ^ 5 - c₀ • (h * y₂) - (3 / 2 : k) • (c₁ • (y₁ ^ 2 * y₂ +
      y₂ * y₁ ^ 2)) + d₁ • (h ^ 2 * y₁) + d₂ • (h * y₁ ^ 3) + (3 / 2 * c₀ * c₁) • (h * y₁) +
      (7 / 2 * c₁ ^ 2) • y₁ ^ 3

theorem isQuinticTuple_def {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (c₀ c₁ r₅ d₁ d₂ : k) (y₁ y₂ q h : A) : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h =
      (h * y₁ = y₁ * h ∧ h * y₂ = y₂ * h ∧ h * q = q * h ∧ y₁ * y₂ - y₂ * y₁ = q ∧
        y₁ * q - q * y₁ = c₁ • y₁ ^ 3 + c₀ • (h * y₁) ∧ y₂ * q - q * y₂ = r₅ • y₁ ^ 5 -
          c₀ • (h * y₂) - (3 / 2 : k) • (c₁ • (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2)) + d₁ • (h ^ 2 * y₁) +
          d₂ • (h * y₁ ^ 3) + (3 / 2 * c₀ * c₁) • (h * y₁) + (7 / 2 * c₁ ^ 2) • y₁ ^ 3) := by rfl

@[simp, grind =] theorem isQuinticTuple_iff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {c₀ c₁ r₅ d₁ d₂ : k} {y₁ y₂ q h : A} : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h ↔
      (h * y₁ = y₁ * h ∧ h * y₂ = y₂ * h ∧ h * q = q * h ∧ y₁ * y₂ - y₂ * y₁ = q ∧
        y₁ * q - q * y₁ = c₁ • y₁ ^ 3 + c₀ • (h * y₁) ∧ y₂ * q - q * y₂ = r₅ • y₁ ^ 5 -
          c₀ • (h * y₂) - (3 / 2 : k) • (c₁ • (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2)) + d₁ • (h ^ 2 * y₁) +
          d₂ • (h * y₁ ^ 3) + (3 / 2 * c₀ * c₁) • (h * y₁) + (7 / 2 * c₁ ^ 2) • y₁ ^ 3) := Iff.rfl

theorem IsQuinticTuple.map {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) {c₀ c₁ r₅ d₁ d₂ : k} {y₁ y₂ q h : A}
    (ht : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h) :
    IsQuinticTuple c₀ c₁ r₅ d₁ d₂ (φ y₁) (φ y₂) (φ q) (φ h) := by
  rw [isQuinticTuple_iff] at ht ⊢
  refine ⟨by simpa only [map_mul] using congrArg φ ht.1,
    by simpa only [map_mul] using congrArg φ ht.2.1,
    by simpa only [map_mul] using congrArg φ ht.2.2.1,
    by simpa only [map_sub, map_mul] using congrArg φ ht.2.2.2.1,
    by simpa only [map_sub, map_mul, map_add, map_smul, map_pow] using congrArg φ ht.2.2.2.2.1,
    by simpa only [map_sub, map_mul, map_add, map_smul, map_pow] using congrArg φ ht.2.2.2.2.2⟩

namespace QuinticAlgebra

/-- Generating relations on `FreeAlgebra k (Fin 4)` defining `QuinticAlgebra`. -/
inductive Rel (k : Type*) [Field k] (c₀ c₁ r₅ d₁ d₂ : k) :
    FreeAlgebra k (Fin 4) → FreeAlgebra k (Fin 4) → Prop
  | h_y₁ : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0)
      (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 3)
  | h_y₂ : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1)
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3)
  | h_q : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 2)
      (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 3)
  | y₁_y₂ : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 -
      FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0) (FreeAlgebra.ι k 2)
  | y₁_q : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2 -
      FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0) (c₁ • FreeAlgebra.ι k 0 ^ 3 +
      c₀ • (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0))
  | y₂_q : Rel k c₀ c₁ r₅ d₁ d₂ (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2 -
      FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1) (r₅ • FreeAlgebra.ι k 0 ^ 5 -
      c₀ • (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1) - (3 / 2 : k) • (c₁ • (FreeAlgebra.ι k 0 ^ 2 *
        FreeAlgebra.ι k 1 + FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0 ^ 2)) +
      d₁ • (FreeAlgebra.ι k 3 ^ 2 * FreeAlgebra.ι k 0) +
      d₂ • (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0 ^ 3) +
      (3 / 2 * c₀ * c₁) • (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0) +
      (7 / 2 * c₁ ^ 2) • FreeAlgebra.ι k 0 ^ 3)

end QuinticAlgebra

/-- Universal quintic symmetry algebra $\mathfrak{Q}(5)$ over `[Field k]`. -/
abbrev QuinticAlgebra (k : Type*) [Field k] (c₀ c₁ r₅ d₁ d₂ : k) : Type _ :=
  RingQuot (QuinticAlgebra.Rel k c₀ c₁ r₅ d₁ d₂)

namespace QuinticAlgebra

section Presentation

variable {k : Type*} [Field k] {c₀ c₁ r₅ d₁ d₂ : k}

/-- Generator `Y₁` of `QuinticAlgebra`. -/
def Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ :=
  RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 0)
/-- Generator `Y₂` of `QuinticAlgebra`. -/
def Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ :=
  RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 1)
/-- Generator `K = [Y₁, Y₂]` of `QuinticAlgebra`. -/
def K : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ :=
  RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 2)
/-- Central generator `H` (`\hat{\mathcal{H}}_5`) of `QuinticAlgebra`. -/
def H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ :=
  RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 3)

theorem Y₁_def : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) =
    RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 0) := by rfl
theorem Y₂_def : (Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) =
    RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 1) := by rfl
theorem K_def : (K : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) =
    RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 2) := by rfl
theorem H_def : (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) =
    RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) (FreeAlgebra.ι k 3) := by rfl

theorem isQuinticTuple_generators :
    IsQuinticTuple c₀ c₁ r₅ d₁ d₂ (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) Y₂ K H := by
  rw [isQuinticTuple_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Y₁_def, H_def, map_mul] using
      RingQuot.mkAlgHom_rel k (@Rel.h_y₁ k _ c₀ c₁ r₅ d₁ d₂)
  · simpa only [Y₂_def, H_def, map_mul] using
      RingQuot.mkAlgHom_rel k (@Rel.h_y₂ k _ c₀ c₁ r₅ d₁ d₂)
  · simpa only [K_def, H_def, map_mul] using
      RingQuot.mkAlgHom_rel k (@Rel.h_q k _ c₀ c₁ r₅ d₁ d₂)
  · simpa only [Y₁_def, Y₂_def, K_def, map_sub, map_mul] using
      RingQuot.mkAlgHom_rel k (@Rel.y₁_y₂ k _ c₀ c₁ r₅ d₁ d₂)
  · simpa only [Y₁_def, K_def, H_def, map_sub, map_mul, map_add, map_smul, map_pow] using
      RingQuot.mkAlgHom_rel k (@Rel.y₁_q k _ c₀ c₁ r₅ d₁ d₂)
  · simpa only [Y₁_def, Y₂_def, K_def, H_def, map_sub, map_mul, map_add, map_smul, map_pow] using
      RingQuot.mkAlgHom_rel k (@Rel.y₂_q k _ c₀ c₁ r₅ d₁ d₂)

theorem H_mul_Y₁ : (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * Y₁ = Y₁ * H :=
  (isQuinticTuple_iff.mp isQuinticTuple_generators).1
theorem H_mul_Y₂ : (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * Y₂ = Y₂ * H :=
  (isQuinticTuple_iff.mp isQuinticTuple_generators).2.1
theorem H_mul_K : (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * K = K * H :=
  (isQuinticTuple_iff.mp isQuinticTuple_generators).2.2.1
theorem Y₁_mul_Y₂_sub : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * Y₂ - Y₂ * Y₁ = K :=
  (isQuinticTuple_iff.mp isQuinticTuple_generators).2.2.2.1
theorem Y₁_mul_K_sub : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * K - K * Y₁ =
    c₁ • Y₁ ^ 3 + c₀ • (H * Y₁) := (isQuinticTuple_iff.mp isQuinticTuple_generators).2.2.2.2.1
theorem Y₂_mul_K_sub : (Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * K - K * Y₂ =
    r₅ • Y₁ ^ 5 - c₀ • (H * Y₂) - (3 / 2 : k) • (c₁ • (Y₁ ^ 2 * Y₂ + Y₂ * Y₁ ^ 2)) +
      d₁ • (H ^ 2 * Y₁) + d₂ • (H * Y₁ ^ 3) + (3 / 2 * c₀ * c₁) • (H * Y₁) +
      (7 / 2 * c₁ ^ 2) • Y₁ ^ 3 := (isQuinticTuple_iff.mp isQuinticTuple_generators).2.2.2.2.2

private lemma lift_freeAlgebra_rel {A : Type*} [Ring A] [Algebra k A] {y₁ y₂ q h : A}
    (ht : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h) {u v : FreeAlgebra k (Fin 4)}
    (hrel : Rel k c₀ c₁ r₅ d₁ d₂ u v) :
    FreeAlgebra.lift k (quadFn y₁ y₂ q h) u = FreeAlgebra.lift k (quadFn y₁ y₂ q h) v := by
  rw [isQuinticTuple_iff] at ht
  cases hrel <;> simp [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]

private lemma lift_mk_apply {A : Type*} [Ring A] [Algebra k A] {y₁ y₂ q h : A}
    (ht : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h) (u : FreeAlgebra k (Fin 4)) :
    RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (quadFn y₁ y₂ q h),
        fun _ _ hrel ↦ lift_freeAlgebra_rel ht hrel⟩
        (RingQuot.mkAlgHom k (Rel k c₀ c₁ r₅ d₁ d₂) u) =
      FreeAlgebra.lift k (quadFn y₁ y₂ q h) u :=
  RingQuot.liftAlgHom_mkAlgHom_apply (S := k) (s := Rel k c₀ c₁ r₅ d₁ d₂)
    (FreeAlgebra.lift k (quadFn y₁ y₂ q h)) (fun _ _ hrel ↦ lift_freeAlgebra_rel ht hrel) u

/-- Universal property of `QuinticAlgebra k c₀ c₁ r₅ d₁ d₂`. -/
def lift {A : Type*} [Ring A] [Algebra k A] :
    {p : A × A × A × A // IsQuinticTuple c₀ c₁ r₅ d₁ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2} ≃
      (QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] A) where
  toFun p := RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (quadFn p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2), fun _ _ hrel ↦ lift_freeAlgebra_rel p.2 hrel⟩
  invFun φ := ⟨(φ Y₁, φ Y₂, φ K, φ H), isQuinticTuple_generators.map φ⟩
  left_inv p := by ext <;> exact (lift_mk_apply p.2 _).trans (by simp)
  right_inv φ := by
    let φ' : RingQuot (Rel k c₀ c₁ r₅ d₁ d₂) →ₐ[k] A := φ
    change RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (quadFn (φ Y₁) (φ Y₂) (φ K) (φ H)),
      fun _ _ hrel ↦ lift_freeAlgebra_rel (isQuinticTuple_generators.map φ) hrel⟩ = φ'
    apply RingQuot.ringQuot_ext' k; apply FreeAlgebra.hom_ext; ext i
    fin_cases i <;> exact (lift_mk_apply (isQuinticTuple_generators.map φ) _).trans
      (by simp [φ', Y₁_def, Y₂_def, K_def, H_def])

@[simp, grind =] theorem lift_Y₁ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A × A // IsQuinticTuple c₀ c₁ r₅ d₁ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    lift p Y₁ = p.1.1 := (lift_mk_apply p.2 (FreeAlgebra.ι k 0)).trans (by simp)
@[simp, grind =] theorem lift_Y₂ {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A × A // IsQuinticTuple c₀ c₁ r₅ d₁ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    lift p Y₂ = p.1.2.1 := (lift_mk_apply p.2 (FreeAlgebra.ι k 1)).trans (by simp)
@[simp, grind =] theorem lift_K {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A × A // IsQuinticTuple c₀ c₁ r₅ d₁ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    lift p K = p.1.2.2.1 := (lift_mk_apply p.2 (FreeAlgebra.ι k 2)).trans (by simp)
@[simp, grind =] theorem lift_H {A : Type*} [Ring A] [Algebra k A]
    (p : {p : A × A × A × A // IsQuinticTuple c₀ c₁ r₅ d₁ d₂ p.1 p.2.1 p.2.2.1 p.2.2.2}) :
    lift p H = p.1.2.2.2 := (lift_mk_apply p.2 (FreeAlgebra.ι k 3)).trans (by simp)
@[simp, grind =] theorem lift_symm_apply {A : Type*} [Ring A] [Algebra k A]
    (φ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] A) :
    (lift.symm φ : A × A × A × A) = (φ Y₁, φ Y₂, φ K, φ H) := by rfl

@[ext (iff := false)] theorem algHom_ext {A : Type*} [Ring A] [Algebra k A]
    {φ ψ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] A}
    (h₁ : φ Y₁ = ψ Y₁) (h₂ : φ Y₂ = ψ Y₂) (hK : φ K = ψ K) (hH : φ H = ψ H) : φ = ψ :=
  lift.symm.injective (by ext <;> assumption)

theorem induction_on {motive : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ → Prop}
    (w : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂)
    (halg : ∀ r : k, motive (algebraMap k (QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) r))
    (hY₁ : motive Y₁) (hY₂ : motive Y₂) (hK : motive K) (hH : motive H)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hmul : ∀ a b, motive a → motive b → motive (a * b)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k c₀ c₁ r₅ d₁ d₂) w
  induction u with
  | grade0 r => rw [AlgHom.commutes]; exact halg r | grade1 i => fin_cases i <;> assumption
  | mul _ _ ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add _ _ ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem mem_center_of_commute_generators {z : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂}
    (h₁ : Y₁ * z = z * Y₁) (h₂ : Y₂ * z = z * Y₂) (hK : K * z = z * K) (hH : H * z = z * H) :
    z ∈ Subalgebra.center k (QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) := by
  rw [Subalgebra.mem_center_iff]; intro w; induction w using induction_on with
  | halg r => exact Algebra.commutes r z
  | hY₁ => exact h₁ | hY₂ => exact h₂ | hK => exact hK | hH => exact hH
  | hadd _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | hmul _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem H_mem_center :
    (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ∈
      Subalgebra.center k (QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) :=
  mem_center_of_commute_generators H_mul_Y₁.symm H_mul_Y₂.symm H_mul_K.symm rfl

end Presentation

section CasimirAndIdentity

variable {k : Type*} [Field k] {c₀ c₁ r₅ d₁ d₂ : k}

/-- Exact central Casimir $C_{(5)}$ of `QuinticAlgebra`. -/
def casimir : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ :=
  K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) +
    (r₅ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 + (d₂ / 2) • (H * Y₁ ^ 4) +
    (3 * c₀ * c₁) • (H * Y₁ ^ 2) + d₁ • (H ^ 2 * Y₁ ^ 2)

theorem casimir_def : (casimir : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) =
    K ^ 2 - c₁ • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) - c₀ • (H * (Y₁ * Y₂ + Y₂ * Y₁)) +
      (r₅ / 3) • Y₁ ^ 6 + (4 * c₁ ^ 2) • Y₁ ^ 4 + (d₂ / 2) • (H * Y₁ ^ 4) +
      (3 * c₀ * c₁) • (H * Y₁ ^ 2) + d₁ • (H ^ 2 * Y₁ ^ 2) := by rfl

private lemma casimir_comm_y₁ {A : Type*} [Ring A] [Algebra k A] {y₁ y₂ q h : A}
    (ht : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h) :
    let C : A := q ^ 2 - c₁ • (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - c₀ • (h * (y₁ * y₂ + y₂ * y₁)) +
      (r₅ / 3) • y₁ ^ 6 + (4 * c₁ ^ 2) • y₁ ^ 4 + (d₂ / 2) • (h * y₁ ^ 4) +
      (3 * c₀ * c₁) • (h * y₁ ^ 2) + d₁ • (h ^ 2 * y₁ ^ 2)
    y₁ * C = C * y₁ := by
  intro C; rcases isQuinticTuple_iff.mp ht with ⟨hh1, _, hhq, h12, h1q, _⟩
  have hq2 : y₁ * q ^ 2 - q ^ 2 * y₁ =
      c₁ • (y₁ ^ 3 * q + q * y₁ ^ 3) + c₀ • (h * (y₁ * q + q * y₁)) := by
    rw [comm_sq_right h1q]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc h y₁ q, show q * (h * y₁) = h * (q * y₁) by rw [← mul_assoc, ← hhq, mul_assoc]]
    module
  have h3 : y₁ * (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) * y₁ =
      y₁ ^ 3 * q + q * y₁ ^ 3 := by rw [← h12]; noncomm_ring
  have h1 : y₁ * (h * (y₁ * y₂ + y₂ * y₁)) - (h * (y₁ * y₂ + y₂ * y₁)) * y₁ =
      h * (y₁ * q + q * y₁) := by
    rw [← h12, show y₁ * (h * (y₁ * y₂ + y₂ * y₁)) - (h * (y₁ * y₂ + y₂ * y₁)) * y₁ =
      h * (y₁ * (y₁ * y₂ - y₂ * y₁) + (y₁ * y₂ - y₂ * y₁) * y₁) by
      rw [← mul_assoc, ← hh1]; noncomm_ring]
  have hpoly (n : ℕ) : y₁ * (h * y₁ ^ n) - (h * y₁ ^ n) * y₁ = 0 := by
    rw [← mul_assoc, ← hh1, mul_assoc h y₁ _, mul_assoc h _ y₁, ← pow_succ', ← pow_succ, sub_self]
  have hh2y2 : y₁ * (h ^ 2 * y₁ ^ 2) - (h ^ 2 * y₁ ^ 2) * y₁ = 0 := by
    rw [← mul_assoc, (Commute.pow_left hh1 2).symm.eq, mul_assoc (h ^ 2) y₁ _,
      mul_assoc (h ^ 2) _ y₁, ← pow_succ', ← pow_succ, sub_self]
  apply sub_eq_zero.mp
  rw [show y₁ * C - C * y₁ = (y₁ * q ^ 2 - q ^ 2 * y₁) -
        c₁ • (y₁ * (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) * y₁) -
        c₀ • (y₁ * (h * (y₁ * y₂ + y₂ * y₁)) - (h * (y₁ * y₂ + y₂ * y₁)) * y₁) +
        (r₅ / 3) • (y₁ * y₁ ^ 6 - y₁ ^ 6 * y₁) + (4 * c₁ ^ 2) • (y₁ * y₁ ^ 4 - y₁ ^ 4 * y₁) +
        (d₂ / 2) • (y₁ * (h * y₁ ^ 4) - (h * y₁ ^ 4) * y₁) + (3 * c₀ * c₁) • (y₁ * (h * y₁ ^ 2) -
          (h * y₁ ^ 2) * y₁) + d₁ • (y₁ * (h ^ 2 * y₁ ^ 2) - (h ^ 2 * y₁ ^ 2) * y₁) by
      simp only [C, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
    hq2, h3, h1, hpoly 4, hpoly 2, hh2y2, show y₁ * y₁ ^ 6 - y₁ ^ 6 * y₁ = 0 by noncomm_ring,
    show y₁ * y₁ ^ 4 - y₁ ^ 4 * y₁ = 0 by noncomm_ring]; module

private lemma casimir_comm_y₂ {A : Type*} [Ring A] [Algebra k A] {y₁ y₂ q h : A}
    (ht : IsQuinticTuple c₀ c₁ r₅ d₁ d₂ y₁ y₂ q h) (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    let C : A := q ^ 2 - c₁ • (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - c₀ • (h * (y₁ * y₂ + y₂ * y₁)) +
      (r₅ / 3) • y₁ ^ 6 + (4 * c₁ ^ 2) • y₁ ^ 4 + (d₂ / 2) • (h * y₁ ^ 4) +
      (3 * c₀ * c₁) • (h * y₁ ^ 2) + d₁ • (h ^ 2 * y₁ ^ 2)
    y₂ * C = C * y₂ := by
  intro C; rcases isQuinticTuple_iff.mp ht with ⟨hh1, hh2, hhq, h12, h1q, h2q⟩
  let c : A := c₁ • y₁ ^ 3 + c₀ • (h * y₁); have h1q' : y₁ * q - q * y₁ = c := h1q
  have hhy (n : ℕ) : h * y₁ ^ n = y₁ ^ n * h := (Commute.pow_right hh1 n).eq
  have hh2_y1sq : y₁ ^ 2 * h ^ 2 = h ^ 2 * y₁ ^ 2 := ((Commute.pow_right hh1 2).symm.pow_right 2).eq
  have hcy1 : y₁ * c = c * y₁ := by
    simp only [c, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [← mul_assoc y₁ h y₁, ← hh1, show y₁ * y₁ ^ 3 = y₁ ^ 3 * y₁ by rw [← pow_succ', ← pow_succ]]
  have hch : h * c = c * h := by
    simp only [c, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hhy 3, mul_assoc h y₁ h, ← hh1]
  have hc_pow : ∀ n : ℕ, y₁ ^ n * q - q * y₁ ^ n = (n : k) • (c * y₁ ^ (n - 1)) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [show y₁ ^ (n + 1) * q - q * y₁ ^ (n + 1) =
        y₁ * (y₁ ^ n * q - q * y₁ ^ n) + (y₁ * q - q * y₁) * y₁ ^ n by rw [pow_succ']; noncomm_ring,
        ih, h1q', mul_smul_comm, ← mul_assoc, hcy1, mul_assoc]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, ← pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hpow_q (a b : ℕ) :
      y₁ ^ a * q * y₁ ^ b = q * y₁ ^ (a + b) + (a : k) • (c * y₁ ^ (a + b - 1)) := by
    rw [sub_eq_add (hc_pow a), add_mul, smul_mul_assoc, mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    rcases a with _ | a <;> simp
  have h21_2 : y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂ = -((2 : k) • (q * y₁) + c) := by
    rw [show y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂ = -(y₁ * (y₁ * y₂ - y₂ * y₁) + (y₁ * y₂ - y₂ * y₁) * y₁) by
      noncomm_ring, h12, sub_eq_add h1q']; module
  have h21_3 : y₂ * y₁ ^ 3 - y₁ ^ 3 * y₂ = -(3 / 2 : k) • (y₁ ^ 2 * q + q * y₁ ^ 2) := by
    have hmid : (2 : k) • (y₁ * q * y₁) = y₁ ^ 2 * q + q * y₁ ^ 2 := by
      have hz : y₁ * (y₁ * q - q * y₁) - (y₁ * q - q * y₁) * y₁ = 0 := by
        rw [h1q']; exact sub_eq_zero.mpr hcy1
      rw [show y₁ * (y₁ * q - q * y₁) - (y₁ * q - q * y₁) * y₁ =
        y₁ ^ 2 * q + q * y₁ ^ 2 - (2 : k) • (y₁ * q * y₁) by rw [two_smul]; noncomm_ring] at hz
      exact (eq_of_sub_eq_zero hz).symm
    have hdiv : y₁ * q * y₁ = (1 / 2 : k) • (y₁ ^ 2 * q + q * y₁ ^ 2) := by
      rw [← hmid, smul_smul, one_div_mul_cancel h2, one_smul]
    rw [show y₂ * y₁ ^ 3 - y₁ ^ 3 * y₂ = -(y₁ ^ 2 * (y₁ * y₂ - y₂ * y₁) +
      y₁ * (y₁ * y₂ - y₂ * y₁) * y₁ + (y₁ * y₂ - y₂ * y₁) * y₁ ^ 2) by noncomm_ring, h12, hdiv,
      neg_smul]; congr 1
    rw [show y₁ ^ 2 * q + (1 / 2 : k) • (y₁ ^ 2 * q + q * y₁ ^ 2) + q * y₁ ^ 2 =
      (1 + 1 / 2 : k) • (y₁ ^ 2 * q + q * y₁ ^ 2) by rw [add_smul, one_smul]; abel,
      show (1 + 1 / 2 : k) = 3 / 2 by field_simp [h2]; ring]
  have h21_4 : y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂ = -((4 : k) • (q * y₁ ^ 3) + (6 : k) • (c * y₁ ^ 2)) := by
    rw [show y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂ = -(y₁ ^ 3 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 0 +
      y₁ ^ 2 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 1 + y₁ ^ 1 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 2 +
      y₁ ^ 0 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 3) by
        simp only [pow_zero, mul_one, pow_one, one_mul]; noncomm_ring,
      h12, hpow_q 3 0, hpow_q 2 1, hpow_q 1 2, hpow_q 0 3, show (3 + 0 - 1 : ℕ) = 2 from rfl]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_smul, one_smul, add_zero]; module
  have h21_6 : y₂ * y₁ ^ 6 - y₁ ^ 6 * y₂ = -((6 : k) • (q * y₁ ^ 5) + (15 : k) • (c * y₁ ^ 4)) := by
    rw [show y₂ * y₁ ^ 6 - y₁ ^ 6 * y₂ = -(y₁ ^ 5 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 0 +
      y₁ ^ 4 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 1 + y₁ ^ 3 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 2 +
      y₁ ^ 2 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 3 + y₁ ^ 1 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 4 +
      y₁ ^ 0 * (y₁ * y₂ - y₂ * y₁) * y₁ ^ 5) by
        simp only [pow_zero, mul_one, pow_one, one_mul]; noncomm_ring,
      h12, hpow_q 5 0, hpow_q 4 1, hpow_q 3 2, hpow_q 2 3, hpow_q 1 4, hpow_q 0 5,
      show (5 + 0 - 1 : ℕ) = 4 from rfl]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_smul, one_smul, add_zero]; module
  let R : A := r₅ • y₁ ^ 5 + d₁ • (h ^ 2 * y₁) + d₂ • (h * y₁ ^ 3) +
    (3 / 2 * c₀ * c₁) • (h * y₁) + (7 / 2 * c₁ ^ 2) • y₁ ^ 3
  have hR_comm_y1sq : y₁ ^ 2 * R = R * y₁ ^ 2 := by
    simp only [R, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [show y₁ ^ 2 * y₁ ^ 5 = y₁ ^ 5 * y₁ ^ 2 by noncomm_ring,
      show y₁ ^ 2 * (h ^ 2 * y₁) = (h ^ 2 * y₁) * y₁ ^ 2 by
        rw [← mul_assoc, hh2_y1sq]; noncomm_ring,
      show y₁ ^ 2 * (h * y₁ ^ 3) = (h * y₁ ^ 3) * y₁ ^ 2 by rw [← mul_assoc, ← hhy 2]; noncomm_ring,
      show y₁ ^ 2 * (h * y₁) = (h * y₁) * y₁ ^ 2 by rw [← mul_assoc, ← hhy 2]; noncomm_ring,
      show y₁ ^ 2 * y₁ ^ 3 = y₁ ^ 3 * y₁ ^ 2 by noncomm_ring]
  have hhq1 : h * (q * y₁) = q * (h * y₁) := by rw [← mul_assoc, hhq, mul_assoc]
  have hhq3 : h * (q * y₁ ^ 3) = q * (h * y₁ ^ 3) := by rw [← mul_assoc, hhq, mul_assoc]
  have hh2q1 : h ^ 2 * (q * y₁) = q * (h ^ 2 * y₁) := by
    rw [sq, mul_assoc h h (q * y₁), hhq1, ← mul_assoc h q (h * y₁), hhq, mul_assoc, mul_assoc]
  have hhc : h * (c * y₁ ^ 2) = c * (h * y₁ ^ 2) := by rw [← mul_assoc, hch, mul_assoc]
  have hh2c : h ^ 2 * c = c * h ^ 2 := (Commute.pow_left hch 2).eq
  have hRq : R * q + q * R = (2 : k) • (q * R) + (5 * r₅) • (c * y₁ ^ 4) + d₁ • (c * h ^ 2) +
      (3 * d₂) • (c * (h * y₁ ^ 2)) + (3 / 2 * c₀ * c₁) • (c * h) +
      (21 / 2 * c₁ ^ 2) • (c * y₁ ^ 2) := by
    have hh2y1q : h ^ 2 * y₁ * q - q * (h ^ 2 * y₁) = c * h ^ 2 := by
      rw [show h ^ 2 * y₁ * q - q * (h ^ 2 * y₁) = h ^ 2 * (y₁ * q - q * y₁) by
        rw [mul_assoc (h ^ 2) y₁ q, ← mul_assoc q (h ^ 2) y₁, (Commute.pow_left hhq 2).symm.eq,
          mul_assoc, mul_sub], h1q', ← hh2c]
    have hhy3q : h * y₁ ^ 3 * q - q * (h * y₁ ^ 3) = (3 : k) • (c * (h * y₁ ^ 2)) := by
      rw [show h * y₁ ^ 3 * q - q * (h * y₁ ^ 3) = h * (y₁ ^ 3 * q - q * y₁ ^ 3) by
        rw [mul_assoc h (y₁ ^ 3) q, ← mul_assoc q h (y₁ ^ 3), ← hhq, mul_assoc, mul_sub],
        hc_pow 3, mul_smul_comm]; simp [hhc]
    have hhy1q : h * y₁ * q - q * (h * y₁) = c * h := by
      rw [show h * y₁ * q - q * (h * y₁) = h * (y₁ * q - q * y₁) by
        rw [mul_assoc h y₁ q, ← mul_assoc q h y₁, ← hhq, mul_assoc, mul_sub], h1q', hch]
    rw [show R * q + q * R = (2 : k) • (q * R) + (R * q - q * R) by rw [two_smul]; noncomm_ring,
      show R * q - q * R = r₅ • (y₁ ^ 5 * q - q * y₁ ^ 5) +
        d₁ • (h ^ 2 * y₁ * q - q * (h ^ 2 * y₁)) + d₂ • (h * y₁ ^ 3 * q - q * (h * y₁ ^ 3)) +
        (3 / 2 * c₀ * c₁) • (h * y₁ * q - q * (h * y₁)) +
        (7 / 2 * c₁ ^ 2) • (y₁ ^ 3 * q - q * y₁ ^ 3) by
        simp only [R, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module,
      hc_pow 5, hh2y1q, hhy3q, hhy1q, hc_pow 3]; simp only [Nat.cast_ofNat, smul_smul]; module
  have h2q_split : y₂ * q - q * y₂ = -c₀ • (h * y₂) -
      (3 / 2 * c₁) • (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) + R := by
    rw [h2q, smul_smul, neg_smul]; simp only [R]; module
  have hy1sq_2q : y₁ ^ 2 * (y₂ * q - q * y₂) - (y₂ * q - q * y₂) * y₁ ^ 2 =
      c₀ • (h * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂)) + (3 / 2 * c₁) • (y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂) := by
    rw [h2q_split]
    have h1a : y₁ ^ 2 * (h * y₂) - (h * y₂) * y₁ ^ 2 = -(h * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂)) := by
      rw [← mul_assoc, ← hhy 2]; noncomm_ring
    have h1b : y₁ ^ 2 * (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) - (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) * y₁ ^ 2 =
        -(y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂) := by noncomm_ring
    rw [show y₁ ^ 2 * (-c₀ • (h * y₂) - (3 / 2 * c₁) • (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) + R) -
        (-c₀ • (h * y₂) - (3 / 2 * c₁) • (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) + R) * y₁ ^ 2 =
        (-c₀) • (y₁ ^ 2 * (h * y₂) - (h * y₂) * y₁ ^ 2) - (3 / 2 * c₁) • (y₁ ^ 2 * (y₁ ^ 2 * y₂ +
          y₂ * y₁ ^ 2) - (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) * y₁ ^ 2) + (y₁ ^ 2 * R - R * y₁ ^ 2) by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
      h1a, h1b, hR_comm_y1sq, sub_self, add_zero, smul_neg, neg_smul]; module
  have hq_sq : y₂ * q ^ 2 - q ^ 2 * y₂ = -c₀ • (h * (y₂ * q + q * y₂)) -
      (3 / 2 * c₁) • ((y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) * q + q * (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2)) +
      (R * q + q * R) := by
    rw [comm_sq_right h2q_split]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc h y₂ q, show q * (h * y₂) = h * (q * y₂) by rw [← mul_assoc, ← hhq, mul_assoc]]
    module
  have hy12_symm : y₂ * (h * (y₁ * y₂ + y₂ * y₁)) - (h * (y₁ * y₂ + y₂ * y₁)) * y₂ =
      -(h * (y₂ * q + q * y₂)) := by
    rw [show y₂ * (h * (y₁ * y₂ + y₂ * y₁)) - (h * (y₁ * y₂ + y₂ * y₁)) * y₂ =
      -(h * ((y₁ * y₂ - y₂ * y₁) * y₂ + y₂ * (y₁ * y₂ - y₂ * y₁))) by
      rw [← mul_assoc, ← hh2]; noncomm_ring, h12]; noncomm_ring
  have hy13_symm : y₂ * (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) * y₂ =
      -(3 / 2 : k) • ((y₁ ^ 2 * q + q * y₁ ^ 2) * y₂ + y₂ * (y₁ ^ 2 * q + q * y₁ ^ 2)) := by
    rw [show y₂ * (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) - (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) * y₂ =
      (y₂ * y₁ ^ 3 - y₁ ^ 3 * y₂) * y₂ + y₂ * (y₂ * y₁ ^ 3 - y₁ ^ 3 * y₂) by noncomm_ring,
      h21_3, smul_mul_assoc, mul_smul_comm, ← smul_add, neg_smul]
  have hhy12_2 : y₂ * (h * y₁ ^ 2) - (h * y₁ ^ 2) * y₂ = h * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂) := by
    rw [← mul_assoc, ← hh2]; noncomm_ring
  have hhy12_4 : y₂ * (h * y₁ ^ 4) - (h * y₁ ^ 4) * y₂ = h * (y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂) := by
    rw [← mul_assoc, ← hh2]; noncomm_ring
  have hh2y1_2 : y₂ * (h ^ 2 * y₁ ^ 2) - (h ^ 2 * y₁ ^ 2) * y₂ =
      h ^ 2 * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂) := by
    rw [← mul_assoc, (Commute.pow_left hh2 2).symm.eq]; noncomm_ring
  have hcomb : -c₁ • (-(3 / 2 : k) • ((y₁ ^ 2 * q + q * y₁ ^ 2) * y₂ +
        y₂ * (y₁ ^ 2 * q + q * y₁ ^ 2))) - (3 / 2 * c₁) • ((y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) * q +
        q * (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2)) =
      -(3 / 2 * c₁) • (y₁ ^ 2 * (y₂ * q - q * y₂) - (y₂ * q - q * y₂) * y₁ ^ 2) := by
    simp only [neg_smul, smul_neg, smul_smul, neg_mul, neg_neg]
    rw [mul_comm c₁ (3 / 2), ← smul_sub, ← smul_neg]; congr 1; noncomm_ring
  have hdiff : y₂ * C - C * y₂ = (-c₁ • (-(3 / 2 : k) • ((y₁ ^ 2 * q + q * y₁ ^ 2) * y₂ +
        y₂ * (y₁ ^ 2 * q + q * y₁ ^ 2))) - (3 / 2 * c₁) • ((y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2) * q +
        q * (y₁ ^ 2 * y₂ + y₂ * y₁ ^ 2))) + (R * q + q * R) +
      (r₅ / 3) • (y₂ * y₁ ^ 6 - y₁ ^ 6 * y₂) + (4 * c₁ ^ 2) • (y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂) +
      (d₂ / 2) • (h * (y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂)) +
      (3 * c₀ * c₁) • (h * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂)) +
      d₁ • (h ^ 2 * (y₂ * y₁ ^ 2 - y₁ ^ 2 * y₂)) := by
    rw [show y₂ * C - C * y₂ = (y₂ * q ^ 2 - q ^ 2 * y₂) - c₁ • (y₂ * (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) -
          (y₁ ^ 3 * y₂ + y₂ * y₁ ^ 3) * y₂) - c₀ • (y₂ * (h * (y₁ * y₂ + y₂ * y₁)) -
          (h * (y₁ * y₂ + y₂ * y₁)) * y₂) + (r₅ / 3) • (y₂ * y₁ ^ 6 - y₁ ^ 6 * y₂) +
          (4 * c₁ ^ 2) • (y₂ * y₁ ^ 4 - y₁ ^ 4 * y₂) + (d₂ / 2) • (y₂ * (h * y₁ ^ 4) -
          (h * y₁ ^ 4) * y₂) + (3 * c₀ * c₁) • (y₂ * (h * y₁ ^ 2) - (h * y₁ ^ 2) * y₂) +
          d₁ • (y₂ * (h ^ 2 * y₁ ^ 2) - (h ^ 2 * y₁ ^ 2) * y₂) by
        simp only [C, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module,
      hq_sq, hy13_symm, hy12_symm, hhy12_4, hhy12_2, hh2y1_2]
    simp only [smul_neg, neg_smul]; module
  apply sub_eq_zero.mp
  rw [hdiff, hcomb, hy1sq_2q, hRq, h21_2, h21_4, h21_6,
    show q * R = r₅ • (q * y₁ ^ 5) + d₁ • (q * (h ^ 2 * y₁)) + d₂ • (q * (h * y₁ ^ 3)) +
      (3 / 2 * c₀ * c₁) • (q * (h * y₁)) + (7 / 2 * c₁ ^ 2) • (q * y₁ ^ 3) by
      simp only [R, mul_add, mul_smul_comm]]
  simp only [mul_add, mul_neg, mul_smul_comm, smul_add, smul_neg, smul_smul, hhq1, hhq3, hh2q1,
    hhc, hh2c, hch]
  have hZ : (2 * r₅ + r₅ / 3 * (-6)) • (q * y₁ ^ 5) +
      (2 * d₂ + d₂ / 2 * (-4)) • (q * (h * y₁ ^ 3)) +
      (2 * (7 / 2 * c₁ ^ 2) + -(3 / 2 * c₁) * (3 / 2 * c₁ * (-4)) + 4 * c₁ ^ 2 * (-4)) •
        (q * y₁ ^ 3) + (2 * d₁ + d₁ * (-2)) • (q * (h ^ 2 * y₁)) +
      (2 * (3 / 2 * c₀ * c₁) + -(3 / 2 * c₁) * (c₀ * (-2)) + 3 * c₀ * c₁ * (-2)) • (q * (h * y₁)) +
      (5 * r₅ + r₅ / 3 * (-15)) • (c * y₁ ^ 4) + (3 * d₂ + d₂ / 2 * (-6)) • (c * (h * y₁ ^ 2)) +
      (21 / 2 * c₁ ^ 2 + -(3 / 2 * c₁) * (3 / 2 * c₁ * (-6)) + 4 * c₁ ^ 2 * (-6)) • (c * y₁ ^ 2) +
      (3 / 2 * c₀ * c₁ + -(3 / 2 * c₁) * (-c₀) + 3 * c₀ * c₁ * (-1)) • (c * h) +
      (d₁ + d₁ * (-1)) • (c * h ^ 2) = 0 := by
    rw [show 2 * r₅ + r₅ / 3 * (-6) = (0 : k) by field_simp [h3]; ring,
      show 2 * d₂ + d₂ / 2 * (-4) = (0 : k) by field_simp [h2]; ring,
      show 2 * (7 / 2 * c₁ ^ 2) + -(3 / 2 * c₁) * (3 / 2 * c₁ * (-4)) + 4 * c₁ ^ 2 * (-4) =
        (0 : k) by field_simp [h2]; ring, show 2 * d₁ + d₁ * (-2) = (0 : k) by ring,
      show 2 * (3 / 2 * c₀ * c₁) + -(3 / 2 * c₁) * (c₀ * (-2)) + 3 * c₀ * c₁ * (-2) =
        (0 : k) by field_simp [h2]; ring,
      show 5 * r₅ + r₅ / 3 * (-15) = (0 : k) by field_simp [h3]; ring,
      show 3 * d₂ + d₂ / 2 * (-6) = (0 : k) by field_simp [h2]; ring,
      show 21 / 2 * c₁ ^ 2 + -(3 / 2 * c₁) * (3 / 2 * c₁ * (-6)) + 4 * c₁ ^ 2 * (-6) =
        (0 : k) by field_simp [h2]; ring,
      show 3 / 2 * c₀ * c₁ + -(3 / 2 * c₁) * (-c₀) + 3 * c₀ * c₁ * (-1) =
        (0 : k) by field_simp [h2]; ring, show d₁ + d₁ * (-1) = (0 : k) by ring]
    simp only [zero_smul, add_zero]
  rw [← hZ]; module

/-- Over `[Field k]` with `2 ≠ 0` and `3 ≠ 0`, `casimir` lies in `Subalgebra.center k`. -/
theorem casimir_mem_center (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    (casimir : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ∈
      Subalgebra.center k (QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) := by
  have h1c : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * casimir = casimir * Y₁ := by
    simpa only [casimir_def] using casimir_comm_y₁ isQuinticTuple_generators
  have h2c : (Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * casimir = casimir * Y₂ := by
    simpa only [casimir_def] using casimir_comm_y₂ isQuinticTuple_generators h2 h3
  have hKc : (K : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * casimir = casimir * K := by
    rw [← Y₁_mul_Y₂_sub, sub_mul, mul_sub]
    rw [mul_assoc Y₁, h2c, ← mul_assoc Y₁, h1c, mul_assoc casimir]
    rw [mul_assoc Y₂, h1c, ← mul_assoc Y₂, h2c, mul_assoc casimir]
  have hHc : (H : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * casimir = casimir * H :=
    (Subalgebra.mem_center_iff.mp H_mem_center casimir).symm
  exact mem_center_of_commute_generators h1c h2c hKc hHc

/-- Functional identity for the `Y₂` recurrence in Proposition 4.1. -/
theorem two_mul_Y₂_mul_cubic_eq :
    (2 : k) • ((Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * (c₀ • (H * Y₁) + c₁ • Y₁ ^ 3)) =
      K ^ 2 - K * (c₀ • H + (3 * c₁) • Y₁ ^ 2) + (r₅ / 3) • Y₁ ^ 6 + (c₁ ^ 2) • Y₁ ^ 4 +
        (d₂ / 2) • (H * Y₁ ^ 4) + d₁ • (H ^ 2 * Y₁ ^ 2) - casimir := by
  have h12 : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * Y₂ + Y₂ * Y₁ = (2 : k) • (Y₂ * Y₁) + K := by
    rw [← Y₁_mul_Y₂_sub, two_smul]; noncomm_ring
  have h1q1 : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * K =
      K * Y₁ + c₁ • Y₁ ^ 3 + c₀ • (H * Y₁) := by rw [add_assoc, ← Y₁_mul_K_sub]; abel
  have h3_comm : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ^ 3 * Y₂ - Y₂ * Y₁ ^ 3 =
      (3 : k) • (K * Y₁ ^ 2) + (3 * c₁) • Y₁ ^ 4 + (3 * c₀) • (H * Y₁ ^ 2) := by
    have hsplit : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ^ 3 * Y₂ - Y₂ * Y₁ ^ 3 =
        Y₁ ^ 2 * K + Y₁ * K * Y₁ + K * Y₁ ^ 2 := by rw [← Y₁_mul_Y₂_sub]; noncomm_ring
    have h1q1_r : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * K * Y₁ =
        K * Y₁ ^ 2 + c₁ • Y₁ ^ 4 + c₀ • (H * Y₁ ^ 2) := by
      rw [h1q1]; simp only [add_mul, smul_mul_assoc, mul_assoc, ← pow_succ, ← sq]
    have h12q : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ^ 2 * K =
        K * Y₁ ^ 2 + (2 * c₁) • Y₁ ^ 4 + (2 * c₀) • (H * Y₁ ^ 2) := by
      calc Y₁ ^ 2 * K = Y₁ * (Y₁ * K) := by noncomm_ring
        _ = Y₁ * (K * Y₁) + c₁ • Y₁ ^ 4 + c₀ • (Y₁ * (H * Y₁)) := by
              rw [h1q1]; simp only [mul_add, mul_smul_comm, ← pow_succ']
        _ = K * Y₁ ^ 2 + (2 * c₁) • Y₁ ^ 4 + (2 * c₀) • (H * Y₁ ^ 2) := by
              rw [← mul_assoc Y₁ K Y₁, h1q1_r, show Y₁ * (H * Y₁) = H * Y₁ ^ 2 by
                rw [← mul_assoc, ← H_mul_Y₁, mul_assoc, ← sq]]; module
    rw [hsplit, h12q, h1q1_r]; module
  have h13_sum : (Y₁ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) ^ 3 * Y₂ + Y₂ * Y₁ ^ 3 =
      (2 : k) • (Y₂ * Y₁ ^ 3) + (3 : k) • (K * Y₁ ^ 2) + (3 * c₁) • Y₁ ^ 4 +
        (3 * c₀) • (H * Y₁ ^ 2) := by
    rw [show Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3 = (2 : k) • (Y₂ * Y₁ ^ 3) + (Y₁ ^ 3 * Y₂ - Y₂ * Y₁ ^ 3) by
      rw [two_smul]; noncomm_ring, h3_comm]; module
  rw [casimir_def, h12, h13_sum]; simp only [mul_add, mul_smul_comm, smul_add, smul_smul]
  rw [show (Y₂ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * (H * Y₁) = H * (Y₂ * Y₁) by
      rw [← mul_assoc, ← H_mul_Y₂, mul_assoc],
    show (K : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂) * H = H * K by rw [← H_mul_K]]; module

end CasimirAndIdentity

end QuinticAlgebra

end UniversalAlgebra

section Prop41AndCor42

open QuinticAlgebra

/-- Sequence of cyclic powers `psiSeq ρ Ψ m = (ρ K ^ m) Ψ`. -/
def psiSeq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {c₀ c₁ r₅ d₁ d₂ : k}
    (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) (m : ℕ) : V := (ρ K ^ m) Ψ

theorem psiSeq_def {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {c₀ c₁ r₅ d₁ d₂ : k}
    (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) (m : ℕ) :
    psiSeq ρ Ψ m = (ρ K ^ m) Ψ := by rfl
@[simp] theorem psiSeq_zero {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) :
    psiSeq ρ Ψ 0 = Ψ := by simp [psiSeq_def]
@[simp] theorem psiSeq_K {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V)
    (m : ℕ) : ρ K (psiSeq ρ Ψ m) = psiSeq ρ Ψ (m + 1) := by
  rw [psiSeq_def, psiSeq_def, pow_succ', mul_apply_eq_comp]

theorem H_psiSeq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {c₀ c₁ r₅ d₁ d₂ E : k}
    (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) {Ψ : V} (hH : ρ H Ψ = E • Ψ)
    (m : ℕ) : ρ H (psiSeq ρ Ψ m) = E • psiSeq ρ Ψ m := by
  have hHK : Commute (ρ H) (ρ K) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_K]
  exact Module.End.mem_eigenspace_iff.mp
    (pow_apply_mem_eigenspace_of_commute hHK (Module.End.mem_eigenspace_iff.mpr hH) m)

/-- Cubic derivation polynomial `-(c₀ E X + c₁ X^3)` governing `[ρ K, ρ Y₁]` on `E`-eigenspace. -/
noncomputable def quinticPoly {k : Type*} [CommRing k] (c₀ c₁ E : k) : Polynomial k :=
  -(Polynomial.C (c₀ * E) * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 3)

theorem quinticPoly_def {k : Type*} [CommRing k] (c₀ c₁ E : k) : quinticPoly c₀ c₁ E =
    -(Polynomial.C (c₀ * E) * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 3) := by rfl

private lemma comm_K_aeval_Y₁_on_eigenspace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {w : V} (hw : ρ H w = E • w) (q : Polynomial k) :
    comm (ρ K) (Polynomial.aeval (ρ Y₁) q) w =
      (Polynomial.aeval (ρ Y₁) (polyDerive (quinticPoly c₀ c₁ E) q)) w := by
  have hHY₁ : Commute (ρ H) (ρ Y₁) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_Y₁]
  have hbase : ∀ v : V, ρ H v = E • v →
      comm (ρ K) (ρ Y₁) v = (Polynomial.aeval (ρ Y₁) (quinticPoly c₀ c₁ E)) v := by
    intro v hv
    have h1 : comm (ρ K) (ρ Y₁) = -(c₁ • ρ Y₁ ^ 3 + c₀ • (ρ H * ρ Y₁)) := by
      rw [comm_def, ← neg_sub (ρ Y₁ * ρ K), ← map_mul, ← map_mul, ← map_sub, Y₁_mul_K_sub,
        map_add, map_smul, map_smul, map_pow, map_mul]
    have hHv1 : ρ H (ρ Y₁ v) = E • ρ Y₁ v := Module.End.mem_eigenspace_iff.mp
      (apply_mem_eigenspace_of_commute hHY₁ (Module.End.mem_eigenspace_iff.mpr hv))
    rw [h1, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, hHv1, quinticPoly_def]
    simp only [map_neg, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self, smul_smul]; abel
  have hpow : ∀ (n : ℕ) (v : V), ρ H v = E • v → comm (ρ K) (ρ Y₁ ^ n) v =
      (n : k) • ((ρ Y₁ ^ (n - 1)) ((Polynomial.aeval (ρ Y₁) (quinticPoly c₀ c₁ E)) v)) := by
    intro n v hv; rw [comm_pow_right_eq_sum_telescoping, LinearMap.sum_apply]
    have hcomm : Commute (ρ Y₁) (Polynomial.aeval (ρ Y₁) (quinticPoly c₀ c₁ E)) := by
      simpa only [Polynomial.aeval_X] using (Commute.all (Polynomial.X : Polynomial k) _).map
        (Polynomial.aeval (ρ Y₁))
    have hterm : ∀ j ∈ range n, (ρ Y₁ ^ j * comm (ρ K) (ρ Y₁) * ρ Y₁ ^ (n - 1 - j)) v =
        (ρ Y₁ ^ (n - 1)) ((Polynomial.aeval (ρ Y₁) (quinticPoly c₀ c₁ E)) v) := by
      intro j hj; have hjlt : j < n := mem_range.mp hj
      have hvj : ρ H ((ρ Y₁ ^ (n - 1 - j)) v) = E • (ρ Y₁ ^ (n - 1 - j)) v :=
        Module.End.mem_eigenspace_iff.mp
          (pow_apply_mem_eigenspace_of_commute hHY₁ (Module.End.mem_eigenspace_iff.mpr hv) _)
      rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, hbase _ hvj,
        ← mul_apply_eq_comp _ (ρ Y₁ ^ (n - 1 - j)), (hcomm.pow_left (n - 1 - j)).symm.eq,
        mul_apply_eq_comp, ← mul_apply_eq_comp (ρ Y₁ ^ j), ← pow_add,
        show j + (n - 1 - j) = n - 1 by omega]
    rw [sum_congr rfl hterm, sum_const, card_range, ← Nat.cast_smul_eq_nsmul k]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, comm_add_right, LinearMap.add_apply, ih₁, ih₂, map_add, map_add,
      LinearMap.add_apply]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, comm_smul_right, LinearMap.smul_apply,
      hpow n w hw, polyDerive_apply, Polynomial.derivative_monomial, map_mul,
      Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, LinearMap.smul_apply,
      mul_apply_eq_comp, smul_smul, mul_comm a (n : k)]

/-- Iterated commutator `adIter (ρ K) j (ρ Y₁)` acting on any `E`-eigenvector of `ρ H`. -/
theorem adIter_K_Y₁_on_eigenspace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {w : V} (hw : ρ H w = E • w) (j : ℕ) : adIter (ρ K) j (ρ Y₁) w =
      (Polynomial.aeval (ρ Y₁) ((polyDerive (quinticPoly c₀ c₁ E))^[j] Polynomial.X)) w := by
  have hHK : Commute (ρ H) (ρ K) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_K]
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    have hKw : ρ H (ρ K w) = E • ρ K w := Module.End.mem_eigenspace_iff.mp
      (apply_mem_eigenspace_of_commute hHK (Module.End.mem_eigenspace_iff.mpr hw))
    rw [adIter_succ, comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ih hw,
      ih hKw, ← mul_apply_eq_comp (ρ K), ← mul_apply_eq_comp _ (ρ K), ← LinearMap.sub_apply,
      ← comm_def, comm_K_aeval_Y₁_on_eigenspace ρ hw, Function.iterate_succ_apply']

/-- Triangular coefficient `prop41C` in Proposition 4.1. -/
noncomputable def prop41C {k : Type*} [CommRing k] (c₀ c₁ E s : k) (m l : ℕ) : k :=
  ((-1 : ℤ) ^ (m - l - 1) * (m.choose l : ℤ) : k) *
    Polynomial.eval s ((polyDerive (quinticPoly c₀ c₁ E))^[m - l] Polynomial.X)

theorem prop41C_def {k : Type*} [CommRing k] (c₀ c₁ E s : k) (m l : ℕ) :
    prop41C c₀ c₁ E s m l = ((-1 : ℤ) ^ (m - l - 1) * (m.choose l : ℤ) : k) *
      Polynomial.eval s ((polyDerive (quinticPoly c₀ c₁ E))^[m - l] Polynomial.X) := by rfl

/-- Repaired Proposition 4.1: action of `ρ Y₁` on `psiSeq ρ Ψ m`. -/
theorem prop41_Y₁ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (m : ℕ) :
    ρ Y₁ (psiSeq ρ Ψ m) =
      s • psiSeq ρ Ψ m - ∑ l ∈ range m, prop41C c₀ c₁ E s m l • psiSeq ρ Ψ l := by
  have hmul : ρ Y₁ * ρ K ^ m = ρ K ^ m * ρ Y₁ - comm (ρ K ^ m) (ρ Y₁) :=
    mul_eq_sub_comm (ρ K ^ m) (ρ Y₁)
  have hstep : ρ Y₁ (psiSeq ρ Ψ m) = (ρ K ^ m) (ρ Y₁ Ψ) - (comm (ρ K ^ m) (ρ Y₁)) Ψ := by
    simpa only [psiSeq_def, mul_apply_eq_comp, LinearMap.sub_apply] using
      congr_fun (congr_arg DFunLike.coe hmul) Ψ
  rw [hstep, hY₁, map_smul, ← psiSeq_def, comm_pow_left_eq_sum_range_left, LinearMap.sum_apply]
  congr 1; refine sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, adIter_K_Y₁_on_eigenspace ρ hH,
    aeval_apply_of_eigenvector hY₁, map_smul, ← psiSeq_def, ← Int.cast_smul_eq_zsmul k,
    smul_smul, prop41C_def]; push_cast; rfl

/-- Triangular coefficients for `(ρ Y₁ ^ n) (psiSeq ρ Ψ m)`. -/
noncomputable def prop41PowC {k : Type*} [CommRing k] (c₀ c₁ E s : k) : ℕ → ℕ → ℕ → k
  | 0, _, _ => 0
  | n + 1, m, l => s * prop41PowC c₀ c₁ E s n m l - s ^ n * prop41C c₀ c₁ E s m l -
      ∑ j ∈ Ico (l + 1) m, prop41PowC c₀ c₁ E s n m j * prop41C c₀ c₁ E s j l

@[simp] theorem prop41PowC_zero {k : Type*} [CommRing k] (c₀ c₁ E s : k) (m l : ℕ) :
    prop41PowC c₀ c₁ E s 0 m l = 0 := by rfl
theorem prop41PowC_succ {k : Type*} [CommRing k] (c₀ c₁ E s : k) (n m l : ℕ) :
    prop41PowC c₀ c₁ E s (n + 1) m l =
      s * prop41PowC c₀ c₁ E s n m l - s ^ n * prop41C c₀ c₁ E s m l -
        ∑ j ∈ Ico (l + 1) m, prop41PowC c₀ c₁ E s n m j * prop41C c₀ c₁ E s j l := by rfl

private lemma sum_range_sum_range_swap {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (m : ℕ) :
    ∑ l ∈ range m, ∑ i ∈ range l, f l i = ∑ i ∈ range m, ∑ l ∈ Ico (i + 1) m, f l i := by
  induction m with | zero => simp | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Ico_self, sum_empty, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun i hi ↦ (sum_Ico_succ_top (mem_range.mp hi) _).symm

/-- Action of `(ρ Y₁ ^ n)` on `psiSeq ρ Ψ m` in Proposition 4.1. -/
theorem prop41_pow_Y₁ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (n m : ℕ) : (ρ Y₁ ^ n) (psiSeq ρ Ψ m) =
      s ^ n • psiSeq ρ Ψ m + ∑ l ∈ range m, prop41PowC c₀ c₁ E s n m l • psiSeq ρ Ψ l := by
  induction n with | zero => simp | succ n ih =>
    let a := prop41PowC c₀ c₁ E s n m; let c := prop41C c₀ c₁ E s
    have h1 : ρ Y₁ ((ρ Y₁ ^ n) (psiSeq ρ Ψ m)) =
        s ^ n • ρ Y₁ (psiSeq ρ Ψ m) + ∑ j ∈ range m, a j • ρ Y₁ (psiSeq ρ Ψ j) := by
      rw [ih, map_add, map_smul, map_sum]
      congr 1; exact sum_congr rfl fun j _ ↦ map_smul (ρ Y₁) _ _
    have h2 : ∑ j ∈ range m, a j • ρ Y₁ (psiSeq ρ Ψ j) =
        ∑ l ∈ range m, (s * a l) • psiSeq ρ Ψ l -
          ∑ l ∈ range m, (∑ j ∈ Ico (l + 1) m, a j * c j l) • psiSeq ρ Ψ l := by
      rw [show ∑ j ∈ range m, a j • ρ Y₁ (psiSeq ρ Ψ j) =
          ∑ j ∈ range m, ((s * a j) • psiSeq ρ Ψ j - ∑ l ∈ range j, (a j * c j l) • psiSeq ρ Ψ l)
          from sum_congr rfl fun j _ ↦ by
            rw [prop41_Y₁ ρ hH hY₁ j, smul_sub, smul_smul, mul_comm (a j) s, smul_sum]
            congr 1; exact sum_congr rfl fun l _ ↦ smul_smul _ _ _,
        sum_sub_distrib, sum_range_sum_range_swap]
      congr 1; exact sum_congr rfl fun l _ ↦ (sum_smul (s := Ico (l + 1) m)).symm
    rw [pow_succ', mul_apply_eq_comp, h1, h2, prop41_Y₁ ρ hH hY₁ m, smul_sub, smul_smul,
      ← pow_succ, smul_sum]
    rw [show s ^ (n + 1) • psiSeq ρ Ψ m - ∑ x ∈ range m, s ^ n • c m x • psiSeq ρ Ψ x +
        (∑ l ∈ range m, (s * a l) • psiSeq ρ Ψ l -
          ∑ l ∈ range m, (∑ j ∈ Ico (l + 1) m, a j * c j l) • psiSeq ρ Ψ l) =
        s ^ (n + 1) • psiSeq ρ Ψ m + ∑ l ∈ range m, prop41PowC c₀ c₁ E s (n + 1) m l • psiSeq ρ Ψ l
        by
      simp only [sub_eq_add_neg, ← sum_neg_distrib, add_assoc]
      congr 1; rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by
        rw [prop41PowC_succ]; simp only [a, c, sub_smul, smul_smul]; abel]

/-- Triangular coefficients for `(Polynomial.aeval (ρ Y₁) p) (psiSeq ρ Ψ m)`. -/
noncomputable def prop41PolyC {k : Type*} [CommRing k] (c₀ c₁ E s : k) (p : Polynomial k)
    (m l : ℕ) : k := p.sum fun n a ↦ a * prop41PowC c₀ c₁ E s n m l

theorem prop41PolyC_def {k : Type*} [CommRing k] (c₀ c₁ E s : k) (p : Polynomial k) (m l : ℕ) :
    prop41PolyC c₀ c₁ E s p m l = p.sum fun n a ↦ a * prop41PowC c₀ c₁ E s n m l := by rfl

/-- Polynomial action `(Polynomial.aeval (ρ Y₁) p) (psiSeq ρ Ψ m)` in Proposition 4.1. -/
theorem prop41_poly_Y₁ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (p : Polynomial k) (m : ℕ) :
    (Polynomial.aeval (ρ Y₁) p) (psiSeq ρ Ψ m) = (Polynomial.eval s p) • psiSeq ρ Ψ m +
      ∑ l ∈ range m, prop41PolyC c₀ c₁ E s p m l • psiSeq ρ Ψ l := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, Polynomial.eval_add, add_smul]
    simp only [prop41PolyC_def]
    rw [show ∑ l ∈ range m, (p₁ + p₂).sum (fun n a ↦ a * prop41PowC c₀ c₁ E s n m l) •
        psiSeq ρ Ψ l = ∑ l ∈ range m, (p₁.sum (fun n a ↦ a * prop41PowC c₀ c₁ E s n m l) •
        psiSeq ρ Ψ l + p₂.sum (fun n a ↦ a * prop41PowC c₀ c₁ E s n m l) • psiSeq ρ Ψ l) from
      sum_congr rfl fun l _ ↦ by
        rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
          add_smul], sum_add_distrib]; module
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Algebra.smul_def,
      LinearMap.smul_apply, prop41_pow_Y₁ ρ hH hY₁ n m, smul_add, smul_smul, smul_sum]
    congr 1; exact sum_congr rfl fun l _ ↦ by
      rw [prop41PolyC_def, Polynomial.sum_monomial_index a _ (zero_mul _), smul_smul]

/-- Base identity (`m = 0`) of Proposition 4.1 comparing directly with `\eqref{eq:coelast}`. -/
theorem prop41_Y₂_base {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s CV : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (hC : ρ casimir Ψ = CV • Ψ) :
    (2 * (c₀ * E * s + c₁ * s ^ 3)) • ρ Y₂ Ψ =
      psiSeq ρ Ψ 2 - (c₀ * E + 3 * c₁ * s ^ 2) • psiSeq ρ Ψ 1 +
        ((r₅ / 3) * s ^ 6 + (c₁ ^ 2 + d₂ / 2 * E) * s ^ 4 + d₁ * E ^ 2 * s ^ 2 - CV) • Ψ := by
  have hpowY1 (n : ℕ) : (ρ Y₁ ^ n) Ψ = s ^ n • Ψ := by
    simpa only [psiSeq_zero, range_zero, sum_empty, add_zero] using prop41_pow_Y₁ ρ hH hY₁ n 0
  have hid := congrArg (fun op : Module.End k V ↦ op Ψ) (congrArg ρ (two_mul_Y₂_mul_cubic_eq
    (k := k) (c₀ := c₀) (c₁ := c₁) (r₅ := r₅) (d₁ := d₁) (d₂ := d₂)))
  have hHY₁ : ρ H (ρ Y₁ Ψ) = E • ρ Y₁ Ψ := by
    rw [← mul_apply_eq_comp, ← map_mul, H_mul_Y₁, map_mul, mul_apply_eq_comp, hH, map_smul]
  have hHY14 : ρ H ((ρ Y₁ ^ 4) Ψ) = E • (ρ Y₁ ^ 4) Ψ := by rw [hpowY1 4, map_smul, hH, smul_comm]
  have hH2Y12 : (ρ H ^ 2) ((ρ Y₁ ^ 2) Ψ) = E ^ 2 • (ρ Y₁ ^ 2) Ψ := by
    rw [hpowY1 2, map_smul, sq (ρ H), mul_apply_eq_comp, hH, map_smul, hH]
    simp only [smul_smul]; congr 1; ring
  simp only [map_sub, map_add, map_mul, map_pow, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hid
  rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, hHY₁, hY₁, hpowY1 3, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, hH, hpowY1 2, mul_apply_eq_comp, hHY14,
    mul_apply_eq_comp, hH2Y12, hpowY1 6, hpowY1 4, hpowY1 2, hC] at hid
  simp only [smul_smul, ← add_smul, map_smul] at hid; rw [← mul_assoc c₀ E s] at hid
  rw [hid, show (ρ K ^ 2) Ψ = psiSeq ρ Ψ 2 by rw [psiSeq_def],
    show ρ K Ψ = psiSeq ρ Ψ 1 by simp [psiSeq_def]]
  simp only [add_smul, sub_smul, add_mul, mul_assoc]; module

/-- Repaired Proposition 4.1: triangular recurrence for `ρ Y₂ (psiSeq ρ Ψ m)`. -/
theorem prop41_Y₂_recurrence {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s CV : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (hC : ρ casimir Ψ = CV • Ψ) (m : ℕ) :
    (2 * (c₀ * E * s + c₁ * s ^ 3)) • ρ Y₂ (psiSeq ρ Ψ m) +
        ∑ l ∈ range m, (2 * prop41PolyC c₀ c₁ E s
          (Polynomial.C (c₀ * E) * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 3) m l) •
          ρ Y₂ (psiSeq ρ Ψ l) =
      psiSeq ρ Ψ (m + 2) - (c₀ * E + 3 * c₁ * s ^ 2) • psiSeq ρ Ψ (m + 1) +
        ((r₅ / 3) * s ^ 6 + (c₁ ^ 2 + d₂ / 2 * E) * s ^ 4 + d₁ * E ^ 2 * s ^ 2 - CV) •
          psiSeq ρ Ψ m +
        ∑ l ∈ range m, (-(3 * c₁ * prop41PowC c₀ c₁ E s 2 m l) • psiSeq ρ Ψ (l + 1) +
          ((r₅ / 3) * prop41PowC c₀ c₁ E s 6 m l + (c₁ ^ 2 + d₂ / 2 * E) *
            prop41PowC c₀ c₁ E s 4 m l + d₁ * E ^ 2 * prop41PowC c₀ c₁ E s 2 m l) •
            psiSeq ρ Ψ l) := by
  let pCub : Polynomial k :=
    Polynomial.C (c₀ * E) * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 3
  have hcas_m : ρ casimir (psiSeq ρ Ψ m) = CV • psiSeq ρ Ψ m := by
    have h1 := congrArg (fun op : Module.End k V ↦ op Ψ)
      (congrArg ρ (Subalgebra.mem_center_iff.mp (casimir_mem_center h2 h3) (K ^ m)))
    simp only [map_mul, map_pow, mul_apply_eq_comp] at h1; rw [psiSeq_def, ← h1, hC, map_smul]
  have hHY₁ : Commute (ρ H) (ρ Y₁) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_Y₁]
  have hH_pow_Y1 (n : ℕ) : ρ H ((ρ Y₁ ^ n) (psiSeq ρ Ψ m)) = E • (ρ Y₁ ^ n) (psiSeq ρ Ψ m) :=
    Module.End.mem_eigenspace_iff.mp (pow_apply_mem_eigenspace_of_commute hHY₁
      (Module.End.mem_eigenspace_iff.mpr (H_psiSeq ρ hH m)) n)
  have hH2_pow_Y1 (n : ℕ) : (ρ H ^ 2) ((ρ Y₁ ^ n) (psiSeq ρ Ψ m)) =
      E ^ 2 • (ρ Y₁ ^ n) (psiSeq ρ Ψ m) := by
    rw [sq (ρ H), mul_apply_eq_comp, hH_pow_Y1, map_smul, hH_pow_Y1, smul_smul, ← sq]
  have hcub : (c₀ • (ρ H * ρ Y₁) + c₁ • ρ Y₁ ^ 3) (psiSeq ρ Ψ m) = (c₀ * E * s + c₁ * s ^ 3) •
      psiSeq ρ Ψ m + ∑ l ∈ range m, prop41PolyC c₀ c₁ E s pCub m l • psiSeq ρ Ψ l := by
    have hLHS : (Polynomial.aeval (ρ Y₁) pCub) (psiSeq ρ Ψ m) =
        (c₀ • (ρ H * ρ Y₁) + c₁ • ρ Y₁ ^ 3) (psiSeq ρ Ψ m) := by
      simp only [pCub, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, one_apply_eq_self,
        show ρ H (ρ Y₁ (psiSeq ρ Ψ m)) = E • ρ Y₁ (psiSeq ρ Ψ m) by simpa using hH_pow_Y1 1,
        smul_smul]
    rw [← hLHS, prop41_poly_Y₁ ρ hH hY₁ pCub m]
    simp only [pCub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, mul_assoc]
  have hlhs : (2 : k) • (ρ Y₂ * (c₀ • (ρ H * ρ Y₁) + c₁ • ρ Y₁ ^ 3)) (psiSeq ρ Ψ m) =
      (2 * (c₀ * E * s + c₁ * s ^ 3)) • ρ Y₂ (psiSeq ρ Ψ m) +
        ∑ l ∈ range m, (2 * prop41PolyC c₀ c₁ E s pCub m l) • ρ Y₂ (psiSeq ρ Ψ l) := by
    rw [mul_apply_eq_comp, hcub, map_add, map_smul, map_sum, smul_add, smul_smul, smul_sum]
    congr 1; exact sum_congr rfl fun l _ ↦ by rw [map_smul, smul_smul]
  have hK_mid : (ρ K * (c₀ • ρ H + (3 * c₁) • ρ Y₁ ^ 2)) (psiSeq ρ Ψ m) =
      (c₀ * E + 3 * c₁ * s ^ 2) • psiSeq ρ Ψ (m + 1) +
        ∑ l ∈ range m, (3 * c₁ * prop41PowC c₀ c₁ E s 2 m l) • psiSeq ρ Ψ (l + 1) := by
    rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      H_psiSeq ρ hH m, prop41_pow_Y₁ ρ hH hY₁ 2 m, smul_add, smul_smul, smul_smul, smul_sum,
      ← add_assoc, ← add_smul, map_add, map_smul, map_sum, psiSeq_K]
    congr 1; exact sum_congr rfl fun l _ ↦ by simp only [map_smul, psiSeq_K, smul_smul]
  have hid := congrArg (fun op : Module.End k V ↦ op (psiSeq ρ Ψ m)) (congrArg ρ
    (two_mul_Y₂_mul_cubic_eq (k := k) (c₀ := c₀) (c₁ := c₁) (r₅ := r₅) (d₁ := d₁) (d₂ := d₂)))
  simp only [map_sub, map_add, map_mul, map_pow, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply] at hid
  rw [hlhs, hK_mid, show (ρ K ^ 2) (psiSeq ρ Ψ m) = psiSeq ρ Ψ (m + 2) by
      rw [psiSeq_def, psiSeq_def, ← mul_apply_eq_comp, ← pow_add, add_comm 2 m],
    mul_apply_eq_comp, hH_pow_Y1 4, mul_apply_eq_comp, hH2_pow_Y1 2, prop41_pow_Y₁ ρ hH hY₁ 6 m,
    prop41_pow_Y₁ ρ hH hY₁ 4 m, prop41_pow_Y₁ ρ hH hY₁ 2 m, hcas_m] at hid
  have hsum : -∑ l ∈ range m, (3 * c₁ * prop41PowC c₀ c₁ E s 2 m l) • psiSeq ρ Ψ (l + 1) +
      (r₅ / 3) • ∑ l ∈ range m, prop41PowC c₀ c₁ E s 6 m l • psiSeq ρ Ψ l +
      c₁ ^ 2 • ∑ l ∈ range m, prop41PowC c₀ c₁ E s 4 m l • psiSeq ρ Ψ l +
      (d₂ / 2 * E) • ∑ l ∈ range m, prop41PowC c₀ c₁ E s 4 m l • psiSeq ρ Ψ l +
      (d₁ * E ^ 2) • ∑ l ∈ range m, prop41PowC c₀ c₁ E s 2 m l • psiSeq ρ Ψ l =
      ∑ l ∈ range m, (-(3 * c₁ * prop41PowC c₀ c₁ E s 2 m l) • psiSeq ρ Ψ (l + 1) +
        ((r₅ / 3) * prop41PowC c₀ c₁ E s 6 m l + (c₁ ^ 2 + d₂ / 2 * E) *
          prop41PowC c₀ c₁ E s 4 m l + d₁ * E ^ 2 * prop41PowC c₀ c₁ E s 2 m l) •
          psiSeq ρ Ψ l) := by
    simp only [smul_sum, smul_smul, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [neg_smul, add_smul, add_assoc, mul_assoc]; congr 1
    simp only [← add_smul, ← mul_assoc]; congr 1; ring
  have hscalar : (r₅ / 3 * s ^ 6) • psiSeq ρ Ψ m + (c₁ ^ 2 * s ^ 4) • psiSeq ρ Ψ m +
      (d₂ / 2 * E * s ^ 4) • psiSeq ρ Ψ m + (d₁ * E ^ 2 * s ^ 2) • psiSeq ρ Ψ m -
      CV • psiSeq ρ Ψ m = ((r₅ / 3) * s ^ 6 + (c₁ ^ 2 + d₂ / 2 * E) * s ^ 4 +
        d₁ * E ^ 2 * s ^ 2 - CV) • psiSeq ρ Ψ m := by
    simp only [← add_smul, ← sub_smul]; congr 1; ring
  rw [hid]; simp only [smul_add, smul_smul]; rw [← hsum, ← hscalar]; module

/-- Cyclic `K`-submodule `W` generated by `Ψ`. -/
def cyclicSpan {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) :
    Submodule k V := Submodule.span k {w | ∃ j : ℕ, w = (ρ K ^ j) Ψ}

theorem cyclicSpan_def {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) :
    cyclicSpan ρ Ψ = Submodule.span k {w | ∃ j : ℕ, w = (ρ K ^ j) Ψ} := by rfl

/-- Monomial `Y₂^n K^m`-submodule `V_{m,n}` generated by `Ψ`. -/
def monomialSpan {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) :
    Submodule k V := Submodule.span k {w | ∃ n m : ℕ, w = (ρ Y₂ ^ n * ρ K ^ m) Ψ}

theorem monomialSpan_def {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V) (Ψ : V) :
    monomialSpan ρ Ψ = Submodule.span k {w | ∃ n m : ℕ, w = (ρ Y₂ ^ n * ρ K ^ m) Ψ} := by rfl

/-- Leading-term decomposition of `ρ Y₂ (psiSeq ρ Ψ m)` modulo `{psiSeq ρ Ψ j | j ≤ m + 1}`. -/
theorem prop41_Y₂_eq_add_span {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s CV : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (hC : ρ casimir Ψ = CV • Ψ)
    (hρ : c₀ * E * s + c₁ * s ^ 3 ≠ 0) (m : ℕ) :
    ∃ w ∈ Submodule.span k {v | ∃ j ≤ m + 1, v = psiSeq ρ Ψ j},
      ρ Y₂ (psiSeq ρ Ψ m) = (2 * (c₀ * E * s + c₁ * s ^ 3))⁻¹ • psiSeq ρ Ψ (m + 2) + w := by
  have hγ : 2 * (c₀ * E * s + c₁ * s ^ 3) ≠ 0 := mul_ne_zero h2 hρ
  induction m using Nat.strong_induction_on with | ind m ih =>
    let S := Submodule.span k {v | ∃ j ≤ m + 1, v = psiSeq ρ Ψ j}
    have hm : ∀ j ≤ m + 1, psiSeq ρ Ψ j ∈ S := fun j hj ↦ Submodule.subset_span ⟨j, hj, rfl⟩
    have hY2_lt : ∀ l ∈ range m, ρ Y₂ (psiSeq ρ Ψ l) ∈ S := fun l hl ↦ by
      have hlm : l < m := mem_range.mp hl; obtain ⟨wl, hwl, heq⟩ := ih l hlm
      have hsub : Submodule.span k {v | ∃ j ≤ l + 1, v = psiSeq ρ Ψ j} ≤ S :=
        Submodule.span_mono fun v ⟨j, hj, hv⟩ ↦ ⟨j, by omega, hv⟩
      rw [heq]; exact S.add_mem (S.smul_mem _ (hm (l + 2) (by omega))) (hsub hwl)
    set w0 := -(c₀ * E + 3 * c₁ * s ^ 2) • psiSeq ρ Ψ (m + 1) +
      ((r₅ / 3) * s ^ 6 + (c₁ ^ 2 + d₂ / 2 * E) * s ^ 4 + d₁ * E ^ 2 * s ^ 2 - CV) •
        psiSeq ρ Ψ m +
      ∑ l ∈ range m, (-(3 * c₁ * prop41PowC c₀ c₁ E s 2 m l) • psiSeq ρ Ψ (l + 1) +
        ((r₅ / 3) * prop41PowC c₀ c₁ E s 6 m l + (c₁ ^ 2 + d₂ / 2 * E) *
          prop41PowC c₀ c₁ E s 4 m l + d₁ * E ^ 2 * prop41PowC c₀ c₁ E s 2 m l) •
          psiSeq ρ Ψ l) -
      ∑ l ∈ range m, (2 * prop41PolyC c₀ c₁ E s
        (Polynomial.C (c₀ * E) * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 3) m l) •
        ρ Y₂ (psiSeq ρ Ψ l)
    have h1 : (2 * (c₀ * E * s + c₁ * s ^ 3)) • ρ Y₂ (psiSeq ρ Ψ m) =
        psiSeq ρ Ψ (m + 2) + w0 := by
      have hrec := prop41_Y₂_recurrence ρ h2 h3 hH hY₁ hC m
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hrec; dsimp [w0]; rw [← hrec]; module)
    have hw : w0 ∈ S := S.sub_mem (S.add_mem (S.add_mem (S.smul_mem _ (hm (m + 1) le_rfl))
      (S.smul_mem _ (hm m (Nat.le_succ m)))) (S.sum_mem fun l hl ↦ S.add_mem
        (S.smul_mem _ (hm (l + 1) (Nat.le_succ_of_le (mem_range.mp hl))))
        (S.smul_mem _ (hm l (le_trans (mem_range.mp hl).le (Nat.le_succ m))))))
      (S.sum_mem fun l hl ↦ S.smul_mem _ (hY2_lt l hl))
    refine ⟨(2 * (c₀ * E * s + c₁ * s ^ 3))⁻¹ • w0, S.smul_mem _ hw, ?_⟩
    have hmul := congrArg (fun v : V ↦ (2 * (c₀ * E * s + c₁ * s ^ 3))⁻¹ • v) h1
    rwa [smul_smul, inv_mul_cancel₀ hγ, one_smul, smul_add] at hmul

/-- Corollary 4.2 (first step): `ρ Y₂ (psiSeq ρ Ψ m)` belongs to `cyclicSpan ρ Ψ`. -/
theorem cor42_Y₂_mem_span {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s CV : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (hC : ρ casimir Ψ = CV • Ψ)
    (hρ : c₀ * E * s + c₁ * s ^ 3 ≠ 0) (m : ℕ) : ρ Y₂ (psiSeq ρ Ψ m) ∈ cyclicSpan ρ Ψ := by
  obtain ⟨w, hw, heq⟩ := prop41_Y₂_eq_add_span ρ h2 h3 hH hY₁ hC hρ m
  have hle : Submodule.span k {v | ∃ j ≤ m + 1, v = psiSeq ρ Ψ j} ≤ cyclicSpan ρ Ψ :=
    Submodule.span_mono fun v ⟨j, _, hv⟩ ↦ ⟨j, hv⟩
  rw [heq, cyclicSpan_def]
  exact (Submodule.span k {w | ∃ j : ℕ, w = (ρ K ^ j) Ψ}).add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 2, rfl⟩)) (hle hw)

/-- Corollary 4.2: when `2 ≠ 0`, `3 ≠ 0`, `c₀ E s + c₁ s³ ≠ 0`, and `Ψ` is a joint eigenvector of
`H`, `Y₁`, and `casimir`, the monomial submodule `V_{m,n}` equals the cyclic `K`-submodule `W`. -/
theorem submodule_monomials_eq_cyclic {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E s CV : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) (hY₁ : ρ Y₁ Ψ = s • Ψ) (hC : ρ casimir Ψ = CV • Ψ)
    (hρ : c₀ * E * s + c₁ * s ^ 3 ≠ 0) : monomialSpan ρ Ψ = cyclicSpan ρ Ψ := by
  have hY2_inv (w : V) (hw : w ∈ cyclicSpan ρ Ψ) : ρ Y₂ w ∈ cyclicSpan ρ Ψ := by
    rw [cyclicSpan_def] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, rfl⟩
      simpa only [cyclicSpan_def, psiSeq_def] using cor42_Y₂_mem_span ρ h2 h3 hH hY₁ hC hρ j
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro w ⟨n, m, rfl⟩; induction n with
    | zero =>
      simp only [pow_zero, one_mul]; rw [cyclicSpan_def]; exact Submodule.subset_span ⟨m, rfl⟩
    | succ n ih => rw [pow_succ', mul_assoc, mul_apply_eq_comp]; exact hY2_inv _ ih
  · rw [monomialSpan_def, cyclicSpan_def]
    exact Submodule.span_le.mpr fun w ⟨j, hw⟩ ↦ Submodule.subset_span ⟨0, j, by simp [hw]⟩

/-- Both `cyclicSpan ρ Ψ` and `monomialSpan ρ Ψ` lie inside `Module.End.eigenspace (ρ H) E`. -/
theorem cyclicSpan_le_eigenspace_H {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) : cyclicSpan ρ Ψ ≤ Module.End.eigenspace (ρ H) E := by
  have hHY2 : Commute (ρ H) (ρ Y₂) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_Y₂]
  have hHK : Commute (ρ H) (ρ K) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_K]
  rw [cyclicSpan_def]
  exact (span_monomials_le_eigenspace hHY2 hHK (Module.End.mem_eigenspace_iff.mpr hH)).2

theorem monomialSpan_le_eigenspace_H {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {c₀ c₁ r₅ d₁ d₂ E : k} (ρ : QuinticAlgebra k c₀ c₁ r₅ d₁ d₂ →ₐ[k] Module.End k V)
    {Ψ : V} (hH : ρ H Ψ = E • Ψ) : monomialSpan ρ Ψ ≤ Module.End.eigenspace (ρ H) E := by
  have hHY2 : Commute (ρ H) (ρ Y₂) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_Y₂]
  have hHK : Commute (ρ H) (ρ K) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, H_mul_K]
  rw [monomialSpan_def]
  exact (span_monomials_le_eigenspace hHY2 hHK (Module.End.mem_eigenspace_iff.mpr hH)).1

end Prop41AndCor42

end Papers.arxiv_2302_11945.Quintic
