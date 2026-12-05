module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Basic.Finite.Prod

/-!
# Right Congruences and Semigroup Right Diameter

This module formalizes the core definitions and initial results of Section 2.1 of
`arXiv:2310.07655`:

- Action of `WithOne S` on `S` (`rmulOne`, `lmulOne`, `opWithOne`, `unopWithOne`,
  `foldWithOneHom`).
- Left and right ideals (`IsRightIdealSet`, `IsRightGenSet`, `IsRightIdealFG`, `IsLeftIdealSet`,
  `IsLeftGenSet`, `IsLeftIdealFG`) and basic generation criteria for monoids, left-identity
  semigroups, and right/left simple semigroups.
- Right congruences (`RightCongruence`), generated right congruences (`rightCongen`),
  $U$-sequences (`USeqStep`, `USeq`), and the Kilp–Knauer–Mikhalev sequence lemma.
- Right $U$-distance (`rightDist`), right $U$-diameter (`rightDiamOf`), finite and countable
  generation of $\omega_S^r$ (`IsRightUniversalFG`, `IsRightUniversalCG`), and right diameter
  (`rightDiameter`) in `ℕ∞`.
- Generator symmetrization and right-ideal generation.

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - `\label{lem:sequence}`: `mem_rightCongen_iff_exists_uSeq`
  - Definition (`main.tex:307-315`): `rightDiamOf`, `rightDiameter`
  - `\label{lem:w}`: `isRightUniversalSetGen_of_isRightUniversalGen`,
    `rightDiamOfSet_le_rightDiamOf`, `isRightGenSet_of_isRightUniversalGen`,
    `isRightIdealFG_of_isRightUniversalFG`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Semigroup

section WithOneOp

variable {S : Type*}

/-- Transport `WithOne S` into `WithOne Sᵐᵒᵖ` via `MulOpposite.op`. -/
def opWithOne (s : WithOne S) : WithOne Sᵐᵒᵖ :=
  WithOne.recOneCoe 1 (fun x ↦ (MulOpposite.op x : WithOne Sᵐᵒᵖ)) s

/-- Transport `WithOne Sᵐᵒᵖ` back into `WithOne S` via `MulOpposite.unop`. -/
def unopWithOne (s : WithOne Sᵐᵒᵖ) : WithOne S :=
  WithOne.recOneCoe 1 (fun x ↦ ((MulOpposite.unop x : S) : WithOne S)) s

@[simp] theorem opWithOne_one : opWithOne (1 : WithOne S) = 1 := by rfl
@[simp] theorem opWithOne_coe (x : S) :
    opWithOne (x : WithOne S) = (MulOpposite.op x : WithOne Sᵐᵒᵖ) := by rfl
@[simp] theorem unopWithOne_one : unopWithOne (1 : WithOne Sᵐᵒᵖ) = 1 := by rfl
@[simp] theorem unopWithOne_coe (x : Sᵐᵒᵖ) :
    unopWithOne (x : WithOne Sᵐᵒᵖ) = ((MulOpposite.unop x : S) : WithOne S) := by rfl
@[simp] theorem unopWithOne_opWithOne (s : WithOne S) : unopWithOne (opWithOne s) = s := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp
@[simp] theorem opWithOne_unopWithOne (s : WithOne Sᵐᵒᵖ) : opWithOne (unopWithOne s) = s := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp

end WithOneOp

section WithOneMul

variable {S : Type*} [Semigroup S]

/-- Right multiplication of `a : S` by `s : WithOne S`, collapsing `1` to `a`. -/
def rmulOne (a : S) (s : WithOne S) : S :=
  WithOne.recOneCoe a (fun x ↦ a * x) s

lemma rmulOne_def (a : S) (s : WithOne S) :
    rmulOne a s = WithOne.recOneCoe a (fun x ↦ a * x) s := by rfl

@[simp] theorem rmulOne_one (a : S) : rmulOne a (1 : WithOne S) = a := by rfl

@[simp] theorem rmulOne_coe (a x : S) : rmulOne a (x : WithOne S) = a * x := by rfl

@[simp] theorem coe_rmulOne (a : S) (s : WithOne S) :
    ((rmulOne a s : S) : WithOne S) = (a : WithOne S) * s :=
  @WithOne.cases_on S (fun t ↦ ((rmulOne a t : S) : WithOne S) = (a : WithOne S) * t) s
    (by rw [rmulOne_one, mul_one]) fun x ↦ by rw [rmulOne_coe, WithOne.coe_mul]

theorem rmulOne_mul (a : S) (s : WithOne S) (c : S) :
    rmulOne a s * c = rmulOne a (s * (c : WithOne S)) := by
  apply WithOne.coe_inj.mp
  rw [WithOne.coe_mul, coe_rmulOne, coe_rmulOne, mul_assoc]

theorem rmulOne_assoc (a : S) (s t : WithOne S) :
    rmulOne (rmulOne a s) t = rmulOne a (s * t) := by
  apply WithOne.coe_inj.mp
  rw [coe_rmulOne, coe_rmulOne, coe_rmulOne, mul_assoc]

/-- Left multiplication of `a : S` by `s : WithOne S`, collapsing `1` to `a`. -/
def lmulOne (s : WithOne S) (a : S) : S :=
  WithOne.recOneCoe a (fun x ↦ x * a) s

lemma lmulOne_def (s : WithOne S) (a : S) :
    lmulOne s a = WithOne.recOneCoe a (fun x ↦ x * a) s := by rfl

@[simp] theorem lmulOne_one (a : S) : lmulOne (1 : WithOne S) a = a := by rfl

@[simp] theorem lmulOne_coe (x a : S) : lmulOne (x : WithOne S) a = x * a := by rfl

@[simp] theorem coe_lmulOne (s : WithOne S) (a : S) :
    ((lmulOne s a : S) : WithOne S) = s * (a : WithOne S) :=
  @WithOne.cases_on S (fun t ↦ ((lmulOne t a : S) : WithOne S) = t * (a : WithOne S)) s
    (by rw [lmulOne_one, one_mul]) fun x ↦ by rw [lmulOne_coe, WithOne.coe_mul]

theorem mul_lmulOne (c : S) (s : WithOne S) (a : S) :
    c * lmulOne s a = lmulOne ((c : WithOne S) * s) a := by
  apply WithOne.coe_inj.mp
  rw [WithOne.coe_mul, coe_lmulOne, coe_lmulOne, mul_assoc]

theorem lmulOne_assoc (s t : WithOne S) (a : S) :
    lmulOne s (lmulOne t a) = lmulOne (s * t) a := by
  apply WithOne.coe_inj.mp
  rw [coe_lmulOne, coe_lmulOne, coe_lmulOne, mul_assoc]

theorem op_rmulOne (a : S) (s : WithOne S) :
    MulOpposite.op (rmulOne a s) = lmulOne (opWithOne s) (MulOpposite.op a) := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp [MulOpposite.op_mul]

theorem unop_rmulOne (a : Sᵐᵒᵖ) (s : WithOne Sᵐᵒᵖ) :
    MulOpposite.unop (rmulOne a s) = lmulOne (unopWithOne s) (MulOpposite.unop a) := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp [MulOpposite.unop_mul]

theorem op_lmulOne (s : WithOne S) (a : S) :
    MulOpposite.op (lmulOne s a) = rmulOne (MulOpposite.op a) (opWithOne s) := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp [MulOpposite.op_mul]

end WithOneMul

section MonoidWithOneMul

variable {M : Type*} [Monoid M]

/-- Collapse `WithOne M` to `M` when `M` is already a monoid. -/
def foldWithOneHom : WithOne M →* M where
  toFun := WithOne.recOneCoe (1 : M) id
  map_one' := rfl
  map_mul' u v := by
    refine WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
      WithOne.cases_on v (by rw [mul_one]; exact (mul_one _).symm) fun y ↦ by
        rw [← WithOne.coe_mul]; rfl

@[simp] theorem foldWithOneHom_coe (m : M) : foldWithOneHom (m : WithOne M) = m := by rfl

@[simp] theorem foldWithOneHom_one : foldWithOneHom (1 : WithOne M) = 1 := by rfl

theorem rmulOne_eq_mul_fold (a : M) (s : WithOne M) :
    rmulOne a s = a * foldWithOneHom s := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp

theorem lmulOne_eq_fold_mul (s : WithOne M) (a : M) :
    lmulOne s a = foldWithOneHom s * a := by
  refine WithOne.cases_on s (by simp) fun _ ↦ by simp

end MonoidWithOneMul

section Ideals

section
variable {S : Type*} [Semigroup S]

/-- A subset `I ⊆ S` is a right ideal of `S` if `I * S ⊆ I`. -/
def IsRightIdealSet (I : Set S) : Prop :=
  ∀ a ∈ I, ∀ s : S, a * s ∈ I

lemma isRightIdealSet_def (I : Set S) :
    IsRightIdealSet I = (∀ a ∈ I, ∀ s : S, a * s ∈ I) := by rfl

@[simp] theorem isRightIdealSet_iff {I : Set S} :
    IsRightIdealSet I ↔ ∀ a ∈ I, ∀ s : S, a * s ∈ I := by rfl

/-- A subset `U ⊆ S` generates `S` as a right ideal (`S^r = U S^1`). -/
def IsRightGenSet (U : Set S) : Prop :=
  ∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, rmulOne u s = a

lemma isRightGenSet_def (U : Set S) :
    IsRightGenSet U = (∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, rmulOne u s = a) := by rfl

@[simp] theorem isRightGenSet_iff {U : Set S} :
    IsRightGenSet U ↔ ∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, rmulOne u s = a := by rfl

/-- On a monoid `M`, `U` generates `M^r` iff every `a : M` has `a = u * s` with `u ∈ U, s : M`. -/
theorem isRightGenSet_monoid_iff {M : Type*} [Monoid M] {U : Set M} :
    IsRightGenSet U ↔ ∀ a : M, ∃ u ∈ U, ∃ s : M, u * s = a := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨u, hu, s, rfl⟩ := h a
    exact ⟨u, hu, foldWithOneHom s, (rmulOne_eq_mul_fold u s).symm⟩
  · obtain ⟨u, hu, s, rfl⟩ := h a
    exact ⟨u, hu, (s : WithOne M), rmulOne_coe u s⟩

/-- A subset `I ⊆ S` is a left ideal of `S` if `S * I ⊆ I`. -/
def IsLeftIdealSet (I : Set S) : Prop :=
  ∀ s : S, ∀ a ∈ I, s * a ∈ I

lemma isLeftIdealSet_def (I : Set S) :
    IsLeftIdealSet I = (∀ s : S, ∀ a ∈ I, s * a ∈ I) := by rfl

@[simp] theorem isLeftIdealSet_iff {I : Set S} :
    IsLeftIdealSet I ↔ ∀ s : S, ∀ a ∈ I, s * a ∈ I := by rfl

/-- A subset `U ⊆ S` generates `S` as a left ideal (`S^l = S^1 U`). -/
def IsLeftGenSet (U : Set S) : Prop :=
  ∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, lmulOne s u = a

lemma isLeftGenSet_def (U : Set S) :
    IsLeftGenSet U = (∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, lmulOne s u = a) := by rfl

@[simp] theorem isLeftGenSet_iff {U : Set S} :
    IsLeftGenSet U ↔ ∀ a : S, ∃ u ∈ U, ∃ s : WithOne S, lmulOne s u = a := by rfl

/-- On a monoid `M`, `U` generates `M^l` iff every `a : M` has `a = s * u` with `u ∈ U, s : M`. -/
theorem isLeftGenSet_monoid_iff {M : Type*} [Monoid M] {U : Set M} :
    IsLeftGenSet U ↔ ∀ a : M, ∃ u ∈ U, ∃ s : M, s * u = a := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨u, hu, s, rfl⟩ := h a
    exact ⟨u, hu, foldWithOneHom s, (lmulOne_eq_fold_mul s u).symm⟩
  · obtain ⟨u, hu, s, rfl⟩ := h a
    exact ⟨u, hu, (s : WithOne M), lmulOne_coe s u⟩

end

/-- The semigroup `S` is finitely generated as a right ideal (`S^r` is f.g.). -/
def IsRightIdealFG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set S, U.Finite ∧ IsRightGenSet U

lemma isRightIdealFG_def (S : Type*) [Semigroup S] :
    IsRightIdealFG S = (∃ U : Set S, U.Finite ∧ IsRightGenSet U) := by rfl

@[simp] theorem isRightIdealFG_iff {S : Type*} [Semigroup S] :
    IsRightIdealFG S ↔ ∃ U : Set S, U.Finite ∧ IsRightGenSet U := by rfl

/-- The semigroup `S` is finitely generated as a left ideal (`S^l` is f.g.). -/
def IsLeftIdealFG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set S, U.Finite ∧ IsLeftGenSet U

lemma isLeftIdealFG_def (S : Type*) [Semigroup S] :
    IsLeftIdealFG S = (∃ U : Set S, U.Finite ∧ IsLeftGenSet U) := by rfl

@[simp] theorem isLeftIdealFG_iff {S : Type*} [Semigroup S] :
    IsLeftIdealFG S ↔ ∃ U : Set S, U.Finite ∧ IsLeftGenSet U := by rfl

/-- Every monoid is finitely generated as a right ideal (`{1}`). -/
theorem isRightIdealFG_of_monoid (M : Type*) [Monoid M] : IsRightIdealFG M :=
  ⟨{1}, Set.finite_singleton 1, fun a ↦ ⟨1, rfl, (a : WithOne M), by simp⟩⟩

/-- Every monoid is finitely generated as a left ideal (`{1}`). -/
theorem isLeftIdealFG_of_monoid (M : Type*) [Monoid M] : IsLeftIdealFG M :=
  ⟨{1}, Set.finite_singleton 1, fun a ↦ ⟨1, rfl, (a : WithOne M), by simp⟩⟩

section
variable {S : Type*} [Semigroup S]

/-- Every right simple semigroup (`GreenR a b` for all `a, b`) has finitely generated `S^r`. -/
theorem isRightIdealFG_of_isRightSimple [Nonempty S]
    (hR : ∀ a b : S, GreenR a b) : IsRightIdealFG S := by
  obtain ⟨u⟩ := ‹Nonempty S›
  refine ⟨{u}, Set.finite_singleton u, fun a ↦ ?_⟩
  obtain ⟨s, hs⟩ := (hR a u).1
  refine ⟨u, rfl, s, WithOne.coe_inj.mp ?_⟩
  rw [coe_rmulOne]
  exact hs

/-- Every left simple semigroup (`GreenL a b` for all `a, b`) has finitely generated `S^l`. -/
theorem isLeftIdealFG_of_isLeftSimple [Nonempty S]
    (hL : ∀ a b : S, GreenL a b) : IsLeftIdealFG S := by
  obtain ⟨u⟩ := ‹Nonempty S›
  refine ⟨{u}, Set.finite_singleton u, fun a ↦ ?_⟩
  obtain ⟨s, hs⟩ := (hL a u).1
  refine ⟨u, rfl, s, WithOne.coe_inj.mp ?_⟩
  rw [coe_lmulOne]
  exact hs

theorem isRightIdealFG_op_iff : IsRightIdealFG Sᵐᵒᵖ ↔ IsLeftIdealFG S := by
  constructor
  · rintro ⟨U, hfin, hgen⟩
    refine ⟨MulOpposite.unop '' U, hfin.image MulOpposite.unop, fun a ↦ ?_⟩
    obtain ⟨u, hu, s, hs⟩ := hgen (MulOpposite.op a)
    refine ⟨u.unop, ⟨u, hu, rfl⟩, unopWithOne s, MulOpposite.op_injective ?_⟩
    rw [op_lmulOne, opWithOne_unopWithOne, MulOpposite.op_unop]
    exact hs
  · rintro ⟨U, hfin, hgen⟩
    refine ⟨MulOpposite.op '' U, hfin.image MulOpposite.op, fun a ↦ ?_⟩
    obtain ⟨u, hu, s, hs⟩ := hgen a.unop
    refine ⟨MulOpposite.op u, ⟨u, hu, rfl⟩, opWithOne s, MulOpposite.unop_injective ?_⟩
    rw [unop_rmulOne, unopWithOne_opWithOne, MulOpposite.unop_op]
    exact hs

end

end Ideals

section RightCongruencesAndDiameter

/-- A right congruence on a semigroup `S`: an equivalence relation preserved by right
multiplication. -/
structure RightCongruence (S : Type*) [Semigroup S] extends Setoid S where
  /-- Compatibility with right multiplication. -/
  mul_right' : ∀ {a b : S}, r a b → ∀ c : S, r (a * c) (b * c)

namespace RightCongruence

section
variable {S : Type*} [Semigroup S]

instance instFunLike : FunLike (RightCongruence S) S (S → Prop) where
  coe ρ := ρ.r
  coe_injective _ _ h := by
    cases ‹RightCongruence S›
    cases ‹RightCongruence S›
    congr
    exact Setoid.ext (fun x y ↦ iff_of_eq (congrFun (congrFun h x) y))

@[ext] theorem ext {ρ₁ ρ₂ : RightCongruence S} (h : ∀ a b : S, ρ₁ a b ↔ ρ₂ a b) : ρ₁ = ρ₂ := by
  rcases ρ₁ with ⟨s₁, _⟩
  rcases ρ₂ with ⟨s₂, _⟩
  congr 1
  exact Setoid.ext h

@[refl] theorem refl (ρ : RightCongruence S) (a : S) : ρ a a := ρ.iseqv.refl a
@[symm] theorem symm {ρ : RightCongruence S} {a b : S} (h : ρ a b) : ρ b a := ρ.iseqv.symm h
theorem trans {ρ : RightCongruence S} {a b c : S} (h₁ : ρ a b) (h₂ : ρ b c) : ρ a c :=
  ρ.iseqv.trans h₁ h₂
theorem mul_right (ρ : RightCongruence S) {a b : S} (h : ρ a b) (c : S) : ρ (a * c) (b * c) :=
  ρ.mul_right' h c

theorem rmulOne_rel (ρ : RightCongruence S) {a b : S} (h : ρ a b) (s : WithOne S) :
    ρ (rmulOne a s) (rmulOne b s) := by
  refine WithOne.cases_on s (by simpa using h) fun x ↦ by simpa using ρ.mul_right h x

end

/-- The universal right congruence `ω_S^r = S × S`. -/
def universal (S : Type*) [Semigroup S] : RightCongruence S where
  r _ _ := True
  iseqv := ⟨fun _ ↦ trivial, fun h ↦ h, fun _ h ↦ h⟩
  mul_right' _ _ := trivial

@[simp] theorem universal_apply {S : Type*} [Semigroup S] (a b : S) :
    universal S a b ↔ True := by rfl

end RightCongruence

section
variable {S : Type*} [Semigroup S]

/-- The right congruence `⟨U⟩` generated by `U : Set (S × S)`. -/
def rightCongen (U : Set (S × S)) : RightCongruence S where
  r a b := ∀ ρ : RightCongruence S, (∀ p ∈ U, ρ p.1 p.2) → ρ a b
  iseqv :=
    { refl := fun a ρ _ ↦ ρ.refl a
      symm := fun h ρ hU ↦ ρ.symm (h ρ hU)
      trans := fun h₁ h₂ ρ hU ↦ ρ.trans (h₁ ρ hU) (h₂ ρ hU) }
  mul_right' h c ρ hU := ρ.mul_right (h ρ hU) c

theorem mem_rightCongen_of {U : Set (S × S)} {a b : S} (h : (a, b) ∈ U) :
    rightCongen U a b := fun _ hU ↦ hU (a, b) h

theorem rightCongen_le {U : Set (S × S)} {ρ : RightCongruence S}
    (hU : ∀ p ∈ U, ρ p.1 p.2) {a b : S} (hab : rightCongen U a b) : ρ a b :=
  hab ρ hU

/-- A single `U`-transition step on the right: `a = u s` and `v s = b` for some `(u, v)` in
`U ∪ Uᵒᵖ` and `s ∈ S^1`. -/
def USeqStep (U : Set (S × S)) (a b : S) : Prop :=
  ∃ (u v : S) (s : WithOne S), ((u, v) ∈ U ∨ (v, u) ∈ U) ∧ rmulOne u s = a ∧ rmulOne v s = b

lemma uSeqStep_def (U : Set (S × S)) (a b : S) :
    USeqStep U a b = ∃ (u v : S) (s : WithOne S),
      ((u, v) ∈ U ∨ (v, u) ∈ U) ∧ rmulOne u s = a ∧ rmulOne v s = b := by rfl

@[simp] theorem uSeqStep_iff {U : Set (S × S)} {a b : S} :
    USeqStep U a b ↔ ∃ (u v : S) (s : WithOne S),
      ((u, v) ∈ U ∨ (v, u) ∈ U) ∧ rmulOne u s = a ∧ rmulOne v s = b := by rfl

theorem USeqStep.symm {U : Set (S × S)} {a b : S} (h : USeqStep U a b) : USeqStep U b a :=
  let ⟨u, v, s, huv, ha, hb⟩ := h
  ⟨v, u, s, huv.symm, hb, ha⟩

theorem USeqStep.mul_right {U : Set (S × S)} {a b : S} (h : USeqStep U a b) (c : S) :
    USeqStep U (a * c) (b * c) :=
  let ⟨u, v, s, huv, ha, hb⟩ := h
  ⟨u, v, s * (c : WithOne S), huv, by rw [← rmulOne_mul, ha], by rw [← rmulOne_mul, hb]⟩

theorem USeqStep.mono {U V : Set (S × S)} (hUV : U ⊆ V) {a b : S} (h : USeqStep U a b) :
    USeqStep V a b :=
  let ⟨u, v, s, huv, ha, hb⟩ := h
  ⟨u, v, s, huv.imp (fun hx ↦ hUV hx) (fun hx ↦ hUV hx), ha, hb⟩

/-- A `U`-sequence of length `n` from `a` to `b`. -/
inductive USeq (U : Set (S × S)) : ℕ → S → S → Prop where
  | refl (a : S) : USeq U 0 a a
  | step {n : ℕ} {a b c : S} : USeqStep U a b → USeq U n b c → USeq U (n + 1) a c

theorem USeq.single {U : Set (S × S)} {a b : S} (h : USeqStep U a b) : USeq U 1 a b :=
  USeq.step h (USeq.refl b)

theorem USeq.trans {U : Set (S × S)} {m n : ℕ} {a b c : S}
    (h₁ : USeq U m a b) (h₂ : USeq U n b c) : USeq U (m + n) a c := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact USeq.step hs (ih h₂)

theorem USeq.symm {U : Set (S × S)} {n : ℕ} {a b : S} (h : USeq U n a b) : USeq U n b a := by
  induction h with
  | refl a => exact USeq.refl a
  | step hs _ ih => exact ih.trans (USeq.single hs.symm)

theorem USeq.mul_right {U : Set (S × S)} {n : ℕ} {a b : S} (h : USeq U n a b) (c : S) :
    USeq U n (a * c) (b * c) := by
  induction h with
  | refl _ => exact USeq.refl _
  | step hs _ ih => exact USeq.step (hs.mul_right c) ih

theorem USeq.mono {U V : Set (S × S)} (hUV : U ⊆ V) {n : ℕ} {a b : S} (h : USeq U n a b) :
    USeq V n a b := by
  induction h with
  | refl a => exact USeq.refl a
  | step hs _ ih => exact USeq.step (hs.mono hUV) ih

theorem uSeq_zero_iff {U : Set (S × S)} {a b : S} : USeq U 0 a b ↔ a = b :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ USeq.refl a⟩

theorem uSeq_succ_iff {U : Set (S × S)} {n : ℕ} {a c : S} :
    USeq U (n + 1) a c ↔ ∃ b : S, USeqStep U a b ∧ USeq U n b c :=
  ⟨fun h ↦ by cases h with | step hs ht => exact ⟨_, hs, ht⟩,
   fun ⟨_, hs, ht⟩ ↦ USeq.step hs ht⟩

private lemma rightCongen_of_uSeq {U : Set (S × S)} {n : ℕ} {a b : S} (hn : USeq U n a b) :
    rightCongen U a b := by
  induction hn with
  | refl _ => exact (rightCongen U).refl _
  | step hs _ ih =>
    obtain ⟨u, v, s, huv, rfl, rfl⟩ := hs
    have huv_rel : rightCongen U u v := by
      rcases huv with h | h
      · exact mem_rightCongen_of h
      · exact (rightCongen U).symm (mem_rightCongen_of h)
    exact (rightCongen U).trans ((rightCongen U).rmulOne_rel huv_rel s) ih

/-- **Kilp–Knauer–Mikhalev sequence lemma**: `(a, b) ∈ ⟨U⟩` iff there is a `U`-sequence of some
length `n : ℕ` from `a` to `b`. -/
theorem mem_rightCongen_iff_exists_uSeq {U : Set (S × S)} {a b : S} :
    rightCongen U a b ↔ ∃ n : ℕ, USeq U n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hn⟩ ↦ rightCongen_of_uSeq hn⟩
  let ρ : RightCongruence S :=
    { r := fun x y ↦ ∃ n : ℕ, USeq U n x y
      iseqv :=
        { refl := fun x ↦ ⟨0, USeq.refl x⟩
          symm := fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩
          trans := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, hm.trans hn⟩ }
      mul_right' := fun ⟨n, hn⟩ c ↦ ⟨n, hn.mul_right c⟩ }
  exact h ρ fun p hp ↦ ⟨1, USeq.single ⟨p.1, p.2, 1, Or.inl hp, rfl, rfl⟩⟩

/-- Positive-length formulation of `\label{lem:sequence}`: `(a, b) ∈ ⟨U⟩` iff `a = b` or there
exists a `U`-sequence of positive length `n ≥ 1` from `a` to `b`. -/
theorem mem_rightCongen_iff_eq_or_exists_pos_uSeq {U : Set (S × S)} {a b : S} :
    rightCongen U a b ↔ a = b ∨ ∃ n : ℕ, 0 < n ∧ USeq U n a b := by
  rw [mem_rightCongen_iff_exists_uSeq]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · cases n with
    | zero => exact Or.inl (uSeq_zero_iff.mp hn)
    | succ m => exact Or.inr ⟨m + 1, Nat.succ_pos m, hn⟩
  · rintro (rfl | ⟨n, _, hn⟩)
    · exact ⟨0, USeq.refl a⟩
    · exact ⟨n, hn⟩

/-- Extended-natural-valued right distance `d_U^r(a, b)` with respect to `U`. -/
noncomputable def rightDist (U : Set (S × S)) (a b : S) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : USeq U n a b), (n : ℕ∞)

lemma rightDist_def (U : Set (S × S)) (a b : S) :
    rightDist U a b = ⨅ (n : ℕ) (_ : USeq U n a b), (n : ℕ∞) := by rfl

theorem rightDist_le_of_uSeq {U : Set (S × S)} {a b : S} {n : ℕ} (h : USeq U n a b) :
    rightDist U a b ≤ (n : ℕ∞) :=
  iInf₂_le n h

@[simp] theorem rightDist_self (U : Set (S × S)) (a : S) : rightDist U a a = 0 :=
  le_antisymm (rightDist_le_of_uSeq (USeq.refl a)) zero_le

/-- `rightDist U a b = 0` iff `a = b` (identity of indiscernibles for `d_U^r`). -/
theorem rightDist_eq_zero_iff {U : Set (S × S)} {a b : S} :
    rightDist U a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rightDist_self U a⟩
  by_contra hab
  have h1 : (1 : ℕ∞) ≤ rightDist U a b := by
    refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    cases n with
    | zero => exact absurd (uSeq_zero_iff.mp hn) hab
    | succ m => exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  rw [h] at h1
  exact absurd h1 (by decide)

/-- Symmetry of `rightDist U`. -/
theorem rightDist_symm (U : Set (S × S)) (a b : S) :
    rightDist U a b = rightDist U b a :=
  le_antisymm
    (le_iInf fun _ ↦ le_iInf fun hn ↦ rightDist_le_of_uSeq hn.symm)
    (le_iInf fun _ ↦ le_iInf fun hn ↦ rightDist_le_of_uSeq hn.symm)

theorem rightDist_eq_top_iff {U : Set (S × S)} {a b : S} :
    rightDist U a b = ⊤ ↔ ¬ rightCongen U a b := by
  rw [mem_rightCongen_iff_exists_uSeq]
  constructor
  · intro h ⟨n, hn⟩
    have hle : rightDist U a b ≤ (n : ℕ∞) := rightDist_le_of_uSeq hn
    rw [h] at hle
    exact (ENat.natCast_lt_top n).not_ge hle
  · intro h
    rw [rightDist_def]
    push Not at h
    simp [h]

theorem rightDist_le_nat_iff {U : Set (S × S)} {a b : S} {k : ℕ} :
    rightDist U a b ≤ (k : ℕ∞) ↔ ∃ n : ℕ, n ≤ k ∧ USeq U n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hnk, hn⟩ ↦
    (rightDist_le_of_uSeq hn).trans (by exact_mod_cast hnk)⟩
  have hlt : rightDist U a b < ⊤ := h.trans_lt (ENat.natCast_lt_top k)
  have hmem : rightCongen U a b := by
    by_contra hc
    exact hlt.ne (rightDist_eq_top_iff.mpr hc)
  obtain ⟨m, hm⟩ := mem_rightCongen_iff_exists_uSeq.mp hmem
  classical
  let n := Nat.find (⟨m, hm⟩ : ∃ n, USeq U n a b)
  have hn : USeq U n a b := Nat.find_spec (⟨m, hm⟩ : ∃ n, USeq U n a b)
  have hle : (n : ℕ∞) ≤ rightDist U a b := by
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    exact_mod_cast Nat.find_min' (⟨m, hm⟩ : ∃ n, USeq U n a b) ht
  exact ⟨n, by exact_mod_cast (hle.trans h), hn⟩

/-- Triangle inequality for `rightDist U`. -/
theorem rightDist_triangle (U : Set (S × S)) (a b c : S) :
    rightDist U a c ≤ rightDist U a b + rightDist U b c := by
  rcases eq_top_or_lt_top (rightDist U a b) with h1 | h1
  · rw [h1, top_add]
    exact le_top
  · rcases eq_top_or_lt_top (rightDist U b c) with h2 | h2
    · rw [h2, add_top]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h1.ne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h2.ne
      rw [← hm, ← hn]
      obtain ⟨m', hm', hseq1⟩ := rightDist_le_nat_iff.mp hm.symm.le
      obtain ⟨n', hn', hseq2⟩ := rightDist_le_nat_iff.mp hn.symm.le
      refine (rightDist_le_of_uSeq (hseq1.trans hseq2)).trans ?_
      exact_mod_cast Nat.add_le_add hm' hn'

theorem rightDist_mono {U V : Set (S × S)} (hUV : U ⊆ V) (a b : S) :
    rightDist V a b ≤ rightDist U a b :=
  le_iInf fun _ ↦ le_iInf fun hn ↦ rightDist_le_of_uSeq (hn.mono hUV)

end

/-- Predicate stating that `U` generates the universal right congruence `ω_S^r`. -/
def IsRightUniversalGen (S : Type*) [Semigroup S] (U : Set (S × S)) : Prop :=
  rightCongen U = RightCongruence.universal S

lemma isRightUniversalGen_def (S : Type*) [Semigroup S] (U : Set (S × S)) :
    IsRightUniversalGen S U = (rightCongen U = RightCongruence.universal S) := by rfl

/-- The right `U`-diameter `D_r(U, S)` in `ℕ∞`. -/
noncomputable def rightDiamOf (S : Type*) [Semigroup S] (U : Set (S × S)) : ℕ∞ :=
  ⨆ a : S, ⨆ b : S, rightDist U a b

lemma rightDiamOf_def (S : Type*) [Semigroup S] (U : Set (S × S)) :
    rightDiamOf S U = ⨆ a : S, ⨆ b : S, rightDist U a b := by rfl

/-- `ω_S^r` is finitely generated. -/
def IsRightUniversalFG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U

lemma isRightUniversalFG_def (S : Type*) [Semigroup S] :
    IsRightUniversalFG S = (∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U) := by rfl

@[simp] theorem isRightUniversalFG_iff {S : Type*} [Semigroup S] :
    IsRightUniversalFG S ↔ ∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U := by rfl

/-- `ω_S^r` is countably generated. -/
def IsRightUniversalCG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set (S × S), U.Countable ∧ IsRightUniversalGen S U

lemma isRightUniversalCG_def (S : Type*) [Semigroup S] :
    IsRightUniversalCG S = (∃ U : Set (S × S), U.Countable ∧ IsRightUniversalGen S U) := by rfl

@[simp] theorem isRightUniversalCG_iff {S : Type*} [Semigroup S] :
    IsRightUniversalCG S ↔ ∃ U : Set (S × S), U.Countable ∧ IsRightUniversalGen S U := by rfl

/-- The right diameter `D_r(S)` of `S` (`⊤` if `ω_S^r` is not f.g. or unbounded). -/
noncomputable def rightDiameter (S : Type*) [Semigroup S] : ℕ∞ :=
  ⨅ (U : Set (S × S)) (_ : U.Finite) (_ : IsRightUniversalGen S U), rightDiamOf S U

lemma rightDiameter_def (S : Type*) [Semigroup S] :
    rightDiameter S =
      ⨅ (U : Set (S × S)) (_ : U.Finite) (_ : IsRightUniversalGen S U),
        rightDiamOf S U := by rfl

section
variable {S : Type*} [Semigroup S]

theorem isRightUniversalGen_iff {U : Set (S × S)} :
    IsRightUniversalGen S U ↔ ∀ a b : S, ∃ n : ℕ, USeq U n a b := by
  rw [isRightUniversalGen_def, RightCongruence.ext_iff]
  refine ⟨fun h a b ↦ mem_rightCongen_iff_exists_uSeq.mp ((h a b).mpr trivial),
    fun h a b ↦ ⟨fun _ ↦ trivial, fun _ ↦ mem_rightCongen_iff_exists_uSeq.mpr (h a b)⟩⟩

theorem rightDiamOf_le_nat_iff {U : Set (S × S)} {k : ℕ} :
    rightDiamOf S U ≤ (k : ℕ∞) ↔ ∀ a b : S, ∃ n : ℕ, n ≤ k ∧ USeq U n a b := by
  simp only [rightDiamOf_def, iSup_le_iff, rightDist_le_nat_iff]

theorem rightDiamOf_mono {U V : Set (S × S)} (hUV : U ⊆ V) :
    rightDiamOf S V ≤ rightDiamOf S U :=
  iSup_mono fun a ↦ iSup_mono fun b ↦ rightDist_mono hUV a b

theorem rightDiameter_le_rightDiamOf {U : Set (S × S)} (hfin : U.Finite)
    (hgen : IsRightUniversalGen S U) : rightDiameter S ≤ rightDiamOf S U :=
  (iInf₂_le U hfin).trans (iInf_le _ hgen)

theorem rightDiameter_le_nat_iff {k : ℕ} :
    rightDiameter S ≤ (k : ℕ∞) ↔
      ∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U ∧
        ∀ a b : S, ∃ n : ℕ, n ≤ k ∧ USeq U n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hfin, hgen, hle⟩ ↦
    (rightDiameter_le_rightDiamOf hfin hgen).trans (rightDiamOf_le_nat_iff.mpr hle)⟩
  let A : Set ℕ∞ :=
    { d | ∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U ∧ rightDiamOf S U = d }
  have hinf : sInf A = rightDiameter S := by
    apply le_antisymm
    · refine le_iInf fun U ↦ le_iInf fun hfin ↦ le_iInf fun hgen ↦ ?_
      exact sInf_le ⟨U, hfin, hgen, rfl⟩
    · refine le_sInf ?_
      rintro d ⟨U, hfin, hgen, rfl⟩
      exact rightDiameter_le_rightDiamOf hfin hgen
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sInf_empty] at hinf
    rw [← hinf] at h
    exact (ENat.natCast_lt_top k).not_ge h
  obtain ⟨U, hfin, hgen, hUd⟩ := csInf_mem hAne
  rw [hinf] at hUd
  exact ⟨U, hfin, hgen, rightDiamOf_le_nat_iff.mp (hUd.symm ▸ h)⟩

theorem rightDiameter_le_nat_iff_diam {k : ℕ} :
    rightDiameter S ≤ (k : ℕ∞) ↔
      ∃ U : Set (S × S), U.Finite ∧ IsRightUniversalGen S U ∧ rightDiamOf S U ≤ (k : ℕ∞) := by
  rw [rightDiameter_le_nat_iff]
  simp only [rightDiamOf_le_nat_iff]

theorem isRightUniversalFG_of_rightDiameter_lt_top (h : rightDiameter S < ⊤) :
    IsRightUniversalFG S := by
  cases hD : rightDiameter S using WithTop.recTopCoe with
  | top =>
    rw [hD] at h
    exact absurd h (lt_irrefl ⊤)
  | coe k =>
    obtain ⟨U, hfin, hgen, _⟩ := rightDiameter_le_nat_iff.mp (le_of_eq hD)
    exact ⟨U, hfin, hgen⟩

theorem isRightUniversalGen_of_rightDiamOf_le_nat {U : Set (S × S)} {k : ℕ}
    (h : rightDiamOf S U ≤ (k : ℕ∞)) : IsRightUniversalGen S U :=
  isRightUniversalGen_iff.mpr fun a b ↦
    let ⟨n, _, hn⟩ := rightDiamOf_le_nat_iff.mp h a b
    ⟨n, hn⟩

theorem rightDiameter_eq_zero_of_subsingleton [Subsingleton S] : rightDiameter S = 0 := by
  refine le_antisymm ?_ zero_le
  refine rightDiameter_le_nat_iff.mpr ⟨∅, Set.finite_empty, ?_, ?_⟩
  · exact isRightUniversalGen_iff.mpr fun a b ↦ ⟨0, Subsingleton.elim a b ▸ USeq.refl a⟩
  · intro a b
    exact ⟨0, le_rfl, Subsingleton.elim a b ▸ USeq.refl a⟩

theorem one_le_rightDiameter [Nontrivial S] : (1 : ℕ∞) ≤ rightDiameter S := by
  refine le_iInf fun U ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  have h1 : (1 : ℕ∞) ≤ rightDist U a b := by
    refine le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    cases n with
    | zero => exact absurd (uSeq_zero_iff.mp hn) hab
    | succ m => exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  rw [rightDiamOf_def]
  exact h1.trans (le_iSup_of_le a (le_iSup (fun y ↦ rightDist U a y) b))

theorem isRightUniversalFG_of_finite [Finite S] : IsRightUniversalFG S :=
  ⟨Set.univ, Set.univ_prod_univ ▸ (Set.finite_univ (α := S)).prod Set.finite_univ,
    isRightUniversalGen_iff.mpr fun a b ↦
      ⟨1, USeq.single ⟨a, b, 1, Or.inl trivial, rfl, rfl⟩⟩⟩

theorem rightDiameter_le_one_of_finite [Finite S] : rightDiameter S ≤ 1 :=
  rightDiameter_le_nat_iff.mpr
    ⟨Set.univ, Set.univ_prod_univ ▸ (Set.finite_univ (α := S)).prod Set.finite_univ,
      isRightUniversalGen_of_rightDiamOf_le_nat (rightDiamOf_le_nat_iff.mpr fun a b ↦
        ⟨1, le_rfl, USeq.single ⟨a, b, 1, Or.inl trivial, rfl, rfl⟩⟩),
      fun a b ↦ ⟨1, le_rfl, USeq.single ⟨a, b, 1, Or.inl trivial, rfl, rfl⟩⟩⟩

end

end RightCongruencesAndDiameter

section SubsetGeneratorsAndLemmaW

/-- `V ⊆ S` generates `ω_S^r` via `V × V`. -/
def IsRightUniversalSetGen (S : Type*) [Semigroup S] (V : Set S) : Prop :=
  IsRightUniversalGen S (V ×ˢ V)

/-- Right `(V × V)`-diameter `D_r(V, S)`. -/
noncomputable def rightDiamOfSet (S : Type*) [Semigroup S] (V : Set S) : ℕ∞ :=
  rightDiamOf S (V ×ˢ V)

section
variable {S : Type*}

/-- Symmetrized component set `V` of a relation `U ⊆ S × S`. -/
def supportSet (U : Set (S × S)) : Set S :=
  { v : S | ∃ u : S, (u, v) ∈ U ∨ (v, u) ∈ U }

lemma supportSet_def (U : Set (S × S)) :
    supportSet U = { v : S | ∃ u : S, (u, v) ∈ U ∨ (v, u) ∈ U } := by rfl

@[simp] theorem mem_supportSet_iff {U : Set (S × S)} {v : S} :
    v ∈ supportSet U ↔ ∃ u : S, (u, v) ∈ U ∨ (v, u) ∈ U := by rfl

/-- `supportSet U` is finite whenever `U` is finite. -/
theorem supportSet_finite {U : Set (S × S)} (hfin : U.Finite) : (supportSet U).Finite := by
  refine (hfin.image Prod.fst |>.union (hfin.image Prod.snd)).subset ?_
  rintro v ⟨u, h | h⟩
  · exact Or.inr ⟨(u, v), h, rfl⟩
  · exact Or.inl ⟨(v, u), h, rfl⟩

end

variable {S : Type*} [Semigroup S]

/-- Replacing `U` by `supportSet U ×ˢ supportSet U` preserves generation of `ω_S^r`. -/
theorem isRightUniversalSetGen_of_isRightUniversalGen {U : Set (S × S)}
    (hgen : IsRightUniversalGen S U) : IsRightUniversalSetGen S (supportSet U) := by
  rw [IsRightUniversalSetGen, isRightUniversalGen_iff]
  intro a b
  obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen a b
  refine ⟨n, hn.mono ?_⟩
  rintro ⟨x, y⟩ hxy
  exact ⟨⟨y, Or.inr hxy⟩, ⟨x, Or.inl hxy⟩⟩

/-- Replacing `U` by `supportSet U ×ˢ supportSet U` does not increase the right diameter. -/
theorem rightDiamOfSet_le_rightDiamOf (U : Set (S × S)) :
    rightDiamOfSet S (supportSet U) ≤ rightDiamOf S U := by
  refine rightDiamOf_mono ?_
  rintro ⟨x, y⟩ hxy
  exact ⟨⟨y, Or.inr hxy⟩, ⟨x, Or.inl hxy⟩⟩

/-- For non-trivial `S`, `supportSet U` generates `S` as a right ideal whenever `U` generates
`ω_S^r`. -/
theorem isRightGenSet_of_isRightUniversalGen [Nontrivial S] {U : Set (S × S)}
    (hgen : IsRightUniversalGen S U) : IsRightGenSet (supportSet U) := by
  intro a
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen a b
  cases hn with
  | refl => exact absurd rfl hab
  | step hs _ =>
    obtain ⟨u, v, s, huv, ha, _⟩ := hs
    exact ⟨u, ⟨v, huv.symm⟩, s, ha⟩

/-- If `ω_S^r` is finitely generated on a non-trivial semigroup `S`, then `S^r` is finitely
generated. -/
theorem isRightIdealFG_of_isRightUniversalFG [Nontrivial S] (h : IsRightUniversalFG S) :
    IsRightIdealFG S := by
  obtain ⟨U, hfin, hgen⟩ := h
  exact ⟨supportSet U, supportSet_finite hfin, isRightGenSet_of_isRightUniversalGen hgen⟩

/-- Finite generation of `ω_S^r` via a finite subset `V ⊆ S` (`V ×ˢ V`). -/
theorem isRightUniversalFG_iff_exists_set :
    IsRightUniversalFG S ↔ ∃ V : Set S, V.Finite ∧ IsRightUniversalSetGen S V := by
  refine ⟨fun ⟨U, hfin, hgen⟩ ↦
      ⟨supportSet U, supportSet_finite hfin, isRightUniversalSetGen_of_isRightUniversalGen hgen⟩,
    fun ⟨V, hfin, hgen⟩ ↦ ⟨V ×ˢ V, hfin.prod hfin, hgen⟩⟩

/-- The right diameter of a semigroup equals the infimum of `D_r(V, S)` over finite subset
generators `V ⊆ S`. -/
theorem rightDiameter_eq_iInf_set :
    rightDiameter S =
      ⨅ (V : Set S) (_ : V.Finite) (_ : IsRightUniversalSetGen S V), rightDiamOfSet S V := by
  apply le_antisymm
  · refine le_iInf fun V ↦ le_iInf fun hfin ↦ le_iInf fun hgen ↦ ?_
    exact rightDiameter_le_rightDiamOf (hfin.prod hfin) hgen
  · refine le_iInf fun U ↦ le_iInf fun hfin ↦ le_iInf fun hgen ↦ ?_
    refine (iInf₂_le (supportSet U) (supportSet_finite hfin)).trans ?_
    refine (iInf_le _ (isRightUniversalSetGen_of_isRightUniversalGen hgen)).trans ?_
    exact rightDiamOfSet_le_rightDiamOf U

/-- If `U` and `U'` are two finite generating sets for `ω_S^r`, then `D_r(U, S) < ⊤` iff
`D_r(U', S) < ⊤` (Dandan et al. Lemma 2.5, noted at `main.tex:317`). -/
theorem rightDiamOf_lt_top_iff_of_finite {U U' : Set (S × S)}
    (hUfin : U.Finite) (hU'fin : U'.Finite)
    (hUgen : IsRightUniversalGen S U) (hU'gen : IsRightUniversalGen S U') :
    rightDiamOf S U < ⊤ ↔ rightDiamOf S U' < ⊤ := by
  have haux : ∀ {A B : Set (S × S)}, A.Finite → IsRightUniversalGen S B →
      rightDiamOf S A < ⊤ → rightDiamOf S B < ⊤ := by
    intro A B hAfin hBgen hAlt
    cases hd : rightDiamOf S A using WithTop.recTopCoe with
    | top => rw [hd] at hAlt; exact absurd hAlt (lt_irrefl ⊤)
    | coe k =>
      classical
      have hpair : ∀ p : A, ∃ m : ℕ, USeq B m p.1.1 p.1.2 := fun p ↦
        isRightUniversalGen_iff.mp hBgen p.1.1 p.1.2
      have : Fintype A := hAfin.fintype
      let fSup : A → ℕ := fun p ↦ Classical.choose (hpair p)
      let M : ℕ := Finset.univ.sup fSup
      have hstep : ∀ a b : S, USeqStep A a b → ∃ m ≤ M, USeq B m a b := by
        rintro a b ⟨u, v, s, huv, rfl, rfl⟩
        rcases huv with hmem | hmem
        · let p : A := ⟨(u, v), hmem⟩
          have hm : USeq B (fSup p) u v := Classical.choose_spec (hpair p)
          have hle : fSup p ≤ M := Finset.le_sup (f := fSup) (Finset.mem_univ p)
          refine ⟨fSup p, hle, ?_⟩
          refine WithOne.cases_on s hm fun c ↦ hm.mul_right c
        · let p : A := ⟨(v, u), hmem⟩
          have hm : USeq B (fSup p) u v := (Classical.choose_spec (hpair p)).symm
          have hle : fSup p ≤ M := Finset.le_sup (f := fSup) (Finset.mem_univ p)
          refine ⟨fSup p, hle, ?_⟩
          refine WithOne.cases_on s hm fun c ↦ hm.mul_right c
      have hseq : ∀ n : ℕ, ∀ a b : S, USeq A n a b → ∃ m ≤ n * M, USeq B m a b := by
        intro n
        induction n with
        | zero =>
          intro a b h0
          exact ⟨0, Nat.zero_le _, uSeq_zero_iff.mp h0 ▸ USeq.refl a⟩
        | succ n ih =>
          intro a c hsn
          obtain ⟨b, hs1, hsn'⟩ := uSeq_succ_iff.mp hsn
          obtain ⟨m₁, hm₁, hb1⟩ := hstep a b hs1
          obtain ⟨m₂, hm₂, hb2⟩ := ih b c hsn'
          refine ⟨m₁ + m₂, ?_, hb1.trans hb2⟩
          calc m₁ + m₂ ≤ M + n * M := Nat.add_le_add hm₁ hm₂
            _ = (n + 1) * M := by rw [Nat.succ_mul, Nat.add_comm]
      have hB : rightDiamOf S B ≤ ((k * M : ℕ) : ℕ∞) := by
        refine rightDiamOf_le_nat_iff.mpr fun a b ↦ ?_
        obtain ⟨n, hnk, hn⟩ := rightDiamOf_le_nat_iff.mp (le_of_eq hd) a b
        obtain ⟨m, hm, hBm⟩ := hseq n a b hn
        exact ⟨m, hm.trans (Nat.mul_le_mul_right M hnk), hBm⟩
      exact hB.trans_lt (ENat.natCast_lt_top (k * M))
  exact ⟨haux hUfin hU'gen, haux hU'fin hUgen⟩

/-- When `ω_S^r` is finitely generated on a semigroup `S`, there exists a finite subset `V ⊆ S`
attaining `D_r(S) = D_r(V, S)` (`main.tex:325`). -/
theorem exists_finite_set_rightDiamOfSet_eq_rightDiameter
    (hFG : IsRightUniversalFG S) :
    ∃ V : Set S, V.Finite ∧ IsRightUniversalSetGen S V ∧ rightDiamOfSet S V = rightDiameter S := by
  cases hD : rightDiameter S using WithTop.recTopCoe with
  | top =>
    obtain ⟨V, hfin, hgen⟩ := isRightUniversalFG_iff_exists_set.mp hFG
    refine ⟨V, hfin, hgen, le_antisymm le_top ?_⟩
    rw [← hD]
    exact rightDiameter_le_rightDiamOf (hfin.prod hfin) hgen
  | coe k =>
    obtain ⟨U, hfin, hgen, hle⟩ := rightDiameter_le_nat_iff_diam.mp (le_of_eq hD)
    refine ⟨supportSet U, supportSet_finite hfin,
      isRightUniversalSetGen_of_isRightUniversalGen hgen, ?_⟩
    apply le_antisymm
    · exact (rightDiamOfSet_le_rightDiamOf U).trans hle
    · rw [← hD, rightDiamOfSet]
      exact rightDiameter_le_rightDiamOf ((supportSet_finite hfin).prod (supportSet_finite hfin))
        (isRightUniversalSetGen_of_isRightUniversalGen hgen)

/-- If a single pair `(u, v)` connects all `a, b : S` in at most `k` steps, then `{(u, v)}`
generates `ω_S^r` and `D_r(S) ≤ k`. -/
theorem isRightUniversalGen_and_diameter_le_of_pair {u v : S} {k : ℕ}
    (h : ∀ a b : S, ∃ n : ℕ, n ≤ k ∧ USeq {(u, v)} n a b) :
    IsRightUniversalGen S {(u, v)} ∧ rightDiameter S ≤ (k : ℕ∞) := by
  have hgen : IsRightUniversalGen S {(u, v)} :=
    isRightUniversalGen_iff.mpr fun a b ↦ let ⟨n, _, hn⟩ := h a b; ⟨n, hn⟩
  exact ⟨hgen, rightDiameter_le_nat_iff.mpr ⟨{(u, v)}, Set.finite_singleton (u, v), hgen, h⟩⟩

/-- Any semigroup with a left identity element `e` is finitely generated as a right ideal. -/
theorem isRightIdealFG_of_hasLeftId (e : S) (he : ∀ a : S, e * a = a) : IsRightIdealFG S :=
  ⟨{e}, Set.finite_singleton e, fun a ↦ ⟨e, rfl, (a : WithOne S), by simp [he a]⟩⟩

/-- Any semigroup with a right identity element `e` is finitely generated as a left ideal. -/
theorem isLeftIdealFG_of_hasRightId (e : S) (he : ∀ a : S, a * e = a) : IsLeftIdealFG S :=
  ⟨{e}, Set.finite_singleton e, fun a ↦ ⟨e, rfl, (a : WithOne S), by simp [he a]⟩⟩

end SubsetGeneratorsAndLemmaW

section MulEquivInvariance

private def mapWithOneEquiv {S T : Type*} (e : S ≃ T) : WithOne S ≃ WithOne T where
  toFun := WithOne.recOneCoe 1 (fun s ↦ (e s : WithOne T))
  invFun := WithOne.recOneCoe 1 (fun t ↦ (e.symm t : WithOne S))
  left_inv s := by
    refine WithOne.cases_on s (by rfl) fun x ↦ ?_
    change (e.symm (e x) : WithOne S) = (x : WithOne S)
    simp
  right_inv t := by
    refine WithOne.cases_on t (by rfl) fun x ↦ ?_
    change (e (e.symm x) : WithOne T) = (x : WithOne T)
    simp

private lemma mapWithOneEquiv_rmulOne {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (a : S) (s : WithOne S) :
    rmulOne (e a) (mapWithOneEquiv e s) = e (rmulOne a s) := by
  refine WithOne.cases_on s (by simp [mapWithOneEquiv]) fun x ↦ ?_
  change rmulOne (e a) (e x : WithOne T) = e (rmulOne a (x : WithOne S))
  simp [map_mul]

private def mapPairSet {S T : Type*} (e : S → T) (U : Set (S × S)) : Set (T × T) :=
  (fun p : S × S ↦ (e p.1, e p.2)) '' U

private lemma mapPairSet_finite {S T : Type*} (e : S → T) {U : Set (S × S)} (hfin : U.Finite) :
    (mapPairSet e U).Finite :=
  hfin.image _

private lemma uSeqStep_mapPairSet_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {U : Set (S × S)} {a b : S} :
    USeqStep (mapPairSet e U) (e a) (e b) ↔ USeqStep U a b := by
  constructor
  · rintro ⟨u, v, s, huv, ha, hb⟩
    refine ⟨e.symm u, e.symm v, mapWithOneEquiv e.symm s, ?_, ?_, ?_⟩
    · rcases huv with ⟨⟨x, y⟩, hxy, heq⟩ | ⟨⟨x, y⟩, hxy, heq⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        have hx : e.symm u = x := e.injective (by rw [e.apply_symm_apply]; exact h1.symm)
        have hy : e.symm v = y := e.injective (by rw [e.apply_symm_apply]; exact h2.symm)
        rw [hx, hy]
        exact Or.inl hxy
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        have hx : e.symm v = x := e.injective (by rw [e.apply_symm_apply]; exact h1.symm)
        have hy : e.symm u = y := e.injective (by rw [e.apply_symm_apply]; exact h2.symm)
        rw [hx, hy]
        exact Or.inr hxy
    · rw [mapWithOneEquiv_rmulOne e.symm u s, ha, e.symm_apply_apply]
    · rw [mapWithOneEquiv_rmulOne e.symm v s, hb, e.symm_apply_apply]
  · rintro ⟨u, v, s, huv, ha, hb⟩
    refine ⟨e u, e v, mapWithOneEquiv e s, ?_, ?_, ?_⟩
    · exact huv.imp (fun h ↦ ⟨(u, v), h, rfl⟩) (fun h ↦ ⟨(v, u), h, rfl⟩)
    · rw [mapWithOneEquiv_rmulOne, ha]
    · rw [mapWithOneEquiv_rmulOne, hb]

private lemma uSeq_mapPairSet_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) {U : Set (S × S)} {n : ℕ} {a b : S} :
    USeq (mapPairSet e U) n (e a) (e b) ↔ USeq U n a b := by
  constructor
  · intro h
    induction n generalizing a with
    | zero =>
      exact (e.injective (uSeq_zero_iff.mp h)) ▸ USeq.refl a
    | succ m ih =>
      obtain ⟨c, h1, h2⟩ := uSeq_succ_iff.mp h
      rw [← e.apply_symm_apply c] at h1 h2
      exact USeq.step ((uSeqStep_mapPairSet_iff e).mp h1) (ih h2)
  · intro h
    induction h with
    | refl _ => exact USeq.refl _
    | step hs _ ih => exact USeq.step ((uSeqStep_mapPairSet_iff e).mpr hs) ih

private lemma isRightUniversalFG_of_mulEquiv {A B : Type*} [Semigroup A] [Semigroup B]
    (f : A ≃* B) (hA : IsRightUniversalFG A) : IsRightUniversalFG B := by
  obtain ⟨U, hfin, hgen⟩ := hA
  refine ⟨mapPairSet f U, mapPairSet_finite f hfin, isRightUniversalGen_iff.mpr fun a b ↦ ?_⟩
  rw [← f.apply_symm_apply a, ← f.apply_symm_apply b]
  obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen (f.symm a) (f.symm b)
  exact ⟨n, (uSeq_mapPairSet_iff f).mpr hn⟩

/-- Invariance of `IsRightUniversalFG` under semigroup isomorphism. -/
theorem isRightUniversalFG_congr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsRightUniversalFG S ↔ IsRightUniversalFG T :=
  ⟨isRightUniversalFG_of_mulEquiv e, isRightUniversalFG_of_mulEquiv e.symm⟩

private lemma rightDiameter_le_of_mulEquiv {A B : Type*} [Semigroup A] [Semigroup B]
    (f : A ≃* B) : rightDiameter B ≤ rightDiameter A := by
  refine le_iInf fun U ↦ le_iInf fun hfin ↦ le_iInf fun hgen ↦ ?_
  have hgen' : IsRightUniversalGen B (mapPairSet f U) :=
    isRightUniversalGen_iff.mpr fun a b ↦ by
      rw [← f.apply_symm_apply a, ← f.apply_symm_apply b]
      obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen (f.symm a) (f.symm b)
      exact ⟨n, (uSeq_mapPairSet_iff f).mpr hn⟩
  refine (rightDiameter_le_rightDiamOf (mapPairSet_finite f hfin) hgen').trans ?_
  refine iSup_le fun a ↦ iSup_le fun b ↦ ?_
  rw [← f.apply_symm_apply a, ← f.apply_symm_apply b]
  have hdist : rightDist (mapPairSet f U) (f (f.symm a)) (f (f.symm b)) =
      rightDist U (f.symm a) (f.symm b) := by
    simp only [rightDist_def, uSeq_mapPairSet_iff]
  rw [hdist]
  rw [rightDiamOf_def]
  exact le_iSup_of_le (f.symm a) (le_iSup (fun y ↦ rightDist U (f.symm a) y) (f.symm b))

/-- Invariance of `rightDiameter` under semigroup isomorphism. -/
theorem rightDiameter_congr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    rightDiameter S = rightDiameter T :=
  le_antisymm (rightDiameter_le_of_mulEquiv e.symm) (rightDiameter_le_of_mulEquiv e)

end MulEquivInvariance

end Papers.arxiv_2310_07655
