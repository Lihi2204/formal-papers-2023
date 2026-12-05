module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu, "On
   groups occurring as absolute centers of finite groups", arXiv:2310.12372,
   https://arxiv.org/abs/2310.12372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.AbsoluteCenter

import Mathlib.Algebra.Group.Shrink

/-!
# Group-Construction Realisability, Absolute Center Realisability, and Coprime Assembly

This module formalizes the inverse group-theoretical realisability framework from Section 1 of
Georgiana Fasolă and Marius Tărnăuceanu, *On groups occurring as absolute centers of finite groups*
(`arXiv:2310.12372v1`), specializes it to Hegarty's absolute center construction $H \mapsto L(H)$,
establishes foundational obstructions, base cases, universe-transfer theorems, and a reusable
coprime direct-product assembly lemma for complete $L$-realisability, and states the open
conjecture for finite abelian groups.

## Main declarations

- **General group-construction realisability**: `Group.IsRealisable`, `Group.isRealisable_def`,
  `Group.isRealisable_iff`, `Group.IsCompletelyRealisable`, `Group.isCompletelyRealisable_def`,
  `Group.isCompletelyRealisable_iff`, `Group.IsFiniteRealisable`, `Group.isFiniteRealisable_def`,
  `Group.isFiniteRealisable_iff`, `Group.IsFiniteCompletelyRealisable`,
  `Group.isFiniteCompletelyRealisable_def`, `Group.isFiniteCompletelyRealisable_iff`,
  `Group.IsFiniteRealisable.isRealisable`, `Group.IsCompletelyRealisable.isRealisable`,
  `Group.IsFiniteCompletelyRealisable.isCompletelyRealisable`,
  `Group.IsFiniteCompletelyRealisable.isFiniteRealisable`, `MulEquiv.isRealisable_iff`,
  `MulEquiv.isCompletelyRealisable_iff`, `MulEquiv.isFiniteRealisable_iff`,
  `MulEquiv.isFiniteCompletelyRealisable_iff`.
- **Absolute center construction**: `Group.absoluteCenterConstruction`,
  `Group.absoluteCenterConstruction_def`, `Group.instGroupAbsoluteCenterConstruction`,
  `Group.instCommGroupAbsoluteCenterConstruction`, `Group.instFiniteAbsoluteCenterConstruction`,
  `Group.instSubsingletonAbsoluteCenterConstruction`, `Group.absoluteCenterConstructionEquiv`,
  `Group.absoluteCenterConstructionEquiv_def`, `MulEquiv.absoluteCenterConstructionCongr`,
  `MulEquiv.absoluteCenterConstructionCongr_def`, `MulEquiv.absoluteCenterConstructionCongr_refl`,
  `MulEquiv.absoluteCenterConstructionCongr_symm`, `MulEquiv.absoluteCenterConstructionCongr_trans`,
  `MulEquiv.absoluteCenterConstructionEquiv_congr`.
- **Necessity, obstructions, base cases, and universe transfer**:
  `Group.mul_comm_of_isRealisable_absoluteCenter`,
  `Group.finite_and_mul_comm_of_isFiniteRealisable_absoluteCenter`,
  `Group.not_isRealisable_absoluteCenter_perm_fin_three`,
  `Group.isFiniteCompletelyRealisable_absoluteCenter_of_subsingleton`,
  `Group.isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv`,
  `MulEquiv.isFiniteRealisable_absoluteCenter_iff`,
  `MulEquiv.isFiniteCompletelyRealisable_absoluteCenter_iff`.
- **Coprime product assembly**:
  `Group.isFiniteCompletelyRealisable_absoluteCenter_of_coprime_pi`.
- **Finite abelian conjecture and elementary consequences**:
  `Group.FiniteAbelianCompletelyLRealisableConjecture`,
  `Group.finiteAbelianCompletelyLRealisableConjecture_def`,
  `Group.finiteAbelianCompletelyLRealisableConjecture_iff`,
  `Group.finiteAbelianCompletelyLRealisableConjecture_iff_univ`,
  `Group.isFiniteRealisable_absoluteCenter_of_conjecture`,
  `Group.isFiniteRealisable_absoluteCenter_iff_of_conjecture`,
  `Subgroup.absoluteCenter_multiplicative_zmod_two_eq_top`,
  `Group.isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod_two`.

## Source correspondence

- `main.tex` (`arXiv:2310.12372v1`):
  - Abstract and Section 1: general realisability and complete realisability (`Group.IsRealisable`,
    `Group.IsCompletelyRealisable`), finite-group specialization (`Group.IsFiniteRealisable`,
    `Group.IsFiniteCompletelyRealisable`), absolute center construction
    (`Group.absoluteCenterConstruction`), abelian necessity
    (`Group.mul_comm_of_isRealisable_absoluteCenter`), $S_3$ obstruction
    (`Group.not_isRealisable_absoluteCenter_perm_fin_three`), trivial-group base case
    (`Group.isFiniteCompletelyRealisable_absoluteCenter_of_subsingleton`), Question (2) and the
    finite abelian conjecture (`Group.FiniteAbelianCompletelyLRealisableConjecture`,
    `Group.isFiniteRealisable_absoluteCenter_iff_of_conjecture`,
    `Group.isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod_two`).
  - Section 3 (coprime direct-product assembly step):
    `Group.isFiniteCompletelyRealisable_absoluteCenter_of_coprime_pi`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2310_12372

/-! ### 1. General group-construction realisability -/

namespace Group

section RealisabilityDefs

variable (F : ∀ (H : Type u) [Group H], Type u) [∀ (H : Type u) [Group H], Group (F H)]
variable (G : Type u) [Group G]

/-- A group `G` is `$F$-realisable` if there exists a group `H` such that `G ≃* F H`. -/
def IsRealisable : Prop :=
  ∃ (H : Type u) (_ : Group H), Nonempty (G ≃* F H)

/-- Definitional equality for `Group.IsRealisable`. -/
theorem isRealisable_def :
    IsRealisable F G = ∃ (H : Type u) (_ : Group H), Nonempty (G ≃* F H) := rfl

/-- Unfolding characterization of `Group.IsRealisable`. -/
@[simp, grind =]
theorem isRealisable_iff :
    IsRealisable F G ↔ ∃ (H : Type u) (_ : Group H), Nonempty (G ≃* F H) := Iff.rfl

/-- A group `G` is `completely $F$-realisable` if there exists a group `H` such that `G ≃* F H`,
every subgroup of `G` is isomorphic to `F H₁` for some subgroup `H₁ ≤ H`, and conversely every
subgroup `H₁ ≤ H` has `F H₁` isomorphic to some subgroup of `G`. -/
def IsCompletelyRealisable : Prop :=
  ∃ (H : Type u) (_ : Group H),
    Nonempty (G ≃* F H) ∧
      (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
      (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁))

/-- Definitional equality for `Group.IsCompletelyRealisable`. -/
theorem isCompletelyRealisable_def :
    IsCompletelyRealisable F G =
      ∃ (H : Type u) (_ : Group H),
        Nonempty (G ≃* F H) ∧
          (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
          (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁)) := rfl

/-- Unfolding characterization of `Group.IsCompletelyRealisable`. -/
@[simp, grind =]
theorem isCompletelyRealisable_iff :
    IsCompletelyRealisable F G ↔
      ∃ (H : Type u) (_ : Group H),
        Nonempty (G ≃* F H) ∧
          (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
          (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁)) := Iff.rfl

/-- A group `G` is `finitely $F$-realisable` if there exists a finite group `H` such that
`G ≃* F H`. -/
def IsFiniteRealisable : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : Finite H), Nonempty (G ≃* F H)

/-- Definitional equality for `Group.IsFiniteRealisable`. -/
theorem isFiniteRealisable_def :
    IsFiniteRealisable F G =
      ∃ (H : Type u) (_ : Group H) (_ : Finite H), Nonempty (G ≃* F H) := rfl

/-- Unfolding characterization of `Group.IsFiniteRealisable`. -/
@[simp, grind =]
theorem isFiniteRealisable_iff :
    IsFiniteRealisable F G ↔
      ∃ (H : Type u) (_ : Group H) (_ : Finite H), Nonempty (G ≃* F H) := Iff.rfl

/-- A group `G` is `finitely completely $F$-realisable` if there exists a finite group `H` such
that `G ≃* F H`, every subgroup of `G` is isomorphic to `F H₁` for some subgroup `H₁ ≤ H`, and
conversely every subgroup `H₁ ≤ H` has `F H₁` isomorphic to some subgroup of `G`. -/
def IsFiniteCompletelyRealisable : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : Finite H),
    Nonempty (G ≃* F H) ∧
      (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
      (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁))

/-- Definitional equality for `Group.IsFiniteCompletelyRealisable`. -/
theorem isFiniteCompletelyRealisable_def :
    IsFiniteCompletelyRealisable F G =
      ∃ (H : Type u) (_ : Group H) (_ : Finite H),
        Nonempty (G ≃* F H) ∧
          (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
          (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁)) := rfl

/-- Unfolding characterization of `Group.IsFiniteCompletelyRealisable`. -/
@[simp, grind =]
theorem isFiniteCompletelyRealisable_iff :
    IsFiniteCompletelyRealisable F G ↔
      ∃ (H : Type u) (_ : Group H) (_ : Finite H),
        Nonempty (G ≃* F H) ∧
          (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
          (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁)) := Iff.rfl

end RealisabilityDefs

section RealisabilityMonotonicity

variable {F : ∀ (H : Type u) [Group H], Type u} [∀ (H : Type u) [Group H], Group (F H)]
variable {G : Type u} [Group G]

/-- Finite `$F$-realisability` implies unrestricted `$F$-realisability`. -/
theorem IsFiniteRealisable.isRealisable (h : IsFiniteRealisable F G) : IsRealisable F G := by
  rcases h with ⟨H, hH, _, hG⟩
  exact ⟨H, hH, hG⟩

/-- Complete `$F$-realisability` implies `$F$-realisability`. -/
theorem IsCompletelyRealisable.isRealisable (h : IsCompletelyRealisable F G) :
    IsRealisable F G := by
  rcases h with ⟨H, hH, hG, _, _⟩
  exact ⟨H, hH, hG⟩

/-- Finite complete `$F$-realisability` implies unrestricted complete `$F$-realisability`. -/
theorem IsFiniteCompletelyRealisable.isCompletelyRealisable
    (h : IsFiniteCompletelyRealisable F G) : IsCompletelyRealisable F G := by
  rcases h with ⟨H, hH, _, hG, hsubG, hsubH⟩
  exact ⟨H, hH, hG, hsubG, hsubH⟩

/-- Finite complete `$F$-realisability` implies finite `$F$-realisability`. -/
theorem IsFiniteCompletelyRealisable.isFiniteRealisable
    (h : IsFiniteCompletelyRealisable F G) : IsFiniteRealisable F G := by
  rcases h with ⟨H, hH, hFin, hG, _, _⟩
  exact ⟨H, hH, hFin, hG⟩

end RealisabilityMonotonicity

end Group

namespace MulEquiv

section RealisabilityTransport

variable {F : ∀ (H : Type u) [Group H], Type u} [∀ (H : Type u) [Group H], Group (F H)]
variable {G G' : Type u} [Group G] [Group G']

private lemma isRealisable_of_mulEquiv (e : G ≃* G') (h : Group.IsRealisable F G) :
    Group.IsRealisable F G' := by
  rcases h with ⟨H, hH, ⟨φ⟩⟩
  exact ⟨H, hH, ⟨e.symm.trans φ⟩⟩

/-- `$F$-realisability` is preserved and reflected by group isomorphisms. -/
theorem isRealisable_iff (e : G ≃* G') :
    Group.IsRealisable F G ↔ Group.IsRealisable F G' :=
  ⟨isRealisable_of_mulEquiv e, isRealisable_of_mulEquiv e.symm⟩

private lemma complete_witness_transport (e : G ≃* G') {H : Type u} [Group H]
    (h : Nonempty (G ≃* F H) ∧
      (∀ G₁ : Subgroup G, ∃ H₁ : Subgroup H, Nonempty (G₁ ≃* F H₁)) ∧
      (∀ H₁ : Subgroup H, ∃ G₁ : Subgroup G, Nonempty (F H₁ ≃* G₁))) :
    Nonempty (G' ≃* F H) ∧
      (∀ G₁' : Subgroup G', ∃ H₁ : Subgroup H, Nonempty (G₁' ≃* F H₁)) ∧
      (∀ H₁ : Subgroup H, ∃ G₁' : Subgroup G', Nonempty (F H₁ ≃* G₁')) := by
  rcases h with ⟨⟨φ⟩, hsubG, hsubH⟩
  refine ⟨⟨e.symm.trans φ⟩, fun G₁' ↦ ?_, fun H₁ ↦ ?_⟩
  · obtain ⟨H₁, ⟨ψ⟩⟩ := hsubG (G₁'.map e.symm.toMonoidHom)
    exact ⟨H₁, ⟨(e.symm.subgroupMap G₁').trans ψ⟩⟩
  · obtain ⟨G₁, ⟨ψ⟩⟩ := hsubH H₁
    exact ⟨G₁.map e.toMonoidHom, ⟨ψ.trans (e.subgroupMap G₁)⟩⟩

private lemma isCompletelyRealisable_of_mulEquiv (e : G ≃* G')
    (h : Group.IsCompletelyRealisable F G) : Group.IsCompletelyRealisable F G' := by
  rcases h with ⟨H, hH, hwit⟩
  exact ⟨H, hH, complete_witness_transport e hwit⟩

/-- Complete `$F$-realisability` is preserved and reflected by group isomorphisms. -/
theorem isCompletelyRealisable_iff (e : G ≃* G') :
    Group.IsCompletelyRealisable F G ↔ Group.IsCompletelyRealisable F G' :=
  ⟨isCompletelyRealisable_of_mulEquiv e, isCompletelyRealisable_of_mulEquiv e.symm⟩

private lemma isFiniteRealisable_of_mulEquiv (e : G ≃* G')
    (h : Group.IsFiniteRealisable F G) : Group.IsFiniteRealisable F G' := by
  rcases h with ⟨H, hH, hFin, ⟨φ⟩⟩
  exact ⟨H, hH, hFin, ⟨e.symm.trans φ⟩⟩

/-- Finite `$F$-realisability` is preserved and reflected by group isomorphisms. -/
theorem isFiniteRealisable_iff (e : G ≃* G') :
    Group.IsFiniteRealisable F G ↔ Group.IsFiniteRealisable F G' :=
  ⟨isFiniteRealisable_of_mulEquiv e, isFiniteRealisable_of_mulEquiv e.symm⟩

private lemma isFiniteCompletelyRealisable_of_mulEquiv (e : G ≃* G')
    (h : Group.IsFiniteCompletelyRealisable F G) : Group.IsFiniteCompletelyRealisable F G' := by
  rcases h with ⟨H, hH, hFin, hwit⟩
  exact ⟨H, hH, hFin, complete_witness_transport e hwit⟩

/-- Finite complete `$F$-realisability` is preserved and reflected by group isomorphisms. -/
theorem isFiniteCompletelyRealisable_iff (e : G ≃* G') :
    Group.IsFiniteCompletelyRealisable F G ↔ Group.IsFiniteCompletelyRealisable F G' :=
  ⟨isFiniteCompletelyRealisable_of_mulEquiv e, isFiniteCompletelyRealisable_of_mulEquiv e.symm⟩

end RealisabilityTransport

end MulEquiv

/-! ### 2. Hegarty's absolute center construction $L(H)$ -/

namespace Group

/-- Hegarty's absolute center group construction $H \mapsto L(H)$, sending a group `H` to the
underlying type of `Subgroup.absoluteCenter H`. -/
def absoluteCenterConstruction (H : Type u) [Group H] : Type u :=
  ↥(Subgroup.absoluteCenter H)

/-- Definitional equality for `Group.absoluteCenterConstruction`. -/
theorem absoluteCenterConstruction_def (H : Type u) [Group H] :
    absoluteCenterConstruction H = ↥(Subgroup.absoluteCenter H) := rfl

/-- The group structure on `Group.absoluteCenterConstruction H` inherited from
`Subgroup.absoluteCenter H`. -/
instance instGroupAbsoluteCenterConstruction (H : Type u) [Group H] :
    Group (absoluteCenterConstruction H) :=
  (Subgroup.absoluteCenter H).toGroup

/-- The commutative group structure on `Group.absoluteCenterConstruction H` inherited from
`Subgroup.instCommGroupAbsoluteCenter`. -/
instance instCommGroupAbsoluteCenterConstruction (H : Type u) [Group H] :
    CommGroup (absoluteCenterConstruction H) :=
  { instGroupAbsoluteCenterConstruction H with
    mul_comm := (Subgroup.instCommGroupAbsoluteCenter H).mul_comm }

/-- `Group.absoluteCenterConstruction H` is finite whenever `H` is finite. -/
instance instFiniteAbsoluteCenterConstruction (H : Type u) [Group H] [Finite H] :
    Finite (absoluteCenterConstruction H) :=
  inferInstanceAs (Finite ↥(Subgroup.absoluteCenter H))

/-- `Group.absoluteCenterConstruction H` is a subsingleton whenever `H` is a subsingleton. -/
instance instSubsingletonAbsoluteCenterConstruction (H : Type u) [Group H] [Subsingleton H] :
    Subsingleton (absoluteCenterConstruction H) :=
  inferInstanceAs (Subsingleton ↥(Subgroup.absoluteCenter H))

/-- Canonical group isomorphism between `Group.absoluteCenterConstruction H` and
`↥(Subgroup.absoluteCenter H)`. -/
def absoluteCenterConstructionEquiv (H : Type u) [Group H] :
    absoluteCenterConstruction H ≃* Subgroup.absoluteCenter H :=
  MulEquiv.refl _

/-- Definitional equality for `Group.absoluteCenterConstructionEquiv`. -/
theorem absoluteCenterConstructionEquiv_def (H : Type u) [Group H] :
    absoluteCenterConstructionEquiv H = MulEquiv.refl (Subgroup.absoluteCenter H) := rfl

end Group

namespace MulEquiv

section AbsoluteCenterConstructionCongr

variable {H₁ : Type u} {H₂ : Type v} {H₃ : Type*} [Group H₁] [Group H₂] [Group H₃]

/-- Group isomorphism `Group.absoluteCenterConstruction H₁ ≃* Group.absoluteCenterConstruction H₂`
induced by `e : H₁ ≃* H₂`. -/
def absoluteCenterConstructionCongr (e : H₁ ≃* H₂) :
    Group.absoluteCenterConstruction H₁ ≃* Group.absoluteCenterConstruction H₂ :=
  (Group.absoluteCenterConstructionEquiv H₁).trans
    (e.absoluteCenterCongr.trans (Group.absoluteCenterConstructionEquiv H₂).symm)

/-- Definitional equality for `MulEquiv.absoluteCenterConstructionCongr`. -/
theorem absoluteCenterConstructionCongr_def (e : H₁ ≃* H₂) :
    absoluteCenterConstructionCongr e =
      (Group.absoluteCenterConstructionEquiv H₁).trans
        (e.absoluteCenterCongr.trans (Group.absoluteCenterConstructionEquiv H₂).symm) := rfl

/-- `MulEquiv.absoluteCenterConstructionCongr` preserves the identity isomorphism. -/
@[simp]
theorem absoluteCenterConstructionCongr_refl (H : Type u) [Group H] :
    absoluteCenterConstructionCongr (MulEquiv.refl H) =
      MulEquiv.refl (Group.absoluteCenterConstruction H) := by
  ext x; rfl

/-- `MulEquiv.absoluteCenterConstructionCongr` commutes with isomorphism inversion. -/
@[simp]
theorem absoluteCenterConstructionCongr_symm (e : H₁ ≃* H₂) :
    (absoluteCenterConstructionCongr e).symm = absoluteCenterConstructionCongr e.symm := by
  ext x; simp [absoluteCenterConstructionCongr_def, MulEquiv.absoluteCenterCongr_symm]

/-- `MulEquiv.absoluteCenterConstructionCongr` respects composition of group isomorphisms. -/
@[simp]
theorem absoluteCenterConstructionCongr_trans (e₁ : H₁ ≃* H₂) (e₂ : H₂ ≃* H₃) :
    (absoluteCenterConstructionCongr e₁).trans (absoluteCenterConstructionCongr e₂) =
      absoluteCenterConstructionCongr (e₁.trans e₂) := by
  ext x; rfl

/-- Naturality of `Group.absoluteCenterConstructionEquiv` with respect to
`MulEquiv.absoluteCenterConstructionCongr`. -/
@[simp, grind =]
theorem absoluteCenterConstructionEquiv_congr (e : H₁ ≃* H₂)
    (x : Group.absoluteCenterConstruction H₁) :
    Group.absoluteCenterConstructionEquiv H₂ (absoluteCenterConstructionCongr e x) =
      e.absoluteCenterCongr (Group.absoluteCenterConstructionEquiv H₁ x) := rfl

end AbsoluteCenterConstructionCongr

end MulEquiv

/-! ### 3. Necessity, obstructions, trivial base case, and universe transfer -/

namespace Group

/-- Every `$L$-realisable` group is abelian. -/
theorem mul_comm_of_isRealisable_absoluteCenter {G : Type u} [Group G]
    (h : IsRealisable absoluteCenterConstruction G) : ∀ x y : G, x * y = y * x := by
  rcases h with ⟨H, _, ⟨e⟩⟩
  intro x y
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- Every finitely `$L$-realisable` group is finite and abelian. -/
theorem finite_and_mul_comm_of_isFiniteRealisable_absoluteCenter {G : Type u} [Group G]
    (h : IsFiniteRealisable absoluteCenterConstruction G) :
    Finite G ∧ ∀ x y : G, x * y = y * x := by
  refine ⟨?_, mul_comm_of_isRealisable_absoluteCenter h.isRealisable⟩
  rcases h with ⟨H, _, _, ⟨e⟩⟩
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Concrete non-abelian obstruction: the symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is not
`$L$-realisable`. -/
theorem not_isRealisable_absoluteCenter_perm_fin_three :
    ¬ IsRealisable absoluteCenterConstruction (Equiv.Perm (Fin 3)) := by
  intro h
  have hcomm :=
    mul_comm_of_isRealisable_absoluteCenter h (Equiv.swap 0 1) (Equiv.swap 1 2)
  exact absurd hcomm (by decide)

private def mulEquivOfSubsingleton {A : Type u} {B : Type v} [Group A] [Group B]
    [Subsingleton A] [Subsingleton B] : A ≃* B where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := (mul_one (1 : B)).symm

/-- Every trivial (subsingleton) group is finitely completely `$L$-realisable`, witnessed by
`ULift.{u} PUnit`. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_of_subsingleton (G : Type u) [Group G]
    [Subsingleton G] : IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  refine ⟨ULift.{u} PUnit, inferInstance, inferInstance, ⟨mulEquivOfSubsingleton⟩,
    fun _ ↦ ⟨⊥, ⟨mulEquivOfSubsingleton⟩⟩, fun _ ↦ ⟨⊥, ⟨mulEquivOfSubsingleton⟩⟩⟩

private lemma isFiniteCompletelyRealisable_absoluteCenter_transport
    {G : Type u} [Group G] {G' : Type v} [Group G']
    {H : Type u} [Group H] [Finite H] {H' : Type v} [Group H']
    (eG : G ≃* G') (eH : H ≃* H')
    (h1' : Nonempty (G' ≃* absoluteCenterConstruction H'))
    (h2' : ∀ G₁' : Subgroup G',
      ∃ H₁' : Subgroup H', Nonempty (G₁' ≃* absoluteCenterConstruction H₁'))
    (h3' : ∀ H₁' : Subgroup H',
      ∃ G₁' : Subgroup G', Nonempty (absoluteCenterConstruction H₁' ≃* G₁')) :
    IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  rcases h1' with ⟨φ⟩
  refine ⟨H, inferInstance, inferInstance,
    ⟨eG.trans (φ.trans (MulEquiv.absoluteCenterConstructionCongr eH.symm))⟩, fun G₁ ↦ ?_,
    fun H₁ ↦ ?_⟩
  · obtain ⟨H₁', ⟨ψ⟩⟩ := h2' (G₁.map eG.toMonoidHom)
    refine ⟨H₁'.map eH.symm.toMonoidHom, ⟨(eG.subgroupMap G₁).trans (ψ.trans ?_)⟩⟩
    exact MulEquiv.absoluteCenterConstructionCongr (eH.symm.subgroupMap H₁')
  · obtain ⟨G₁', ⟨ψ⟩⟩ := h3' (H₁.map eH.toMonoidHom)
    exact ⟨G₁'.map eG.symm.toMonoidHom,
      ⟨(MulEquiv.absoluteCenterConstructionCongr (eH.subgroupMap H₁)).trans
        (ψ.trans (eG.symm.subgroupMap G₁'))⟩⟩

/-- Universe-lifting of finite complete `$L$-realisability`: if `G₀ : Type` is finitely completely
`$L$-realisable` and `e : G ≃* G₀` for `G : Type u`, then `G` is finitely completely
`$L$-realisable` (witnessed by `ULift.{u} H₀`). -/
theorem isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv
    {G : Type u} [Group G] {G₀ : Type} [Group G₀] (e : G ≃* G₀)
    (hG₀ : IsFiniteCompletelyRealisable absoluteCenterConstruction G₀) :
    IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  rcases hG₀ with ⟨H₀, _, _, h1, h2, h3⟩
  have hfin : Finite (ULift.{u} H₀) := Finite.of_equiv _ Equiv.ulift.symm
  exact isFiniteCompletelyRealisable_absoluteCenter_transport e MulEquiv.ulift h1 h2 h3

end Group

namespace MulEquiv

private lemma isFiniteRealisable_absoluteCenter_of_mulEquiv
    {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂] (e : G₁ ≃* G₂)
    (hG₂ : Group.IsFiniteRealisable Group.absoluteCenterConstruction G₂) :
    Group.IsFiniteRealisable Group.absoluteCenterConstruction G₁ := by
  rcases hG₂ with ⟨H₂, _, _, ⟨φ⟩⟩
  obtain ⟨H₁, _, _, ⟨eH⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{v, u} H₂
  exact ⟨H₁, inferInstance, inferInstance,
    ⟨e.trans (φ.trans (absoluteCenterConstructionCongr eH))⟩⟩

/-- Cross-universe invariance of finite `$L$-realisability` under group isomorphisms. -/
theorem isFiniteRealisable_absoluteCenter_iff {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂]
    (e : G₁ ≃* G₂) :
    Group.IsFiniteRealisable Group.absoluteCenterConstruction G₁ ↔
      Group.IsFiniteRealisable Group.absoluteCenterConstruction G₂ :=
  ⟨isFiniteRealisable_absoluteCenter_of_mulEquiv e.symm,
    isFiniteRealisable_absoluteCenter_of_mulEquiv e⟩

private lemma isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv_cross
    {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂] (e : G₁ ≃* G₂)
    (hG₂ : Group.IsFiniteCompletelyRealisable Group.absoluteCenterConstruction G₂) :
    Group.IsFiniteCompletelyRealisable Group.absoluteCenterConstruction G₁ := by
  rcases hG₂ with ⟨H₂, _, _, h1, h2, h3⟩
  obtain ⟨H₁, _, _, ⟨eH⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{v, u} H₂
  exact Group.isFiniteCompletelyRealisable_absoluteCenter_transport e eH.symm h1 h2 h3

/-- Cross-universe invariance of finite complete `$L$-realisability` under group isomorphisms. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_iff
    {G₁ : Type u} [Group G₁] {G₂ : Type v} [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsFiniteCompletelyRealisable Group.absoluteCenterConstruction G₁ ↔
      Group.IsFiniteCompletelyRealisable Group.absoluteCenterConstruction G₂ :=
  ⟨isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv_cross e.symm,
    isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv_cross e⟩

end MulEquiv

/-! ### 4. Coprime product assembly for complete $L$-realisability -/

namespace Group

private def piUnivSubgroupMulEquiv {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    (S : ∀ i, Subgroup (H i)) : ↥(Subgroup.pi Set.univ S) ≃* ∀ i, ↥(S i) where
  toFun x i := ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  invFun y := ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := rfl

private lemma pairwise_coprime_subgroup {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (S : ∀ i, Subgroup (H i)) :
    Pairwise fun i j ↦ Nat.Coprime (Nat.card (S i)) (Nat.card (S j)) :=
  fun _ _ hij ↦ ((hcop hij).coprime_dvd_left
    (Subgroup.card_subgroup_dvd_card _)).coprime_dvd_right (Subgroup.card_subgroup_dvd_card _)

/-- **Coprime product assembly for complete $L$-realisability**: if `H : ι → Type u` is a finite
indexed family of finite groups of pairwise coprime orders whose absolute centers assemble to `G`
at the top level and under both directions of subgroup correspondence, then `G` is finitely
completely `$L$-realisable` (witnessed by `∀ i, H i`). -/
theorem isFiniteCompletelyRealisable_absoluteCenter_of_coprime_pi
    {G : Type u} [Group G] {ι : Type} [Finite ι] {H : ι → Type u}
    [∀ i, Group (H i)] [∀ i, Finite (H i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)))
    (hG : Nonempty (G ≃* ∀ i, Subgroup.absoluteCenter (H i)))
    (hsubG : ∀ G₁ : Subgroup G,
      ∃ S : ∀ i, Subgroup (H i), Nonempty (G₁ ≃* ∀ i, Subgroup.absoluteCenter (S i)))
    (hsubH : ∀ T : ∀ i, Subgroup (H i),
      ∃ G₁ : Subgroup G, Nonempty ((∀ i, Subgroup.absoluteCenter (T i)) ≃* G₁)) :
    IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  rcases hG with ⟨eG⟩
  refine ⟨∀ i, H i, inferInstance, inferInstance,
    ⟨eG.trans ((Subgroup.absoluteCenterPiMulEquiv hcop).symm.trans
      (absoluteCenterConstructionEquiv (∀ i, H i)).symm)⟩,
    fun G₁ ↦ ?_, fun H₁ ↦ ?_⟩
  · obtain ⟨S, ⟨e₁⟩⟩ := hsubG G₁
    have hcopS := pairwise_coprime_subgroup hcop S
    let Sprod : Subgroup (∀ i, H i) := Subgroup.pi Set.univ S
    refine ⟨Sprod, ⟨e₁.trans ((Subgroup.absoluteCenterPiMulEquiv hcopS).symm.trans ?_)⟩⟩
    exact ((piUnivSubgroupMulEquiv S).symm.absoluteCenterCongr).trans
      (absoluteCenterConstructionEquiv Sprod).symm
  · let T : ∀ i, Subgroup (H i) := fun i ↦ H₁.map (Pi.evalMonoidHom H i)
    have hcopT := pairwise_coprime_subgroup hcop T
    obtain ⟨G₁, ⟨e₂⟩⟩ := hsubH T
    refine ⟨G₁, ⟨(absoluteCenterConstructionEquiv H₁).trans ?_⟩⟩
    exact (((Subgroup.piSubgroupMulEquivOfCoprime hcop H₁).absoluteCenterCongr).trans
      (Subgroup.absoluteCenterPiMulEquiv hcopT)).trans e₂

end Group

/-! ### 5. Finite abelian complete $L$-realisability conjecture -/

namespace Group

/-- Open conjecture of Fasolă and Tărnăuceanu: every finite abelian group is finitely completely
`$L$-realisable`. -/
def FiniteAbelianCompletelyLRealisableConjecture : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G],
    IsFiniteCompletelyRealisable absoluteCenterConstruction G

/-- Definitional equality for `Group.FiniteAbelianCompletelyLRealisableConjecture`. -/
theorem finiteAbelianCompletelyLRealisableConjecture_def :
    FiniteAbelianCompletelyLRealisableConjecture =
      ∀ (G : Type) [CommGroup G] [Finite G],
        IsFiniteCompletelyRealisable absoluteCenterConstruction G := rfl

/-- Unfolding characterization of `Group.FiniteAbelianCompletelyLRealisableConjecture`. -/
@[simp, grind =]
theorem finiteAbelianCompletelyLRealisableConjecture_iff :
    FiniteAbelianCompletelyLRealisableConjecture ↔
      ∀ (G : Type) [CommGroup G] [Finite G],
        IsFiniteCompletelyRealisable absoluteCenterConstruction G := Iff.rfl

/-- Universe-polymorphic equivalence: `Group.FiniteAbelianCompletelyLRealisableConjecture` holds
if and only if every finite abelian group in an arbitrary universe `Type u` is finitely completely
`$L$-realisable`. -/
theorem finiteAbelianCompletelyLRealisableConjecture_iff_univ :
    FiniteAbelianCompletelyLRealisableConjecture ↔
      ∀ (G : Type u) [CommGroup G] [Finite G],
        IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  refine ⟨fun h G _ _ ↦ ?_, fun h G₀ _ _ ↦ ?_⟩
  · obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin G
    have : Small.{0} G := ⟨⟨Fin n, ⟨eqv⟩⟩⟩
    have hfin : Finite (Shrink.{0} G) := Finite.of_equiv _ (equivShrink G)
    exact isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv
      (Shrink.mulEquiv (α := G)).symm (h (Shrink.{0} G))
  · have hfin : Finite (ULift.{u} G₀) := Finite.of_equiv _ Equiv.ulift.symm
    exact (MulEquiv.isFiniteCompletelyRealisable_absoluteCenter_iff
      (MulEquiv.ulift (α := G₀))).mp (h (ULift.{u} G₀))

/-- Under `Group.FiniteAbelianCompletelyLRealisableConjecture`, every finite abelian group occurs
as the absolute center of a finite group. -/
theorem isFiniteRealisable_absoluteCenter_of_conjecture
    (hconj : FiniteAbelianCompletelyLRealisableConjecture) (G : Type u) [CommGroup G] [Finite G] :
    IsFiniteRealisable absoluteCenterConstruction G :=
  ((finiteAbelianCompletelyLRealisableConjecture_iff_univ.mp hconj) G).isFiniteRealisable

/-- Conditional characterization of groups occurring as absolute centers of finite groups under
`Group.FiniteAbelianCompletelyLRealisableConjecture`: a group is finitely `$L$-realisable` if and
only if it is finite and abelian. -/
theorem isFiniteRealisable_absoluteCenter_iff_of_conjecture
    (hconj : FiniteAbelianCompletelyLRealisableConjecture) (G : Type u) [Group G] :
    IsFiniteRealisable absoluteCenterConstruction G ↔
      Finite G ∧ ∀ x y : G, x * y = y * x := by
  refine ⟨finite_and_mul_comm_of_isFiniteRealisable_absoluteCenter, fun ⟨_, hcomm⟩ ↦ ?_⟩
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact isFiniteRealisable_absoluteCenter_of_conjecture hconj G

end Group

section ZModTwoWitness

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma absoluteCenter_eq_top_of_injective_zmod_two {K : Type*} [Group K]
    (e : K →* Multiplicative (ZMod 2)) (he : Function.Injective e) :
    Subgroup.absoluteCenter K = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  refine Subgroup.mem_absoluteCenter_iff.mpr fun α ↦ ?_
  rcases zmod_two_eq_zero_or_one (e x).toAdd with h0 | h1
  · have hx : x = 1 := he (by
      rw [map_one]
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))
    rw [hx, map_one]
  · have hx1 : x ≠ 1 := fun hx ↦ by
      rw [hx, map_one, toAdd_one] at h1
      exact one_ne_zero h1.symm
    have hαx1 : α x ≠ 1 := fun hα ↦ hx1 (α.injective (hα.trans (map_one α).symm))
    have hne0 : (e (α x)).toAdd ≠ 0 := fun h0 ↦ hαx1 (he (by
      rw [map_one]
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)))
    have heq1 : (e (α x)).toAdd = 1 :=
      (zmod_two_eq_zero_or_one (e (α x)).toAdd).resolve_left hne0
    exact he (Multiplicative.toAdd.injective (heq1.trans h1.symm))

namespace Subgroup

/-- The absolute center of `Multiplicative (ZMod 2)` equals the whole group (`L(C_2) = C_2`). -/
theorem absoluteCenter_multiplicative_zmod_two_eq_top :
    _root_.Subgroup.absoluteCenter (Multiplicative (ZMod 2)) = ⊤ :=
  absoluteCenter_eq_top_of_injective_zmod_two (MonoidHom.id _) Function.injective_id

end Subgroup

namespace Group

/-- Concrete finite complete `$L$-realisability` witness: `Multiplicative (ZMod 2)` is finitely
completely `$L$-realisable`, witnessed by `Multiplicative (ZMod 2)` itself. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod_two :
    IsFiniteCompletelyRealisable absoluteCenterConstruction (Multiplicative (ZMod 2)) := by
  have hsub : ∀ H₁ : Subgroup (Multiplicative (ZMod 2)),
      Nonempty (↥H₁ ≃* absoluteCenterConstruction H₁) := fun H₁ ↦ by
    have htop : Subgroup.absoluteCenter H₁ = ⊤ :=
      absoluteCenter_eq_top_of_injective_zmod_two H₁.subtype H₁.subtype_injective
    exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).trans
      (absoluteCenterConstructionEquiv H₁).symm⟩
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    ⟨(Subgroup.topEquiv.symm.trans
        (MulEquiv.subgroupCongr Subgroup.absoluteCenter_multiplicative_zmod_two_eq_top.symm)).trans
      (absoluteCenterConstructionEquiv (Multiplicative (ZMod 2))).symm⟩,
    fun G₁ ↦ ⟨G₁, hsub G₁⟩, fun H₁ ↦ ?_⟩
  rcases hsub H₁ with ⟨e⟩
  exact ⟨H₁, ⟨e.symm⟩⟩

end Group

end ZModTwoWitness

end Papers.arxiv_2310_12372
