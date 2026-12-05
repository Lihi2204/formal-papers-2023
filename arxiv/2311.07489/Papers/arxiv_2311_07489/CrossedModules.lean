module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Shan Deval, Tim Van der Linden, "Twisted
   Commutators and Internal Crossed Modules", arXiv:2311.07489,
   https://arxiv.org/abs/2311.07489v1, DOI: https://doi.org/10.32513/asetmj/1932200824027.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07489.TwistedCommutators

/-!
# Internal Precrossed Modules, Internal Crossed Modules, and Twisted Commutator Characterizations

This module formalizes the action-twisted commutator form of `\label{rem:star-mult commut}`,
Section 3.1 (definitions of internal precrossed and crossed modules), and the semi-abelian
characterizations in Section 3.3 (`\label{thm:charact precross mod}`, the
Peiffer--star-multiplicativity equivalence of `\label{thm:charact cross mod}`, and
`\label{rem:Peiffer graph}`) of Bo Shan Deval and Tim Van der Linden, *Twisted Commutators and
Internal Crossed Modules* (`arXiv:2311.07489v1`).

## Main declarations
- `Papers.arxiv_2311_07489.starAction`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_actionCommute`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_actionCommutator_eq_bot`: internal
  action associated to `starSplitExtOver G` and twisted-commutator characterization of
  star-multiplicativity.
- `Papers.arxiv_2311_07489.IsInternalPrecrossedModule`,
  `Papers.arxiv_2311_07489.precrossedCodomain`,
  `Papers.arxiv_2311_07489.precrossedReflGraph`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule`: internal precrossed and crossed modules on
  canonical `BFlatActionObj` and `InternalReflGraph` carriers.
- `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_actionCommute`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_actionCommutator_eq_bot`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_isActionEquivariant`: Precrossed Module
  Condition `[∂, 𝟙 B]_ξ = ⊥`.
- `Papers.arxiv_2311_07489.actionCommute_conjAction_iff_peiffer_eq`,
  `Papers.arxiv_2311_07489.actionCommutator_conjAction_eq_bot_iff_peiffer_eq`: equivalence
  between the Peiffer commutator condition `[k, ∂ ≫ e]_{conjAction X} = ⊥` and the Peiffer action
  identity `(∂ ♭ 𝟙 X) ≫ ξ = conjAction X`.
- `Papers.arxiv_2311_07489.actionCommute_conjAction_iff_isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.actionCommutator_conjAction_eq_bot_iff_isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule.actionCommutator_conjAction_eq_bot`:
  equivalence between the Peiffer Condition and star-multiplicativity of `precrossedReflGraph`, and
  unconditional necessity of the Peiffer Condition for internal crossed modules.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- `\label{rem:star-mult commut}` (action form, L979--984) ↔
  `Papers.arxiv_2311_07489.starAction`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_actionCommute`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_actionCommutator_eq_bot`
- `\label{def:internal precrossed module}`, Section 3.1 (L770--789) ↔
  `Papers.arxiv_2311_07489.IsInternalPrecrossedModule`,
  `Papers.arxiv_2311_07489.precrossedCodomain`,
  `Papers.arxiv_2311_07489.precrossedReflGraph`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule`
- `\label{thm:charact precross mod}` ↔
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_actionCommute`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_actionCommutator_eq_bot`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_isActionEquivariant`
- `\label{thm:charact cross mod}` (star-multiplicativity equivalence & forward implication) ↔
  `Papers.arxiv_2311_07489.actionCommute_conjAction_iff_isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.actionCommutator_conjAction_eq_bot_iff_isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule.actionCommutator_conjAction_eq_bot`
- `\label{rem:Peiffer graph}` ↔
  `Papers.arxiv_2311_07489.actionCommute_conjAction_iff_peiffer_eq`,
  `Papers.arxiv_2311_07489.actionCommutator_conjAction_eq_bot_iff_peiffer_eq`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc equalizer.lift_ι equalizer.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

section StarMultiplicativeTwistedCommutator
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C] [HasKernels C]
  [HasBinaryCoproducts C]

/-- The canonical internal action of `kernel G.d` on itself induced by `starSplitExtOver G`. -/
noncomputable def starAction (G : InternalReflGraph C) :
    BFlatActionObj (kernel G.d) (kernel G.d) :=
  BFlatActionObj.ofSplitExtOverCat (starSplitExtOver G)

/-- Definitional unfolding of `starAction`. -/
lemma starAction_def (G : InternalReflGraph C) :
    starAction G = BFlatActionObj.ofSplitExtOverCat (starSplitExtOver G) := by rfl

/-- `starSplitExtOver G` induces `starAction G`. -/
@[simp]
lemma ofSplitExtOverCat_starSplitExtOver (G : InternalReflGraph C) :
    BFlatActionObj.ofSplitExtOverCat (starSplitExtOver G) = starAction G := by rfl

/-- In a semi-abelian category, an internal reflexive graph `G` is star-multiplicative if and only
if `𝟙 (kernel G.d)` commutes with itself relatively to `starAction G`. -/
theorem isStarMultiplicativeGraph_iff_actionCommute (hC : IsSemiAbelian C)
    (G : InternalReflGraph C)
    [HasCoequalizer (bFlatκ (kernel G.d) (kernel G.d)) ((starAction G).ξ ≫ coprod.inr)] :
    IsStarMultiplicativeGraph G ↔
      ActionCommute (starAction G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) := by
  rw [isStarMultiplicativeGraph_iff_relCommute,
    actionCommute_iff_relCommute_of_splitExt hC (starAction G) (starSplitExtOver G)
      (ofSplitExtOverCat_starSplitExtOver G)]
  rfl

end StarMultiplicativeTwistedCommutator

section StarMultiplicativeTwistedCommutatorRegular
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] [Regular C]
  [HasBinaryCoproducts C]

/-- In a semi-abelian category, an internal reflexive graph `G` is star-multiplicative if and only
if the twisted commutator `actionCommutator (starAction G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d))`
vanishes. -/
theorem isStarMultiplicativeGraph_iff_actionCommutator_eq_bot
    (hC : IsSemiAbelian C) (G : InternalReflGraph C)
    [HasCoequalizer (bFlatκ (kernel G.d) (kernel G.d)) ((starAction G).ξ ≫ coprod.inr)] :
    IsStarMultiplicativeGraph G ↔
      actionCommutator (starAction G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) = ⊥ := by
  rw [isStarMultiplicativeGraph_iff_actionCommute hC G,
    actionCommute_iff_actionCommutator_eq_bot hC (starAction G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d))]

end StarMultiplicativeTwistedCommutatorRegular

section Definitions
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- A pair `(∂, ξ)` consisting of a morphism `∂ : X ⟶ B` and an internal action
`ξ : BFlatActionObj B X` is an **internal precrossed module** if there exists a codomain morphism
`c : semidirectObj ξ ⟶ B` satisfying `semidirectSec ξ ≫ c = 𝟙 B` and `semidirectKer ξ ≫ c = ∂`. -/
def IsInternalPrecrossedModule {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) : Prop :=
  ∃ c : semidirectObj ξ ⟶ B, semidirectSec ξ ≫ c = 𝟙 B ∧ semidirectKer ξ ≫ c = del

/-- Definitional characterization of `IsInternalPrecrossedModule`. -/
@[simp, grind =]
lemma isInternalPrecrossedModule_iff {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔
      ∃ c : semidirectObj ξ ⟶ B, semidirectSec ξ ≫ c = 𝟙 B ∧ semidirectKer ξ ≫ c = del := Iff.rfl

/-- Characterization of `IsInternalPrecrossedModule ξ del` using any split extension
`E : SplitExtOverCat B X` inducing `ξ` in a semi-abelian category. -/
theorem isInternalPrecrossedModule_iff_of_splitExt (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔ ∃ c : E.A ⟶ B, E.β ≫ c = 𝟙 B ∧ E.k ≫ c = del := by
  let e := semidirectIsoOfSplitExt hC ξ E hE
  have hk : semidirectKer ξ ≫ e.hom = E.k := semidirectKer_isoOfSplitExt_hom hC ξ E hE
  have hs : semidirectSec ξ ≫ e.hom = E.β := semidirectSec_isoOfSplitExt_hom hC ξ E hE
  rw [isInternalPrecrossedModule_iff]
  refine ⟨fun ⟨c, hcs, hck⟩ ↦ ⟨e.inv ≫ c, ?_, ?_⟩, fun ⟨c, hcs, hck⟩ ↦ ⟨e.hom ≫ c, ?_, ?_⟩⟩
  · rw [← hs, assoc, e.hom_inv_id_assoc, hcs]
  · rw [← hk, assoc, e.hom_inv_id_assoc, hck]
  · rw [← assoc, hs, hcs]
  · rw [← assoc, hk, hck]

/-- Uniqueness of the codomain morphism `c : semidirectObj ξ ⟶ B` of an internal precrossed module:
any two morphisms agreeing with `𝟙 B` on `semidirectSec ξ` and `del` on `semidirectKer ξ` are equal,
since `coprod.desc (semidirectSec ξ) (semidirectKer ξ) = semidirectQuot ξ` is an epimorphism. -/
theorem IsInternalPrecrossedModule.codomain_unique {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    {c₁ c₂ : semidirectObj ξ ⟶ B}
    (hs₁ : semidirectSec ξ ≫ c₁ = 𝟙 B) (hk₁ : semidirectKer ξ ≫ c₁ = del)
    (hs₂ : semidirectSec ξ ≫ c₂ = 𝟙 B) (hk₂ : semidirectKer ξ ≫ c₂ = del) : c₁ = c₂ := by
  refine coequalizer.hom_ext ?_
  rw [← semidirectQuot_def, ← coprod_desc_semidirectSec_ker ξ]
  exact coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, hs₁, coprod.inl_desc_assoc, hs₂])
    (by rw [coprod.inr_desc_assoc, hk₁, coprod.inr_desc_assoc, hk₂])

/-- The unique codomain morphism `c : semidirectObj ξ ⟶ B` associated to an internal precrossed
module `hP : IsInternalPrecrossedModule ξ del`. -/
noncomputable def precrossedCodomain {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) : semidirectObj ξ ⟶ B :=
  hP.choose

@[reassoc (attr := simp)]
lemma semidirectSec_precrossedCodomain {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    semidirectSec ξ ≫ precrossedCodomain hP = 𝟙 B :=
  hP.choose_spec.1

@[reassoc (attr := simp)]
lemma semidirectKer_precrossedCodomain {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    semidirectKer ξ ≫ precrossedCodomain hP = del :=
  hP.choose_spec.2

@[reassoc (attr := simp)]
lemma semidirectQuot_precrossedCodomain {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    semidirectQuot ξ ≫ precrossedCodomain hP = coprod.desc (𝟙 B) del := by
  rw [← coprod_desc_semidirectSec_ker ξ]
  exact coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, semidirectSec_precrossedCodomain, coprod.inl_desc])
    (by rw [coprod.inr_desc_assoc, semidirectKer_precrossedCodomain, coprod.inr_desc])

/-- The internal reflexive graph `(semidirectObj ξ, B, semidirectProj ξ, precrossedCodomain hP,
semidirectSec ξ)` associated to an internal precrossed module `hP`. -/
noncomputable abbrev precrossedReflGraph {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) : InternalReflGraph C where
  G₁ := semidirectObj ξ
  G₀ := B
  d := semidirectProj ξ
  c := precrossedCodomain hP
  e := semidirectSec ξ
  ed := semidirectSec_proj ξ
  ec := semidirectSec_precrossedCodomain hP

lemma precrossedReflGraph_d {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    (precrossedReflGraph hP).d = semidirectProj ξ := rfl

lemma precrossedReflGraph_c {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    (precrossedReflGraph hP).c = precrossedCodomain hP := rfl

lemma precrossedReflGraph_e {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hP : IsInternalPrecrossedModule ξ del) :
    (precrossedReflGraph hP).e = semidirectSec ξ := rfl

/-- An internal precrossed module `(del, ξ)` is an **internal crossed module** if its associated
internal reflexive graph `precrossedReflGraph hP` admits an internal groupoid structure. -/
def IsInternalCrossedModule [HasPullbacks C] {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) : Prop :=
  ∃ hP : IsInternalPrecrossedModule ξ del, (precrossedReflGraph hP).IsInternalGroupoid

/-- Definitional characterization of `IsInternalCrossedModule`. -/
@[simp, grind =]
lemma isInternalCrossedModule_iff [HasPullbacks C] {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalCrossedModule ξ del ↔
      ∃ hP : IsInternalPrecrossedModule ξ del, (precrossedReflGraph hP).IsInternalGroupoid :=
  Iff.rfl

/-- Every internal crossed module is an internal precrossed module. -/
lemma IsInternalCrossedModule.isInternalPrecrossedModule [HasPullbacks C] {B X : C}
    {ξ : BFlatActionObj B X} [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B}
    (hX : IsInternalCrossedModule ξ del) : IsInternalPrecrossedModule ξ del :=
  hX.1

end Definitions

section CrossedModuleMultiplicative
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteLimits C]
  [HasBinaryCoproducts C]

/-- In a finitely complete Bourn-protomodular category, an internal precrossed module `(del, ξ)` is
an internal crossed module if and only if `precrossedReflGraph hP` is multiplicative. -/
theorem isInternalCrossedModule_iff_isMultiplicativeGraph
    (hB : IsBournProtomodular C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalCrossedModule ξ del ↔
      ∃ hP : IsInternalPrecrossedModule ξ del, IsMultiplicativeGraph (precrossedReflGraph hP) := by
  rw [isInternalCrossedModule_iff]
  exact exists_congr fun hP ↦
    isInternalGroupoid_iff_isMultiplicativeGraph hB (precrossedReflGraph hP)

end CrossedModuleMultiplicative

section PrecrossedAndPeifferCharacterizations
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- `IsInternalPrecrossedModule ξ del` is equivalent to `ActionCommute ξ del (𝟙 B)` (existence of a
cooperator `φ : semidirectObj ξ ⟶ B` with `k ≫ φ = del` and `e ≫ φ = 𝟙 B`). -/
theorem isInternalPrecrossedModule_iff_actionCommute {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔ ActionCommute ξ del (𝟙 B) := by
  rw [isInternalPrecrossedModule_iff, actionCommute_iff, relCommute_iff]
  exact exists_congr fun _ ↦ and_comm

/-- Equivariance reformulation of `IsInternalPrecrossedModule`: in a semi-abelian category,
`(del, ξ)` is an internal precrossed module if and only if `(del, 𝟙 B)` is equivariant with respect
to `ξ` and `conjAction B`, i.e., `bFlatMap B del ≫ (conjAction B).ξ = ξ.ξ ≫ del`. -/
theorem isInternalPrecrossedModule_iff_isActionEquivariant [HasBinaryProducts C]
    (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔ IsActionEquivariant ξ (conjAction B) del (𝟙 B) := by
  rw [isInternalPrecrossedModule_iff_actionCommute,
    actionCommute_iff_isActionEquivariant_conjAction hC ξ del (𝟙 B)]

/-- **Peiffer Graph / Action Identity Equivalence**: in a semi-abelian category, the Peiffer
commutativity condition `ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)` is
equivalent to the Peiffer square `bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ`. -/
theorem actionCommute_conjAction_iff_peiffer_eq [HasBinaryProducts C] (hC : IsSemiAbelian C)
    {B X : C} (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)] (del : X ⟶ B) :
    ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) ↔
      bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ := by
  have hiff := isActionEquivariant_iff_actionCommute_semidirect hC (conjAction X) ξ (𝟙 X) del
  rw [id_comp, isActionEquivariant_iff, comp_id] at hiff
  exact hiff.symm

end PrecrossedAndPeifferCharacterizations

section PrecrossedAndPeifferFiniteLimits
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasFiniteLimits C]
  [HasBinaryCoproducts C]

/-- **Peiffer Characterization of Star-Multiplicativity**: in a semi-abelian category, an internal
precrossed module `hP : IsInternalPrecrossedModule ξ del` satisfies the Peiffer Condition
`ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)` if and only if its
associated internal reflexive graph `precrossedReflGraph hP` is star-multiplicative. -/
theorem actionCommute_conjAction_iff_isStarMultiplicativeGraph
    (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hP : IsInternalPrecrossedModule ξ del) :
    ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) ↔
      IsStarMultiplicativeGraph (precrossedReflGraph hP) := by
  have := hC.hasZeroObject
  let G := precrossedReflGraph hP
  let E := semidirectSplitExt hC ξ
  let hk : IsLimit (KernelFork.ofι (semidirectKer ξ) (f := G.d) (semidirectKer_proj ξ)) :=
    E.isKernel
  have hk_c : semidirectKer ξ ≫ G.c = del := semidirectKer_precrossedCodomain hP
  rw [actionCommute_iff_relCommute_of_splitExt hC (conjAction X) (conjSplitExt X)
      (ofSplitExtOverCat_conjSplitExt X),
    relCommute_iff, isStarMultiplicativeGraph_iff_of_isKernel G hk]
  change (∃ φ : X ⨯ X ⟶ semidirectObj ξ,
      Limits.prod.lift (𝟙 X) 0 ≫ φ = semidirectKer ξ ∧
      Limits.prod.lift (𝟙 X) (𝟙 X) ≫ φ = del ≫ semidirectSec ξ) ↔ _
  refine ⟨fun ⟨φ, hφk, hφs⟩ ↦ ?_, fun ⟨ζ, hζL, hζR⟩ ↦ ?_⟩
  · have hφ_d : φ ≫ G.d = Limits.prod.snd ≫ (semidirectKer ξ ≫ G.c) := by
      refine (conjSplitExt X).toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular
        hC.isProtomodular ?_ ?_
      · change Limits.prod.lift (𝟙 X) 0 ≫ φ ≫ semidirectProj ξ =
          Limits.prod.lift (𝟙 X) 0 ≫ Limits.prod.snd ≫ (semidirectKer ξ ≫ G.c)
        rw [← assoc, hφk, semidirectKer_proj, Limits.prod.lift_snd_assoc, zero_comp]
      · change Limits.prod.lift (𝟙 X) (𝟙 X) ≫ φ ≫ semidirectProj ξ =
          Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.snd ≫ (semidirectKer ξ ≫ G.c)
        rw [← assoc, hφs, assoc, semidirectSec_proj, comp_id, Limits.prod.lift_snd_assoc, id_comp,
          hk_c]
    let homExt : (conjSplitExt X).toSplitExtCat ⟶ E.toSplitExtCat :=
      { θ := φ
        g := semidirectKer ξ ≫ G.c
        comm_k := hφk
        comm_α := hφ_d
        comm_β := by
          change (semidirectKer ξ ≫ G.c) ≫ semidirectSec ξ = Limits.prod.lift (𝟙 X) (𝟙 X) ≫ φ
          rw [hk_c, hφs] }
    have hpb : IsPullback φ Limits.prod.snd G.d (semidirectKer ξ ≫ G.c) :=
      SplitExtCat.Hom.isPullback_of_isProtomodular hC.isProtomodular homExt
    let ψ : pullback G.d (semidirectKer ξ ≫ G.c) ⟶ X ⨯ X :=
      hpb.lift (pullback.fst G.d (semidirectKer ξ ≫ G.c))
        (pullback.snd G.d (semidirectKer ξ ≫ G.c)) pullback.condition
    have hInl_ψ :
        pullback.lift (semidirectKer ξ) 0 (by simp [G]) ≫ ψ = Limits.prod.lift (𝟙 X) 0 :=
      hpb.hom_ext
        (by rw [assoc, hpb.lift_fst, pullback.lift_fst, hφk])
        (by rw [assoc, hpb.lift_snd, pullback.lift_snd, Limits.prod.lift_snd])
    have hInr_ψ :
        pullback.lift ((semidirectKer ξ ≫ G.c) ≫ G.e) (𝟙 X) (by simp [G]) ≫ ψ =
          Limits.prod.lift (𝟙 X) (𝟙 X) :=
      hpb.hom_ext
        (by rw [assoc, hpb.lift_fst, pullback.lift_fst, hk_c, ← hφs])
        (by rw [assoc, hpb.lift_snd, pullback.lift_snd, Limits.prod.lift_snd])
    refine ⟨ψ ≫ Limits.prod.fst, ?_, ?_⟩
    · rw [← assoc, hInl_ψ, Limits.prod.lift_fst]
    · rw [← assoc, hInr_ψ, Limits.prod.lift_fst]
  · let inlP : X ⟶ pullback G.d (semidirectKer ξ ≫ G.c) :=
      pullback.lift (semidirectKer ξ) 0 (by simp [G])
    let inrP : X ⟶ pullback G.d (semidirectKer ξ ≫ G.c) :=
      pullback.lift ((semidirectKer ξ ≫ G.c) ≫ G.e) (𝟙 X) (by simp [G])
    let PExt : SplitExtOverCat X X :=
      { A := pullback G.d (semidirectKer ξ ≫ G.c)
        k := inlP
        α := pullback.snd G.d (semidirectKer ξ ≫ G.c)
        β := inrP
        w := pullback.lift_snd _ _ _
        isKernel := KernelFork.IsLimit.ofι inlP (pullback.lift_snd _ _ _)
          (fun {_} u hu ↦ E.toSplitExtCat.lift (u ≫ pullback.fst G.d (semidirectKer ξ ≫ G.c))
            (by change (u ≫ pullback.fst G.d (semidirectKer ξ ≫ G.c)) ≫ G.d = 0
                rw [assoc, pullback.condition, ← assoc, hu, zero_comp]))
          (fun {_} u hu ↦ pullback.hom_ext
            (by dsimp [inlP]
                rw [assoc, pullback.lift_fst]
                exact E.toSplitExtCat.lift_k _ _)
            (by dsimp [inlP]; rw [assoc, pullback.lift_snd, comp_zero, hu]))
          (fun {_} _ _ m hm ↦ E.toSplitExtCat.hom_ext_k (by
            have hm1 := hm =≫ pullback.fst G.d (semidirectKer ξ ≫ G.c)
            dsimp [inlP] at hm1
            rw [assoc, pullback.lift_fst] at hm1
            exact hm1.trans (E.toSplitExtCat.lift_k _ _).symm))
        sec := pullback.lift_snd _ _ _ }
    let θ : PExt ⟶ conjSplitExt X :=
      { θ := Limits.prod.lift ζ (pullback.snd G.d (semidirectKer ξ ≫ G.c))
        comm_k := Limits.prod.hom_ext
          (by change (inlP ≫ _) ≫ Limits.prod.fst = Limits.prod.lift (𝟙 X) 0 ≫ Limits.prod.fst
              rw [assoc, Limits.prod.lift_fst, hζL, Limits.prod.lift_fst])
          (by change (inlP ≫ _) ≫ Limits.prod.snd = Limits.prod.lift (𝟙 X) 0 ≫ Limits.prod.snd
              rw [assoc, Limits.prod.lift_snd, pullback.lift_snd, Limits.prod.lift_snd])
        comm_α := Limits.prod.lift_snd _ _
        comm_β := Limits.prod.hom_ext
          (by change (inrP ≫ _) ≫ Limits.prod.fst = Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.fst
              rw [assoc, Limits.prod.lift_fst, hζR, Limits.prod.lift_fst])
          (by change (inrP ≫ _) ≫ Limits.prod.snd = Limits.prod.lift (𝟙 X) (𝟙 X) ≫ Limits.prod.snd
              rw [assoc, Limits.prod.lift_snd, pullback.lift_snd, Limits.prod.lift_snd]) }
    have : IsIso θ := SplitExtOverCat.isIso_of_isProtomodular hC.isProtomodular θ
    let θInv : conjSplitExt X ⟶ PExt := inv θ
    have hθ_inv : θ.θ ≫ θInv.θ = 𝟙 PExt.A := congrArg SplitExtOverCat.Hom.θ (IsIso.hom_inv_id θ)
    have hk_inv : (conjSplitExt X).k ≫ θInv.θ = inlP := by
      rw [← θ.comm_k, assoc, hθ_inv, comp_id]
    have hs_inv : (conjSplitExt X).β ≫ θInv.θ = inrP := by
      rw [← θ.comm_β, assoc, hθ_inv, comp_id]
    refine ⟨θInv.θ ≫ pullback.fst G.d (semidirectKer ξ ≫ G.c), ?_, ?_⟩
    · change (conjSplitExt X).k ≫ θInv.θ ≫ pullback.fst G.d (semidirectKer ξ ≫ G.c) = _
      rw [← assoc, hk_inv]; exact pullback.lift_fst _ _ _
    · change (conjSplitExt X).β ≫ θInv.θ ≫ pullback.fst G.d (semidirectKer ξ ≫ G.c) = _
      rw [← assoc, hs_inv, pullback.lift_fst, hk_c]

/-- In **every** semi-abelian category (without assuming `SmithIsHuq`), every internal crossed
module `(del, ξ)` satisfies
`ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)`. -/
theorem IsInternalCrossedModule.actionCommute_conjAction (hC : IsSemiAbelian C)
    {B X : C} {ξ : BFlatActionObj B X} [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hX : IsInternalCrossedModule ξ del) :
    ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) := by
  have := hC.hasZeroObject
  obtain ⟨hP, hGpd⟩ := hX
  have hMult : IsMultiplicativeGraph (precrossedReflGraph hP) :=
    (isInternalGroupoid_iff_isMultiplicativeGraph hC.isProtomodular.isBournProtomodular
      (precrossedReflGraph hP)).mp hGpd
  exact (actionCommute_conjAction_iff_isStarMultiplicativeGraph hC hP).mpr
    (hMult.isStarMultiplicativeGraph hC.isProtomodular)

end PrecrossedAndPeifferFiniteLimits

section PrecrossedAndPeifferRegular
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C] [Regular C]
  [HasBinaryCoproducts C]

/-- **Twisted Commutator Characterization of Internal Precrossed Modules**: in a semi-abelian
category, a pair `(del, ξ)` is an internal precrossed module if and only if it satisfies the
**Precrossed Module Condition `(PCM)`**, namely `actionCommutator ξ del (𝟙 B) = ⊥`. -/
theorem isInternalPrecrossedModule_iff_actionCommutator_eq_bot
    (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔ actionCommutator ξ del (𝟙 B) = ⊥ := by
  rw [isInternalPrecrossedModule_iff_actionCommute,
    actionCommute_iff_actionCommutator_eq_bot hC ξ del (𝟙 B)]

/-- Subobject commutator form of `actionCommute_conjAction_iff_peiffer_eq`:
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥` holds if and only if
`bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ`. -/
theorem actionCommutator_conjAction_eq_bot_iff_peiffer_eq
    (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)] (del : X ⟶ B) :
    actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ ↔
      bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ := by
  rw [← actionCommute_iff_actionCommutator_eq_bot hC (conjAction X),
    actionCommute_conjAction_iff_peiffer_eq hC ξ del]

/-- Subobject commutator form of `actionCommute_conjAction_iff_isStarMultiplicativeGraph`: an
internal precrossed module `hP` satisfies the Peiffer Condition
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥` if and only if
`precrossedReflGraph hP` is star-multiplicative. -/
theorem actionCommutator_conjAction_eq_bot_iff_isStarMultiplicativeGraph
    (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hP : IsInternalPrecrossedModule ξ del) :
    actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ ↔
      IsStarMultiplicativeGraph (precrossedReflGraph hP) := by
  rw [← actionCommute_iff_actionCommutator_eq_bot hC (conjAction X),
    actionCommute_conjAction_iff_isStarMultiplicativeGraph hC hP]

/-- Subobject commutator form of `IsInternalCrossedModule.actionCommute_conjAction`: in every
semi-abelian category, every internal crossed module satisfies the Peiffer Condition
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥`. -/
theorem IsInternalCrossedModule.actionCommutator_conjAction_eq_bot
    (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} (hX : IsInternalCrossedModule ξ del) :
    actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ :=
  (actionCommute_iff_actionCommutator_eq_bot hC (conjAction X) (semidirectKer ξ)
    (del ≫ semidirectSec ξ)).mp (hX.actionCommute_conjAction hC)

end PrecrossedAndPeifferRegular

end Papers.arxiv_2311_07489
