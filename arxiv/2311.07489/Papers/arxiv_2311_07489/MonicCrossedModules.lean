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

public import Papers.arxiv_2311_07489.StarMultiplicativeSmithHuq

/-!
# Monic Internal Crossed Modules, Normal Subobjects, and Kernel Centrality

This module formalizes the first part of Section 3.4 ("Two Special Cases of Crossed Modules",
lines 1119--1216) of Bo Shan Deval and Tim Van der Linden, *Twisted Commutators and Internal
Crossed Modules* (`arXiv:2311.07489v1`): the characterization of internal precrossed and crossed
modules with monic boundary `del : X ⟶ B` as normal subobjects equipped with the restricted
conjugation action, together with `\label{lemma:kappa central}` and its subtractor remark showing
that `kernel.ι del` is central for every internal crossed module.

## Main declarations
- `Papers.arxiv_2311_07489.IsConjSubobjectAction`,
  `Papers.arxiv_2311_07489.IsConjSubobjectAction.unique`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_isConjSubobjectAction`,
  `Papers.arxiv_2311_07489.isNormalMono_iff_exists_isConjSubobjectAction`:
  conjugation actions on subobjects and equivalence between normal monomorphisms and internal
  precrossed modules with monic `del`.
- `Papers.arxiv_2311_07489.peiffer_eq_of_isConjSubobjectAction`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_of_isInternalPrecrossedModule_of_mono`,
  `Papers.arxiv_2311_07489.isNormalMono_iff_exists_isInternalCrossedModule`:
  automatic satisfaction of the Peiffer identity and coincidence of internal precrossed modules,
  internal crossed modules, and normal subobjects when `del` is monic (unconditionally in every
  semi-abelian category).
- `Papers.arxiv_2311_07489.huqCooperate_id_iff_hasSubtractor`,
  `Papers.arxiv_2311_07489.huqCooperate_kernel_of_peiffer`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule.huqCooperate_kernel`,
  `Papers.arxiv_2311_07489.huqCooperate_kernel_of_peiffer_via_subtractor`:
  centrality of `kernel.ι del` from the Peiffer Condition (both via restriction to the trivial
  action and via the subtractor characterization of central morphisms).

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- Section 3.4, Monic `del` (`\label{diagr:conj action}`, L1123--1160) ↔
  `Papers.arxiv_2311_07489.IsConjSubobjectAction`,
  `Papers.arxiv_2311_07489.IsConjSubobjectAction.unique`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_iff_isConjSubobjectAction`,
  `Papers.arxiv_2311_07489.isNormalMono_iff_exists_isConjSubobjectAction`,
  `Papers.arxiv_2311_07489.peiffer_eq_of_isConjSubobjectAction`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_of_isInternalPrecrossedModule_of_mono`,
  `Papers.arxiv_2311_07489.isInternalCrossedModule_iff_isInternalPrecrossedModule_of_mono`,
  `Papers.arxiv_2311_07489.isNormalMono_iff_exists_isInternalPrecrossedModule`,
  `Papers.arxiv_2311_07489.isNormalMono_iff_exists_isInternalCrossedModule`
- `\label{lemma:kappa central}` and Remark (L1174--1216) ↔
  `Papers.arxiv_2311_07489.huqCooperate_id_iff_hasSubtractor`,
  `Papers.arxiv_2311_07489.huqCooperate_kernel_of_peiffer`,
  `Papers.arxiv_2311_07489.IsInternalCrossedModule.huqCooperate_kernel`,
  `Papers.arxiv_2311_07489.huqCooperate_kernel_of_peiffer_via_subtractor`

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

section ConjugationNaturality
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]
  [HasBinaryCoproducts C] [HasKernels C]

/-- Naturality of conjugation actions: `(f ♭ f) ≫ (conjAction Y).ξ = (conjAction X).ξ ≫ f` for
every morphism `f : X ⟶ Y`. -/
@[reassoc]
lemma bFlatBimap_conjAction {X Y : C} (f : X ⟶ Y) :
    bFlatBimap f f ≫ (conjAction Y).ξ = (conjAction X).ξ ≫ f := by
  rw [conjAction_ξ, conjAction_ξ, bFlatBimap_bFlatκ_assoc, assoc]
  exact congrArg (bFlatκ X X ≫ ·) (coprod.hom_ext (by simp) (by simp))

/-- Every morphism `f : X ⟶ Y` is equivariant with respect to `conjAction X` and `conjAction Y`. -/
lemma isActionEquivariant_conjAction {X Y : C} (f : X ⟶ Y) :
    IsActionEquivariant (conjAction X) (conjAction Y) f f :=
  (isActionEquivariant_iff _ _ _ _).mpr (bFlatBimap_conjAction f)

end ConjugationNaturality

section ConjSubobjectAction
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]
  [HasBinaryCoproducts C] [HasKernels C]

/-- An internal action `ξ : BFlatActionObj B X` restricts the conjugation action `conjAction B`
along `del : X ⟶ B` if `bFlatMap B del ≫ (conjAction B).ξ = ξ.ξ ≫ del`. -/
def IsConjSubobjectAction {B X : C} (ξ : BFlatActionObj B X) (del : X ⟶ B) : Prop :=
  bFlatMap B del ≫ (conjAction B).ξ = ξ.ξ ≫ del

/-- Definitional characterization of `IsConjSubobjectAction`. -/
@[simp, grind =]
lemma isConjSubobjectAction_iff {B X : C} (ξ : BFlatActionObj B X) (del : X ⟶ B) :
    IsConjSubobjectAction ξ del ↔ bFlatMap B del ≫ (conjAction B).ξ = ξ.ξ ≫ del := Iff.rfl

/-- `IsConjSubobjectAction ξ del` is equivalent to `IsActionEquivariant ξ (conjAction B) del (𝟙 B)`.
-/
lemma isConjSubobjectAction_iff_isActionEquivariant {B X : C} (ξ : BFlatActionObj B X)
    (del : X ⟶ B) :
    IsConjSubobjectAction ξ del ↔ IsActionEquivariant ξ (conjAction B) del (𝟙 B) := by
  rw [isConjSubobjectAction_iff, isActionEquivariant_iff, bFlatBimap_id_left]

/-- When `del : X ⟶ B` is a monomorphism, at most one internal action `ξ : BFlatActionObj B X`
restricts `conjAction B` along `del`. -/
theorem IsConjSubobjectAction.unique {B X : C} {del : X ⟶ B} [Mono del]
    {ξ₁ ξ₂ : BFlatActionObj B X} (h₁ : IsConjSubobjectAction ξ₁ del)
    (h₂ : IsConjSubobjectAction ξ₂ del) : ξ₁ = ξ₂ := by
  ext
  exact (cancel_mono del).mp (h₁.symm.trans h₂)

/-- In a semi-abelian category, `(del, ξ)` is an internal precrossed module if and only if `ξ`
satisfies `IsConjSubobjectAction ξ del`. -/
theorem isInternalPrecrossedModule_iff_isConjSubobjectAction (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) :
    IsInternalPrecrossedModule ξ del ↔ IsConjSubobjectAction ξ del := by
  rw [isInternalPrecrossedModule_iff_isActionEquivariant hC ξ del,
    isConjSubobjectAction_iff_isActionEquivariant]

/-- Every normal monomorphism `del : X ⟶ B` in a semi-abelian category admits a conjugation action
`ξ : BFlatActionObj B X` satisfying `IsConjSubobjectAction ξ del`. -/
theorem exists_isConjSubobjectAction_of_isNormalMono (hC : IsSemiAbelian C) {B X : C}
    {del : X ⟶ B} (hN : IsNormalMono del) :
    ∃ ξ : BFlatActionObj B X, IsConjSubobjectAction ξ del := by
  let _ := hC.regular
  have : Mono del := hN.mono
  obtain ⟨hcok, hSE⟩ := hN.hasCokernel_and_isShortExact hC.isProtomodular
  let q : B ⟶ @cokernel _ _ _ _ _ del hcok := @cokernel.π _ _ _ _ _ del hcok
  have hzero_bimap : bFlatBimap q (0 : X ⟶ @cokernel _ _ _ _ _ del hcok) = 0 := by
    refine (cancel_mono (bFlatκ _ _)).mp ?_
    rw [bFlatBimap_bFlatκ, zero_comp]
    have hmap : coprod.map q (0 : X ⟶ @cokernel _ _ _ _ _ del hcok) =
        bFlatProj B X ≫ q ≫ coprod.inl :=
      coprod.hom_ext (by simp) (by simp)
    rw [hmap, ← assoc, bFlatκ_bFlatProj, zero_comp]
  have hq_zero : (bFlatMap B del ≫ (conjAction B).ξ) ≫ q = 0 := by
    calc (bFlatMap B del ≫ (conjAction B).ξ) ≫ q
      _ = bFlatBimap (𝟙 B) del ≫ (conjAction B).ξ ≫ q := by rw [bFlatBimap_id_left, assoc]
      _ = bFlatBimap (𝟙 B) del ≫ bFlatBimap q q ≫ (conjAction _).ξ := by
            rw [bFlatBimap_conjAction q]
      _ = bFlatBimap (𝟙 B ≫ q) (del ≫ q) ≫ (conjAction _).ξ := by rw [← bFlatBimap_comp_assoc]
      _ = bFlatBimap q 0 ≫ (conjAction _).ξ := by rw [id_comp, hSE.w]
      _ = 0 := by rw [hzero_bimap, zero_comp]
  let ξ₀ : bFlatObj B X ⟶ X := (KernelFork.IsLimit.lift' hSE.isLimitKernelFork _ hq_zero).1
  have hξ₀ : ξ₀ ≫ del = bFlatMap B del ≫ (conjAction B).ξ :=
    (KernelFork.IsLimit.lift' hSE.isLimitKernelFork _ hq_zero).2
  have hη_map : bFlatη B X ≫ bFlatMap B del = del ≫ bFlatη B B :=
    (cancel_mono (bFlatκ B B)).mp (by simp)
  have hμ_map : bFlatμ B X ≫ bFlatMap B del = bFlatMap B (bFlatMap B del) ≫ bFlatμ B B :=
    (cancel_mono (bFlatκ B B)).mp (by
      rw [assoc, bFlatMap_bFlatκ, bFlatμ_bFlatκ_assoc, assoc, bFlatμ_bFlatκ, bFlatMap_bFlatκ_assoc]
      exact congrArg (bFlatκ B (bFlatObj B X) ≫ ·) (coprod.hom_ext (by simp) (by simp)))
  have hunit : bFlatη B X ≫ ξ₀ = 𝟙 X :=
    (cancel_mono del).mp (by
      rw [assoc, hξ₀, ← assoc, hη_map, assoc, (conjAction B).unit, comp_id, id_comp])
  have hassoc : bFlatμ B X ≫ ξ₀ = bFlatMap B ξ₀ ≫ ξ₀ :=
    (cancel_mono del).mp (by
      have hm1 : bFlatMap B (bFlatMap B del) ≫ bFlatMap B (conjAction B).ξ =
          bFlatMap B (bFlatMap B del ≫ (conjAction B).ξ) :=
        ((bFlatMonad B).map_comp _ _).symm
      have hm2 : bFlatMap B (ξ₀ ≫ del) = bFlatMap B ξ₀ ≫ bFlatMap B del :=
        (bFlatMonad B).map_comp _ _
      rw [assoc, hξ₀, ← assoc, hμ_map, assoc, (conjAction B).assoc, ← assoc, hm1, ← hξ₀, hm2,
        assoc, ← hξ₀, assoc])
  exact ⟨⟨ξ₀, hunit, hassoc⟩, hξ₀.symm⟩

/-- **Automatic Peiffer Identity for Monic `del`**: if `del : X ⟶ B` is a monomorphism and
`IsConjSubobjectAction ξ del`, then `bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ`. -/
theorem peiffer_eq_of_isConjSubobjectAction {B X : C} {ξ : BFlatActionObj B X} {del : X ⟶ B}
    [Mono del] (h : IsConjSubobjectAction ξ del) :
    bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ :=
  (cancel_mono del).mp <| by
    calc (bFlatBimap del (𝟙 X) ≫ ξ.ξ) ≫ del
      _ = bFlatBimap del (𝟙 X) ≫ bFlatBimap (𝟙 B) del ≫ (conjAction B).ξ := by
            rw [assoc, ← h, bFlatBimap_id_left]
      _ = bFlatBimap del del ≫ (conjAction B).ξ := by rw [← bFlatBimap_comp_assoc, comp_id, id_comp]
      _ = (conjAction X).ξ ≫ del := bFlatBimap_conjAction del

end ConjSubobjectAction

section MonicBoundary
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C]

/-- For any internal precrossed module `hP : IsInternalPrecrossedModule ξ del` with monic `del` in
a semi-abelian category, the associated reflexive graph `precrossedReflGraph hP` is an internal
equivalence relation. -/
lemma isInternalEqRel_precrossedReflGraph_of_mono [HasFiniteLimits C] (hC : IsSemiAbelian C)
    {B X : C} {ξ : BFlatActionObj B X} [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    {del : X ⟶ B} [Mono del] (hP : IsInternalPrecrossedModule ξ del) :
    IsInternalEqRel (precrossedReflGraph hP).d (precrossedReflGraph hP).c := by
  have := hC.hasZeroObject
  let G := precrossedReflGraph hP
  let E := semidirectSplitExt hC ξ
  have hkc : semidirectKer ξ ≫ G.c = del := semidirectKer_precrossedCodomain hP
  have hmono_kc : Mono (semidirectKer ξ ≫ G.c) := by rwa [hkc]
  have hrel : IsReflexiveRelation G :=
    isReflexiveRelation_of_mono_comp_c hC.isProtomodular E.isKernel hmono_kc
  exact isInternalEqRel_of_reflexive_of_isBournProtomodular
    hC.isProtomodular.isBournProtomodular ((isReflexiveRelation_iff G).mp hrel) G.ed G.ec

/-- In a semi-abelian category, if `del : X ⟶ B` is a monomorphism admitting an internal precrossed
module structure `(del, ξ)`, then `del` is a normal monomorphism. -/
theorem isNormalMono_of_isInternalPrecrossedModule_of_mono [HasKernels C]
    (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B} [Mono del]
    (hP : IsInternalPrecrossedModule ξ del) : IsNormalMono del := by
  let _ := hC.regular
  let G := precrossedReflGraph hP
  let E := semidirectSplitExt hC ξ
  have heqRel : IsInternalEqRel G.d G.c := isInternalEqRel_precrossedReflGraph_of_mono hC hP
  obtain ⟨Q, q, hkp⟩ := hC.isBarrExact.exists_isKernelPair heqRel
  have heff : IsEffectiveEqRel G.d G.c := (isEffectiveEqRel_iff G.d G.c).mpr ⟨Q, q, hkp⟩
  have hnorm_G : IsNormalMono (kernel.ι G.d ≫ G.c) := heff.isNormalMono_kernel_comp
  let nm : NormalMono (kernel.ι G.d ≫ G.c) := hnorm_G.some
  let e : X ≅ kernel G.d := BFlatActionObj.kerIso E
  have hker : e.hom ≫ kernel.ι G.d = semidirectKer ξ := BFlatActionObj.kerIso_hom_ι E
  have he_del : e.hom ≫ (kernel.ι G.d ≫ G.c) = del := by
    rw [← assoc, hker, precrossedReflGraph_c, semidirectKer_precrossedCodomain]
  have hw : del ≫ nm.g = 0 := by rw [← he_del, assoc, nm.w, comp_zero]
  exact ⟨{
    Z := nm.Z
    g := nm.g
    w := hw
    isLimit := KernelFork.IsLimit.ofι del hw
      (fun u hu ↦ (KernelFork.IsLimit.lift' nm.isLimit u hu).1 ≫ e.inv)
      (fun u hu ↦ by
        have hlu : (KernelFork.IsLimit.lift' nm.isLimit u hu).1 ≫ (kernel.ι G.d ≫ G.c) = u :=
          (KernelFork.IsLimit.lift' nm.isLimit u hu).2
        rw [assoc, ← he_del, e.inv_hom_id_assoc, hlu])
      (fun u hu m hm ↦ (cancel_mono del).mp (by
        have hlu : (KernelFork.IsLimit.lift' nm.isLimit u hu).1 ≫ (kernel.ι G.d ≫ G.c) = u :=
          (KernelFork.IsLimit.lift' nm.isLimit u hu).2
        rw [hm, assoc, ← he_del, e.inv_hom_id_assoc, hlu])) }⟩

/-- In a semi-abelian category, a monomorphism `del : X ⟶ B` is normal if and only if it admits a
conjugation subobject action `IsConjSubobjectAction ξ del`. -/
theorem isNormalMono_iff_exists_isConjSubobjectAction [HasBinaryProducts C] [HasKernels C]
    (hC : IsSemiAbelian C) {B X : C} (del : X ⟶ B) [Mono del] :
    IsNormalMono del ↔ ∃ ξ : BFlatActionObj B X, IsConjSubobjectAction ξ del := by
  have := hC.hasCoequalizers
  refine ⟨exists_isConjSubobjectAction_of_isNormalMono hC, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  exact isNormalMono_of_isInternalPrecrossedModule_of_mono hC
    ((isInternalPrecrossedModule_iff_isConjSubobjectAction hC ξ del).mpr hξ)

/-- In a semi-abelian category, every internal precrossed module `(del, ξ)` with `del` monic
automatically satisfies the Peiffer commutator condition
`actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥`. -/
theorem actionCommutator_conjAction_eq_bot_of_isInternalPrecrossedModule_of_mono [HasZeroObject C]
    [Regular C] (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)]
    {del : X ⟶ B} [Mono del] (hP : IsInternalPrecrossedModule ξ del) :
    actionCommutator (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) = ⊥ :=
  (actionCommutator_conjAction_eq_bot_iff_peiffer_eq hC ξ del).mpr
    (peiffer_eq_of_isConjSubobjectAction
      ((isInternalPrecrossedModule_iff_isConjSubobjectAction hC ξ del).mp hP))

/-- **Unconditional Crossed Module Automaticity for Monic `del`**: in **every** semi-abelian
category (without assuming `SmithIsHuq`), every internal precrossed module `(del, ξ)` with `del`
monic is an internal crossed module, because `precrossedReflGraph hP` is a reflexive relation in a
Mal'tsev category, hence transitive and multiplicative. -/
theorem isInternalCrossedModule_of_isInternalPrecrossedModule_of_mono [HasFiniteLimits C]
    (hC : IsSemiAbelian C) {B X : C} {ξ : BFlatActionObj B X}
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] {del : X ⟶ B} [Mono del]
    (hP : IsInternalPrecrossedModule ξ del) : IsInternalCrossedModule ξ del := by
  let G := precrossedReflGraph hP
  have heqRel : IsInternalEqRel G.d G.c := isInternalEqRel_precrossedReflGraph_of_mono hC hP
  obtain ⟨m, hm_d, hm_c⟩ :=
    heqRel.trans (pullback.snd G.d G.c) (pullback.fst G.d G.c) pullback.condition.symm
  have hmult : IsMultiplicativeGraph G := by
    rw [isMultiplicativeGraph_iff]
    refine ⟨m, ?_, ?_⟩
    · exact heqRel.hom_ext
        (by rw [assoc, hm_d, multInl_snd_assoc, G.ed, comp_id, id_comp])
        (by rw [assoc, hm_c, multInl_fst_assoc, id_comp])
    · exact heqRel.hom_ext
        (by rw [assoc, hm_d, multInr_snd_assoc, id_comp])
        (by rw [assoc, hm_c, multInr_fst_assoc, G.ec, comp_id, id_comp])
  rw [isInternalCrossedModule_iff_isMultiplicativeGraph hC.isProtomodular.isBournProtomodular]
  exact ⟨hP, hmult⟩

/-- When `del : X ⟶ B` is a monomorphism in a semi-abelian category, internal crossed modules and
internal precrossed modules coincide. -/
theorem isInternalCrossedModule_iff_isInternalPrecrossedModule_of_mono [HasFiniteLimits C]
    (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (del : X ⟶ B) [Mono del] :
    IsInternalCrossedModule ξ del ↔ IsInternalPrecrossedModule ξ del :=
  ⟨IsInternalCrossedModule.isInternalPrecrossedModule,
    isInternalCrossedModule_of_isInternalPrecrossedModule_of_mono hC⟩

/-- In a semi-abelian category, a monomorphism `del : X ⟶ B` is normal if and only if it admits an
internal precrossed module structure. -/
theorem isNormalMono_iff_exists_isInternalPrecrossedModule [HasKernels C] [HasCoequalizers C]
    (hC : IsSemiAbelian C) {B X : C} (del : X ⟶ B) [Mono del] :
    IsNormalMono del ↔ ∃ ξ : BFlatActionObj B X, IsInternalPrecrossedModule ξ del := by
  let _ := hC.regular
  rw [isNormalMono_iff_exists_isConjSubobjectAction hC del]
  exact exists_congr fun ξ ↦ (isInternalPrecrossedModule_iff_isConjSubobjectAction hC ξ del).symm

/-- In a semi-abelian category, a monomorphism `del : X ⟶ B` is normal if and only if it admits an
internal crossed module structure (and such an action `ξ` is unique). -/
theorem isNormalMono_iff_exists_isInternalCrossedModule [HasFiniteLimits C] [HasCoequalizers C]
    (hC : IsSemiAbelian C) {B X : C} (del : X ⟶ B) [Mono del] :
    IsNormalMono del ↔ ∃ ξ : BFlatActionObj B X, IsInternalCrossedModule ξ del := by
  rw [isNormalMono_iff_exists_isInternalPrecrossedModule hC del]
  exact exists_congr fun ξ ↦
    (isInternalCrossedModule_iff_isInternalPrecrossedModule_of_mono hC ξ del).symm

end MonicBoundary

section CentralityOfKernel
variable {C : Type u} [Category.{v} C]

/-- **Subtractor Characterization of Central Morphisms** (`[Sha23]`): in a pointed protomodular
category with binary products, a morphism `f : K ⟶ X` cooperates with `𝟙 X` in the sense of Huq if
and only if `HasSubtractor f`. -/
theorem huqCooperate_id_iff_hasSubtractor [HasZeroMorphisms C] [HasBinaryProducts C]
    (hP : IsProtomodular C) {K X : C} (f : K ⟶ X) :
    HuqCooperate f (𝟙 X) ↔ HasSubtractor f := by
  rw [huqCooperate_iff, hasSubtractor_iff]
  refine ⟨fun ⟨χ, hχL, hχR⟩ ↦ ?_, fun ⟨φ, hφL, hφR⟩ ↦ ?_⟩
  · let swapKX : X ⨯ K ⟶ K ⨯ X := Limits.prod.lift Limits.prod.snd Limits.prod.fst
    let θ₀ : X ⨯ K ⟶ X ⨯ K := Limits.prod.lift (swapKX ≫ χ) Limits.prod.snd
    have hθ_k : Limits.prod.lift (𝟙 X) 0 ≫ θ₀ = Limits.prod.lift (𝟙 X) 0 := by
      have hs : Limits.prod.lift (𝟙 X) 0 ≫ swapKX = Limits.prod.lift 0 (𝟙 X) :=
        Limits.prod.hom_ext (by simp [swapKX]) (by simp [swapKX])
      exact Limits.prod.hom_ext
        (by dsimp only [θ₀]; rw [assoc, Limits.prod.lift_fst, ← assoc, hs, hχR,
              Limits.prod.lift_fst])
        (by dsimp only [θ₀]; simp)
    have hθ_β : Limits.prod.lift 0 (𝟙 K) ≫ θ₀ = Limits.prod.lift f (𝟙 K) := by
      have hs : Limits.prod.lift 0 (𝟙 K) ≫ swapKX = Limits.prod.lift (𝟙 K) 0 :=
        Limits.prod.hom_ext (by simp [swapKX]) (by simp [swapKX])
      exact Limits.prod.hom_ext
        (by dsimp only [θ₀]; rw [assoc, Limits.prod.lift_fst, ← assoc, hs, hχL,
              Limits.prod.lift_fst])
        (by dsimp only [θ₀]; simp)
    let θ : trivSplitExt K X ⟶ subtractorSplitExt f :=
      { θ := θ₀
        comm_k := hθ_k
        comm_α := Limits.prod.lift_snd _ _
        comm_β := hθ_β }
    have : IsIso θ := SplitExtOverCat.isIso_of_isProtomodular hP θ
    let θInv : subtractorSplitExt f ⟶ trivSplitExt K X := inv θ
    have hθ_inv : θ.θ ≫ θInv.θ = 𝟙 (trivSplitExt K X).A :=
      congrArg SplitExtOverCat.Hom.θ (IsIso.hom_inv_id θ)
    have hk_inv : (subtractorSplitExt f).k ≫ θInv.θ = (trivSplitExt K X).k := by
      rw [← θ.comm_k, assoc, hθ_inv, comp_id]
    have hs_inv : (subtractorSplitExt f).β ≫ θInv.θ = (trivSplitExt K X).β := by
      rw [← θ.comm_β, assoc, hθ_inv, comp_id]
    refine ⟨θInv.θ ≫ Limits.prod.fst, ?_, ?_⟩
    · exact (assoc (subtractorSplitExt f).k θInv.θ _).symm.trans
        ((congrArg (· ≫ _) hk_inv).trans (Limits.prod.lift_fst _ _))
    · exact (assoc (subtractorSplitExt f).β θInv.θ _).symm.trans
        ((congrArg (· ≫ _) hs_inv).trans (Limits.prod.lift_fst _ _))
  · let θ'₀ : X ⨯ K ⟶ X ⨯ K := Limits.prod.lift φ Limits.prod.snd
    have hθ'_k : Limits.prod.lift (𝟙 X) 0 ≫ θ'₀ = Limits.prod.lift (𝟙 X) 0 :=
      Limits.prod.hom_ext (by dsimp only [θ'₀]; simp [hφL]) (by dsimp only [θ'₀]; simp)
    have hθ'_β : Limits.prod.lift f (𝟙 K) ≫ θ'₀ = Limits.prod.lift 0 (𝟙 K) :=
      Limits.prod.hom_ext (by dsimp only [θ'₀]; simp [hφR]) (by dsimp only [θ'₀]; simp)
    let θ' : subtractorSplitExt f ⟶ trivSplitExt K X :=
      { θ := θ'₀
        comm_k := hθ'_k
        comm_α := Limits.prod.lift_snd _ _
        comm_β := hθ'_β }
    have : IsIso θ' := SplitExtOverCat.isIso_of_isProtomodular hP θ'
    let θ'Inv : trivSplitExt K X ⟶ subtractorSplitExt f := inv θ'
    have hθ'_inv : θ'.θ ≫ θ'Inv.θ = 𝟙 (subtractorSplitExt f).A :=
      congrArg SplitExtOverCat.Hom.θ (IsIso.hom_inv_id θ')
    have hk_inv : (trivSplitExt K X).k ≫ θ'Inv.θ = (subtractorSplitExt f).k := by
      rw [← θ'.comm_k, assoc, hθ'_inv, comp_id]
    have hs_inv : (trivSplitExt K X).β ≫ θ'Inv.θ = (subtractorSplitExt f).β := by
      rw [← θ'.comm_β, assoc, hθ'_inv, comp_id]
    let swapXK : K ⨯ X ⟶ X ⨯ K := Limits.prod.lift Limits.prod.snd Limits.prod.fst
    refine ⟨swapXK ≫ θ'Inv.θ ≫ Limits.prod.fst, ?_, ?_⟩
    · have hs : Limits.prod.lift (𝟙 K) 0 ≫ swapXK = (trivSplitExt K X).β :=
        Limits.prod.hom_ext (by simp [swapXK]) (by simp [swapXK])
      rw [← assoc _ swapXK, hs]
      exact (assoc (trivSplitExt K X).β θ'Inv.θ _).symm.trans
        ((congrArg (· ≫ _) hs_inv).trans (Limits.prod.lift_fst _ _))
    · have hs : Limits.prod.lift 0 (𝟙 X) ≫ swapXK = (trivSplitExt K X).k :=
        Limits.prod.hom_ext (by simp [swapXK]) (by simp [swapXK])
      rw [← assoc _ swapXK, hs]
      exact (assoc (trivSplitExt K X).k θ'Inv.θ _).symm.trans
        ((congrArg (· ≫ _) hk_inv).trans (Limits.prod.lift_fst _ _))

/-- **Centrality of `kernel.ι del` from the Peiffer Condition**: for any morphism `del : X ⟶ B`
and internal action `ξ : BFlatActionObj B X` in a semi-abelian category (even without `(PCM)`), if
the Peiffer Condition `ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)`
holds, then `HuqCooperate (kernel.ι del) (𝟙 X)` via restriction of `conjAction X` to
`trivAction (kernel del) X`. -/
theorem huqCooperate_kernel_of_peiffer [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasBinaryCoproducts C] [HasKernels C] [HasCoequalizers C] (hC : IsSemiAbelian C)
    {B X : C} (ξ : BFlatActionObj B X) (del : X ⟶ B)
    (hpff : ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)) :
    HuqCooperate (kernel.ι del) (𝟙 X) := by
  have : Mono (semidirectKer ξ) := (semidirectSplitExt hC ξ).toSplitExtCat.mono_k
  let ζ : BFlatActionObj (kernel del) X := (conjAction X).pullbackMap (kernel.ι del)
  have htop : IsActionEquivariant ζ (conjAction X) (𝟙 X) (kernel.ι del) := by
    rw [isActionEquivariant_iff, bFlatBimap_id_right, comp_id]
    rfl
  have hbot : bFlatBimap (del ≫ semidirectSec ξ) (semidirectKer ξ) ≫
      (conjAction (semidirectObj ξ)).ξ = (conjAction X).ξ ≫ semidirectKer ξ :=
    (isActionEquivariant_iff _ _ _ _).mp
      ((actionCommute_iff_isActionEquivariant_conjAction hC (conjAction X) (semidirectKer ξ)
        (del ≫ semidirectSec ξ)).mp hpff)
  have hζ_ker : ζ.ξ ≫ semidirectKer ξ = (trivAction (kernel del) X).ξ ≫ semidirectKer ξ := by
    calc ζ.ξ ≫ semidirectKer ξ
      _ = bFlatBimap (kernel.ι del) (𝟙 X) ≫ (conjAction X).ξ ≫ semidirectKer ξ := by
            rw [bFlatBimap_id_right, ← assoc]; rfl
      _ = bFlatBimap (kernel.ι del) (𝟙 X) ≫
            bFlatBimap (del ≫ semidirectSec ξ) (semidirectKer ξ) ≫
              (conjAction (semidirectObj ξ)).ξ := by rw [hbot]
      _ = bFlatBimap ((kernel.ι del ≫ del) ≫ semidirectSec ξ) (𝟙 X ≫ semidirectKer ξ) ≫
            (conjAction (semidirectObj ξ)).ξ := by rw [← assoc, ← bFlatBimap_comp, assoc]
      _ = bFlatBimap 0 (semidirectKer ξ) ≫ bFlatκ _ _ ≫ coprod.desc (𝟙 _) (𝟙 _) := by
            rw [kernel.condition, zero_comp, id_comp, conjAction_ξ]
      _ = bFlatκ (kernel del) X ≫ coprod.map 0 (semidirectKer ξ) ≫ coprod.desc (𝟙 _) (𝟙 _) := by
            rw [bFlatBimap_bFlatκ_assoc]
      _ = (trivAction (kernel del) X).ξ ≫ semidirectKer ξ := by
            rw [trivAction_ξ, assoc]
            exact congrArg (bFlatκ (kernel del) X ≫ ·) (coprod.hom_ext (by simp) (by simp))
  have hζ_triv : ζ = trivAction (kernel del) X :=
    BFlatActionObj.ext ((cancel_mono (semidirectKer ξ)).mp hζ_ker)
  rw [hζ_triv] at htop
  have hcomm : ActionCommute (trivAction (kernel del) X) (𝟙 X) (kernel.ι del) :=
    (actionCommute_iff_isActionEquivariant_conjAction hC (trivAction (kernel del) X)
      (𝟙 X) (kernel.ι del)).mpr htop
  exact ((actionCommute_trivAction_iff hC (𝟙 X) (kernel.ι del)).mp hcomm).symm

/-- **Kernel Centrality for Internal Crossed Modules**: in every semi-abelian category, for every
internal crossed module `(del, ξ)`, the kernel `kernel.ι del` cooperates with `𝟙 X` in the sense of
Huq (i.e. `kernel.ι del` is central). -/
theorem IsInternalCrossedModule.huqCooperate_kernel [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] [HasCoequalizers C] (hC : IsSemiAbelian C) {B X : C}
    {ξ : BFlatActionObj B X} {del : X ⟶ B} (hX : IsInternalCrossedModule ξ del) :
    HuqCooperate (kernel.ι del) (𝟙 X) :=
  huqCooperate_kernel_of_peiffer hC ξ del (hX.actionCommute_conjAction hC)

/-- **Subtractor Proof of Kernel Centrality**: deduces `HuqCooperate (kernel.ι del) (𝟙 X)` from the
Peiffer Condition via `RelCommute.comp_left`, `RelCommute.of_comp_mono`, and
`huqCooperate_id_iff_hasSubtractor`. -/
theorem huqCooperate_kernel_of_peiffer_via_subtractor [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    [HasCoequalizer (bFlatκ X X) ((conjAction X).ξ ≫ coprod.inr)] (del : X ⟶ B)
    (hpff : ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ)) :
    HuqCooperate (kernel.ι del) (𝟙 X) := by
  have := hC.hasZeroObject
  have : Mono (semidirectKer ξ) := (semidirectSplitExt hC ξ).toSplitExtCat.mono_k
  have hpff_rel : RelCommute (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift (𝟙 X) (𝟙 X))
      (semidirectKer ξ) (del ≫ semidirectSec ξ) :=
    (actionCommute_iff_relCommute_of_splitExt hC (conjAction X) (conjSplitExt X)
      (ofSplitExtOverCat_conjSplitExt X) (semidirectKer ξ) (del ≫ semidirectSec ξ)).mp hpff
  have hsq : RelCommute (Limits.prod.lift (𝟙 X) 0)
      (Limits.prod.lift (kernel.ι del) (𝟙 (kernel del)))
      (𝟙 X ≫ Limits.prod.lift (𝟙 X) 0) (kernel.ι del ≫ Limits.prod.lift (𝟙 X) (𝟙 X)) :=
    (relCommute_iff _ _ _ _).mpr ⟨Limits.prod.map (𝟙 X) (kernel.ι del),
      Limits.prod.hom_ext (by simp) (by simp),
      Limits.prod.hom_ext (by simp) (by simp)⟩
  have hpre : RelCommute (Limits.prod.lift (𝟙 X) 0)
      (Limits.prod.lift (kernel.ι del) (𝟙 (kernel del)))
      (𝟙 X ≫ semidirectKer ξ) ((0 : kernel del ⟶ X) ≫ semidirectKer ξ) := by
    have h1 := hsq.comp_left hpff_rel
    rwa [← assoc (kernel.ι del), kernel.condition, zero_comp, ← zero_comp (f := semidirectKer ξ)]
      at h1
  have hks : IsJointlyStronglyEpi (Limits.prod.lift (𝟙 X) (0 : X ⟶ kernel del))
      (Limits.prod.lift (kernel.ι del) (𝟙 (kernel del))) :=
    isJointlyStronglyEpi_of_splitShortExact hC.isProtomodular
      (subtractorSplitExt (kernel.ι del)).toSplitExtCat.toSplitShortExact
  have hsub : HasSubtractor (kernel.ι del) := by
    rw [hasSubtractor_def, hasSubtractorAlong_def]
    exact hpre.of_comp_mono hks
  exact (huqCooperate_id_iff_hasSubtractor hC.isProtomodular (kernel.ι del)).mpr hsub

end CentralityOfKernel

end Papers.arxiv_2311_07489
