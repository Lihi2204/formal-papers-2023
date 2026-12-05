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

public import Papers.arxiv_2311_07489.MonicCrossedModules

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.Perm.Fin

/-!
# Central Extensions, Regularly Epic Crossed Modules, and Non-Abelian Witnesses

This module formalizes the second part of Section 3.4 ("Two Special Cases of Crossed Modules",
lines 1162--1244) of Bo Shan Deval and Tim Van der Linden, *Twisted Commutators and Internal
Crossed Modules* (`arXiv:2311.07489v1`): the bijection between central extensions and internal
crossed modules whose boundary morphism `del : X ⟶ B` is a regular epimorphism, together with joint
non-abelian witnesses in `GrpCat.{0}` on `S₃ = Equiv.Perm (Fin 3)`.

## Main declarations
- `Papers.arxiv_2311_07489.IsCentralExtension`,
  `Papers.arxiv_2311_07489.isRegularEpi_bFlatMapLeft`,
  `Papers.arxiv_2311_07489.isRegularEpi_bFlatMap`,
  `Papers.arxiv_2311_07489.bFlatActionObjOfRegularEpi`,
  `Papers.arxiv_2311_07489.existsUnique_peiffer_action_of_isCentralExtension`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_of_peiffer_of_isRegularEpi`,
  `Papers.arxiv_2311_07489.isCentralExtension_iff_exists_isInternalCrossedModule`,
  `Papers.arxiv_2311_07489.existsUnique_isInternalCrossedModule_of_isCentralExtension`:
  bijection between central extensions and internal crossed modules with regularly epic `del`.
- `Papers.arxiv_2311_07489.exists_nontrivial_crossedModule_and_nonCrossedPrecrossedModule`:
  joint non-abelian `S₃` witnesses separating internal crossed modules, non-crossed internal
  precrossed modules, non-precrossed actions, and non-central regular epimorphisms.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- Section 3.4, Regularly epic `del` (`\label{diagr:def xi del reg epi}`, L1162--1173 & L1218--1244)
  ↔ `Papers.arxiv_2311_07489.IsCentralExtension`,
  `Papers.arxiv_2311_07489.isRegularEpi_bFlatMapLeft`,
  `Papers.arxiv_2311_07489.isRegularEpi_bFlatMap`,
  `Papers.arxiv_2311_07489.bFlatActionObjOfRegularEpi`,
  `Papers.arxiv_2311_07489.existsUnique_peiffer_action_of_isCentralExtension`,
  `Papers.arxiv_2311_07489.isInternalPrecrossedModule_of_peiffer_of_isRegularEpi`,
  `Papers.arxiv_2311_07489.isCentralExtension_iff_exists_isInternalCrossedModule`,
  `Papers.arxiv_2311_07489.existsUnique_isInternalCrossedModule_of_isCentralExtension`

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

section RegularEpiBoundary
variable {C : Type u} [Category.{v} C]

/-- A morphism `del : X ⟶ B` is a **central extension** if `del` is a regular epimorphism and its
kernel `kernel.ι del` cooperates with `𝟙 X` in the sense of Huq. -/
def IsCentralExtension [HasZeroMorphisms C] [HasBinaryProducts C] {B X : C} (del : X ⟶ B)
    [HasKernel del] : Prop :=
  IsRegularEpi del ∧ HuqCooperate (kernel.ι del) (𝟙 X)

/-- Definitional characterization of `IsCentralExtension`. -/
@[simp, grind =]
lemma isCentralExtension_iff [HasZeroMorphisms C] [HasBinaryProducts C] {B X : C} (del : X ⟶ B)
    [HasKernel del] :
    IsCentralExtension del ↔ IsRegularEpi del ∧ HuqCooperate (kernel.ι del) (𝟙 X) := Iff.rfl

private lemma isRegularEpi_coprod_map_left [HasBinaryCoproducts C] {B' B : C} (f : B' ⟶ B)
    [hf : IsRegularEpi f] (X : C) : IsRegularEpi (coprod.map f (𝟙 X)) := by
  let r := IsRegularEpi.getStruct f
  have : Epi f := r.epi
  have hw : coprod.map r.left (𝟙 X) ≫ coprod.map f (𝟙 X) =
      coprod.map r.right (𝟙 X) ≫ coprod.map f (𝟙 X) :=
    coprod.hom_ext (by simp [r.w]) (by simp)
  have hs_inl (s : Cofork (coprod.map r.left (𝟙 X)) (coprod.map r.right (𝟙 X))) :
      r.left ≫ (coprod.inl ≫ s.π) = r.right ≫ (coprod.inl ≫ s.π) := by
    simpa only [coprod.inl_map_assoc] using coprod.inl ≫= s.condition
  let descL (s : Cofork (coprod.map r.left (𝟙 X)) (coprod.map r.right (𝟙 X))) : B ⟶ s.pt :=
    r.isColimit.desc (Cofork.ofπ (coprod.inl ≫ s.π) (hs_inl s))
  have hf_descL (s) : f ≫ descL s = coprod.inl ≫ s.π :=
    Cofork.IsColimit.π_desc r.isColimit
  let descS (s : Cofork (coprod.map r.left (𝟙 X)) (coprod.map r.right (𝟙 X))) : B ⨿ X ⟶ s.pt :=
    coprod.desc (descL s) (coprod.inr ≫ s.π)
  have hdesc_inl (s) : coprod.inl ≫ descS s = descL s := coprod.inl_desc _ _
  have hdesc_inr (s) : coprod.inr ≫ descS s = coprod.inr ≫ s.π := coprod.inr_desc _ _
  exact ⟨⟨{
    W := r.W ⨿ X
    left := coprod.map r.left (𝟙 X)
    right := coprod.map r.right (𝟙 X)
    w := hw
    isColimit := Cofork.IsColimit.mk (Cofork.ofπ (coprod.map f (𝟙 X)) hw) descS
      (fun s ↦ by
        change coprod.map f (𝟙 X) ≫ descS s = s.π
        refine coprod.hom_ext ?_ ?_
        · rw [coprod.inl_map_assoc, hdesc_inl, hf_descL]
        · rw [coprod.inr_map_assoc, id_comp, hdesc_inr])
      (fun s m hm ↦ by
        change coprod.map f (𝟙 X) ≫ m = s.π at hm
        refine coprod.hom_ext ?_ ?_
        · have hm1 := coprod.inl ≫= hm
          rw [coprod.inl_map_assoc, ← hf_descL, ← hdesc_inl] at hm1
          exact (cancel_epi f).mp hm1
        · have hm2 := coprod.inr ≫= hm
          rw [coprod.inr_map_assoc, id_comp] at hm2
          exact hm2.trans (hdesc_inr s).symm) }⟩⟩

private lemma isRegularEpi_coprod_map_right [HasBinaryCoproducts C] (B : C) {X' X : C}
    (g : X' ⟶ X) [hg : IsRegularEpi g] : IsRegularEpi (coprod.map (𝟙 B) g) := by
  let r := IsRegularEpi.getStruct g
  have : Epi g := r.epi
  have hw : coprod.map (𝟙 B) r.left ≫ coprod.map (𝟙 B) g =
      coprod.map (𝟙 B) r.right ≫ coprod.map (𝟙 B) g :=
    coprod.hom_ext (by simp) (by simp [r.w])
  have hs_inr (s : Cofork (coprod.map (𝟙 B) r.left) (coprod.map (𝟙 B) r.right)) :
      r.left ≫ (coprod.inr ≫ s.π) = r.right ≫ (coprod.inr ≫ s.π) := by
    simpa only [coprod.inr_map_assoc] using coprod.inr ≫= s.condition
  let descR (s : Cofork (coprod.map (𝟙 B) r.left) (coprod.map (𝟙 B) r.right)) : X ⟶ s.pt :=
    r.isColimit.desc (Cofork.ofπ (coprod.inr ≫ s.π) (hs_inr s))
  have hg_descR (s) : g ≫ descR s = coprod.inr ≫ s.π :=
    Cofork.IsColimit.π_desc r.isColimit
  let descS (s : Cofork (coprod.map (𝟙 B) r.left) (coprod.map (𝟙 B) r.right)) : B ⨿ X ⟶ s.pt :=
    coprod.desc (coprod.inl ≫ s.π) (descR s)
  have hdesc_inl (s) : coprod.inl ≫ descS s = coprod.inl ≫ s.π := coprod.inl_desc _ _
  have hdesc_inr (s) : coprod.inr ≫ descS s = descR s := coprod.inr_desc _ _
  exact ⟨⟨{
    W := B ⨿ r.W
    left := coprod.map (𝟙 B) r.left
    right := coprod.map (𝟙 B) r.right
    w := hw
    isColimit := Cofork.IsColimit.mk (Cofork.ofπ (coprod.map (𝟙 B) g) hw) descS
      (fun s ↦ by
        change coprod.map (𝟙 B) g ≫ descS s = s.π
        refine coprod.hom_ext ?_ ?_
        · rw [coprod.inl_map_assoc, id_comp, hdesc_inl]
        · rw [coprod.inr_map_assoc, hdesc_inr, hg_descR])
      (fun s m hm ↦ by
        change coprod.map (𝟙 B) g ≫ m = s.π at hm
        refine coprod.hom_ext ?_ ?_
        · have hm1 := coprod.inl ≫= hm
          rw [coprod.inl_map_assoc, id_comp] at hm1
          exact hm1.trans (hdesc_inl s).symm
        · have hm2 := coprod.inr ≫= hm
          rw [coprod.inr_map_assoc, ← hg_descR, ← hdesc_inr] at hm2
          exact (cancel_epi g).mp hm2) }⟩⟩

private lemma isShortExact_bFlat [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]
    (B X : C) : IsShortExact (bFlatκ B X) (bFlatProj B X) :=
  IsSplitShortExact.isShortExact
    ⟨bFlatκ_bFlatProj B X, ⟨kernelIsKernel (bFlatProj B X)⟩, inl_bFlatProj B X⟩

/-- In a semi-abelian category, if `f : B' ⟶ B` is a regular epimorphism, then
`bFlatMapLeft f X : bFlatObj B' X ⟶ bFlatObj B X` (`f ♭ 𝟙 X`) is a regular epimorphism. -/
theorem isRegularEpi_bFlatMapLeft [HasZeroMorphisms C] [HasFiniteLimits C] [HasBinaryCoproducts C]
    (hC : IsSemiAbelian C) {B' B : C} (f : B' ⟶ B) [IsRegularEpi f] (X : C) :
    IsRegularEpi (bFlatMapLeft f X) := by
  let _ := hC.regular
  have : IsRegularEpi (coprod.map f (𝟙 X)) := isRegularEpi_coprod_map_left f X
  have : IsSplitEpi (bFlatProj B' X) := ⟨⟨coprod.inl, inl_bFlatProj B' X⟩⟩
  have : IsRegularEpi (bFlatProj B' X) := isRegularEpi_of_strongEpi (bFlatProj B' X)
  have hw : bFlatProj B' X ≫ f = coprod.map f (𝟙 X) ≫ bFlatProj B X :=
    coprod.hom_ext (by simp) (by simp)
  have hpo : IsPushout (bFlatProj B' X) (coprod.map f (𝟙 X)) f (bFlatProj B X) :=
    { w := hw
      isColimit' := ⟨PushoutCocone.IsColimit.mk hw
        (fun s ↦ coprod.inl ≫ s.inr)
        (fun s ↦ by
          have hs1 := coprod.inl ≫= s.condition
          rw [inl_bFlatProj_assoc, coprod.inl_map_assoc] at hs1
          exact hs1.symm)
        (fun s ↦ coprod.hom_ext
          (by rw [inl_bFlatProj_assoc])
          (by rw [inr_bFlatProj_assoc, zero_comp]
              have hs2 := coprod.inr ≫= s.condition
              rw [inr_bFlatProj_assoc, zero_comp, coprod.inr_map_assoc, id_comp] at hs2
              exact hs2))
        (fun s m _ hm₂ ↦ by
          have hm := coprod.inl ≫= hm₂
          rwa [inl_bFlatProj_assoc] at hm)⟩ }
  have hrp : IsRegularPushout (bFlatProj B' X) (coprod.map f (𝟙 X)) f (bFlatProj B X) :=
    isRegularPushout_of_isPushout_of_isMaltsev hC.isBarrExact (isMaltsev_of_isSemiAbelian hC) hpo
  exact (isRegularPushout_iff_isRegularEpi_kernel hC.isProtomodular
    (isShortExact_bFlat B' X) (isShortExact_bFlat B X)
    (bFlatMapLeft_bFlatκ f X) hw).mp hrp

/-- In a semi-abelian category, if `g : X' ⟶ X` is a regular epimorphism, then
`bFlatMap B g : bFlatObj B X' ⟶ bFlatObj B X` (`𝟙 B ♭ g`) is a regular epimorphism. -/
theorem isRegularEpi_bFlatMap [HasZeroMorphisms C] [HasFiniteLimits C] [HasBinaryCoproducts C]
    (hC : IsSemiAbelian C) (B : C) {X' X : C} (g : X' ⟶ X) [IsRegularEpi g] :
    IsRegularEpi (bFlatMap B g) := by
  let _ := hC.regular
  have : IsRegularEpi (coprod.map (𝟙 B) g) := isRegularEpi_coprod_map_right B g
  have : Epi (coprod.map (𝟙 B) g) := (IsRegularEpi.getStruct (coprod.map (𝟙 B) g)).epi
  have : IsSplitEpi (bFlatProj B X') := ⟨⟨coprod.inl, inl_bFlatProj B X'⟩⟩
  have : IsRegularEpi (bFlatProj B X') := isRegularEpi_of_strongEpi (bFlatProj B X')
  have hw : bFlatProj B X' ≫ 𝟙 B = coprod.map (𝟙 B) g ≫ bFlatProj B X :=
    coprod.hom_ext (by simp) (by simp)
  have hpo : IsPushout (bFlatProj B X') (coprod.map (𝟙 B) g) (𝟙 B) (bFlatProj B X) :=
    { w := hw
      isColimit' := ⟨PushoutCocone.IsColimit.mk hw
        (fun s ↦ s.inl)
        (fun s ↦ id_comp s.inl)
        (fun s ↦ (cancel_epi (coprod.map (𝟙 B) g)).mp
          (by rw [← assoc, ← hw, comp_id, s.condition]))
        (fun _ _ hm₁ _ ↦ (id_comp _).symm.trans hm₁)⟩ }
  have hrp : IsRegularPushout (bFlatProj B X') (coprod.map (𝟙 B) g) (𝟙 B) (bFlatProj B X) :=
    isRegularPushout_of_isPushout_of_isMaltsev hC.isBarrExact (isMaltsev_of_isSemiAbelian hC) hpo
  exact (isRegularPushout_iff_isRegularEpi_kernel hC.isProtomodular
    (isShortExact_bFlat B X') (isShortExact_bFlat B X)
    (bFlatMap_bFlatκ B g) hw).mp hrp

/-- **Action Descent along a Regular Epimorphism** (`[dMVdL20]`): in a semi-abelian category, if
`del : X ⟶ B` is a regular epimorphism and `ξ₀ : bFlatObj B X ⟶ X` factors an internal action
`α : BFlatActionObj X X` as `bFlatMapLeft del X ≫ ξ₀ = α.ξ`, then `ξ₀` automatically satisfies the
unit and associativity laws of `BFlatActionObj B X`. -/
noncomputable def bFlatActionObjOfRegularEpi [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C} (del : X ⟶ B) [IsRegularEpi del]
    (α : BFlatActionObj X X) (ξ₀ : bFlatObj B X ⟶ X) (hξ₀ : bFlatMapLeft del X ≫ ξ₀ = α.ξ) :
    BFlatActionObj B X where
  ξ := ξ₀
  unit := by rw [← bFlatη_bFlatMapLeft del X, assoc, hξ₀, α.unit]
  assoc := by
    let _ := hC.regular
    have hreg₁ : IsRegularEpi (bFlatMapLeft del X) := isRegularEpi_bFlatMapLeft hC del X
    have hreg₂ : IsRegularEpi (bFlatMap X (bFlatMapLeft del X)) :=
      isRegularEpi_bFlatMap hC X (bFlatMapLeft del X)
    have hreg₃ : IsRegularEpi (bFlatMapLeft del (bFlatObj B X)) :=
      isRegularEpi_bFlatMapLeft hC del (bFlatObj B X)
    have : Epi (bFlatMap X (bFlatMapLeft del X)) := hreg₂.regularEpi.some.epi
    have : Epi (bFlatMapLeft del (bFlatObj B X)) := hreg₃.regularEpi.some.epi
    refine (cancel_epi (bFlatMap X (bFlatMapLeft del X) ≫ bFlatMapLeft del (bFlatObj B X))).mp ?_
    have hm : bFlatMap X (bFlatMapLeft del X) ≫ bFlatMap X ξ₀ =
        bFlatMap X (bFlatMapLeft del X ≫ ξ₀) :=
      ((bFlatMonad X).map_comp _ _).symm
    calc (bFlatMap X (bFlatMapLeft del X) ≫ bFlatMapLeft del (bFlatObj B X)) ≫ bFlatμ B X ≫ ξ₀
      _ = (bFlatμ X X ≫ bFlatMapLeft del X) ≫ ξ₀ := by
            simp only [assoc, bFlatμ_bFlatMapLeft_assoc del X ξ₀]
      _ = bFlatμ X X ≫ α.ξ := by rw [assoc, hξ₀]
      _ = bFlatMap X α.ξ ≫ α.ξ := α.assoc
      _ = bFlatMap X (bFlatMapLeft del X) ≫ bFlatMap X ξ₀ ≫ bFlatMapLeft del X ≫ ξ₀ := by
            rw [← hξ₀, ← hm, assoc]
      _ = (bFlatMap X (bFlatMapLeft del X) ≫ bFlatMapLeft del (bFlatObj B X)) ≫
            bFlatMap B ξ₀ ≫ ξ₀ := by
            simp only [assoc]
            rw [← bFlatMapLeft_naturality_assoc del ξ₀]

private lemma isShortExact_zero_id [HasZeroMorphisms C] [HasZeroObject C] (Y : C) :
    IsShortExact (0 : (0 : C) ⟶ Y) (𝟙 Y) :=
  IsSplitShortExact.isShortExact
    ⟨zero_comp, ⟨KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0) (by simp)
      (fun _ _ m _ ↦ (isZero_zero C).eq_of_tgt m 0)⟩, id_comp (𝟙 Y)⟩

/-- **Existence and Uniqueness of the Peiffer Action for a Central Extension** (`[HVdL11]`,
`[dMVdL20]`): in a semi-abelian category, every central extension `del : X ⟶ B` admits a unique
internal action `ξ : BFlatActionObj B X` making `(del ♭ 𝟙 X) ≫ ξ.ξ = (conjAction X).ξ`. -/
theorem existsUnique_peiffer_action_of_isCentralExtension [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C} {del : X ⟶ B}
    (hcent : IsCentralExtension del) :
    ∃! ξ : BFlatActionObj B X, bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ := by
  have := hC.hasZeroObject
  let _ := hC.regular
  obtain ⟨hreg_del, hcoop⟩ := hcent
  have : IsRegularEpi del := hreg_del
  have : Epi del := hreg_del.regularEpi.some.epi
  let κ_E : kernel del ⟶ X ⨯ X := kernel.ι del ≫ Limits.prod.lift (𝟙 X) (𝟙 X)
  have hκ_fst : κ_E ≫ Limits.prod.fst = kernel.ι del := by
    dsimp only [κ_E]; rw [assoc, Limits.prod.lift_fst, comp_id]
  have : Mono (κ_E ≫ Limits.prod.fst) := by rw [hκ_fst]; infer_instance
  have : Mono κ_E := mono_of_mono κ_E Limits.prod.fst
  have hcoop_κ : HuqCooperate κ_E (𝟙 (X ⨯ X)) := by
    rw [huqCooperate_iff] at hcoop ⊢
    obtain ⟨ψ, hψL, hψR⟩ := hcoop
    let Ψ : kernel del ⨯ (X ⨯ X) ⟶ X ⨯ X :=
      Limits.prod.lift (Limits.prod.map (𝟙 (kernel del)) Limits.prod.fst ≫ ψ)
        (Limits.prod.map (𝟙 (kernel del)) Limits.prod.snd ≫ ψ)
    refine ⟨Ψ, ?_, ?_⟩
    · have hm1 : Limits.prod.lift (𝟙 (kernel del)) 0 ≫
          Limits.prod.map (𝟙 (kernel del)) (Limits.prod.fst : X ⨯ X ⟶ X) =
          Limits.prod.lift (𝟙 (kernel del)) 0 := Limits.prod.hom_ext (by simp) (by simp)
      have hm2 : Limits.prod.lift (𝟙 (kernel del)) 0 ≫
          Limits.prod.map (𝟙 (kernel del)) (Limits.prod.snd : X ⨯ X ⟶ X) =
          Limits.prod.lift (𝟙 (kernel del)) 0 := Limits.prod.hom_ext (by simp) (by simp)
      exact Limits.prod.hom_ext
        (by dsimp only [Ψ, κ_E]
            rw [assoc, Limits.prod.lift_fst, ← assoc, hm1, hψL, assoc, Limits.prod.lift_fst,
              comp_id])
        (by dsimp only [Ψ, κ_E]
            rw [assoc, Limits.prod.lift_snd, ← assoc, hm2, hψL, assoc, Limits.prod.lift_snd,
              comp_id])
    · have hm1 : Limits.prod.lift 0 (𝟙 (X ⨯ X)) ≫
          Limits.prod.map (𝟙 (kernel del)) (Limits.prod.fst : X ⨯ X ⟶ X) =
          Limits.prod.fst ≫ Limits.prod.lift 0 (𝟙 X) := Limits.prod.hom_ext (by simp) (by simp)
      have hm2 : Limits.prod.lift 0 (𝟙 (X ⨯ X)) ≫
          Limits.prod.map (𝟙 (kernel del)) (Limits.prod.snd : X ⨯ X ⟶ X) =
          Limits.prod.snd ≫ Limits.prod.lift 0 (𝟙 X) := Limits.prod.hom_ext (by simp) (by simp)
      exact Limits.prod.hom_ext
        (by dsimp only [Ψ]
            rw [assoc, Limits.prod.lift_fst, ← assoc, hm1, assoc, hψR, comp_id, id_comp])
        (by dsimp only [Ψ]
            rw [assoc, Limits.prod.lift_snd, ← assoc, hm2, assoc, hψR, comp_id, id_comp])
  have hnorm_κ : IsNormalMono κ_E := isNormalMono_of_huqCooperate_id hC κ_E hcoop_κ
  obtain ⟨hcok_κ, hColA⟩ := hnorm_κ.hasCokernel_and_isShortExact hC.isProtomodular
  have : HasCokernel κ_E := hcok_κ
  let A_E : C := cokernel κ_E
  let q_E : X ⨯ X ⟶ A_E := cokernel.π κ_E
  let k_E : X ⟶ A_E := Limits.prod.lift (𝟙 X) 0 ≫ q_E
  have hκ_del : κ_E ≫ (Limits.prod.snd ≫ del) = 0 := by
    dsimp only [κ_E]; rw [assoc, Limits.prod.lift_snd_assoc, id_comp, kernel.condition]
  let α_E : A_E ⟶ B := cokernel.desc κ_E (Limits.prod.snd ≫ del) hκ_del
  have hq_α : q_E ≫ α_E = Limits.prod.snd ≫ del := cokernel.π_desc _ _ _
  let hc_del := (isNormalCategory_of_isSemiAbelian hC).isColimitCokernelCofork del
  have hker_diag : kernel.ι del ≫ (Limits.prod.lift (𝟙 X) (𝟙 X) ≫ q_E) = 0 := by
    rw [← assoc]; exact cokernel.condition κ_E
  let β_E : B ⟶ A_E :=
    hc_del.desc (CokernelCofork.ofπ (Limits.prod.lift (𝟙 X) (𝟙 X) ≫ q_E) hker_diag)
  have hdel_β : del ≫ β_E = Limits.prod.lift (𝟙 X) (𝟙 X) ≫ q_E :=
    Cofork.IsColimit.π_desc hc_del
  have hsec_E : β_E ≫ α_E = 𝟙 B :=
    (cancel_epi del).mp (by
      rw [← assoc, hdel_β, assoc, hq_α, Limits.prod.lift_snd_assoc, id_comp, comp_id])
  have hw_E : k_E ≫ α_E = 0 := by
    dsimp only [k_E]; rw [assoc, hq_α, Limits.prod.lift_snd_assoc, zero_comp]
  have hColB : IsShortExact (kernel.ι del) del :=
    ⟨kernel.condition del, ⟨kernelIsKernel del⟩, hreg_del⟩
  have hRowMid : IsShortExact (Limits.prod.lift (𝟙 X) 0) (Limits.prod.snd : X ⨯ X ⟶ X) :=
    (conjSplitExt X).toSplitExtCat.isSplitShortExact.isShortExact
  have hBot : IsShortExact k_E α_E :=
    IsShortExact.bot_of_three_by_three_of_isProtomodular hC.isProtomodular
      (isShortExact_zero_id X) hColA hColB hRowMid
      (by rw [zero_comp, zero_comp])
      (by dsimp only [κ_E]; rw [id_comp, assoc, Limits.prod.lift_snd, comp_id])
      (id_comp _) hq_α.symm hw_E (isShortExact_zero_id (kernel del))
  let E : SplitExtOverCat B X :=
    { A := A_E
      k := k_E
      α := α_E
      β := β_E
      w := hw_E
      isKernel := hBot.isLimitKernelFork
      sec := hsec_E }
  let ξ : BFlatActionObj B X := BFlatActionObj.ofSplitExtOverCat E
  have heq : IsActionEquivariant (conjAction X) ξ (𝟙 X) del :=
    (isActionEquivariant_iff_exists_splitExtHom hC (conjSplitExt X)
      (ofSplitExtOverCat_conjSplitExt X) E rfl (𝟙 X) del).mpr
      ⟨q_E, (id_comp k_E).symm, hq_α, hdel_β.symm⟩
  have hξ_eq : bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ := by
    simpa only [isActionEquivariant_iff, comp_id] using heq
  have hreg_map : IsRegularEpi (bFlatMapLeft del X) := isRegularEpi_bFlatMapLeft hC del X
  have : Epi (bFlatMapLeft del X) := hreg_map.regularEpi.some.epi
  refine ⟨ξ, hξ_eq, fun ξ' hξ' ↦ BFlatActionObj.ext ?_⟩
  rw [bFlatBimap_id_right] at hξ_eq hξ'
  exact (cancel_epi (bFlatMapLeft del X)).mp (hξ'.trans hξ_eq.symm)

/-- **Automatic Precrossed Module Condition for Regularly Epic `del`**: in a semi-abelian category,
if `del : X ⟶ B` is a regular epimorphism and `bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ`,
then `(del, ξ)` automatically satisfies the Precrossed Module Condition
`IsInternalPrecrossedModule ξ del`. -/
theorem isInternalPrecrossedModule_of_peiffer_of_isRegularEpi [HasZeroMorphisms C]
    [HasFiniteLimits C] [HasBinaryCoproducts C] (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    {del : X ⟶ B} [IsRegularEpi del]
    (hpff : bFlatBimap del (𝟙 X) ≫ ξ.ξ = (conjAction X).ξ) :
    IsInternalPrecrossedModule ξ del := by
  let _ := hC.regular
  have hreg : IsRegularEpi (bFlatMapLeft del X) := isRegularEpi_bFlatMapLeft hC del X
  have : Epi (bFlatMapLeft del X) := hreg.regularEpi.some.epi
  rw [isInternalPrecrossedModule_iff_isActionEquivariant hC ξ del, isActionEquivariant_iff,
    bFlatBimap_id_left]
  refine (cancel_epi (bFlatMapLeft del X)).mp ?_
  calc bFlatMapLeft del X ≫ bFlatMap B del ≫ (conjAction B).ξ
    _ = bFlatBimap del del ≫ (conjAction B).ξ := by rw [← assoc, ← bFlatBimap_def]
    _ = (conjAction X).ξ ≫ del := bFlatBimap_conjAction del
    _ = bFlatMapLeft del X ≫ ξ.ξ ≫ del := by rw [← hpff, bFlatBimap_id_right, assoc]

/-- **Characterization of Central Extensions via Internal Crossed Modules**: in a semi-abelian
category satisfying `SmithIsHuq hC`, a morphism `del : X ⟶ B` is a central extension if and only if
`del` is a regular epimorphism admitting an internal crossed module structure `(del, ξ)`. -/
theorem isCentralExtension_iff_exists_isInternalCrossedModule [HasZeroMorphisms C]
    [HasFiniteLimits C] [HasBinaryCoproducts C] [HasCoequalizers C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} (del : X ⟶ B) :
    IsCentralExtension del ↔
      IsRegularEpi del ∧ ∃ ξ : BFlatActionObj B X, IsInternalCrossedModule ξ del := by
  refine ⟨fun hcent ↦ ⟨hcent.1, ?_⟩, fun ⟨hreg, ξ, hX⟩ ↦ ⟨hreg, hX.huqCooperate_kernel hC⟩⟩
  have : IsRegularEpi del := hcent.1
  obtain ⟨ξ, hξ, _⟩ := existsUnique_peiffer_action_of_isCentralExtension hC hcent
  have hP : IsInternalPrecrossedModule ξ del :=
    isInternalPrecrossedModule_of_peiffer_of_isRegularEpi hC ξ hξ
  have hpff : ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) :=
    (actionCommute_conjAction_iff_peiffer_eq hC ξ del).mpr hξ
  exact ⟨ξ, isInternalCrossedModule_of_actionCommute_conjAction hC hSH hP hpff⟩

/-- In a semi-abelian category satisfying `SmithIsHuq hC`, every central extension `del : X ⟶ B`
admits a **unique** internal crossed module structure `ξ : BFlatActionObj B X`. -/
theorem existsUnique_isInternalCrossedModule_of_isCentralExtension [HasZeroMorphisms C]
    [HasFiniteLimits C] [HasBinaryCoproducts C] [HasCoequalizers C]
    (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC) {B X : C} {del : X ⟶ B}
    (hcent : IsCentralExtension del) :
    ∃! ξ : BFlatActionObj B X, IsInternalCrossedModule ξ del := by
  have : IsRegularEpi del := hcent.1
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_peiffer_action_of_isCentralExtension hC hcent
  have hP : IsInternalPrecrossedModule ξ del :=
    isInternalPrecrossedModule_of_peiffer_of_isRegularEpi hC ξ hξ
  have hpff : ActionCommute (conjAction X) (semidirectKer ξ) (del ≫ semidirectSec ξ) :=
    (actionCommute_conjAction_iff_peiffer_eq hC ξ del).mpr hξ
  refine ⟨ξ, isInternalCrossedModule_of_actionCommute_conjAction hC hSH hP hpff, fun ξ' hX' ↦ ?_⟩
  exact huniq ξ' ((actionCommute_conjAction_iff_peiffer_eq hC ξ' del).mp
    (hX'.actionCommute_conjAction hC))

end RegularEpiBoundary

section Witnesses

/-- Joint non-abelian witnesses in `GrpCat.{0}` on `S₃ = Equiv.Perm (Fin 3)` simultaneously
exhibiting:
1. `conjAction S₃ ≠ trivAction S₃ S₃`, with `(𝟙 S₃, conjAction S₃)` a genuine non-abelian internal
   crossed module (both a normal monomorphism and a central extension),
2. `(0 : S₃ ⟶ S₃, trivAction S₃ S₃)` an internal precrossed module failing the Peiffer Condition
   (hence not an internal crossed module),
3. `(𝟙 S₃, trivAction S₃ S₃)` failing the Precrossed Module Condition, and
4. `(0 : S₃ ⟶ 0)` a regular epimorphism that is not a central extension and admits no internal
   crossed module structure. -/
theorem exists_nontrivial_crossedModule_and_nonCrossedPrecrossedModule :
    let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
    ∃ (S : GrpCat.{0}) (_ : Nontrivial S),
      conjAction S ≠ trivAction S S ∧
      IsInternalCrossedModule (conjAction S) (𝟙 S) ∧
      IsNormalMono (𝟙 S) ∧
      IsCentralExtension (𝟙 S) ∧
      IsInternalPrecrossedModule (trivAction S S) (0 : S ⟶ S) ∧
      ¬ IsInternalCrossedModule (trivAction S S) (0 : S ⟶ S) ∧
      ¬ IsInternalPrecrossedModule (trivAction S S) (𝟙 S) ∧
      IsRegularEpi (0 : S ⟶ (0 : GrpCat.{0})) ∧
      ¬ IsCentralExtension (0 : S ⟶ (0 : GrpCat.{0})) := by
  let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
  let hC := GrpCat.isSemiAbelian.{0}
  let S : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  have hnt : Nontrivial S := ⟨1, Equiv.swap 0 1, by decide⟩
  have hnot_ab : ¬ HuqCooperate (𝟙 S) (𝟙 S) := not_huqCooperate_id_perm_fin_three
  have hnorm_id : IsNormalMono (𝟙 S) := isNormalMono_id S
  have hconj_sub : IsConjSubobjectAction (conjAction S) (𝟙 S) := by
    rw [isConjSubobjectAction_iff, ← bFlatBimap_id_left, bFlatBimap_id, id_comp, comp_id]
  have hpcm_id : IsInternalPrecrossedModule (conjAction S) (𝟙 S) :=
    (isInternalPrecrossedModule_iff_isConjSubobjectAction hC (conjAction S) (𝟙 S)).mpr hconj_sub
  have hxmod_id : IsInternalCrossedModule (conjAction S) (𝟙 S) :=
    isInternalCrossedModule_of_isInternalPrecrossedModule_of_mono hC hpcm_id
  have hreg_id : IsRegularEpi (𝟙 S) := isRegularEpi_of_strongEpi (𝟙 S)
  have hcent_id : IsCentralExtension (𝟙 S) := ⟨hreg_id, hxmod_id.huqCooperate_kernel hC⟩
  have hpcm_zero : IsInternalPrecrossedModule (trivAction S S) (0 : S ⟶ S) := by
    rw [isInternalPrecrossedModule_iff_actionCommute, actionCommute_trivAction_iff hC]
    exact ⟨Limits.prod.snd, Limits.prod.lift_snd _ _, Limits.prod.lift_snd _ _⟩
  have hnot_xmod_zero : ¬ IsInternalCrossedModule (trivAction S S) (0 : S ⟶ S) := by
    intro hX
    have hκ := hX.huqCooperate_kernel hC
    let iS : S ⟶ kernel (0 : S ⟶ S) := kernel.lift (0 : S ⟶ S) (𝟙 S) comp_zero
    have h1 := hκ.comp_left iS (𝟙 S)
    rw [kernel.lift_ι, id_comp] at h1
    exact hnot_ab h1
  have hnot_pcm_triv : ¬ IsInternalPrecrossedModule (trivAction S S) (𝟙 S) := by
    intro hP
    rw [isInternalPrecrossedModule_iff_actionCommute, actionCommute_trivAction_iff hC] at hP
    exact hnot_ab hP
  have hact_ne : conjAction S ≠ trivAction S S :=
    fun heq ↦ hnot_pcm_triv (heq ▸ hpcm_id)
  have : IsSplitEpi (0 : S ⟶ (0 : GrpCat.{0})) :=
    ⟨⟨0, (isZero_zero GrpCat.{0}).eq_of_src _ _⟩⟩
  have hreg_z : IsRegularEpi (0 : S ⟶ (0 : GrpCat.{0})) :=
    isRegularEpi_of_strongEpi (0 : S ⟶ (0 : GrpCat.{0}))
  have hnot_cent_z : ¬ IsCentralExtension (0 : S ⟶ (0 : GrpCat.{0})) := by
    intro ⟨_, hκ⟩
    let iS : S ⟶ kernel (0 : S ⟶ (0 : GrpCat.{0})) :=
      kernel.lift (0 : S ⟶ (0 : GrpCat.{0})) (𝟙 S) (by simp)
    have h1 := hκ.comp_left iS (𝟙 S)
    rw [kernel.lift_ι, id_comp] at h1
    exact hnot_ab h1
  exact ⟨S, hnt, hact_ne, hxmod_id, hnorm_id, hcent_id, hpcm_zero, hnot_xmod_zero,
    hnot_pcm_triv, hreg_z, hnot_cent_z⟩

end Witnesses

end Papers.arxiv_2311_07489
