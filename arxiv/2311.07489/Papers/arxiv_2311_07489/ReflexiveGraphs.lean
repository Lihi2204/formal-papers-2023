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

public import PaperLib.CategoryTheory.RegularCategory.Homological
public import PaperLib.CategoryTheory.SemiAbelian.InternalGroupoid

/-!
# Reflexive Graphs, Normalisation, Reflexive Relations, and Connectedness

This module formalizes the first half of Section 3.2 of Bo Shan Deval and Tim Van der Linden,
*Twisted Commutators and Internal Crossed Modules* (`arXiv:2311.07489v1`), developing the
normalisation of an internal reflexive graph, characterizations of reflexive relations via monic
normalisation in pointed protomodular categories, characterizations of connected reflexive graphs
via regular-epimorphic normalisation in homological categories, and characterizations of connected
reflexive graphs via pushouts in Barr-exact Mal'tsev categories (including the
Carboni--Kelly--Pedicchio regular pushout theorem).

## Main declarations
- `Papers.arxiv_2311_07489.reflGraphNormalization`,
  `Papers.arxiv_2311_07489.reflGraphNormalization_def`: normalisation `kernel.ι G.d ≫ G.c` of an
  internal reflexive graph `G`.
- `Papers.arxiv_2311_07489.IsReflexiveRelation`,
  `Papers.arxiv_2311_07489.IsReflexiveRelation.mono_normalization`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_of_mono_normalization`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_iff_mono_normalization`: reflexive relations and
  their monic-normalisation characterization in pointed protomodular categories.
- `Papers.arxiv_2311_07489.IsConnectedReflGraph`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_iff_isRegularEpi_normalization`: connected
  reflexive graphs and their regular-epimorphic-normalisation characterization in homological
  categories.
- `Papers.arxiv_2311_07489.IsMaltsev`,
  `Papers.arxiv_2311_07489.isMaltsev_of_isBournProtomodular`,
  `Papers.arxiv_2311_07489.isMaltsev_of_isSemiAbelian`,
  `Papers.arxiv_2311_07489.hasPushout_of_isBarrExact_of_isMaltsev`,
  `Papers.arxiv_2311_07489.isRegularPushout_of_isPushout_of_isMaltsev`,
  `Papers.arxiv_2311_07489.epi_prod_lift_iff_isZero_pushout`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_of_epi_prod_lift`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_iff_isZero_pushout`: Mal'tsev categories,
  Carboni--Kelly--Pedicchio regular pushouts, and pushout characterization of connected reflexive
  graphs.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- Section 3.2 Definition (normalisation, L796--800) ↔
  `Papers.arxiv_2311_07489.reflGraphNormalization`,
  `Papers.arxiv_2311_07489.reflGraphNormalization_def`
- `\label{lemma:refl rel iff norm monic}` ↔ `Papers.arxiv_2311_07489.IsReflexiveRelation`,
  `Papers.arxiv_2311_07489.IsReflexiveRelation.mono_comp_c`,
  `Papers.arxiv_2311_07489.IsReflexiveRelation.mono_normalization`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_of_mono_comp_c`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_of_mono_normalization`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_iff_mono_comp_c`,
  `Papers.arxiv_2311_07489.isReflexiveRelation_iff_mono_normalization`
- `\label{lemma:conn refl graph iff norm reg epi}` ↔
  `Papers.arxiv_2311_07489.IsConnectedReflGraph`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_iff_isRegularEpi_comp_c`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_iff_isRegularEpi_normalization`
- Section 3.2 Lemma (connected reflexive graphs in exact Mal'tsev categories, L857--898) ↔
  `Papers.arxiv_2311_07489.IsMaltsev`,
  `Papers.arxiv_2311_07489.isMaltsev_of_isBournProtomodular`,
  `Papers.arxiv_2311_07489.isMaltsev_of_isSemiAbelian`,
  `Papers.arxiv_2311_07489.hasPushout_of_isBarrExact_of_isMaltsev`,
  `Papers.arxiv_2311_07489.isRegularPushout_of_isPushout_of_isMaltsev`,
  `Papers.arxiv_2311_07489.hasPushout_reflGraph_d_c`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_of_isZero_pushout`,
  `Papers.arxiv_2311_07489.epi_prod_lift_iff_isZero_pushout`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_of_epi_prod_lift`,
  `Papers.arxiv_2311_07489.isConnectedReflGraph_iff_isZero_pushout`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc equalizer.lift_ι equalizer.lift_ι_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

/-- In a Bourn-protomodular category with pullbacks, if a monomorphism `m : M ⟶ Q.obj` into the
total object of a point `Q : PtCat B` admits factorizations of both `Q.s` and
`pullback.fst Q.p f` along some `f : E ⟶ B`, then `m` is an isomorphism. -/
lemma isIso_of_mono_of_ptCat_pullback_fac {C : Type u} [Category.{v} C] [HasPullbacks C]
    (hB : IsBournProtomodular C) {E B M : C} (f : E ⟶ B) (Q : PtCat B) (m : M ⟶ Q.obj) [Mono m]
    (s' : B ⟶ M) (hs : s' ≫ m = Q.s) (k' : pullback Q.p f ⟶ M)
    (hk : k' ≫ m = pullback.fst Q.p f) : IsIso m := by
  let P : PtCat B := ⟨M, m ≫ Q.p, s', by rw [← assoc, hs, Q.sec]⟩
  let u : P ⟶ Q := ⟨m, rfl, hs⟩
  have : (PtCat.pullback f).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB f
  let uPb : pullback P.p f ⟶ pullback Q.p f := ((PtCat.pullback f).map u).hom
  let invPb : pullback Q.p f ⟶ pullback P.p f :=
    pullback.lift k' (pullback.snd Q.p f) (by dsimp [P]; rw [← assoc, hk, pullback.condition])
  have h1 : uPb ≫ invPb = 𝟙 _ := pullback.hom_ext
    ((cancel_mono m).mp (by
      rw [assoc, assoc, ← assoc invPb, pullback.lift_fst, hk, id_comp]; dsimp [uPb, u]; simp))
    (by dsimp [uPb, invPb]; simp)
  have h2 : invPb ≫ uPb = 𝟙 _ :=
    pullback.hom_ext (by dsimp [uPb, invPb, u]; simp [hk]) (by dsimp [uPb, invPb]; simp)
  have : IsIso ((PtCat.pullback f).map u).hom := ⟨⟨invPb, h1, h2⟩⟩
  have : IsIso ((PtCat.pullback f).map u) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom u).mp (isIso_of_reflects_iso u (PtCat.pullback f))

section NormalisationAndReflexiveRelations
variable {C : Type u} [Category.{v} C]

/-- The normalisation of an internal reflexive graph `G` in a category with zero morphisms and
kernels is the composite `kernel.ι G.d ≫ G.c : kernel G.d ⟶ G.G₀`. -/
noncomputable def reflGraphNormalization [HasZeroMorphisms C] [HasKernels C]
    (G : InternalReflGraph C) : kernel G.d ⟶ G.G₀ :=
  kernel.ι G.d ≫ G.c

/-- Definitional unfolding of `reflGraphNormalization`. -/
lemma reflGraphNormalization_def [HasZeroMorphisms C] [HasKernels C] (G : InternalReflGraph C) :
    reflGraphNormalization G = kernel.ι G.d ≫ G.c := by
  rfl

/-- Composing `kernel.ι G.d` with `G.d` vanishes. -/
@[reassoc]
lemma reflGraphNormalization_comp_d_zero [HasZeroMorphisms C] [HasKernels C]
    (G : InternalReflGraph C) :
    kernel.ι G.d ≫ G.d = 0 :=
  kernel.condition G.d

/-- An internal reflexive graph `G` is a reflexive relation if its domain and codomain morphisms
are jointly monomorphic, i.e., `Limits.prod.lift G.d G.c : G.G₁ ⟶ G.G₀ ⨯ G.G₀` is a
monomorphism. -/
def IsReflexiveRelation [HasBinaryProducts C] (G : InternalReflGraph C) : Prop :=
  Mono (Limits.prod.lift G.d G.c)

/-- Definitional characterization of `IsReflexiveRelation`. -/
@[simp, grind =]
lemma isReflexiveRelation_iff [HasBinaryProducts C] (G : InternalReflGraph C) :
    IsReflexiveRelation G ↔ Mono (Limits.prod.lift G.d G.c) := Iff.rfl

/-- If an internal reflexive graph `G` is a reflexive relation, then for any kernel `k : X ⟶ G.G₁`
of `G.d`, the normalisation `k ≫ G.c` is a monomorphism. -/
lemma IsReflexiveRelation.mono_comp_c [HasZeroMorphisms C] [HasBinaryProducts C]
    {G : InternalReflGraph C} (hG : IsReflexiveRelation G) {X : C} {k : X ⟶ G.G₁}
    {w : k ≫ G.d = 0} (hk : IsLimit (KernelFork.ofι k w)) : Mono (k ≫ G.c) := by
  have : Mono (Limits.prod.lift G.d G.c) := hG
  have : Mono k := (Fork.IsLimit.regularMono hk).mono
  refine ⟨fun {W} u v huv ↦ (cancel_mono k).mp ((cancel_mono (Limits.prod.lift G.d G.c)).mp ?_)⟩
  exact Limits.prod.hom_ext
    (by simp [w]) (by simpa only [assoc, Limits.prod.lift_snd] using huv)

/-- If an internal reflexive graph `G` is a reflexive relation, then its normalisation
`reflGraphNormalization G` is a monomorphism. -/
lemma IsReflexiveRelation.mono_normalization [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasKernels C] {G : InternalReflGraph C} (hG : IsReflexiveRelation G) :
    Mono (reflGraphNormalization G) :=
  hG.mono_comp_c (w := kernel.condition G.d) (kernelIsKernel G.d)

/-- In a pointed protomodular category with binary products and pullbacks, if `k ≫ G.c` is a
monomorphism for some kernel `k : X ⟶ G.G₁` of `G.d`, then `G` is a reflexive relation. -/
lemma isReflexiveRelation_of_mono_comp_c [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryProducts C] [HasPullbacks C] (hC : IsProtomodular C)
    {G : InternalReflGraph C} {X : C} {k : X ⟶ G.G₁} {w : k ≫ G.d = 0}
    (hk : IsLimit (KernelFork.ofι k w)) (hmono : Mono (k ≫ G.c)) : IsReflexiveRelation G := by
  rw [isReflexiveRelation_iff]
  refine mono_of_zero_kernel_of_isProtomodular hC (Limits.prod.lift G.d G.c) fun {W} u hu ↦ ?_
  have hu_d : u ≫ G.d = 0 := by simpa using hu =≫ Limits.prod.fst
  have hu_c : u ≫ G.c = 0 := by simpa using hu =≫ Limits.prod.snd
  obtain ⟨l, hl : l ≫ k = u⟩ := KernelFork.IsLimit.lift' hk u hu_d
  have hl_zero : l = 0 := (cancel_mono (k ≫ G.c)).mp (by
    rw [← assoc, hl, hu_c, zero_comp])
  rw [← hl, hl_zero, zero_comp]

/-- In a pointed protomodular category with binary products, pullbacks, and kernels, if
`reflGraphNormalization G` is a monomorphism, then `G` is a reflexive relation. -/
lemma isReflexiveRelation_of_mono_normalization [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryProducts C] [HasPullbacks C] [HasKernels C] (hC : IsProtomodular C)
    {G : InternalReflGraph C} (hmono : Mono (reflGraphNormalization G)) :
    IsReflexiveRelation G :=
  isReflexiveRelation_of_mono_comp_c hC (w := kernel.condition G.d) (kernelIsKernel G.d) hmono

/-- In a pointed protomodular category with binary products and pullbacks, an internal reflexive
graph `G` is a reflexive relation if and only if `k ≫ G.c` is a monomorphism for a kernel
`k : X ⟶ G.G₁` of `G.d`. -/
theorem isReflexiveRelation_iff_mono_comp_c [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryProducts C] [HasPullbacks C] (hC : IsProtomodular C)
    {G : InternalReflGraph C} {X : C} {k : X ⟶ G.G₁} {w : k ≫ G.d = 0}
    (hk : IsLimit (KernelFork.ofι k w)) : IsReflexiveRelation G ↔ Mono (k ≫ G.c) :=
  ⟨fun h ↦ h.mono_comp_c hk, isReflexiveRelation_of_mono_comp_c hC hk⟩

/-- In a pointed protomodular category with binary products, pullbacks, and kernels, an internal
reflexive graph `G` is a reflexive relation if and only if `reflGraphNormalization G` is a
monomorphism. -/
theorem isReflexiveRelation_iff_mono_normalization [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryProducts C] [HasPullbacks C] [HasKernels C] (hC : IsProtomodular C)
    (G : InternalReflGraph C) : IsReflexiveRelation G ↔ Mono (reflGraphNormalization G) :=
  isReflexiveRelation_iff_mono_comp_c hC (w := kernel.condition G.d) (kernelIsKernel G.d)

end NormalisationAndReflexiveRelations

section ConnectedReflexiveGraphs
variable {C : Type u} [Category.{v} C]

/-- An internal reflexive graph `G` is connected if `Limits.prod.lift G.d G.c : G.G₁ ⟶ G.G₀ ⨯ G.G₀`
is a regular epimorphism. -/
def IsConnectedReflGraph [HasBinaryProducts C] (G : InternalReflGraph C) : Prop :=
  IsRegularEpi (Limits.prod.lift G.d G.c)

/-- Definitional characterization of `IsConnectedReflGraph`. -/
@[simp, grind =]
lemma isConnectedReflGraph_iff [HasBinaryProducts C] (G : InternalReflGraph C) :
    IsConnectedReflGraph G ↔ IsRegularEpi (Limits.prod.lift G.d G.c) := Iff.rfl

private lemma isPullback_kernel_prod_lift [HasZeroMorphisms C] [HasBinaryProducts C]
    {G : InternalReflGraph C} {X : C} {k : X ⟶ G.G₁} {w : k ≫ G.d = 0}
    (hk : IsLimit (KernelFork.ofι k w)) :
    IsPullback k (k ≫ G.c) (Limits.prod.lift G.d G.c) (Limits.prod.lift 0 (𝟙 G.G₀)) := by
  have hcomm : k ≫ Limits.prod.lift G.d G.c = (k ≫ G.c) ≫ Limits.prod.lift 0 (𝟙 G.G₀) :=
    Limits.prod.hom_ext (by simp [w]) (by simp)
  let l (s : PullbackCone (Limits.prod.lift G.d G.c) (Limits.prod.lift 0 (𝟙 G.G₀))) :=
    KernelFork.IsLimit.lift' hk s.fst (by simpa using s.condition =≫ Limits.prod.fst)
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm (fun s ↦ (l s).1) (fun s ↦ (l s).2)
    (fun s ↦ by
      have hls : (l s).1 ≫ k = s.fst := (l s).2
      rw [← assoc, hls]
      simpa using s.condition =≫ Limits.prod.snd)
    (fun s m hm₁ _ ↦ Fork.IsLimit.hom_ext hk (hm₁.trans (l s).2.symm))⟩⟩

private lemma isShortExact_prod_fst [HasZeroMorphisms C] [HasBinaryProducts C] (A : C) :
    IsShortExact (Limits.prod.lift (0 : A ⟶ A) (𝟙 A)) (Limits.prod.fst : A ⨯ A ⟶ A) := by
  have hw : Limits.prod.lift (0 : A ⟶ A) (𝟙 A) ≫ Limits.prod.fst = 0 := Limits.prod.lift_fst _ _
  have hk : IsLimit (KernelFork.ofι (Limits.prod.lift (0 : A ⟶ A) (𝟙 A)) hw) :=
    KernelFork.IsLimit.ofι _ _ (fun x _ ↦ x ≫ Limits.prod.snd)
      (fun x hx ↦ Limits.prod.hom_ext (by simp [hx]) (by simp))
      (fun x _ _ hm ↦ by simpa using hm =≫ Limits.prod.snd)
  exact IsSplitShortExact.isShortExact ⟨hw, ⟨hk⟩, Limits.prod.lift_fst (𝟙 A) (0 : A ⟶ A)⟩

/-- In a homological category, an internal reflexive graph `G` is connected if and only if
`k ≫ G.c` is a regular epimorphism for a kernel `k : X ⟶ G.G₁` of `G.d`. -/
theorem isConnectedReflGraph_iff_isRegularEpi_comp_c [HasZeroMorphisms C] [HasBinaryProducts C]
    (hH : IsHomological C) {G : InternalReflGraph C} {X : C} {k : X ⟶ G.G₁}
    {w : k ≫ G.d = 0} (hk : IsLimit (KernelFork.ofι k w)) :
    IsConnectedReflGraph G ↔ IsRegularEpi (k ≫ G.c) := by
  have : Regular C := hH.regular
  have hP : IsProtomodular C := hH.isProtomodular
  rw [isConnectedReflGraph_iff]
  refine ⟨fun hG ↦ ?_, fun hkc ↦ ?_⟩
  · exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (isPullback_kernel_prod_lift hk) hG
  · have hTop : IsShortExact k G.d := IsSplitShortExact.isShortExact ⟨w, ⟨hk⟩, G.ed⟩
    have hBot : IsShortExact (Limits.prod.lift (0 : G.G₀ ⟶ G.G₀) (𝟙 G.G₀)) Limits.prod.fst :=
      isShortExact_prod_fst G.G₀
    exact hTop.isRegularEpi_mid_of_isProtomodular hP hBot (k ≫ G.c) (Limits.prod.lift G.d G.c)
      (𝟙 G.G₀) (Limits.prod.hom_ext (by simp [w]) (by simp)) (by simp)

/-- In a homological category, an internal reflexive graph `G` is connected if and only if its
normalisation `reflGraphNormalization G` is a regular epimorphism. -/
theorem isConnectedReflGraph_iff_isRegularEpi_normalization [HasZeroMorphisms C]
    [HasBinaryProducts C] [HasKernels C] (hH : IsHomological C) (G : InternalReflGraph C) :
    IsConnectedReflGraph G ↔ IsRegularEpi (reflGraphNormalization G) :=
  isConnectedReflGraph_iff_isRegularEpi_comp_c hH (w := kernel.condition G.d) (kernelIsKernel G.d)

end ConnectedReflexiveGraphs

section MaltsevCategoriesAndPushouts
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A finitely complete category `C` is a Mal'tsev category if every internal reflexive relation in
`C` is an internal equivalence relation. -/
def IsMaltsev [HasFiniteLimits C] : Prop :=
  ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), Mono (Limits.prod.lift r₁ r₂) →
    (∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) → IsInternalEqRel r₁ r₂

/-- Definitional characterization of `IsMaltsev`. -/
@[simp, grind =]
lemma isMaltsev_iff [HasFiniteLimits C] :
    IsMaltsev C ↔
      ∀ ⦃R X : C⦄ (r₁ r₂ : R ⟶ X), Mono (Limits.prod.lift r₁ r₂) →
        (∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) → IsInternalEqRel r₁ r₂ := Iff.rfl

/-- In a Mal'tsev category, any jointly monomorphic reflexive parallel pair `(r₁, r₂)` is an
internal equivalence relation (independent of the choice of binary product). -/
lemma IsMaltsev.isInternalEqRel_of_jointlyMono [HasFiniteLimits C] (hM : IsMaltsev C)
    {R X : C} {r₁ r₂ : R ⟶ X}
    (hmono : ∀ ⦃W : C⦄ ⦃u v : W ⟶ R⦄, u ≫ r₁ = v ≫ r₁ → u ≫ r₂ = v ≫ r₂ → u = v)
    (hrefl : ∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) : IsInternalEqRel r₁ r₂ := by
  have : Mono (Limits.prod.lift r₁ r₂) := ⟨fun {_} _ _ huv ↦
    hmono (by simpa using huv =≫ Limits.prod.fst) (by simpa using huv =≫ Limits.prod.snd)⟩
  exact hM r₁ r₂ this hrefl

private lemma bourn_prod_factor [HasFiniteLimits C] (hB : IsBournProtomodular C)
    {E B X R : C} (f : E ⟶ B) (Q : PtCat B) (φ : Q.obj ⟶ Limits.prod X X)
    {r₀ r₁ : R ⟶ X} (hmono : Mono (Limits.prod.lift r₀ r₁))
    (sR : B ⟶ R) (hsR : Q.s ≫ φ = sR ≫ Limits.prod.lift r₀ r₁)
    (kR : pullback Q.p f ⟶ R) (hkR : pullback.fst Q.p f ≫ φ = kR ≫ Limits.prod.lift r₀ r₁) :
    ∃ d : Q.obj ⟶ R, d ≫ r₀ = φ ≫ Limits.prod.fst ∧ d ≫ r₁ = φ ≫ Limits.prod.snd := by
  let m := pullback.fst φ (Limits.prod.lift r₀ r₁)
  have : Mono m := pullback.fst_of_mono
  have : IsIso m := isIso_of_mono_of_ptCat_pullback_fac hB f Q m (pullback.lift Q.s sR hsR)
    (pullback.lift_fst _ _ _) (pullback.lift (pullback.fst Q.p f) kR hkR) (pullback.lift_fst _ _ _)
  let d : Q.obj ⟶ R := inv m ≫ pullback.snd φ (Limits.prod.lift r₀ r₁)
  have hd : d ≫ Limits.prod.lift r₀ r₁ = φ := by
    dsimp [d, m]; rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨d, by simpa only [assoc, Limits.prod.lift_fst] using hd =≫ Limits.prod.fst,
    by simpa only [assoc, Limits.prod.lift_snd] using hd =≫ Limits.prod.snd⟩

/-- Every finitely complete Bourn-protomodular category is a Mal'tsev category. -/
theorem isMaltsev_of_isBournProtomodular [HasFiniteLimits C] (hB : IsBournProtomodular C) :
    IsMaltsev C := by
  rw [isMaltsev_iff]
  intro R X r₀ r₁ hmono ⟨δ, hδ₀, hδ₁⟩
  rw [isInternalEqRel_iff]
  let Qsym : PtCat R := ⟨pullback r₀ r₀, pullback.fst r₀ r₀,
    pullback.lift (𝟙 R) (𝟙 R) rfl, pullback.lift_fst _ _ _⟩
  obtain ⟨dsym, hdsym₀, hdsym₁⟩ := bourn_prod_factor hB δ Qsym
    (Limits.prod.lift (pullback.fst r₀ r₀ ≫ r₁) (pullback.snd r₀ r₀ ≫ r₁)) hmono (r₁ ≫ δ)
    (Limits.prod.hom_ext (by dsimp [Qsym]; simp [hδ₀]) (by dsimp [Qsym]; simp [hδ₁]))
    (pullback.fst Qsym.p δ ≫ pullback.snd r₀ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qsym.p δ ≫ pullback.fst r₀ r₀ = pullback.snd Qsym.p δ ≫ δ :=
          pullback.condition
        dsimp [Qsym] at hc1 ⊢; simp only [assoc, Limits.prod.lift_fst]
        rw [← assoc, hc1, assoc, hδ₁, comp_id, ← pullback.condition, ← assoc, hc1, assoc, hδ₀,
          comp_id])
      (by dsimp [Qsym]; simp))
  let Qtr : PtCat R := ⟨pullback r₁ r₀, pullback.fst r₁ r₀,
    pullback.lift (𝟙 R) (r₁ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]), pullback.lift_fst _ _ _⟩
  obtain ⟨dtr, hdtr₀, hdtr₁⟩ := bourn_prod_factor hB δ Qtr
    (Limits.prod.lift (pullback.fst r₁ r₀ ≫ r₀) (pullback.snd r₁ r₀ ≫ r₁)) hmono (𝟙 R)
    (Limits.prod.hom_ext (by dsimp [Qtr]; simp) (by dsimp [Qtr]; simp [hδ₁]))
    (pullback.fst Qtr.p δ ≫ pullback.snd r₁ r₀)
    (Limits.prod.hom_ext
      (by
        have hc1 : pullback.fst Qtr.p δ ≫ pullback.fst r₁ r₀ = pullback.snd Qtr.p δ ≫ δ :=
          pullback.condition
        dsimp [Qtr] at hc1 ⊢; simp only [assoc, Limits.prod.lift_fst]
        rw [← assoc, hc1, assoc, hδ₀, comp_id, ← pullback.condition, ← assoc, hc1, assoc, hδ₁,
          comp_id])
      (by dsimp [Qtr]; simp))
  exact ⟨fun _ _ _ hu₀ hu₁ ↦ (cancel_mono (Limits.prod.lift r₀ r₁)).mp
      (Limits.prod.hom_ext (by simp [hu₀]) (by simp [hu₁])), ⟨δ, hδ₀, hδ₁⟩,
    ⟨pullback.lift (𝟙 R) (r₀ ≫ δ) (by rw [id_comp, assoc, hδ₀, comp_id]) ≫ dsym,
      by simp [hdsym₀], by simp [hdsym₁, hδ₁]⟩,
    fun _ a b hab ↦ ⟨pullback.lift a b hab ≫ dtr, by simp [hdtr₀], by simp [hdtr₁]⟩⟩

/-- Every semi-abelian category is a Mal'tsev category. -/
theorem isMaltsev_of_isSemiAbelian [HasZeroMorphisms C] [HasFiniteLimits C] (hS : IsSemiAbelian C) :
    IsMaltsev C :=
  isMaltsev_of_isBournProtomodular hS.isHomological.isBournProtomodular

private lemma maltsev_exists_regularPushout [Regular C] (hExact : IsBarrExact C)
    (hM : ∀ ⦃R X : C⦄ {r₁ r₂ : R ⟶ X},
      (∀ ⦃W : C⦄ ⦃u v : W ⟶ R⦄, u ≫ r₁ = v ≫ r₁ → u ≫ r₂ = v ≫ r₂ → u = v) →
      (∃ δ : X ⟶ R, δ ≫ r₁ = 𝟙 X ∧ δ ≫ r₂ = 𝟙 X) → IsInternalEqRel r₁ r₂)
    {A Q₁ Q₂ : C} (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) [hq₁ : IsRegularEpi q₁] [hq₂ : IsRegularEpi q₂] :
    ∃ (P : C) (i₁ : Q₁ ⟶ P) (i₂ : Q₂ ⟶ P), IsRegularPushout q₁ q₂ i₁ i₂ := by
  let r₁₀ := pullback.fst q₁ q₁; let r₁₁ := pullback.snd q₁ q₁
  let r₂₀ := pullback.fst q₂ q₂; let r₂₁ := pullback.snd q₂ q₂
  let δ₁ : A ⟶ pullback q₁ q₁ := pullback.lift (𝟙 A) (𝟙 A) rfl
  let δ₂ : A ⟶ pullback q₂ q₂ := pullback.lift (𝟙 A) (𝟙 A) rfl
  let S := pullback r₁₁ r₂₀
  let φ := Limits.prod.lift (pullback.fst r₁₁ r₂₀ ≫ r₁₀) (pullback.snd r₁₁ r₂₀ ≫ r₂₁)
  let fac := Regular.strongEpiMonoFactorisation φ
  let t₀ := fac.m ≫ Limits.prod.fst; let t₁ := fac.m ≫ Limits.prod.snd
  have hmono_t : ∀ ⦃W : C⦄ ⦃u v : W ⟶ fac.I⦄, u ≫ t₀ = v ≫ t₀ → u ≫ t₁ = v ≫ t₁ → u = v :=
    fun _ _ _ h₀ h₁ ↦ (cancel_mono fac.m).mp (Limits.prod.hom_ext
      (by simpa [t₀] using h₀) (by simpa [t₁] using h₁))
  let δS : A ⟶ S := pullback.lift δ₁ δ₂ (by simp [δ₁, δ₂, r₁₁, r₂₀])
  have hδt₀ : (δS ≫ fac.e) ≫ t₀ = 𝟙 A := by
    dsimp [t₀, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]; simp [δ₁, r₁₀]
  have hδt₁ : (δS ≫ fac.e) ≫ t₁ = 𝟙 A := by
    dsimp [t₁, δS, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]; simp [δ₂, r₂₁]
  obtain ⟨_, f₀, hkp₀⟩ := hExact.exists_isKernelPair (hM hmono_t ⟨δS ≫ fac.e, hδt₀, hδt₁⟩)
  obtain ⟨hcoeq, hkpπ⟩ :=
    ((isEffectiveEqRel_iff t₀ t₁).mpr ⟨_, f₀, hkp₀⟩).hasCoequalizer_and_isKernelPair
  let P := @coequalizer _ _ _ _ t₀ t₁ hcoeq
  let π : A ⟶ P := @coequalizer.π _ _ _ _ t₀ t₁ hcoeq
  have hπ : IsRegularEpi π := ⟨⟨@coequalizerRegular _ _ _ _ t₀ t₁ hcoeq⟩⟩
  let j₁ : pullback q₁ q₁ ⟶ S := pullback.lift (𝟙 _) (r₁₁ ≫ δ₂) (by simp [δ₂, r₂₀])
  let j₂ : pullback q₂ q₂ ⟶ S := pullback.lift (r₂₀ ≫ δ₁) (𝟙 _) (by simp [δ₁, r₁₁])
  have hj₁₀ : (j₁ ≫ fac.e) ≫ t₀ = r₁₀ := by
    dsimp [t₀, j₁, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst, pullback.lift_fst_assoc, id_comp]
  have hj₁₁ : (j₁ ≫ fac.e) ≫ t₁ = r₁₁ := by
    dsimp [t₁, j₁, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd]; simp [δ₂, r₂₁]
  have hj₂₀ : (j₂ ≫ fac.e) ≫ t₀ = r₂₀ := by
    dsimp [t₀, j₂, φ]; rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_fst]; simp [δ₁, r₁₀]
  have hj₂₁ : (j₂ ≫ fac.e) ≫ t₁ = r₂₁ := by
    dsimp [t₁, j₂, φ]
    rw [assoc, ← assoc fac.e, fac.fac, Limits.prod.lift_snd, pullback.lift_snd_assoc, id_comp]
  let hc₁ :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₁)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₁)
  let hc₂ :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct q₂)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback q₂)
  let i₁ : Q₁ ⟶ P := hc₁.desc (Cofork.ofπ π (by
    calc r₁₀ ≫ π = ((j₁ ≫ fac.e) ≫ t₀) ≫ π := congrArg (· ≫ π) hj₁₀.symm
      _ = (j₁ ≫ fac.e) ≫ t₀ ≫ π := by rw [assoc]
      _ = (j₁ ≫ fac.e) ≫ t₁ ≫ π := by rw [@coequalizer.condition _ _ _ _ t₀ t₁ hcoeq]
      _ = ((j₁ ≫ fac.e) ≫ t₁) ≫ π := by simp only [assoc]
      _ = r₁₁ ≫ π := congrArg (· ≫ π) hj₁₁))
  let i₂ : Q₂ ⟶ P := hc₂.desc (Cofork.ofπ π (by
    calc r₂₀ ≫ π = ((j₂ ≫ fac.e) ≫ t₀) ≫ π := congrArg (· ≫ π) hj₂₀.symm
      _ = (j₂ ≫ fac.e) ≫ t₀ ≫ π := by rw [assoc]
      _ = (j₂ ≫ fac.e) ≫ t₁ ≫ π := by rw [@coequalizer.condition _ _ _ _ t₀ t₁ hcoeq]
      _ = ((j₂ ≫ fac.e) ≫ t₁) ≫ π := by simp only [assoc]
      _ = r₂₁ ≫ π := congrArg (· ≫ π) hj₂₁))
  have hi₁_fac : q₁ ≫ i₁ = π := Cofork.IsColimit.π_desc hc₁
  have hi₂_fac : q₂ ≫ i₂ = π := Cofork.IsColimit.π_desc hc₂
  have hw : q₁ ≫ i₁ = q₂ ≫ i₂ := hi₁_fac.trans hi₂_fac.symm
  have : StrongEpi (q₁ ≫ i₁) := hi₁_fac ▸ inferInstance
  have : StrongEpi i₁ := strongEpi_of_strongEpi q₁ i₁
  have hi₁ : IsRegularEpi i₁ := isRegularEpi_of_strongEpi i₁
  have : StrongEpi (q₂ ≫ i₂) := hi₂_fac ▸ inferInstance
  have : StrongEpi i₂ := strongEpi_of_strongEpi q₂ i₂
  have hi₂ : IsRegularEpi i₂ := isRegularEpi_of_strongEpi i₂
  have he₀ : fac.e ≫ t₀ = pullback.fst r₁₁ r₂₀ ≫ r₁₀ := by
    dsimp [t₀, φ]; rw [← assoc, fac.fac, Limits.prod.lift_fst]
  have he₁ : fac.e ≫ t₁ = pullback.snd r₁₁ r₂₀ ≫ r₂₁ := by
    dsimp [t₁, φ]; rw [← assoc, fac.fac, Limits.prod.lift_snd]
  have hkpDiag : IsKernelPair (q₁ ≫ i₁) t₀ t₁ := hi₁_fac ▸ hkpπ
  let l := pullback.lift q₂ q₁ hw.symm; let m : S ⟶ A := pullback.fst r₁₁ r₂₀ ≫ r₁₁
  let k₁ : fac.I ⟶ pullback i₂ (q₁ ≫ i₁) :=
    pullback.lift (t₁ ≫ q₂) t₀ (by rw [assoc, ← hw, ← hkpDiag.w])
  have : IsRegularEpi k₁ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_bot (by
      have hr : k₁ ≫ pullback.snd i₂ (q₁ ≫ i₁) = t₀ := by simp [k₁]
      rw [hr, ← hw]; exact hkpDiag.flip)
      (by simp [k₁]) (IsPullback.of_hasPullback i₂ (q₁ ≫ i₁))) hq₂
  let k₂ : pullback i₂ (q₁ ≫ i₁) ⟶ pullback i₂ i₁ :=
    pullback.lift (pullback.fst i₂ (q₁ ≫ i₁)) (pullback.snd i₂ (q₁ ≫ i₁) ≫ q₁)
      (by rw [assoc, pullback.condition])
  have : IsRegularEpi k₂ := Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_bot (by
      have hr : k₂ ≫ pullback.fst i₂ i₁ = pullback.fst i₂ (q₁ ≫ i₁) := by simp [k₂]
      rw [hr]; exact (IsPullback.of_hasPullback i₂ (q₁ ≫ i₁)).flip)
      (by simp [k₂]) (IsPullback.of_hasPullback i₂ i₁).flip) hq₁
  have hml : m ≫ l = fac.e ≫ k₁ ≫ k₂ := pullback.hom_ext
    (by
      have hm₂ : m = pullback.snd r₁₁ r₂₀ ≫ r₂₀ := pullback.condition
      calc (m ≫ l) ≫ pullback.fst i₂ i₁
        _ = (pullback.snd r₁₁ r₂₀ ≫ r₂₁) ≫ q₂ := by
            simp only [l, hm₂, assoc, pullback.lift_fst]
            rw [pullback.condition (f := q₂) (g := q₂)]
        _ = (fac.e ≫ k₁ ≫ k₂) ≫ pullback.fst i₂ i₁ := by rw [← he₁]; simp [k₁, k₂])
    (by
      calc (m ≫ l) ≫ pullback.snd i₂ i₁
        _ = (pullback.fst r₁₁ r₂₀ ≫ r₁₀) ≫ q₁ := by
            simp only [l, m, assoc, pullback.lift_snd]
            rw [← pullback.condition (f := q₁) (g := q₁)]
        _ = (fac.e ≫ k₁ ≫ k₂) ≫ pullback.snd i₂ i₁ := by rw [← he₀]; simp [k₁, k₂])
  have : StrongEpi (m ≫ l) := hml ▸ strongEpi_comp fac.e (k₁ ≫ k₂)
  have : StrongEpi l := strongEpi_of_strongEpi m l
  have hl : IsRegularEpi l := isRegularEpi_of_strongEpi l
  exact ⟨P, i₁, i₂, (isRegularPushout_iff_of_hasPullback q₁ q₂ i₁ i₂).mpr
    ⟨hw, hq₁, hq₂, hi₁, hi₂, hl⟩⟩

/-- **Carboni--Kelly--Pedicchio Pushout Existence**: in a Barr-exact Mal'tsev category, every span
of regular epimorphisms admits a pushout. -/
theorem hasPushout_of_isBarrExact_of_isMaltsev [HasFiniteLimits C] (hExact : IsBarrExact C)
    (hM : IsMaltsev C) {A Q₁ Q₂ : C} (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂)
    [IsRegularEpi q₁] [IsRegularEpi q₂] : HasPushout q₁ q₂ := by
  have : Regular C := hExact.regular
  obtain ⟨_, _, _, hrp⟩ := maltsev_exists_regularPushout hExact
    (fun _ _ _ _ ↦ hM.isInternalEqRel_of_jointlyMono) q₁ q₂
  exact hrp.isPushout.hasPushout

/-- **Carboni--Kelly--Pedicchio Regular Pushout Theorem**: in a Barr-exact Mal'tsev category, every
pushout square of regular epimorphisms is a regular pushout. -/
theorem isRegularPushout_of_isPushout_of_isMaltsev [HasFiniteLimits C]
    (hExact : IsBarrExact C) (hM : IsMaltsev C) {A Q₁ Q₂ P : C}
    {q₁ : A ⟶ Q₁} {q₂ : A ⟶ Q₂} {i₁ : Q₁ ⟶ P} {i₂ : Q₂ ⟶ P}
    [hq₁ : IsRegularEpi q₁] [hq₂ : IsRegularEpi q₂] (hpo : IsPushout q₁ q₂ i₁ i₂) :
    IsRegularPushout q₁ q₂ i₁ i₂ := by
  have : Regular C := hExact.regular
  obtain ⟨P₀, i₁', i₂', hrp'⟩ := maltsev_exists_regularPushout hExact
    (fun _ _ _ _ ↦ hM.isInternalEqRel_of_jointlyMono) q₁ q₂
  have hpo' : IsPushout q₁ q₂ i₁' i₂' := hrp'.isPushout
  let e : P₀ ≅ P := hpo'.isColimit.coconePointUniqueUpToIso hpo.isColimit
  have he₁ : i₁' ≫ e.hom = i₁ :=
    hpo'.isColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.left
  have he₂ : i₂' ≫ e.hom = i₂ :=
    hpo'.isColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit WalkingSpan.right
  have hi₁ : IsRegularEpi i₁ := ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (Iso.refl Q₁) e (by simp [he₁]))
    (IsRegularEpi.getStruct i₁' (h := hrp'.isRegularEpi_right))⟩⟩
  have hi₂ : IsRegularEpi i₂ := ⟨⟨RegularEpi.ofArrowIso
    (Arrow.isoMk (Iso.refl Q₂) e (by simp [he₂]))
    (IsRegularEpi.getStruct i₂' (h := hrp'.isRegularEpi_bot))⟩⟩
  obtain ⟨R, p₁, p₂, hp', hr⟩ := hrp'.choose_spec.2.2.2.2
  have hp : IsPullback p₁ p₂ i₂ i₁ := hp'.of_iso (Iso.refl R) (Iso.refl Q₂) (Iso.refl Q₁) e
    (by simp) (by simp) (by simpa using he₂) (by simpa using he₁)
  have hlift : hp.lift q₂ q₁ hpo.w.symm = hp'.lift q₂ q₁ hrp'.w.symm :=
    hp'.hom_ext (by rw [hp.lift_fst, hp'.lift_fst]) (by rw [hp.lift_snd, hp'.lift_snd])
  exact ⟨hpo.w, hq₁, hq₂, hi₁, hi₂, R, p₁, p₂, hp, hlift ▸ hr⟩

/-- In a Barr-exact Mal'tsev category, the span `(G.d, G.c)` of any internal reflexive graph `G`
admits a pushout `π₀(G)`. -/
lemma hasPushout_reflGraph_d_c [HasFiniteLimits C] (hExact : IsBarrExact C) (hM : IsMaltsev C)
    (G : InternalReflGraph C) : HasPushout G.d G.c := by
  have : IsSplitEpi G.d := ⟨⟨{ section_ := G.e, id := G.ed }⟩⟩
  have : IsSplitEpi G.c := ⟨⟨{ section_ := G.e, id := G.ec }⟩⟩
  exact hasPushout_of_isBarrExact_of_isMaltsev hExact hM G.d G.c

/-- In a Barr-exact Mal'tsev category, if the pushout apex `P` of `(G.d, G.c)` for an internal
reflexive graph `G` is a zero object, then `G` is connected. -/
lemma isConnectedReflGraph_of_isZero_pushout [HasFiniteLimits C] (hExact : IsBarrExact C)
    (hM : IsMaltsev C) {G : InternalReflGraph C} {P : C} {i₁ i₂ : G.G₀ ⟶ P}
    (hpo : IsPushout G.d G.c i₁ i₂) (hP : IsZero P) : IsConnectedReflGraph G := by
  have : IsSplitEpi G.d := ⟨⟨{ section_ := G.e, id := G.ed }⟩⟩
  have : IsSplitEpi G.c := ⟨⟨{ section_ := G.e, id := G.ec }⟩⟩
  have hrp : IsRegularPushout G.d G.c i₁ i₂ :=
    isRegularPushout_of_isPushout_of_isMaltsev hExact hM hpo
  have hw_pb : (Limits.prod.snd : G.G₀ ⨯ G.G₀ ⟶ G.G₀) ≫ i₂ =
      (Limits.prod.fst : G.G₀ ⨯ G.G₀ ⟶ G.G₀) ≫ i₁ := hP.eq_of_tgt _ _
  have hpb : IsPullback (Limits.prod.snd : G.G₀ ⨯ G.G₀ ⟶ G.G₀)
      (Limits.prod.fst : G.G₀ ⨯ G.G₀ ⟶ G.G₀) i₂ i₁ :=
    ⟨⟨hw_pb⟩, ⟨PullbackCone.IsLimit.mk hw_pb
      (fun s ↦ Limits.prod.lift s.snd s.fst)
      (fun _ ↦ Limits.prod.lift_snd _ _)
      (fun _ ↦ Limits.prod.lift_fst _ _)
      (fun _ _ hm₁ hm₂ ↦ Limits.prod.hom_ext (by simpa using hm₂) (by simpa using hm₁))⟩⟩
  have hlift : hpb.lift G.c G.d hrp.w.symm = Limits.prod.lift G.d G.c :=
    Limits.prod.hom_ext (by simp) (by simp)
  rw [isConnectedReflGraph_iff, ← hlift]
  exact hrp.isRegularEpi_lift hpb

/-- In a pointed Barr-exact Mal'tsev category, for any pushout `hpo : IsPushout G.d G.c i₁ i₂` of
an internal reflexive graph `G`, the morphism `Limits.prod.lift G.d G.c` is an epimorphism if and
only if the pushout apex `P` is a zero object. -/
theorem epi_prod_lift_iff_isZero_pushout [HasZeroMorphisms C] [HasFiniteLimits C]
    (hExact : IsBarrExact C) (hM : IsMaltsev C) {G : InternalReflGraph C} {P : C}
    {i₁ i₂ : G.G₀ ⟶ P} (hpo : IsPushout G.d G.c i₁ i₂) :
    Epi (Limits.prod.lift G.d G.c) ↔ IsZero P := by
  refine ⟨fun hepi ↦ ?_, fun hP ↦ ?_⟩
  · have heq : (Limits.prod.fst : G.G₀ ⨯ G.G₀ ⟶ G.G₀) ≫ i₁ =
        (Limits.prod.snd : G.G₀ ⨯ G.G₀ ⟶ G.G₀) ≫ i₂ :=
      (cancel_epi (Limits.prod.lift G.d G.c)).mp (by
        rw [← assoc, Limits.prod.lift_fst, ← assoc, Limits.prod.lift_snd, hpo.w])
    have hi₁ : i₁ = 0 := by
      simpa using Limits.prod.lift (𝟙 G.G₀) (0 : G.G₀ ⟶ G.G₀) ≫= heq
    have hi₂ : i₂ = 0 := by
      simpa using (Limits.prod.lift (0 : G.G₀ ⟶ G.G₀) (𝟙 G.G₀) ≫= heq).symm
    have hid : 𝟙 P = 0 := hpo.hom_ext
      (by rw [comp_id, comp_zero, hi₁]) (by rw [comp_id, comp_zero, hi₂])
    exact ⟨fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← id_comp f, hid, zero_comp] }⟩,
      fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← comp_id f, hid, comp_zero] }⟩⟩
  · exact
      (IsRegularEpi.getStruct _ (h := isConnectedReflGraph_of_isZero_pushout hExact hM hpo hP)).epi

/-- In a pointed Barr-exact Mal'tsev category, if `Limits.prod.lift G.d G.c` is an epimorphism for
an internal reflexive graph `G`, then `G` is connected. -/
theorem isConnectedReflGraph_of_epi_prod_lift [HasZeroMorphisms C] [HasFiniteLimits C]
    (hExact : IsBarrExact C) (hM : IsMaltsev C) (G : InternalReflGraph C)
    (h : Epi (Limits.prod.lift G.d G.c)) : IsConnectedReflGraph G := by
  have := hasPushout_reflGraph_d_c hExact hM G
  have hpo := IsPushout.of_hasPushout G.d G.c
  exact isConnectedReflGraph_of_isZero_pushout hExact hM hpo
    ((epi_prod_lift_iff_isZero_pushout hExact hM hpo).mp h)

/-- In a pointed Barr-exact Mal'tsev category, an internal reflexive graph `G` is connected if and
only if the apex `P` of a pushout `hpo : IsPushout G.d G.c i₁ i₂` is a zero object. -/
theorem isConnectedReflGraph_iff_isZero_pushout [HasZeroMorphisms C] [HasFiniteLimits C]
    (hExact : IsBarrExact C) (hM : IsMaltsev C) {G : InternalReflGraph C} {P : C}
    {i₁ i₂ : G.G₀ ⟶ P} (hpo : IsPushout G.d G.c i₁ i₂) :
    IsConnectedReflGraph G ↔ IsZero P :=
  ⟨fun h ↦
    (epi_prod_lift_iff_isZero_pushout hExact hM hpo).mp (IsRegularEpi.getStruct _ (h := h)).epi,
    isConnectedReflGraph_of_isZero_pushout hExact hM hpo⟩

end MaltsevCategoriesAndPushouts

end Papers.arxiv_2311_07489
