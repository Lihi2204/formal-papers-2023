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

public import PaperLib.CategoryTheory.RegularCategory.InternalAction
public import Papers.arxiv_2311_07489.ReflexiveGraphs
public import Papers.arxiv_2311_07489.RelativeCommutativity

/-!
# Multiplicative Graphs, Star-Multiplicative Graphs, and Internal Groupoids

This module formalizes the second half of Section 3.2 of Bo Shan Deval and Tim Van der Linden,
*Twisted Commutators and Internal Crossed Modules* (`arXiv:2311.07489v1`), developing
multiplicative and star-multiplicative internal reflexive graphs, showing that every multiplicative
graph in a pointed protomodular category is star-multiplicative, establishing the canonical split
short exact sequence and relative-commutator characterization of star-multiplicativity, and proving
the Carboni--Pedicchio--Pirovano equivalence between internal groupoids and multiplicative
reflexive graphs in finitely complete Bourn-protomodular categories.

## Main declarations
- `Papers.arxiv_2311_07489.isJointlyStronglyEpi_of_splitShortExact`: in any pointed protomodular
  category with pullbacks and kernels, the kernel and section `(S.k, S.s)` of any
  `S : SplitShortExact C` are jointly strongly epimorphic.
- `Papers.arxiv_2311_07489.multInl`, `Papers.arxiv_2311_07489.multInr`,
  `Papers.arxiv_2311_07489.IsMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.isMultiplicativeGraph_iff`: multiplicative reflexive graphs.
- `Papers.arxiv_2311_07489.starInl`, `Papers.arxiv_2311_07489.starInr`,
  `Papers.arxiv_2311_07489.IsStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_of_isKernel`: star-multiplicative
  reflexive graphs and invariance under kernel choice.
- `Papers.arxiv_2311_07489.starSplitShortExact`,
  `Papers.arxiv_2311_07489.starSplitExtOver`,
  `Papers.arxiv_2311_07489.IsMultiplicativeGraph.isStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_relCommute`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_relCommutator_eq_bot`: canonical split
  extension of a reflexive graph, implication from multiplicativity to star-multiplicativity, and
  characterization via `RelCommute` and `relCommutator`.
- `Papers.arxiv_2311_07489.isInternalGroupoid_iff_isMultiplicativeGraph`: Carboni--Pedicchio--
  Pirovano theorem equating internal groupoids and multiplicative reflexive graphs.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- `\label{def:(star-)mult graph}` ↔ `Papers.arxiv_2311_07489.multInl`,
  `Papers.arxiv_2311_07489.multInr`, `Papers.arxiv_2311_07489.IsMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.starInl`, `Papers.arxiv_2311_07489.starInr`,
  `Papers.arxiv_2311_07489.IsStarMultiplicativeGraph`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_of_isKernel`
- `\label{rem:mult implies star-mult}` ↔
  `Papers.arxiv_2311_07489.IsMultiplicativeGraph.isStarMultiplicativeGraph`
- `\label{rem:star-mult commut}` ↔ `Papers.arxiv_2311_07489.starSplitShortExact`,
  `Papers.arxiv_2311_07489.starSplitExtOver`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_relCommute`,
  `Papers.arxiv_2311_07489.isStarMultiplicativeGraph_iff_relCommutator_eq_bot`
- Section 3.2 (Carboni--Pedicchio--Pirovano, L900) ↔
  `Papers.arxiv_2311_07489.isInternalGroupoid_iff_isMultiplicativeGraph`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc equalizer.lift_ι equalizer.lift_ι_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

/-- In a pointed protomodular category with pullbacks and kernels, the kernel inclusion `S.k` and
section `S.s` of any split short exact sequence `S : SplitShortExact C` are jointly strongly
epimorphic. -/
theorem isJointlyStronglyEpi_of_splitShortExact {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] [HasPullbacks C] [HasKernels C] (hP : IsProtomodular C)
    (S : SplitShortExact C) : IsJointlyStronglyEpi S.k S.s := by
  rw [isJointlyStronglyEpi_iff]
  intro M m _ ⟨uk, huk⟩ ⟨us, hus⟩
  have hB : IsBournProtomodular C := hP.isBournProtomodular
  let Q : PtCat S.B := ⟨S.A, S.f, S.s, S.sec⟩
  let z : (0 : C) ⟶ S.B := 0
  have hfst_f : pullback.fst Q.p z ≫ S.f = 0 := by
    change pullback.fst Q.p z ≫ Q.p = 0
    rw [pullback.condition, comp_zero]
  let l : pullback Q.p z ⟶ S.K := S.lift (pullback.fst Q.p z) hfst_f
  have hl : l ≫ S.k = pullback.fst Q.p z := S.lift_k (pullback.fst Q.p z) hfst_f
  exact isIso_of_mono_of_ptCat_pullback_fac hB z Q m us hus (l ≫ uk)
    (by rw [assoc, huk, hl])

section Multiplicative
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Left unit inclusion `(𝟙 G.G₁, G.d ≫ G.e) : G.G₁ ⟶ pullback G.d G.c`. -/
noncomputable def multInl (G : InternalReflGraph C) : G.G₁ ⟶ pullback G.d G.c :=
  pullback.lift (𝟙 G.G₁) (G.d ≫ G.e) (by simp)

/-- Definitional unfolding of `multInl`. -/
lemma multInl_def (G : InternalReflGraph C) :
    multInl G = pullback.lift (𝟙 G.G₁) (G.d ≫ G.e) (by simp) := by
  rfl

@[reassoc (attr := simp), grind =]
lemma multInl_fst (G : InternalReflGraph C) :
    multInl G ≫ pullback.fst G.d G.c = 𝟙 G.G₁ := pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma multInl_snd (G : InternalReflGraph C) :
    multInl G ≫ pullback.snd G.d G.c = G.d ≫ G.e := pullback.lift_snd _ _ _

/-- Right unit inclusion `(G.c ≫ G.e, 𝟙 G.G₁) : G.G₁ ⟶ pullback G.d G.c`. -/
noncomputable def multInr (G : InternalReflGraph C) : G.G₁ ⟶ pullback G.d G.c :=
  pullback.lift (G.c ≫ G.e) (𝟙 G.G₁) (by simp)

/-- Definitional unfolding of `multInr`. -/
lemma multInr_def (G : InternalReflGraph C) :
    multInr G = pullback.lift (G.c ≫ G.e) (𝟙 G.G₁) (by simp) := by
  rfl

@[reassoc (attr := simp), grind =]
lemma multInr_fst (G : InternalReflGraph C) :
    multInr G ≫ pullback.fst G.d G.c = G.c ≫ G.e := pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma multInr_snd (G : InternalReflGraph C) :
    multInr G ≫ pullback.snd G.d G.c = 𝟙 G.G₁ := pullback.lift_snd _ _ _

/-- An internal reflexive graph `G` is multiplicative if there exists a multiplication morphism
`m : pullback G.d G.c ⟶ G.G₁` satisfying `multInl G ≫ m = 𝟙 G.G₁` and
`multInr G ≫ m = 𝟙 G.G₁`. -/
def IsMultiplicativeGraph (G : InternalReflGraph C) : Prop :=
  ∃ m : pullback G.d G.c ⟶ G.G₁, multInl G ≫ m = 𝟙 G.G₁ ∧ multInr G ≫ m = 𝟙 G.G₁

/-- Definitional characterization of `IsMultiplicativeGraph`. -/
@[simp, grind =]
lemma isMultiplicativeGraph_iff (G : InternalReflGraph C) :
    IsMultiplicativeGraph G ↔
      ∃ m : pullback G.d G.c ⟶ G.G₁, multInl G ≫ m = 𝟙 G.G₁ ∧ multInr G ≫ m = 𝟙 G.G₁ := Iff.rfl

end Multiplicative

section StarMultiplicative
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C] [HasKernels C]

/-- Left star-multiplication inclusion
`(kernel.ι G.d, 0) : kernel G.d ⟶ pullback G.d (reflGraphNormalization G)`. -/
noncomputable def starInl (G : InternalReflGraph C) :
    kernel G.d ⟶ pullback G.d (reflGraphNormalization G) :=
  pullback.lift (kernel.ι G.d) 0 (by simp)

/-- Definitional unfolding of `starInl`. -/
lemma starInl_def (G : InternalReflGraph C) :
    starInl G = pullback.lift (kernel.ι G.d) 0 (by simp) := by
  rfl

@[reassoc (attr := simp), grind =]
lemma starInl_fst (G : InternalReflGraph C) :
    starInl G ≫ pullback.fst G.d (reflGraphNormalization G) = kernel.ι G.d :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma starInl_snd (G : InternalReflGraph C) :
    starInl G ≫ pullback.snd G.d (reflGraphNormalization G) = 0 :=
  pullback.lift_snd _ _ _

/-- Right star-multiplication inclusion
`(reflGraphNormalization G ≫ G.e, 𝟙 (kernel G.d)) :
kernel G.d ⟶ pullback G.d (reflGraphNormalization G)`. -/
noncomputable def starInr (G : InternalReflGraph C) :
    kernel G.d ⟶ pullback G.d (reflGraphNormalization G) :=
  pullback.lift (reflGraphNormalization G ≫ G.e) (𝟙 (kernel G.d))
    (by simp [reflGraphNormalization_def])

/-- Definitional unfolding of `starInr`. -/
lemma starInr_def (G : InternalReflGraph C) :
    starInr G = pullback.lift (reflGraphNormalization G ≫ G.e) (𝟙 (kernel G.d))
      (by simp [reflGraphNormalization_def]) := by
  rfl

@[reassoc (attr := simp), grind =]
lemma starInr_fst (G : InternalReflGraph C) :
    starInr G ≫ pullback.fst G.d (reflGraphNormalization G) = reflGraphNormalization G ≫ G.e :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp), grind =]
lemma starInr_snd (G : InternalReflGraph C) :
    starInr G ≫ pullback.snd G.d (reflGraphNormalization G) = 𝟙 (kernel G.d) :=
  pullback.lift_snd _ _ _

/-- An internal reflexive graph `G` is star-multiplicative if there exists a star-multiplication
morphism `ζ : pullback G.d (reflGraphNormalization G) ⟶ kernel G.d` satisfying
`starInl G ≫ ζ = 𝟙 (kernel G.d)` and `starInr G ≫ ζ = 𝟙 (kernel G.d)`. -/
def IsStarMultiplicativeGraph (G : InternalReflGraph C) : Prop :=
  ∃ ζ : pullback G.d (reflGraphNormalization G) ⟶ kernel G.d,
    starInl G ≫ ζ = 𝟙 (kernel G.d) ∧ starInr G ≫ ζ = 𝟙 (kernel G.d)

/-- Definitional characterization of `IsStarMultiplicativeGraph`. -/
@[simp, grind =]
lemma isStarMultiplicativeGraph_iff (G : InternalReflGraph C) :
    IsStarMultiplicativeGraph G ↔
      ∃ ζ : pullback G.d (reflGraphNormalization G) ⟶ kernel G.d,
        starInl G ≫ ζ = 𝟙 (kernel G.d) ∧ starInr G ≫ ζ = 𝟙 (kernel G.d) := Iff.rfl

/-- Characterization of `IsStarMultiplicativeGraph G` using any kernel `k : X ⟶ G.G₁` of `G.d`. -/
theorem isStarMultiplicativeGraph_iff_of_isKernel (G : InternalReflGraph C) {X : C} {k : X ⟶ G.G₁}
    {w : k ≫ G.d = 0} (hk : IsLimit (KernelFork.ofι k w)) :
    IsStarMultiplicativeGraph G ↔
      ∃ ζ : pullback G.d (k ≫ G.c) ⟶ X,
        pullback.lift k 0 (by simp [w]) ≫ ζ = 𝟙 X ∧
        pullback.lift ((k ≫ G.c) ≫ G.e) (𝟙 X) (by simp) ≫ ζ = 𝟙 X := by
  rw [isStarMultiplicativeGraph_iff]
  let e : X ≅ kernel G.d :=
    { hom := kernel.lift G.d k w
      inv := (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).1
      hom_inv_id := Fork.IsLimit.hom_ext hk (by
        have hi : (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).1 ≫ k =
            kernel.ι G.d :=
          (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).2
        change (kernel.lift G.d k w ≫ _) ≫ (KernelFork.ofι k w).ι = 𝟙 X ≫ (KernelFork.ofι k w).ι
        change (kernel.lift G.d k w ≫ _) ≫ k = 𝟙 X ≫ k
        rw [assoc, hi, kernel.lift_ι, id_comp])
      inv_hom_id := equalizer.hom_ext (by
        have hi : (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).1 ≫ k =
            kernel.ι G.d :=
          (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).2
        simp [hi]) }
  have he : e.hom ≫ kernel.ι G.d = k := kernel.lift_ι G.d k w
  have he_inv : e.inv ≫ k = kernel.ι G.d :=
    (KernelFork.IsLimit.lift' hk (kernel.ι G.d) (kernel.condition G.d)).2
  have he_norm : e.hom ≫ reflGraphNormalization G = k ≫ G.c := by
    rw [reflGraphNormalization_def, ← assoc, he]
  have he_inv_norm : e.inv ≫ (k ≫ G.c) = reflGraphNormalization G := by
    rw [← he_norm, e.inv_hom_id_assoc]
  let ePb : pullback G.d (k ≫ G.c) ≅ pullback G.d (reflGraphNormalization G) :=
    { hom := pullback.lift (pullback.fst G.d (k ≫ G.c)) (pullback.snd G.d (k ≫ G.c) ≫ e.hom)
        (by rw [assoc, he_norm, pullback.condition])
      inv := pullback.lift (pullback.fst G.d (reflGraphNormalization G))
        (pullback.snd G.d (reflGraphNormalization G) ≫ e.inv)
        (by rw [assoc, he_inv_norm, pullback.condition])
      hom_inv_id := pullback.hom_ext (by simp) (by simp)
      inv_hom_id := pullback.hom_ext (by simp) (by simp) }
  have hInl : pullback.lift k 0 (by simp [w]) ≫ ePb.hom = e.hom ≫ starInl G :=
    pullback.hom_ext (by dsimp [ePb]; simp [he]) (by dsimp [ePb]; simp)
  have hInr : pullback.lift ((k ≫ G.c) ≫ G.e) (𝟙 X) (by simp) ≫ ePb.hom = e.hom ≫ starInr G :=
    pullback.hom_ext (by dsimp [ePb]; simp [← he_norm]) (by dsimp [ePb]; simp)
  refine ⟨fun ⟨ζ, h₁, h₂⟩ ↦ ⟨ePb.hom ≫ ζ ≫ e.inv, ?_, ?_⟩,
    fun ⟨ζ, h₁, h₂⟩ ↦ ⟨ePb.inv ≫ ζ ≫ e.hom, ?_, ?_⟩⟩
  · rw [← assoc, hInl, assoc, ← assoc (starInl G), h₁, id_comp, e.hom_inv_id]
  · rw [← assoc, hInr, assoc, ← assoc (starInr G), h₂, id_comp, e.hom_inv_id]
  · have hInl' : starInl G ≫ ePb.inv = e.inv ≫ pullback.lift k 0 (by simp [w]) :=
      pullback.hom_ext (by dsimp [ePb]; simp [he_inv]) (by dsimp [ePb]; simp)
    rw [← assoc, hInl', assoc, ← assoc _ ζ, h₁, id_comp, e.inv_hom_id]
  · have hInr' : starInr G ≫ ePb.inv = e.inv ≫ pullback.lift ((k ≫ G.c) ≫ G.e) (𝟙 X) (by simp) :=
      pullback.hom_ext
        (by dsimp [ePb]; rw [assoc, pullback.lift_fst, starInr_fst, assoc, pullback.lift_fst,
          ← assoc e.inv, he_inv_norm])
        (by dsimp [ePb]; simp)
    rw [← assoc, hInr', assoc, ← assoc _ ζ, h₂, id_comp, e.inv_hom_id]

/-- The canonical split short exact sequence
`0 ⟶ kernel G.d ⟶ pullback G.d (reflGraphNormalization G) ⇄ kernel G.d ⟶ 0` associated to an
internal reflexive graph `G`. -/
@[expose, simps]
noncomputable def starSplitShortExact (G : InternalReflGraph C) : SplitShortExact C where
  K := kernel G.d
  A := pullback G.d (reflGraphNormalization G)
  B := kernel G.d
  k := starInl G
  f := pullback.snd G.d (reflGraphNormalization G)
  s := starInr G
  w := starInl_snd G
  isKernel := KernelFork.IsLimit.ofι (starInl G) (starInl_snd G)
    (fun {_} f hf ↦ kernel.lift G.d (f ≫ pullback.fst G.d (reflGraphNormalization G))
      (by rw [assoc, pullback.condition, ← assoc, hf, zero_comp]))
    (fun {_} _ hf ↦ pullback.hom_ext (by simp) (by simp [hf]))
    (fun {_} _ _ _ hm ↦ equalizer.hom_ext (by
      simpa using hm =≫ pullback.fst G.d (reflGraphNormalization G)))
  sec := starInr_snd G

/-- Bundled `SplitExtOverCat` form of `starSplitShortExact G`. -/
@[expose, simps]
noncomputable def starSplitExtOver (G : InternalReflGraph C) :
    SplitExtOverCat (kernel G.d) (kernel G.d) where
  A := pullback G.d (reflGraphNormalization G)
  k := starInl G
  α := pullback.snd G.d (reflGraphNormalization G)
  β := starInr G
  w := starInl_snd G
  isKernel := (starSplitShortExact G).isKernel
  sec := starInr_snd G

/-- Star-multiplicativity of `G` is equivalent to `(starInl G, starInr G)`-commutativity of
`𝟙 (kernel G.d)` with itself. -/
lemma isStarMultiplicativeGraph_iff_relCommute (G : InternalReflGraph C) :
    IsStarMultiplicativeGraph G ↔
      RelCommute (starInl G) (starInr G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) := by
  rw [isStarMultiplicativeGraph_iff, relCommute_iff]

end StarMultiplicative

section StarMultiplicativeCriteria
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a pointed protomodular category with pullbacks and equalizers, every multiplicative internal
reflexive graph is star-multiplicative. -/
theorem IsMultiplicativeGraph.isStarMultiplicativeGraph [HasPullbacks C] [HasEqualizers C]
    (hC : IsProtomodular C) {G : InternalReflGraph C} (hG : IsMultiplicativeGraph G) :
    IsStarMultiplicativeGraph G := by
  rw [isMultiplicativeGraph_iff] at hG
  rw [isStarMultiplicativeGraph_iff]
  obtain ⟨m, hmL, hmR⟩ := hG
  let μ : pullback G.d (reflGraphNormalization G) ⟶ pullback G.d G.c :=
    pullback.lift (pullback.fst G.d (reflGraphNormalization G))
      (pullback.snd G.d (reflGraphNormalization G) ≫ kernel.ι G.d)
      (by rw [assoc, ← reflGraphNormalization_def, pullback.condition])
  have hInl_μ : starInl G ≫ μ = kernel.ι G.d ≫ multInl G :=
    pullback.hom_ext (by dsimp [μ]; simp) (by dsimp [μ]; simp)
  have hInr_μ : starInr G ≫ μ = kernel.ι G.d ≫ multInr G :=
    pullback.hom_ext
      (by dsimp [μ]; rw [assoc, pullback.lift_fst, starInr_fst, assoc, multInr_fst,
        reflGraphNormalization_def, assoc])
      (by dsimp [μ]; simp)
  have hInl_μm : starInl G ≫ μ ≫ m = kernel.ι G.d := by
    rw [← assoc, hInl_μ, assoc, hmL, comp_id]
  have hInr_μm : starInr G ≫ μ ≫ m = kernel.ι G.d := by
    rw [← assoc, hInr_μ, assoc, hmR, comp_id]
  have hzero : (μ ≫ m) ≫ G.d = 0 :=
    (starSplitShortExact G).hom_ext_of_isProtomodular hC
      (by dsimp [starSplitShortExact]; rw [← assoc, hInl_μm, kernel.condition, comp_zero])
      (by dsimp [starSplitShortExact]; rw [← assoc, hInr_μm, kernel.condition, comp_zero])
  refine ⟨kernel.lift G.d (μ ≫ m) hzero, ?_, ?_⟩
  · exact equalizer.hom_ext (by rw [assoc, kernel.lift_ι, hInl_μm, id_comp])
  · exact equalizer.hom_ext (by rw [assoc, kernel.lift_ι, hInr_μm, id_comp])

/-- In a homological category with binary coproducts, an internal reflexive graph `G` is
star-multiplicative if and only if the relative commutator
`relCommutator (starInl G) (starInr G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d))` vanishes. -/
theorem isStarMultiplicativeGraph_iff_relCommutator_eq_bot [HasZeroObject C] [Regular C]
    (hH : IsHomological C) (G : InternalReflGraph C)
    [HasBinaryCoproduct (kernel G.d) (kernel G.d)] :
    IsStarMultiplicativeGraph G ↔
      relCommutator (starInl G) (starInr G) (𝟙 (kernel G.d)) (𝟙 (kernel G.d)) = ⊥ := by
  have hks : IsJointlyStronglyEpi (starInl G) (starInr G) :=
    isJointlyStronglyEpi_of_splitShortExact hH.isProtomodular (starSplitShortExact G)
  rw [isStarMultiplicativeGraph_iff_relCommute]
  exact relCommute_iff_relCommutator_eq_bot (isNormalCategory_of_isHomological hH) hks
    (𝟙 (kernel G.d)) (𝟙 (kernel G.d))

end StarMultiplicativeCriteria

section GroupoidsAreMultiplicative
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

private lemma bourn_units_hom_ext (hB : IsBournProtomodular C) (G : InternalReflGraph C)
    {Z : C} {g₁ g₂ : pullback G.c G.d ⟶ Z}
    (hL : G.unitLeft ≫ g₁ = G.unitLeft ≫ g₂) (hR : G.unitRight ≫ g₁ = G.unitRight ≫ g₂) :
    g₁ = g₂ := by
  let Q : PtCat G.G₁ := ⟨pullback G.c G.d, pullback.fst G.c G.d, G.unitRight, G.unitRight_fst⟩
  have hfst : pullback.fst Q.p G.e =
      (pullback.fst Q.p G.e ≫ pullback.snd G.c G.d) ≫ G.unitLeft := by
    refine pullback.hom_ext ?_ (by rw [assoc, G.unitLeft_snd, comp_id])
    have hc : pullback.fst Q.p G.e ≫ pullback.fst G.c G.d = pullback.snd Q.p G.e ≫ G.e :=
      pullback.condition
    dsimp [Q] at hc ⊢
    rw [assoc, G.unitLeft_fst, assoc, ← pullback.condition_assoc, ← assoc, hc, assoc, G.ec_assoc]
  have : IsIso (equalizer.ι g₁ g₂) := isIso_of_mono_of_ptCat_pullback_fac hB G.e Q
    (equalizer.ι g₁ g₂) (equalizer.lift G.unitRight hR) (equalizer.lift_ι _ _)
    (pullback.fst Q.p G.e ≫ pullback.snd G.c G.d ≫ equalizer.lift G.unitLeft hL)
    (by rw [assoc, assoc, equalizer.lift_ι, ← assoc, ← hfst])
  exact (cancel_epi (equalizer.ι g₁ g₂)).mp (equalizer.condition g₁ g₂)

private lemma bourn_triple_hom_ext (hB : IsBournProtomodular C) (G : InternalReflGraph C)
    {Z : C} {g₁ g₂ : pullback (pullback.snd G.c G.d ≫ G.c) G.d ⟶ Z}
    (hL : pullback.lift (𝟙 (pullback G.c G.d)) (pullback.snd G.c G.d ≫ G.c ≫ G.e) (by simp) ≫ g₁ =
      pullback.lift (𝟙 (pullback G.c G.d)) (pullback.snd G.c G.d ≫ G.c ≫ G.e) (by simp) ≫ g₂)
    (hR : pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp) ≫ g₁ =
      pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp) ≫ g₂) : g₁ = g₂ := by
  let uL : pullback G.c G.d ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
    pullback.lift (𝟙 _) (pullback.snd G.c G.d ≫ G.c ≫ G.e) (by simp)
  let uR : G.G₁ ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
    pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp)
  let QL : PtCat (pullback G.c G.d) :=
    ⟨pullback (pullback.snd G.c G.d ≫ G.c) G.d, pullback.fst _ _, uL, pullback.lift_fst _ _ _⟩
  let e₂ : G.G₀ ⟶ pullback G.c G.d := G.e ≫ G.unitLeft
  have hfstL : pullback.fst QL.p e₂ =
      (pullback.fst QL.p e₂ ≫ pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d) ≫ uR := by
    refine pullback.hom_ext ?_ (by dsimp [uR]; rw [assoc, pullback.lift_snd, comp_id])
    have hc : pullback.fst QL.p e₂ ≫ pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d =
        pullback.snd QL.p e₂ ≫ e₂ := pullback.condition
    dsimp [QL, uR] at hc ⊢
    rw [assoc, pullback.lift_fst, assoc,
      ← pullback.condition_assoc (f := pullback.snd G.c G.d ≫ G.c) (g := G.d), ← assoc, hc, assoc]
    dsimp [e₂]; simp
  have : IsIso (equalizer.ι g₁ g₂) := isIso_of_mono_of_ptCat_pullback_fac hB e₂ QL
    (equalizer.ι g₁ g₂) (equalizer.lift uL hL) (equalizer.lift_ι _ _)
    (pullback.fst QL.p e₂ ≫ pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d ≫
      equalizer.lift uR hR)
    (by rw [assoc, assoc, equalizer.lift_ι, ← assoc, ← hfstL])
  exact (cancel_epi (equalizer.ι g₁ g₂)).mp (equalizer.condition g₁ g₂)

private lemma isIso_shear_of_units (hB : IsBournProtomodular C) (G : InternalReflGraph C)
    {m' : pullback G.c G.d ⟶ G.G₁} (hm'_d : m' ≫ G.d = pullback.fst G.c G.d ≫ G.d)
    (hL : G.unitLeft ≫ m' = 𝟙 G.G₁) (hR : G.unitRight ≫ m' = 𝟙 G.G₁) :
    IsIso (pullback.lift (pullback.fst G.c G.d) m' hm'_d.symm :
      pullback G.c G.d ⟶ pullback G.d G.d) := by
  let P₁ : PtCat G.G₁ := ⟨pullback G.c G.d, pullback.fst G.c G.d, G.unitRight, G.unitRight_fst⟩
  let P₂ : PtCat G.G₁ := ⟨pullback G.d G.d, pullback.fst G.d G.d,
    pullback.lift (𝟙 G.G₁) (𝟙 G.G₁) rfl, pullback.lift_fst _ _ _⟩
  let Φ : P₁ ⟶ P₂ := ⟨pullback.lift (pullback.fst G.c G.d) m' hm'_d.symm,
    by dsimp [P₁, P₂]; simp,
    by dsimp [P₁, P₂]; exact pullback.hom_ext (by simp) (by simp [hR])⟩
  have : (PtCat.pullback G.e).ReflectsIsomorphisms := isBournProtomodular_iff.mp hB G.e
  let e₁ : G.G₁ ≅ pullback P₁.p G.e :=
    { hom := pullback.lift G.unitLeft G.d (by dsimp [P₁]; simp)
      inv := pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d
      hom_inv_id := by simp
      inv_hom_id := by
        have hc : pullback.fst P₁.p G.e ≫ pullback.fst G.c G.d = pullback.snd P₁.p G.e ≫ G.e :=
          pullback.condition
        have hgd : (pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d) ≫ G.d = pullback.snd P₁.p G.e :=
          calc (pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d) ≫ G.d
            _ = pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d ≫ G.d := by rw [assoc]
            _ = pullback.fst P₁.p G.e ≫ pullback.fst G.c G.d ≫ G.c := by rw [pullback.condition]
            _ = (pullback.fst P₁.p G.e ≫ pullback.fst G.c G.d) ≫ G.c := by rw [assoc]
            _ = (pullback.snd P₁.p G.e ≫ G.e) ≫ G.c := by rw [hc]
            _ = pullback.snd P₁.p G.e := by rw [assoc, G.ec, comp_id]
        refine pullback.hom_ext ?_ (by rw [assoc, pullback.lift_snd, id_comp, hgd])
        rw [assoc, pullback.lift_fst, id_comp]
        refine pullback.hom_ext ?_ (by simp)
        calc ((pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d) ≫ G.unitLeft) ≫ pullback.fst G.c G.d
          _ = ((pullback.fst P₁.p G.e ≫ pullback.snd G.c G.d) ≫ G.d) ≫ G.e := by
              rw [assoc, G.unitLeft_fst]; simp only [assoc]
          _ = pullback.snd P₁.p G.e ≫ G.e := by rw [hgd]
          _ = pullback.fst P₁.p G.e ≫ pullback.fst G.c G.d := hc.symm }
  let u₂ : G.G₁ ⟶ pullback G.d G.d := pullback.lift (G.d ≫ G.e) (𝟙 G.G₁) (by simp)
  let e₂ : G.G₁ ≅ pullback P₂.p G.e :=
    { hom := pullback.lift u₂ G.d (by dsimp [P₂, u₂]; simp)
      inv := pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d
      hom_inv_id := by dsimp [u₂]; simp
      inv_hom_id := by
        have hc : pullback.fst P₂.p G.e ≫ pullback.fst G.d G.d = pullback.snd P₂.p G.e ≫ G.e :=
          pullback.condition
        have hgd : (pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d) ≫ G.d = pullback.snd P₂.p G.e :=
          calc (pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d) ≫ G.d
            _ = pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d ≫ G.d := by rw [assoc]
            _ = pullback.fst P₂.p G.e ≫ pullback.fst G.d G.d ≫ G.d := by rw [pullback.condition]
            _ = (pullback.fst P₂.p G.e ≫ pullback.fst G.d G.d) ≫ G.d := by rw [assoc]
            _ = (pullback.snd P₂.p G.e ≫ G.e) ≫ G.d := by rw [hc]
            _ = pullback.snd P₂.p G.e := by rw [assoc, G.ed, comp_id]
        refine pullback.hom_ext ?_ (by rw [assoc, pullback.lift_snd, id_comp, hgd])
        rw [assoc, pullback.lift_fst, id_comp]
        refine pullback.hom_ext ?_ (by simp [u₂])
        calc ((pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d) ≫ u₂) ≫ pullback.fst G.d G.d
          _ = ((pullback.fst P₂.p G.e ≫ pullback.snd G.d G.d) ≫ G.d) ≫ G.e := by
              dsimp [u₂]; rw [assoc, pullback.lift_fst]; simp only [assoc]
          _ = pullback.snd P₂.p G.e ≫ G.e := by rw [hgd]
          _ = pullback.fst P₂.p G.e ≫ pullback.fst G.d G.d := hc.symm }
  let ΦPb : pullback P₁.p G.e ⟶ pullback P₂.p G.e := ((PtCat.pullback G.e).map Φ).hom
  have hfac : e₁.hom ≫ ΦPb = e₂.hom :=
    pullback.hom_ext
      (pullback.hom_ext
        (by dsimp [e₁, e₂, u₂, Φ, ΦPb]; simp)
        (by dsimp [e₁, e₂, u₂, Φ, ΦPb]; simp [hL]))
      (by dsimp [e₁, e₂, ΦPb]; simp)
  have : IsIso ((PtCat.pullback G.e).map Φ).hom :=
    @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ e₁.isIso_hom e₂.isIso_hom hfac
  have : IsIso ((PtCat.pullback G.e).map Φ) := PtCat.isIso_of_isIso_hom _
  exact (PtCat.isIso_iff_isIso_hom Φ).mp (isIso_of_reflects_iso Φ (PtCat.pullback G.e))

/-- **Carboni--Pedicchio--Pirovano Theorem**: in a finitely complete Bourn-protomodular category,
an internal reflexive graph `G` is an internal groupoid if and only if it is multiplicative. -/
theorem isInternalGroupoid_iff_isMultiplicativeGraph (hB : IsBournProtomodular C)
    (G : InternalReflGraph C) : G.IsInternalGroupoid ↔ IsMultiplicativeGraph G := by
  rw [isMultiplicativeGraph_iff]
  refine ⟨fun ⟨m', _, _, _, _, _, hL, hR, _, _, _⟩ ↦ ?_, fun ⟨m, hmL, hmR⟩ ↦ ?_⟩
  · refine ⟨(pullbackSymmetry G.d G.c).hom ≫ m', ?_, ?_⟩
    · have h1 : multInl G ≫ (pullbackSymmetry G.d G.c).hom = G.unitLeft :=
        pullback.hom_ext (by simp [pullbackSymmetry]) (by simp [pullbackSymmetry])
      rw [← assoc, h1, hL]
    · have h2 : multInr G ≫ (pullbackSymmetry G.d G.c).hom = G.unitRight :=
        pullback.hom_ext (by simp [pullbackSymmetry]) (by simp [pullbackSymmetry])
      rw [← assoc, h2, hR]
  · let m' : pullback G.c G.d ⟶ G.G₁ := (pullbackSymmetry G.c G.d).hom ≫ m
    have hL : G.unitLeft ≫ m' = 𝟙 G.G₁ := by
      have h1 : G.unitLeft ≫ (pullbackSymmetry G.c G.d).hom = multInl G :=
        pullback.hom_ext (by simp [pullbackSymmetry]) (by simp [pullbackSymmetry])
      dsimp [m']; rw [← assoc, h1, hmL]
    have hR : G.unitRight ≫ m' = 𝟙 G.G₁ := by
      have h2 : G.unitRight ≫ (pullbackSymmetry G.c G.d).hom = multInr G :=
        pullback.hom_ext (by simp [pullbackSymmetry]) (by simp [pullbackSymmetry])
      dsimp [m']; rw [← assoc, h2, hmR]
    have hm'_d : m' ≫ G.d = pullback.fst G.c G.d ≫ G.d :=
      bourn_units_hom_ext hB G (by rw [← assoc, hL, id_comp, G.unitLeft_fst_assoc, G.ed, comp_id])
        (by rw [← assoc, hR, id_comp, G.unitRight_fst_assoc])
    have hm'_c : m' ≫ G.c = pullback.snd G.c G.d ≫ G.c :=
      bourn_units_hom_ext hB G (by rw [← assoc, hL, id_comp, G.unitLeft_snd_assoc])
        (by rw [← assoc, hR, id_comp, G.unitRight_snd_assoc, G.ec, comp_id])
    have hassoc : G.assocLeft m' hm'_c ≫ m' = G.assocRight m' hm'_d ≫ m' := by
      refine bourn_triple_hom_ext hB G ?_ ?_
      · have hL1 : pullback.lift (𝟙 (pullback G.c G.d)) (pullback.snd G.c G.d ≫ G.c ≫ G.e)
            (by simp) ≫ G.assocLeft m' hm'_c = m' ≫ G.unitRight :=
          pullback.hom_ext
            (by simp)
            (by rw [assoc, pullback.lift_snd, pullback.lift_snd, assoc, G.unitRight_snd,
              ← assoc m', hm'_c, assoc])
        have hL2_mid : pullback.lift (𝟙 (pullback G.c G.d)) (pullback.snd G.c G.d ≫ G.c ≫ G.e)
            (by simp) ≫ pullback.lift
              (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
              (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
              (by simpa only [assoc] using
                pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) =
            pullback.snd G.c G.d ≫ G.unitRight :=
          pullback.hom_ext (by simp) (by simp)
        have hL2 : pullback.lift (𝟙 (pullback G.c G.d)) (pullback.snd G.c G.d ≫ G.c ≫ G.e)
            (by simp) ≫ G.assocRight m' hm'_d = 𝟙 (pullback G.c G.d) :=
          pullback.hom_ext
            (by simp)
            (by rw [assoc, pullback.lift_snd, ← assoc, hL2_mid, assoc, hR, comp_id, id_comp])
        rw [← assoc, hL1, assoc, hR, comp_id, ← assoc, hL2, id_comp]
      · have hR1 : pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp) ≫
            G.assocLeft m' hm'_c = G.unitLeft :=
          pullback.hom_ext (by simp [hL]) (by simp)
        have hR2_mid : pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp) ≫
            pullback.lift
              (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
              (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
              (by simpa only [assoc] using
                pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) = G.unitLeft :=
          pullback.hom_ext (by simp) (by simp)
        have hR2 : pullback.lift (G.d ≫ G.e ≫ G.unitLeft) (𝟙 G.G₁) (by simp) ≫
            G.assocRight m' hm'_d = G.unitLeft :=
          pullback.hom_ext
            (by simp)
            (by rw [assoc, pullback.lift_snd, ← assoc, hR2_mid, hL, G.unitLeft_snd])
        rw [← assoc, hR1, hL, ← assoc, hR2, hL]
    let Φ : pullback G.c G.d ⟶ pullback G.d G.d :=
      pullback.lift (pullback.fst G.c G.d) m' hm'_d.symm
    have : IsIso Φ := isIso_shear_of_units hB G hm'_d hL hR
    let σ : G.G₁ ⟶ pullback G.c G.d :=
      pullback.lift (𝟙 G.G₁) (G.d ≫ G.e) (by simp) ≫ inv Φ
    have hσ_Φ : σ ≫ Φ = pullback.lift (𝟙 G.G₁) (G.d ≫ G.e) (by simp) := by
      dsimp [σ]; rw [assoc, IsIso.inv_hom_id, comp_id]
    have hσ_fst : σ ≫ pullback.fst G.c G.d = 𝟙 G.G₁ := by
      simpa [Φ] using hσ_Φ =≫ pullback.fst G.d G.d
    have hσ_m' : σ ≫ m' = G.d ≫ G.e := by
      simpa [Φ] using hσ_Φ =≫ pullback.snd G.d G.d
    let invG : G.G₁ ⟶ G.G₁ := σ ≫ pullback.snd G.c G.d
    have hinv_d : invG ≫ G.d = G.c := by
      dsimp [invG]; rw [assoc, ← pullback.condition, ← assoc, hσ_fst, id_comp]
    have hinv_c : invG ≫ G.c = G.d := by
      dsimp [invG]; rw [assoc, ← hm'_c, ← assoc, hσ_m', assoc, G.ec, comp_id]
    have hright : pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinv_d]) ≫ m' = G.d ≫ G.e := by
      have hσ_eq : pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinv_d]) = σ :=
        pullback.hom_ext (by simp [hσ_fst]) (by simp [invG])
      rw [hσ_eq, hσ_m']
    have hii_d : (invG ≫ invG) ≫ G.d = G.d := by rw [assoc, hinv_d, hinv_c]
    have hinv_right : pullback.lift invG (invG ≫ invG) (by rw [hinv_c, hii_d]) ≫ m' =
        G.c ≫ G.e := by
      have hfac : pullback.lift invG (invG ≫ invG) (by rw [hinv_c, hii_d]) =
          invG ≫ pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinv_d]) :=
        pullback.hom_ext (by simp) (by simp)
      rw [hfac, assoc, hright, ← assoc, hinv_d]
    have hii : invG ≫ invG = 𝟙 G.G₁ := by
      let t : G.G₁ ⟶ pullback (pullback.snd G.c G.d ≫ G.c) G.d :=
        pullback.lift (pullback.lift (𝟙 G.G₁) invG (by rw [id_comp, hinv_d])) (invG ≫ invG)
          (by rw [pullback.lift_snd_assoc, hinv_c, hii_d])
      have htL : t ≫ G.assocLeft m' hm'_c = (invG ≫ invG) ≫ G.unitLeft :=
        pullback.hom_ext
          (by dsimp [t]; rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc, hright,
            assoc, G.unitLeft_fst, ← assoc, hii_d])
          (by dsimp [t]; simp)
      have ht_mid : t ≫ pullback.lift
            (pullback.fst (pullback.snd G.c G.d ≫ G.c) G.d ≫ pullback.snd G.c G.d)
            (pullback.snd (pullback.snd G.c G.d ≫ G.c) G.d)
            (by simpa only [assoc] using
              pullback.condition (f := pullback.snd G.c G.d ≫ G.c) (g := G.d)) =
          pullback.lift invG (invG ≫ invG) (by rw [hinv_c, hii_d]) :=
        pullback.hom_ext (by dsimp [t]; simp) (by dsimp [t]; simp)
      have htR : t ≫ G.assocRight m' hm'_d = G.unitRight :=
        pullback.hom_ext
          (by dsimp [t]; simp)
          (by rw [assoc, pullback.lift_snd, ← assoc, ht_mid, hinv_right, G.unitRight_snd])
      calc invG ≫ invG = (t ≫ G.assocLeft m' hm'_c) ≫ m' := by
            rw [htL]; rw [assoc (invG ≫ invG), hL, comp_id]
        _ = (t ≫ G.assocRight m' hm'_d) ≫ m' := by rw [assoc, hassoc, ← assoc]
        _ = 𝟙 G.G₁ := by rw [htR, hR]
    have hleft : pullback.lift invG (𝟙 G.G₁) (by rw [hinv_c, id_comp]) ≫ m' = G.c ≫ G.e := by
      have hfac : pullback.lift invG (𝟙 G.G₁) (by rw [hinv_c, id_comp]) =
          pullback.lift invG (invG ≫ invG) (by rw [hinv_c, hii_d]) :=
        pullback.hom_ext (by simp) (by simp [hii])
      rw [hfac, hinv_right]
    exact ⟨m', invG, hm'_d, hm'_c, hinv_d, hinv_c, hL, hR, hassoc, hleft, hright⟩

end GroupoidsAreMultiplicative

end Papers.arxiv_2311_07489
