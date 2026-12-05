module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayberk Tosun, Martín Hötzel Escardó, "Patch
   Locale of a Spectral Locale in Univalent Type Theory", arXiv:2301.04728 (v1),
   https://arxiv.org/abs/2301.04728v1, DOI: https://doi.org/10.46298/entics.10808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2301_04728.Extension
public import Papers.arxiv_2301_04728.PatchStone

/-!
# Universal Property of `Patch` and Coreflection of `Stone` in `Spec`

Formalizes the universal property of the patch locale (`thm:main`, Subsection 7.2) and the main
categorical coreflection theorem of Tosun and Escardó, *Patch Locale of a Spectral Locale in
Univalent Type Theory* (`arXiv:2301.04728v1`), exhibiting `StoneLoc` as a coreflective subcategory
of `SpecLoc` via Mathlib's `CategoryTheory.Coreflective`, together with intended-domain non-vacuity
witnesses on the non-Stone spectral Sierpiński locale `Fin 3` and the Stone locale `Bool`.

## Main declarations

- `compactClosedHom`, `compactSpectralClopenHom`, `exists_dnf_of_clopen_patch`,
  `patchClopenExtensionHom`, `patchClopenExtensionHom_dnf`: clopen DNF factorization and extension
  from compact opens of a spectral locale `A` to clopens of a Stone locale `X`.
- `patchLift`, `patchLift_comp`, `patchLift_unique`, `existsUnique_patchLift`: universal property
  of the patch locale for spectral maps from a Stone locale to a spectral locale (`thm:main`).
- `SpecLoc`, `StoneLoc`, `specToLocale`, `stoneToLocale`, `stoneToSpec`, `patchFunctor`,
  `patchCounitHom`, `stoneToSpecAdjPatch`, `stoneToSpecAdjPatch_counit_app`,
  `instCoreflectiveStoneToSpec`: categories of spectral and Stone locales, inclusion and patch
  functors, adjunction `stoneToSpec ⊣ patchFunctor` with counit `closedPatchHom`, and
  `CategoryTheory.Coreflective stoneToSpec`.
- `isSpectralFrame_fin_three`, `not_isStoneFrame_fin_three`, `isStoneFrame_patchFrame_fin_three`,
  `closedPatch_one_ne_openPatch_one_fin_three`, `isStoneFrame_bool`,
  `existsUnique_patchLift_sierpinski_witness`: intended-domain non-vacuity witnesses on the
  Sierpiński locale `Fin 3` and two-point Stone locale `Bool`.

## Source correspondence

- `patch-mfps.tex` (`arXiv:2301.04728v1`):
  - `subsec:universal` (`thm:main`): `compactClosedHom`, `compactSpectralClopenHom`,
    `exists_dnf_of_clopen_patch`, `patchClopenExtensionHom`, `patchLift`, `patchLift_comp`,
    `patchLift_unique`, `existsUnique_patchLift`.
  - `sec:intro`, `sec:coreflection`, `conclusion`: `SpecLoc`, `StoneLoc`, `stoneToSpec`,
    `patchFunctor`, `stoneToSpecAdjPatch`, `instCoreflectiveStoneToSpec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04728

open CategoryTheory Order

/-! ### Universal property of `Patch` (`thm:main`) -/

section UniversalProperty

universe w u v

variable {L_A : Type u} {L_X : Type v} [Order.Frame L_A] [Order.Frame L_X]

/-- Bounded lattice embedding of compact opens of `L_A` into clopens of `PatchFrame L_A` via
`closedPatch`. -/
def compactClosedHom [IsCoherentFrame L_A] :
    BoundedLatticeHom (CompactElements L_A) (ClopenSubalgebra (PatchFrame L_A)) where
  toFun c := ⟨closedPatch (c : L_A), isClopen_closedPatch c.isCompactElement⟩
  map_sup' a b := ClopenSubalgebra.ext (map_sup closedPatchHom (a : L_A) (b : L_A))
  map_inf' a b := ClopenSubalgebra.ext (closedPatch_inf (a : L_A) (b : L_A))
  map_top' := ClopenSubalgebra.ext closedPatch_top
  map_bot' := ClopenSubalgebra.ext closedPatch_bot

/-- Bounded lattice homomorphism sending compact opens of `L_A` to clopens of a Stone frame `L_X`
along a spectral frame homomorphism `f : FrameHom L_A L_X`. -/
def compactSpectralClopenHom [IsCoherentFrame L_A]
    (hX : IsStoneFrame.{w} L_X) (f : FrameHom L_A L_X) (hf : IsSpectralHom f) :
    BoundedLatticeHom (CompactElements L_A) (ClopenSubalgebra L_X) where
  toFun c := ⟨f (c : L_A),
    (isCompactElement_iff_isClopen_of_isStoneFrame hX _).mp (hf _ c.isCompactElement)⟩
  map_sup' a b := ClopenSubalgebra.ext (map_sup f (a : L_A) (b : L_A))
  map_inf' a b := ClopenSubalgebra.ext (map_inf f (a : L_A) (b : L_A))
  map_top' := ClopenSubalgebra.ext (map_top f)
  map_bot' := ClopenSubalgebra.ext (map_bot f)

/-- Every clopen element of `PatchFrame L_A` admits a finite DNF representation over
`compactClosedHom`. -/
theorem exists_dnf_of_clopen_patch (hA : IsSpectralFrame.{w} L_A)
    [IsCoherentFrame L_A] (k : ClopenSubalgebra (PatchFrame L_A)) :
    ∃ l : List (CompactElements L_A × CompactElements L_A),
      dnfEval (compactClosedHom (L_A := L_A)) l = k := by
  have hPatchStone : IsStoneFrame.{w} (PatchFrame L_A) := isStoneFrame_patchFrame hA
  have hk_comp : IsCompactElement k.val :=
    (isCompactElement_iff_isClopen_of_isStoneFrame hPatchStone k.val).mpr k.isClopen
  obtain ⟨ι, B, hB, hc, hjoin, _⟩ := hA.exists_joinMeetClosed_basis
  obtain ⟨l, hl⟩ := exists_eq_of_isCompactElement (isBasis_patchBasis hB hc hjoin)
    (isFiniteJoinClosed_patchBasis B hc) hk_comp
  refine ⟨l.map fun p ↦ (.ofIsCompactElement (B p.1) (hc p.1),
    .ofIsCompactElement (B p.2) (hc p.2)), ClopenSubalgebra.ext ?_⟩
  rw [← hl]
  clear hl
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, dnfEval_cons, ClopenSubalgebra.sup_val, ClopenSubalgebra.inf_val,
      ClopenSubalgebra.compl_val, patchBasis_cons, ih]
    change (closedPatch (B p.1) ⊓ (closedPatch (B p.2))ᶜ) ⊔ patchBasis B hc l =
      (closedPatch (B p.1) ⊓ openPatch (B p.2) (hc p.2)) ⊔ patchBasis B hc l
    rw [compl_closedPatch (hc p.2)]

/-- Well-defined bounded lattice homomorphism `h : ClopenSubalgebra (PatchFrame L_A) → L_X`
extending `f` on compact opens via the DNF/CNF normal-form theorem. -/
noncomputable def patchClopenExtensionHom (hX : IsStoneFrame.{w} L_X)
    (hA : IsSpectralFrame.{w} L_A) [IsCoherentFrame L_A]
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f) :
    BoundedLatticeHom (ClopenSubalgebra (PatchFrame L_A)) L_X :=
  let φ₁ := compactClosedHom (L_A := L_A)
  let φ₂ := compactSpectralClopenHom hX f hf
  have hφ₁ : ∀ a b : CompactElements L_A, φ₁ a ≤ φ₁ b → a ≤ b := fun _ _ h ↦
    closedPatch_le_closedPatch_iff.mp h
  have hwd : ∀ l₁ l₂, dnfEval φ₁ l₁ = dnfEval φ₁ l₂ → dnfEval φ₂ l₁ = dnfEval φ₂ l₂ :=
    fun _ _ heq ↦ le_antisymm
      (dnfEval_mono_of_orderReflecting φ₁ hφ₁ φ₂ heq.le)
      (dnfEval_mono_of_orderReflecting φ₁ hφ₁ φ₂ heq.ge)
  let rep : ClopenSubalgebra (PatchFrame L_A) →
      List (CompactElements L_A × CompactElements L_A) :=
    fun k ↦ (exists_dnf_of_clopen_patch hA k).choose
  have hrep : ∀ k, dnfEval φ₁ (rep k) = k :=
    fun k ↦ (exists_dnf_of_clopen_patch hA k).choose_spec
  have hval : ∀ l, (dnfEval φ₂ (rep (dnfEval φ₁ l))).val = (dnfEval φ₂ l).val :=
    fun l ↦ congrArg ClopenSubalgebra.val (hwd _ _ (hrep (dnfEval φ₁ l)))
  { toFun := fun k ↦ (dnfEval φ₂ (rep k)).val
    map_bot' := by
      have h0 : (⊥ : ClopenSubalgebra (PatchFrame L_A)) = dnfEval φ₁ [] := rfl
      rw [h0, hval []]
      rfl
    map_top' := by
      have h1 : (⊤ : ClopenSubalgebra (PatchFrame L_A)) = dnfEval φ₁ [(⊤, ⊥)] := by
        simp
      rw [h1, hval [(⊤, ⊥)]]
      simp
    map_sup' := fun k₁ k₂ ↦ by
      have hs : k₁ ⊔ k₂ = dnfEval φ₁ (rep k₁ ++ rep k₂) := by
        rw [dnfEval_append, hrep k₁, hrep k₂]
      rw [hs, hval (rep k₁ ++ rep k₂), dnfEval_append, ClopenSubalgebra.sup_val]
    map_inf' := fun k₁ k₂ ↦ by
      have hi : k₁ ⊓ k₂ = dnfEval φ₁ (listInf (rep k₁) (rep k₂)) := by
        rw [dnfEval_listInf, hrep k₁, hrep k₂]
      rw [hi, hval (listInf (rep k₁) (rep k₂)), dnfEval_listInf, ClopenSubalgebra.inf_val] }

/-- Evaluation formula of `patchClopenExtensionHom` on DNF expressions. -/
theorem patchClopenExtensionHom_dnf (hX : IsStoneFrame.{w} L_X)
    (hA : IsSpectralFrame.{w} L_A) [IsCoherentFrame L_A]
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f)
    (l : List (CompactElements L_A × CompactElements L_A)) :
    patchClopenExtensionHom hX hA f hf (dnfEval compactClosedHom l) =
      (dnfEval (compactSpectralClopenHom hX f hf) l).val := by
  let φ₁ := compactClosedHom (L_A := L_A)
  let φ₂ := compactSpectralClopenHom hX f hf
  have hφ₁ : ∀ a b : CompactElements L_A, φ₁ a ≤ φ₁ b → a ≤ b := fun _ _ h ↦
    closedPatch_le_closedPatch_iff.mp h
  have heq : dnfEval φ₁ (exists_dnf_of_clopen_patch hA (dnfEval φ₁ l)).choose = dnfEval φ₁ l :=
    (exists_dnf_of_clopen_patch hA (dnfEval φ₁ l)).choose_spec
  exact congrArg ClopenSubalgebra.val (le_antisymm
    (dnfEval_mono_of_orderReflecting φ₁ hφ₁ φ₂ heq.le)
    (dnfEval_mono_of_orderReflecting φ₁ hφ₁ φ₂ heq.ge))

/-- The canonical lift `f̄* : FrameHom (PatchFrame L_A) L_X` of a spectral frame homomorphism
`f : FrameHom L_A L_X` from a spectral frame `L_A` into a Stone frame `L_X`. -/
noncomputable def patchLift (hX : IsStoneFrame.{w} L_X) (hA : IsSpectralFrame.{w} L_A)
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f) : FrameHom (PatchFrame L_A) L_X :=
  have : IsCoherentFrame L_A := hA.isCoherentFrame
  have hPS : IsStoneFrame.{w} (PatchFrame L_A) := isStoneFrame_patchFrame hA
  have : IsCompactlyGenerated (PatchFrame L_A) := hPS.isSpectralFrame.isCompactlyGenerated
  extensionFrameHom hPS.1 ClopenSubalgebra.coeHom ClopenSubalgebra.coeHom_injective
    (fun c hc ↦ ⟨⟨c, (isCompactElement_iff_isClopen_of_isStoneFrame hPS c).mp hc⟩, rfl⟩)
    (patchClopenExtensionHom hX hA f hf)

/-- The patch lift `patchLift` factors `f` through the counit `closedPatchHom`:
`(patchLift hX hA f hf).comp closedPatchHom = f`. -/
theorem patchLift_comp (hX : IsStoneFrame.{w} L_X) (hA : IsSpectralFrame.{w} L_A)
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f) :
    (patchLift hX hA f hf).comp closedPatchHom = f := by
  have : IsCoherentFrame L_A := hA.isCoherentFrame
  have : IsCompactlyGenerated L_A := hA.isCompactlyGenerated
  have hPS : IsStoneFrame.{w} (PatchFrame L_A) := isStoneFrame_patchFrame hA
  have : IsCompactlyGenerated (PatchFrame L_A) := hPS.isSpectralFrame.isCompactlyGenerated
  ext u
  rw [← sSup_compact_le_eq u]
  simp only [FrameHom.comp_apply, map_sSup]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun c ↦ and_congr_right fun ⟨hc, _⟩ ↦ ?_
  have hcl : closedPatch c = (dnfEval (compactClosedHom (L_A := L_A))
      [(.ofIsCompactElement c hc, ⊥)]).val := by
    change closedPatch c = (closedPatch c ⊓ (closedPatch (⊥ : L_A))ᶜ) ⊔ ⊥
    simp
  have hlhs : patchLift hX hA f hf (closedPatch c) = f c := by
    rw [hcl]
    let b : ClopenSubalgebra (PatchFrame L_A) :=
      dnfEval (compactClosedHom (L_A := L_A)) [(.ofIsCompactElement c hc, ⊥)]
    have hcomp : ∀ x : PatchFrame L_A, IsCompactElement x →
        ∃ y : ClopenSubalgebra (PatchFrame L_A), ClopenSubalgebra.coeHom y = x :=
      fun x hx ↦ ⟨⟨x, (isCompactElement_iff_isClopen_of_isStoneFrame hPS x).mp hx⟩, rfl⟩
    change extensionFrameHom hPS.1 ClopenSubalgebra.coeHom ClopenSubalgebra.coeHom_injective hcomp
      (patchClopenExtensionHom hX hA f hf) (ClopenSubalgebra.coeHom b) = f c
    rw [extensionFrameHom_comp, patchClopenExtensionHom_dnf]
    change (f c ⊓ (f ⊥)ᶜ) ⊔ ⊥ = f c
    simp
  simp [hlhs]

/-- Uniqueness of the patch lift: any frame homomorphism `g : FrameHom (PatchFrame L_A) L_X`
satisfying `g.comp closedPatchHom = f` equals `patchLift hX hA f hf`. -/
theorem patchLift_unique (hX : IsStoneFrame.{w} L_X) (hA : IsSpectralFrame.{w} L_A)
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f)
    {g : FrameHom (PatchFrame L_A) L_X} (hg : g.comp closedPatchHom = f) :
    g = patchLift hX hA f hf := by
  have : IsCoherentFrame L_A := hA.isCoherentFrame
  have hPS : IsStoneFrame.{w} (PatchFrame L_A) := isStoneFrame_patchFrame hA
  have : IsCompactlyGenerated (PatchFrame L_A) := hPS.isSpectralFrame.isCompactlyGenerated
  let hcomp : ∀ c : PatchFrame L_A, IsCompactElement c →
      ∃ b : ClopenSubalgebra (PatchFrame L_A), ClopenSubalgebra.coeHom b = c :=
    fun c hc ↦ ⟨⟨c, (isCompactElement_iff_isClopen_of_isStoneFrame hPS c).mp hc⟩, rfl⟩
  have huniq := existsUnique_frameHom_extension hPS.1 ClopenSubalgebra.coeHom
    ClopenSubalgebra.coeHom_injective hcomp (patchClopenExtensionHom hX hA f hf)
  have hcomp_eq : ∀ b : ClopenSubalgebra (PatchFrame L_A),
      g (ClopenSubalgebra.coeHom b) = patchClopenExtensionHom hX hA f hf b := by
    intro b
    obtain ⟨l, rfl⟩ := exists_dnf_of_clopen_patch hA b
    rw [patchClopenExtensionHom_dnf]
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [dnfEval_cons, ClopenSubalgebra.coeHom_apply, ClopenSubalgebra.sup_val,
        ClopenSubalgebra.inf_val, ClopenSubalgebra.compl_val, map_sup, map_inf] at ih ⊢
      rw [ih]
      congr 1
      have h1 : g (closedPatch (p.1 : L_A)) = f (p.1 : L_A) := by
        simpa [FrameHom.comp_apply] using DFunLike.congr_fun hg (p.1 : L_A)
      have h2 : g (closedPatch (p.2 : L_A))ᶜ = (f (p.2 : L_A))ᶜ := by
        have hmap := (isClopen_closedPatch p.2.isCompactElement).map g
        have hp2 : g (closedPatch (p.2 : L_A)) = f (p.2 : L_A) := by
          simpa [FrameHom.comp_apply] using DFunLike.congr_fun hg (p.2 : L_A)
        rw [← hmap.2, hp2]
      exact congrArg₂ (· ⊓ ·) h1 h2
  exact huniq.unique hcomp_eq (extensionFrameHom_comp hPS.1 ClopenSubalgebra.coeHom
    ClopenSubalgebra.coeHom_injective hcomp (patchClopenExtensionHom hX hA f hf))

/-- Universal property of `Patch` (`thm:main`): for any spectral map `f : FrameHom L_A L_X` from a
Stone locale `X` into a spectral locale `A`, there exists a unique spectral map
`f̄ : FrameHom (PatchFrame L_A) L_X` satisfying `f̄ ∘ ε* = f` (corresponding to `ε ∘ f̄ = f` in
`Spec`). -/
theorem existsUnique_patchLift (hX : IsStoneFrame.{w} L_X) (hA : IsSpectralFrame.{w} L_A)
    (f : FrameHom L_A L_X) (hf : IsSpectralHom f) :
    ∃! fBar : FrameHom (PatchFrame L_A) L_X,
      IsSpectralHom fBar ∧ fBar.comp closedPatchHom = f := by
  refine ⟨patchLift hX hA f hf,
    ⟨isSpectralHom_of_isStoneFrame (isStoneFrame_patchFrame hA) hX _,
      patchLift_comp hX hA f hf⟩,
    fun g ⟨_, hg⟩ ↦ patchLift_unique hX hA f hf hg⟩

end UniversalProperty

/-! ### Categories `SpecLoc` and `StoneLoc`, and `Coreflective stoneToSpec` -/

section CoreflectionCategory

universe u w

/-- The category `Spec` of spectral locales (represented by their frames of opens) and spectral
continuous maps (contravariant spectral frame homomorphisms). -/
structure SpecLoc : Type (u + 1) where
  /-- The underlying frame of opens `𝒪(X)`. -/
  carrier : Type u
  /-- Frame instance on `carrier`. -/
  [frame : Order.Frame carrier]
  /-- Spectrality witness for the frame `carrier`. -/
  isSpectral : IsSpectralFrame.{w} carrier

attribute [instance] SpecLoc.frame

instance instCoeSortSpecLoc : CoeSort (SpecLoc.{u, w}) (Type u) := ⟨SpecLoc.carrier⟩

/-- Spectral continuous maps `X → Y` between spectral locales, given by spectral frame
homomorphisms `𝒪(Y) → 𝒪(X)`. -/
@[ext]
structure SpecHom (X Y : SpecLoc.{u, w}) : Type u where
  /-- The defining frame homomorphism `f* : 𝒪(Y) → 𝒪(X)`. -/
  hom : FrameHom Y X
  /-- Spectrality of `f*`. -/
  isSpectral : IsSpectralHom hom

instance instCategorySpecLoc : Category (SpecLoc.{u, w}) where
  Hom X Y := SpecHom X Y
  id X := ⟨FrameHom.id X, isSpectralHom_id X⟩
  comp f g := ⟨f.hom.comp g.hom, f.isSpectral.comp g.isSpectral⟩
  id_comp _ := SpecHom.ext (FrameHom.comp_id _)
  comp_id _ := SpecHom.ext (FrameHom.id_comp _)
  assoc _ _ _ := SpecHom.ext (FrameHom.comp_assoc _ _ _)

/-- Forgetful functor `SpecLoc ⥤ Locale`. -/
def specToLocale : SpecLoc.{u, w} ⥤ Locale.{u} where
  obj X := Locale.of X
  map f := Quiver.Hom.op (Frm.ofHom f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The category `Stone` of Stone locales (represented by their frames of opens) and all continuous
maps (contravariant frame homomorphisms). -/
structure StoneLoc : Type (u + 1) where
  /-- The underlying frame of opens `𝒪(X)`. -/
  carrier : Type u
  /-- Frame instance on `carrier`. -/
  [frame : Order.Frame carrier]
  /-- Stone-locale witness for the frame `carrier`. -/
  isStone : IsStoneFrame.{w} carrier

attribute [instance] StoneLoc.frame

instance instCoeSortStoneLoc : CoeSort (StoneLoc.{u, w}) (Type u) := ⟨StoneLoc.carrier⟩

/-- Continuous maps `X → Y` between Stone locales, given by arbitrary frame homomorphisms
`𝒪(Y) → 𝒪(X)`. -/
@[ext]
structure StoneHom (X Y : StoneLoc.{u, w}) : Type u where
  /-- The defining frame homomorphism `f* : 𝒪(Y) → 𝒪(X)`. -/
  hom : FrameHom Y X

instance instCategoryStoneLoc : Category (StoneLoc.{u, w}) where
  Hom X Y := StoneHom X Y
  id X := ⟨FrameHom.id X⟩
  comp f g := ⟨f.hom.comp g.hom⟩
  id_comp _ := StoneHom.ext (FrameHom.comp_id _)
  comp_id _ := StoneHom.ext (FrameHom.id_comp _)
  assoc _ _ _ := StoneHom.ext (FrameHom.comp_assoc _ _ _)

/-- Forgetful functor `StoneLoc ⥤ Locale`. -/
def stoneToLocale : StoneLoc.{u, w} ⥤ Locale.{u} where
  obj X := Locale.of X
  map f := Quiver.Hom.op (Frm.ofHom f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full inclusion functor `StoneLoc ⥤ SpecLoc`. -/
def stoneToSpec : StoneLoc.{u, w} ⥤ SpecLoc.{u, w} where
  obj X := ⟨X, X.isStone.isSpectralFrame⟩
  map {X Y} f := ⟨f.hom, isSpectralHom_of_isStoneFrame Y.isStone X.isStone f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulStoneToSpec : (stoneToSpec.{u, w}).Faithful where
  map_injective h := StoneHom.ext (congrArg SpecHom.hom h)

instance instFullStoneToSpec : (stoneToSpec.{u, w}).Full where
  map_surjective f := ⟨⟨f.hom⟩, SpecHom.ext rfl⟩

/-- The patch functor `Patch : SpecLoc ⥤ StoneLoc`, sending a spectral locale `A` to `Patch(A)`
and lifting spectral maps via the universal property `patchLift`. -/
noncomputable def patchFunctor : SpecLoc.{u, w} ⥤ StoneLoc.{u, w} where
  obj A := ⟨PatchFrame A, isStoneFrame_patchFrame A.isSpectral⟩
  map {A B} f :=
    ⟨patchLift (isStoneFrame_patchFrame A.isSpectral) B.isSpectral
      (closedPatchHom.comp f.hom) (isPerfectHom_closedPatchHom.isSpectralHom.comp f.isSpectral)⟩
  map_id A := StoneHom.ext <|
    (patchLift_unique (isStoneFrame_patchFrame A.isSpectral) A.isSpectral
      (closedPatchHom.comp (FrameHom.id A))
      (isPerfectHom_closedPatchHom.isSpectralHom.comp (isSpectralHom_id A))
      (by ext x; rfl)).symm
  map_comp {A B C} f g := StoneHom.ext <| by
    have hspec : IsSpectralHom (closedPatchHom (L := A) |>.comp (f.hom.comp g.hom)) :=
      isPerfectHom_closedPatchHom.isSpectralHom.comp (f.isSpectral.comp g.isSpectral)
    refine (patchLift_unique (isStoneFrame_patchFrame A.isSpectral) C.isSpectral
      (closedPatchHom.comp (f.hom.comp g.hom)) hspec ?_).symm
    have hf := patchLift_comp (isStoneFrame_patchFrame A.isSpectral) B.isSpectral
      (closedPatchHom.comp f.hom) (isPerfectHom_closedPatchHom.isSpectralHom.comp f.isSpectral)
    have hg := patchLift_comp (isStoneFrame_patchFrame B.isSpectral) C.isSpectral
      (closedPatchHom.comp g.hom) (isPerfectHom_closedPatchHom.isSpectralHom.comp g.isSpectral)
    calc ((patchLift _ B.isSpectral _ _).comp (patchLift _ C.isSpectral _ _)).comp closedPatchHom
      _ = (patchLift _ B.isSpectral _ _).comp
          ((patchLift _ C.isSpectral _ _).comp closedPatchHom) :=
        FrameHom.comp_assoc _ _ _
      _ = (patchLift _ B.isSpectral _ _).comp (closedPatchHom.comp g.hom) := by rw [hg]
      _ = ((patchLift _ B.isSpectral _ _).comp closedPatchHom).comp g.hom :=
        (FrameHom.comp_assoc _ _ _).symm
      _ = (closedPatchHom.comp f.hom).comp g.hom := by rw [hf]
      _ = closedPatchHom.comp (f.hom.comp g.hom) := FrameHom.comp_assoc _ _ _

/-- The counit morphism `ε_A : Patch(A) → A` in `SpecLoc`, defined by `closedPatchHom`. -/
def patchCounitHom (A : SpecLoc.{u, w}) :
    stoneToSpec.obj (patchFunctor.obj A) ⟶ A :=
  { hom := (closedPatchHom (L := A) : FrameHom A (stoneToSpec.obj (patchFunctor.obj A)))
    isSpectral := isPerfectHom_closedPatchHom.isSpectralHom }

/-- Core `HomEquiv` data for the adjunction `stoneToSpec ⊣ patchFunctor`. -/
noncomputable def stoneToSpecAdjPatchCore :
    Adjunction.CoreHomEquiv (stoneToSpec.{u, w}) (patchFunctor.{u, w}) where
  homEquiv X A :=
    { toFun := fun f ↦
        ⟨(patchLift X.isStone A.isSpectral f.hom f.isSpectral :
          FrameHom (patchFunctor.obj A) X)⟩
      invFun := fun g ↦
        let gh : FrameHom (PatchFrame A) X := g.hom
        ⟨gh.comp closedPatchHom,
          (isSpectralHom_of_isStoneFrame (isStoneFrame_patchFrame A.isSpectral)
            X.isStone gh).comp isPerfectHom_closedPatchHom.isSpectralHom⟩
      left_inv := fun f ↦ SpecHom.ext (patchLift_comp X.isStone A.isSpectral f.hom f.isSpectral)
      right_inv := fun g ↦ StoneHom.ext <|
        let gh : FrameHom (PatchFrame A) X := g.hom
        let hspec : IsSpectralHom (gh.comp closedPatchHom) :=
          (isSpectralHom_of_isStoneFrame (isStoneFrame_patchFrame A.isSpectral)
            X.isStone gh).comp isPerfectHom_closedPatchHom.isSpectralHom
        (patchLift_unique X.isStone A.isSpectral (gh.comp closedPatchHom) hspec rfl).symm }
  homEquiv_naturality_left_symm _ _ := SpecHom.ext (FrameHom.comp_assoc _ _ _).symm
  homEquiv_naturality_right {X A B} f g := StoneHom.ext <| by
    refine (patchLift_unique X.isStone B.isSpectral (f.hom.comp g.hom)
      (f.isSpectral.comp g.isSpectral) ?_).symm
    have hf := patchLift_comp X.isStone A.isSpectral f.hom f.isSpectral
    have hg := patchLift_comp (isStoneFrame_patchFrame A.isSpectral) B.isSpectral
      (closedPatchHom.comp g.hom) (isPerfectHom_closedPatchHom.isSpectralHom.comp g.isSpectral)
    change ((patchLift X.isStone A.isSpectral f.hom f.isSpectral).comp
      (patchLift (isStoneFrame_patchFrame A.isSpectral) B.isSpectral
        (closedPatchHom.comp g.hom) _)).comp closedPatchHom = f.hom.comp g.hom
    rw [FrameHom.comp_assoc, hg, ← FrameHom.comp_assoc]
    exact congrArg (fun h : FrameHom A X ↦ h.comp g.hom) hf

/-- The adjunction `stoneToSpec ⊣ patchFunctor` exhibiting `Patch` as right adjoint to the
inclusion `StoneLoc ⥤ SpecLoc`. -/
noncomputable def stoneToSpecAdjPatch : stoneToSpec.{u, w} ⊣ patchFunctor.{u, w} :=
  Adjunction.mkOfHomEquiv stoneToSpecAdjPatchCore

/-- The counit of `stoneToSpecAdjPatch` at `A : SpecLoc` is `patchCounitHom A` (whose frame
homomorphism is `closedPatchHom`). -/
theorem stoneToSpecAdjPatch_counit_app (A : SpecLoc.{u, w}) :
    stoneToSpecAdjPatch.counit.app A = patchCounitHom A := by
  change (Adjunction.mkOfHomEquiv stoneToSpecAdjPatchCore).counit.app A = patchCounitHom A
  rw [Adjunction.mkOfHomEquiv_counit_app]
  apply SpecHom.ext
  ext u
  rfl

/-- Main categorical theorem: the inclusion `stoneToSpec : StoneLoc ⥤ SpecLoc` is coreflective,
with coreflector `patchFunctor`. -/
noncomputable instance instCoreflectiveStoneToSpec :
    CategoryTheory.Coreflective (stoneToSpec.{u, w}) where
  R := patchFunctor
  adj := stoneToSpecAdjPatch

end CoreflectionCategory

/-! ### Intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Positive witness: the three-element chain `Fin 3` (frame of opens of the Sierpiński locale) is
a nontrivial spectral locale. -/
theorem isSpectralFrame_fin_three : IsSpectralFrame.{0} (Fin 3) := by
  refine ⟨Fin 3, id, fun u ↦ ⟨PUnit, fun _ ↦ u, by simp⟩,
    fun i ↦ IsCompactElement.of_wellFoundedGT i, ⟨2, rfl⟩, fun i j ↦ ⟨i ⊓ j, rfl⟩⟩

/-- Separation witness: `Fin 3` is not a Stone locale because `1 : Fin 3` is compact but not
clopen. -/
theorem not_isStoneFrame_fin_three : ¬ IsStoneFrame.{0} (Fin 3) := by
  intro hStone
  have hcl : IsClopen (1 : Fin 3) :=
    (isCompactElement_iff_isClopen_of_isStoneFrame hStone 1).mp
      (IsCompactElement.of_wellFoundedGT 1)
  have hcompl : (1 : Fin 3)ᶜ = 0 := by
    refine le_antisymm ?_ bot_le
    change (1 : Fin 3) ⇨ 0 ≤ 0
    have hle : ((1 : Fin 3) ⇨ 0) ⊓ 1 ≤ 0 := himp_inf_le
    revert hle
    decide
  have htop : (1 : Fin 3)ᶜ ⊔ 1 = ⊤ := (isClopen_iff_compl_sup 1).mp hcl
  rw [hcompl] at htop
  exact absurd htop (by decide)

/-- Non-vacuity witness for `thm:patch-is-stone`: `PatchFrame (Fin 3)` is a Stone locale. -/
theorem isStoneFrame_patchFrame_fin_three : IsStoneFrame.{0} (PatchFrame (Fin 3)) :=
  isStoneFrame_patchFrame isSpectralFrame_fin_three

/-- Non-degeneracy witness: in `PatchFrame (Fin 3)`, the closed nucleus `closedPatch 1` and open
nucleus `openPatch 1` are distinct from each other and from `⊥` and `⊤`. -/
theorem closedPatch_one_ne_openPatch_one_fin_three :
    have : IsCoherentFrame (Fin 3) := isSpectralFrame_fin_three.isCoherentFrame
    let c : PatchFrame (Fin 3) := closedPatch (1 : Fin 3)
    let o : PatchFrame (Fin 3) := openPatch (1 : Fin 3) (IsCompactElement.of_wellFoundedGT 1)
    c ≠ o ∧ c ≠ ⊥ ∧ c ≠ ⊤ ∧ o ≠ ⊥ ∧ o ≠ ⊤ := by
  have : IsCoherentFrame (Fin 3) := isSpectralFrame_fin_three.isCoherentFrame
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := DFunLike.congr_fun h 0
    change (1 : Fin 3) ⊔ 0 = (1 : Fin 3) ⇨ 0 at h0
    have hle : ((1 : Fin 3) ⇨ 0) ⊓ 1 ≤ 0 := himp_inf_le
    rw [← h0] at hle
    exact absurd hle (by decide)
  · exact absurd (DFunLike.congr_fun h 0) (by decide)
  · exact absurd (DFunLike.congr_fun h 0) (by decide)
  · have h1 := DFunLike.congr_fun h 1
    change (1 : Fin 3) ⇨ 1 = 1 at h1
    rw [himp_self] at h1
    exact absurd h1 (by decide)
  · have h0 := DFunLike.congr_fun h 0
    change (1 : Fin 3) ⇨ 0 = ⊤ at h0
    have hle : ((1 : Fin 3) ⇨ 0) ⊓ 1 ≤ 0 := himp_inf_le
    rw [h0] at hle
    exact absurd hle (by decide)

/-- Positive witness: `Bool` (frame of opens of the singleton Stone locale) is a nontrivial Stone
locale. -/
theorem isStoneFrame_bool : IsStoneFrame.{0} Bool := by
  refine ⟨IsCompactElement.of_wellFoundedGT ⊤, Bool, id,
    fun u ↦ ⟨PUnit, fun _ ↦ u, by simp⟩, fun b ↦ ?_⟩
  rw [isClopen_iff_compl_sup]
  cases b <;> decide

/-- Concrete intended-domain witness for `thm:main` (`existsUnique_patchLift`): the nontrivial
spectral map `Fin 3 → Bool` (`0 ↦ false`, `1 ↦ true`, `2 ↦ true`) lifts uniquely through
`PatchFrame (Fin 3)`. -/
theorem existsUnique_patchLift_sierpinski_witness :
    let f : FrameHom (Fin 3) Bool :=
      { toFun := fun x ↦ x ≠ 0
        map_inf' := fun x y ↦ by revert x y; decide
        map_top' := by decide
        map_sSup' := fun S ↦ by
          by_cases h : ∃ x ∈ S, x ≠ 0
          · obtain ⟨x, hx, hx0⟩ := h
            have hs0 : sSup S ≠ 0 := by
              intro h0
              have hle : x ≤ 0 := h0 ▸ le_sSup hx
              exact hx0 (le_antisymm hle bot_le)
            have hmem : true ∈ (fun x : Fin 3 ↦ decide (x ≠ 0)) '' S :=
              ⟨x, hx, decide_eq_true hx0⟩
            rw [decide_eq_true hs0]
            exact (eq_top_iff.mpr (le_sSup hmem)).symm
          · push Not at h
            have hs0 : sSup S = 0 := le_antisymm (sSup_le fun x hx ↦ (h x hx).le) bot_le
            simp only [hs0, ne_eq, not_true_eq_false, decide_false]
            refine le_antisymm bot_le (sSup_le fun b ⟨x, hx, hbx⟩ ↦ ?_)
            rw [← hbx, h x hx]
            exact bot_le }
    IsSpectralHom f ∧
      ∃! fBar : FrameHom (PatchFrame (Fin 3)) Bool,
        IsSpectralHom fBar ∧ fBar.comp closedPatchHom = f := by
  intro f
  have hf : IsSpectralHom f := fun c _ ↦ IsCompactElement.of_wellFoundedGT (f c)
  exact ⟨hf, existsUnique_patchLift isStoneFrame_bool isSpectralFrame_fin_three f hf⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_04728
