module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.StronglyIrreducible
public import Papers.arxiv_2304_07582.FreeExtension

/-!
# Free Extensions of Shifts of Finite Type, Strong Irreducibility, Factors, and Automorphisms

This module formalizes the remaining transfer theorems of Section 3.2 and all finitely-generated
subgroup reduction results of Section 3.3 of Raymond's *Shifts of Finite Type on Locally Finite
Groups* (`main.tex`, `arXiv:2304.07582`), together with the
functorial automorphism-lifting homomorphism `Aut(Y) →* Aut(freeExtension Y)` used in Section 4.1.2,
under standard Lean axioms on `SymbolicDynamics.FullShift.MulSubshift A G`.

## Main declarations

* `Papers.«arxiv-2304.07582».mapSubgroupPattern`,
  `Papers.«arxiv-2304.07582».freeExtension_ofForbidden`,
  `Papers.«arxiv-2304.07582».isOfFiniteType_freeExtension`,
  `Papers.«arxiv-2304.07582».isOfFiniteType_of_freeExtension`,
  `Papers.«arxiv-2304.07582».freeExtension_isOfFiniteType_iff`, and
  `Papers.«arxiv-2304.07582».freeExtensionOfLE_isOfFiniteType_iff`: embedding subgroup patterns into
  `G`, commutation of `freeExtension` with `MulSubshift.ofForbidden`, and equivalence of finite type
  between `Y` and `freeExtension Y`.
* `Papers.«arxiv-2304.07582».exists_finset_freeExtension` and
  `Papers.«arxiv-2304.07582».sftEntropySet_eq_iUnion_fg`: presentation of every `G`-SFT as the free
  extension of an SFT on a finitely generated subgroup `Subgroup.closure (F : Set G)`, and the
  induced union decomposition of `sftEntropySet G`.
* `Papers.«arxiv-2304.07582».isStronglyIrreducible_freeExtension`,
  `Papers.«arxiv-2304.07582».isStronglyIrreducible_of_freeExtension`,
  `Papers.«arxiv-2304.07582».freeExtension_isStronglyIrreducible_iff`,
  `Papers.«arxiv-2304.07582».freeExtensionOfLE_isStronglyIrreducible_iff`, and
  `Papers.«arxiv-2304.07582».exists_finset_freeExtension_of_isStronglyIrreducible`: preservation and
  reflection of strong irreducibility under free extensions and finitely generated subgroup
  reduction of every strongly irreducible `G`-subshift.
* `Papers.«arxiv-2304.07582».liftSubgroupLocalRule`,
  `Papers.«arxiv-2304.07582».mulSlidingBlockCode_mapSubgroup_freeExtensionHomeomorph`,
  `Papers.«arxiv-2304.07582».mulSlidingBlockCode_mapSubgroup_eq_comp_freeExtensionHomeomorph`,
  `Papers.«arxiv-2304.07582».range_mulSlidingBlockCode_freeExtension`, and
  `Papers.«arxiv-2304.07582».imageOfMorphism_mulSlidingBlockCode_freeExtension`: cosetwise
  decomposition and commutation of subgroup-supported sliding-block factor maps with
  `freeExtension`.
* `Papers.«arxiv-2304.07582».freeExtensionAutHom`,
  `Papers.«arxiv-2304.07582».coe_freeExtensionAutHom_eq_homeomorph`,
  `Papers.«arxiv-2304.07582».freeExtensionAutHom_injective`, and
  `Papers.«arxiv-2304.07582».coe_freeExtensionAutHom_of_mulSlidingBlockCode`: injective group
  homomorphism lifting automorphisms of `Y` cosetwise to `freeExtension Y`.
* `Papers.«arxiv-2304.07582».witness_nontrivial_freeExtension_evenInt` and
  `Papers.«arxiv-2304.07582».witness_nontrivial_freeExtensionAutHom`: concrete witnesses on `Bool`
  and `evenIntSubgroup ≤ Multiplicative ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 3.2, `\label{FE:forbidden_ext}` (lines 555--574): `mapSubgroupPattern`,
    `freeExtension_ofForbidden`.
  - Section 3.2, `\label{FE:sft}` (lines 578--615): `isOfFiniteType_freeExtension`,
    `isOfFiniteType_of_freeExtension`, `freeExtension_isOfFiniteType_iff`,
    `freeExtensionOfLE_isOfFiniteType_iff`.
  - Section 3.2, `\label{FE:si}` (lines 619--645): `isStronglyIrreducible_freeExtension`,
    `isStronglyIrreducible_of_freeExtension`, `freeExtension_isStronglyIrreducible_iff`,
    `freeExtensionOfLE_isStronglyIrreducible_iff`.
  - Section 3.2, `\label{FE:factor_decomp}` (lines 649--666): `liftSubgroupLocalRule`,
    `mulSlidingBlockCode_mapSubgroup_freeExtensionHomeomorph`,
    `mulSlidingBlockCode_mapSubgroup_eq_comp_freeExtensionHomeomorph`.
  - Section 3.2, `\label{FE:factor_commutes}` (lines 670--685):
    `range_mulSlidingBlockCode_freeExtension`, `imageOfMorphism_mulSlidingBlockCode_freeExtension`.
  - Section 3.3, `\label{SFT_FE}` (lines 691--700): `exists_finset_freeExtension`.
  - Section 3.3, `\label{inf_gen_entropies}` (lines 704--712): `sftEntropySet_eq_iUnion_fg`.
  - Section 3.3, `\label{SI_FE}` (lines 716--753):
    `exists_finset_freeExtension_of_isStronglyIrreducible`.
  - Section 4.1.2, lines 884--921 (cosetwise lifting of subshift automorphisms):
    `freeExtensionAutHom`, `coe_freeExtensionAutHom_eq_homeomorph`, `freeExtensionAutHom_injective`,
    `coe_freeExtensionAutHom_of_mulSlidingBlockCode`.

-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics SymbolicDynamics.FullShift Function Set

/-! ### 1. Forbidden-pattern commutation, SFT preservation/descent, and finitely generated bases -/

section ForbiddenAndSFT

variable {A G : Type*} [Inhabited A] [Group G]

/-- Embed a finite pattern `p : Pattern A H` on a subgroup `H ≤ G` into `Pattern A G` by padding
with `default` outside `H`. -/
def mapSubgroupPattern (H : Subgroup G) (p : Pattern A H) : Pattern A G := by
  classical
  exact
    { config := fun g ↦ if hg : g ∈ H then p.config ⟨g, hg⟩ else default
      support := p.support.map ⟨Subtype.val, Subtype.val_injective⟩
      condition := fun g hg ↦ by
        by_cases hH : g ∈ H
        · rw [dite_eq_left hH]
          exact p.condition ⟨g, hH⟩ fun hmem ↦ hg (Finset.mem_map.mpr ⟨⟨g, hH⟩, hmem, rfl⟩)
        · exact dite_eq_right hH }

/-- Definitional characterization of `mapSubgroupPattern`. -/
theorem mapSubgroupPattern_def (H : Subgroup G) (p : Pattern A H) :
    (mapSubgroupPattern H p).support = p.support.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      (∀ h : H, (mapSubgroupPattern H p).config h.1 = p.config h) ∧
      (∀ g : G, g ∉ H → (mapSubgroupPattern H p).config g = default) := by
  classical
  refine ⟨rfl, fun h ↦ ?_, fun g hg ↦ ?_⟩
  · change (if hh : h.1 ∈ H then p.config ⟨h.1, hh⟩ else default) = p.config h
    rw [dite_eq_left h.2]
  · change (if hh : g ∈ H then p.config ⟨g, hh⟩ else default) = default
    rw [dite_eq_right hg]

@[simp, grind =]
theorem mapSubgroupPattern_support (H : Subgroup G) (p : Pattern A H) :
    (mapSubgroupPattern H p).support = p.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

@[simp, grind =]
theorem mapSubgroupPattern_config_coe (H : Subgroup G) (p : Pattern A H) (h : H) :
    (mapSubgroupPattern H p).config h.1 = p.config h :=
  (mapSubgroupPattern_def H p).2.1 h

/-- Outside `H`, `(mapSubgroupPattern H p).config` takes the default value. -/
theorem mapSubgroupPattern_config_of_notMem (H : Subgroup G) (p : Pattern A H) {g : G}
    (hg : g ∉ H) : (mapSubgroupPattern H p).config g = default :=
  (mapSubgroupPattern_def H p).2.2 g hg

/-- Occurrence of `mapSubgroupPattern H p` in `x : G → A` at `g * h₀.1` coincides with occurrence of
`p` in the `g`-coset restriction `k ↦ x (g * k.1)` at `h₀`. -/
theorem mapSubgroupPattern_mulOccursInAt_iff (H : Subgroup G) (p : Pattern A H) (x : G → A)
    (g : G) (h₀ : H) :
    (mapSubgroupPattern H p).mulOccursInAt x (g * h₀.1) ↔
      p.mulOccursInAt (fun k : H ↦ x (g * k.1)) h₀ := by
  simp only [Pattern.mulOccursInAt_iff, mapSubgroupPattern_support, Finset.mem_map,
    Function.Embedding.coeFn_mk, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mapSubgroupPattern_config_coe, Subgroup.coe_mul, mul_assoc]

variable [TopologicalSpace A] [DiscreteTopology A]

/-- **Forbidden-pattern commutation**: the free extension of `MulSubshift.ofForbidden F` equals the
`G`-subshift obtained by forbidding the embedded pattern family `mapSubgroupPattern H '' F`. -/
theorem freeExtension_ofForbidden {H : Subgroup G} (F : Set (Pattern A H)) :
    freeExtension (MulSubshift.ofForbidden F) =
      MulSubshift.ofForbidden (mapSubgroupPattern H '' F) := by
  ext x
  simp only [mem_freeExtension_iff, MulSubshift.mem_ofForbidden_iff, mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hx p hp g hoc ↦ ?_, fun hx g p hp h₀ hoc ↦ ?_⟩
  · exact hx g p hp 1
      ((mapSubgroupPattern_mulOccursInAt_iff H p x g 1).mp (by simpa using hoc))
  · exact hx p hp (g * h₀.1) ((mapSubgroupPattern_mulOccursInAt_iff H p x g h₀).mpr hoc)

/-- Forward SFT preservation: if `Y : MulSubshift A H` is of finite type, then so is
`freeExtension Y`. -/
theorem isOfFiniteType_freeExtension {H : Subgroup G} {Y : MulSubshift A H}
    (hY : Y.IsOfFiniteType) : (freeExtension Y).IsOfFiniteType := by
  classical
  rcases hY with ⟨F, rfl⟩
  refine ⟨F.image (mapSubgroupPattern H), ?_⟩
  rw [freeExtension_ofForbidden, Finset.coe_image]

/-- Backward SFT descent: over a finite discrete alphabet, if `freeExtension Y` is of finite type,
then `Y` is of finite type. -/
theorem isOfFiniteType_of_freeExtension [Finite A] {H : Subgroup G}
    {Y : MulSubshift A H} (hY : (freeExtension Y).IsOfFiniteType) : Y.IsOfFiniteType := by
  by_cases hbot : Y = ⊥
  · subst hbot; exact MulSubshift.isOfFiniteType_bot
  · classical
    obtain ⟨y₀, hy₀⟩ := MulSubshift.coe_nonempty.mpr hbot
    obtain ⟨W, F_G, hFW, hYF⟩ := hY.exists_hasWindow
    let ζ : G ⧸ H → G := Quotient.out
    have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
    let Q : Finset (G ⧸ H) := W.image (fun g : G ↦ (g : G ⧸ H))
    let E : Finset H := Q.biUnion (cosetSlice H ζ W)
    let F_H : Set (Pattern A H) :=
      {p : Pattern A H | p.support ⊆ E ∧ p ∈ forbiddenPatterns (Y : Set (H → A))}
    refine (show Y.HasWindow E from ⟨F_H, fun _ hp ↦ hp.1, ?_⟩).isOfFiniteType
    refine le_antisymm ?_ ?_
    · rw [← Y.ofForbidden_forbiddenPatterns]
      exact MulSubshift.ofForbidden_anti fun _ hp ↦ hp.2
    · intro y hy
      let x : G → A := freeExtensionHomeomorph H ζ hζ (fun _ ↦ y)
      have hx_mem : x ∈ MulSubshift.ofForbidden F_G := by
        rw [MulSubshift.mem_ofForbidden_iff]
        intro p hp g hoc
        let c : G ⧸ H → H := fun r ↦ ⟨(ζ (g • r))⁻¹ * (g * ζ r), hζ.mul_mem_subgroup g r⟩
        have hloc : ∀ r : G ⧸ H, ∃ y_r ∈ Y, ∀ k ∈ E, y_r k = mulShift (c r) y k := fun r ↦ by
          let pr : Pattern A H := Pattern.fromConfig (mulShift (c r) y) E
          have hpr_not_forb : pr ∉ forbiddenPatterns (Y : Set (H → A)) := fun hforb ↦
            MulSubshift.mem_ofForbidden_iff.mp hy pr ⟨by simp [pr], hforb⟩ (c r)
              (Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp (by simp [pr]))
          rw [mem_forbiddenPatterns_iff, Pattern.fromConfig_support, not_not,
            mem_languageOn_iff] at hpr_not_forb
          rcases hpr_not_forb with ⟨yr, hyr, hyr_eq⟩
          refine ⟨yr, hyr, fun k hk ↦ ?_⟩
          have hcfg := congrArg (fun q ↦ q.config k) hyr_eq
          rwa [Pattern.fromConfig_config_of_mem yr E hk,
            Pattern.fromConfig_config_of_mem (mulShift (c r) y) E hk] at hcfg
        choose yr hyr_mem hyr_eq using hloc
        let u : (G ⧸ H) → (H → A) := fun q ↦
          if g⁻¹ • q ∈ Q then mulShift (c (g⁻¹ • q))⁻¹ (yr (g⁻¹ • q)) else y₀
        let z : G → A := freeExtensionHomeomorph H ζ hζ u
        have hz : z ∈ freeExtension Y := freeExtensionHomeomorph_mem hζ fun q ↦ by
          dsimp only [u]; split_ifs
          · exact Y.mapsTo _ (hyr_mem _)
          · exact hy₀
        have hzg : p.mulOccursInAt z g := fun w hw ↦ by
          have hwW : w ∈ W := hFW p hp hw
          let r : G ⧸ H := (w : G ⧸ H)
          have hrQ : r ∈ Q := Finset.mem_image_of_mem _ hwW
          let k : H := ⟨(ζ r)⁻¹ * w, hζ.mem_subgroup w⟩
          have hkE : k ∈ E := Finset.mem_biUnion.mpr ⟨r, hrQ,
            mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact hwW)⟩
          have hgw : g * w = ζ (g • r) * (c r * k).1 := by
            simp only [c, k, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
          have hzx : z (g * w) = x (g * w) := by
            dsimp only [z, x]
            rw [hgw, freeExtensionHomeomorph_apply_mul H ζ hζ u (g • r) (c r * k),
              freeExtensionHomeomorph_apply_mul H ζ hζ (fun _ ↦ y) (g • r) (c r * k)]
            simp only [u, inv_smul_smul, hrQ, ↓reduceIte, mulShift_apply, inv_mul_cancel_left]
            exact hyr_eq r k hkE
          rw [hzx]; exact hoc w hw
        rw [hYF, MulSubshift.mem_ofForbidden_iff] at hz
        exact hz p hp g hzg
      have hxY : x ∈ freeExtension Y := hYF.symm ▸ hx_mem
      have hyeq : (fun h : H ↦ x (ζ ((1 : G) : G ⧸ H) * h.1)) = y :=
        funext fun h ↦ freeExtensionHomeomorph_apply_mul H ζ hζ (fun _ ↦ y) _ h
      exact hyeq ▸ freeExtension_coset_mem hxY (ζ ((1 : G) : G ⧸ H))

/-- **Finite-type preservation and descent**: over a finite discrete alphabet, `freeExtension Y`
is of finite type if and only if `Y` is of finite type. -/
theorem freeExtension_isOfFiniteType_iff [Finite A] {H : Subgroup G}
    {Y : MulSubshift A H} : (freeExtension Y).IsOfFiniteType ↔ Y.IsOfFiniteType :=
  ⟨isOfFiniteType_of_freeExtension, isOfFiniteType_freeExtension⟩

/-- Over a finite discrete alphabet, `freeExtensionOfLE Y hKH` is of finite type iff `Y` is. -/
theorem freeExtensionOfLE_isOfFiniteType_iff [Finite A] {K H : Subgroup G}
    {Y : MulSubshift A K} (hKH : K ≤ H) :
    (freeExtensionOfLE Y hKH).IsOfFiniteType ↔ Y.IsOfFiniteType := by
  rw [← freeExtension_isOfFiniteType_iff, freeExtension_freeExtensionOfLE,
    freeExtension_isOfFiniteType_iff]

/-- Every subshift of finite type `X : MulSubshift A G` is the free extension of a subshift of
finite type over a finitely generated subgroup `Subgroup.closure (F : Set G)` for some finite set
`F : Finset G`. -/
theorem exists_finset_freeExtension {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    ∃ (F : Finset G) (Y : MulSubshift A (Subgroup.closure (F : Set G))),
      Y.IsOfFiniteType ∧ X = freeExtension Y := by
  classical
  rcases hX with ⟨P, rfl⟩
  let F : Finset G := P.biUnion Pattern.support
  let H : Subgroup G := Subgroup.closure (F : Set G)
  have hsub : ∀ p ∈ P, ∀ g ∈ p.support, g ∈ H := fun p hp g hg ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, hg⟩))
  let pull : ∀ p : P, Pattern A H := fun p ↦
    { config := fun h ↦ p.1.config h.1
      support := p.1.support.preimage Subtype.val Subtype.val_injective.injOn
      condition := fun h hh ↦ p.1.condition h.1 fun hmem ↦ hh (Finset.mem_preimage.mpr hmem) }
  have hmap : ∀ p : P, mapSubgroupPattern H (pull p) = p.1 := fun p ↦ by
    refine Pattern.ext_of_support ?_ fun g hg ↦ ?_
    · ext g
      simp only [mapSubgroupPattern_support, pull, Finset.mem_map, Finset.mem_preimage,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h, hh, hhg⟩ ↦ hhg ▸ hh, fun hg' ↦ ⟨⟨g, hsub p.1 p.2 g hg'⟩, hg', rfl⟩⟩
    · have hgP : g ∈ p.1.support := by
        rcases Finset.mem_map.mp hg with ⟨h, hh, rfl⟩
        dsimp only [pull] at hh
        exact Finset.mem_preimage.mp hh
      exact mapSubgroupPattern_config_coe H (pull p) ⟨g, hsub p.1 p.2 g hgP⟩
  let P_H : Finset (Pattern A H) := P.attach.image pull
  refine ⟨F, MulSubshift.ofForbidden (↑P_H : Set (Pattern A H)), ⟨P_H, rfl⟩, ?_⟩
  rw [freeExtension_ofForbidden]
  congr 1
  ext p
  simp only [P_H, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
    Subtype.exists]
  refine ⟨fun hp ↦ ⟨pull ⟨p, hp⟩, ⟨p, hp, rfl⟩, hmap ⟨p, hp⟩⟩, ?_⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rwa [hmap ⟨q, hq⟩]

end ForbiddenAndSFT

/-! ### 2. Finitely-generated subgroup union formula for the SFT entropy spectrum -/

section SFTSpectrumFG

/-- **Finitely-generated subgroup reduction for the SFT entropy spectrum**: for any group `G`,
`sftEntropySet G` equals the union of `sftEntropySet (Subgroup.closure (F : Set G))` over all finite
subsets `F : Finset G` (in particular, when `G` is infinitely generated, every SFT entropy on `G` is
attained on a proper finitely generated subgroup). -/
theorem sftEntropySet_eq_iUnion_fg (G : Type*) [Group G] :
    sftEntropySet G = ⋃ F : Finset G, sftEntropySet (Subgroup.closure (F : Set G)) := by
  ext r
  simp only [Set.mem_iUnion, mem_sftEntropySet_iff]
  constructor
  · rintro ⟨A, tA, dA, fA, iA, X, hXsft, hXne, rfl⟩
    obtain ⟨F, Y, hYsft, rfl⟩ := exists_finset_freeExtension hXsft
    have hYne : (Y : Set (Subgroup.closure (F : Set G) → A)).Nonempty :=
      freeExtension_nonempty_iff.mp hXne
    exact ⟨F, A, tA, dA, fA, iA, Y, hYsft, hYne, (topEntropy_freeExtension hYne).symm⟩
  · rintro ⟨F, A, tA, dA, fA, iA, Y, hYsft, hYne, rfl⟩
    have hXne : (freeExtension Y : Set (G → A)).Nonempty :=
      freeExtension_nonempty_iff.mpr hYne
    exact ⟨A, tA, dA, fA, iA, freeExtension Y, isOfFiniteType_freeExtension hYsft, hXne,
      topEntropy_freeExtension hYne⟩

end SFTSpectrumFG

/-! ### 3. Strong irreducibility preservation, descent, and finitely generated reduction -/

section FreeExtensionSI

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Forward preservation: if `Y : MulSubshift A H` is strongly irreducible, then its free extension
`freeExtension Y` is strongly irreducible. -/
theorem isStronglyIrreducible_freeExtension {H : Subgroup G} {Y : MulSubshift A H}
    (hY : Y.IsStronglyIrreducible) : (freeExtension Y).IsStronglyIrreducible := by
  rcases MulSubshift.isStronglyIrreducible_iff.mp hY with ⟨K, hK⟩
  let ζ : G ⧸ H → G := Quotient.out
  have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
  refine MulSubshift.isStronglyIrreducible_iff.mpr
    ⟨K.map ⟨Subtype.val, Subtype.val_injective⟩, fun F₁ F₂ x₁ x₂ hx₁ hx₂ hsep ↦ ?_⟩
  have hcoset : ∀ q : G ⧸ H, ∃ w ∈ Y,
      (∀ u ∈ cosetSlice H ζ F₁ q, w u = x₁ (ζ q * u.1)) ∧
      (∀ v ∈ cosetSlice H ζ F₂ q, w v = x₂ (ζ q * v.1)) := fun q ↦ by
    refine hK (cosetSlice H ζ F₁ q) (cosetSlice H ζ F₂ q)
      (fun h : H ↦ x₁ (ζ q * h.1)) (fun h : H ↦ x₂ (ζ q * h.1))
      (freeExtension_coset_mem hx₁ (ζ q)) (freeExtension_coset_mem hx₂ (ζ q))
      fun u hu v hv hmem ↦ ?_
    have hinv : (ζ q * v.1)⁻¹ * (ζ q * u.1) = (v⁻¹ * u).1 := by
      simp [mul_assoc]
    exact hsep (ζ q * u.1) (mem_cosetSlice_iff.mp hu) (ζ q * v.1) (mem_cosetSlice_iff.mp hv)
      (hinv ▸ Finset.mem_map.mpr ⟨v⁻¹ * u, hmem, rfl⟩)
  choose w hwY hw₁ hw₂ using hcoset
  let x : G → A := freeExtensionHomeomorph H ζ hζ w
  have hx : x ∈ freeExtension Y := freeExtensionHomeomorph_mem hζ hwY
  refine ⟨x, hx, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let q : G ⧸ H := (a : G ⧸ H)
    let u : H := ⟨(ζ q)⁻¹ * a, hζ.mem_subgroup a⟩
    have hu : u ∈ cosetSlice H ζ F₁ q :=
      mem_cosetSlice_iff.mpr (by simpa [u] using ha)
    have hxa : x a = w q u := freeExtensionHomeomorph_apply H ζ hζ w a
    rw [hxa, hw₁ q u hu]
    simp [u]
  · let q : G ⧸ H := (b : G ⧸ H)
    let v : H := ⟨(ζ q)⁻¹ * b, hζ.mem_subgroup b⟩
    have hv : v ∈ cosetSlice H ζ F₂ q :=
      mem_cosetSlice_iff.mpr (by simpa [v] using hb)
    have hxb : x b = w q v := freeExtensionHomeomorph_apply H ζ hζ w b
    rw [hxb, hw₂ q v hv]
    simp [v]

/-- Backward descent: if `freeExtension Y` is strongly irreducible, then `Y` is strongly
irreducible. -/
theorem isStronglyIrreducible_of_freeExtension {H : Subgroup G} {Y : MulSubshift A H}
    (hY : (freeExtension Y).IsStronglyIrreducible) : Y.IsStronglyIrreducible := by
  rcases MulSubshift.isStronglyIrreducible_iff.mp hY with ⟨L, hL⟩
  refine MulSubshift.isStronglyIrreducible_iff.mpr
    ⟨L.preimage Subtype.val Subtype.val_injective.injOn, fun U₁ U₂ y₁ y₂ hy₁ hy₂ hsep ↦ ?_⟩
  obtain ⟨x₁, hx₁, hxy₁⟩ := exists_mem_freeExtension_restrict_eq hy₁
  obtain ⟨x₂, hx₂, hxy₂⟩ := exists_mem_freeExtension_restrict_eq hy₂
  have hsepG : ∀ a ∈ U₁.map ⟨Subtype.val, Subtype.val_injective⟩,
      ∀ b ∈ U₂.map ⟨Subtype.val, Subtype.val_injective⟩, b⁻¹ * a ∉ L := by
    intro a ha b hb hmem
    rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
    exact hsep u hu v hv (Finset.mem_preimage.mpr hmem)
  obtain ⟨x, hx, hxF₁, hxF₂⟩ :=
    hL (U₁.map ⟨Subtype.val, Subtype.val_injective⟩)
      (U₂.map ⟨Subtype.val, Subtype.val_injective⟩) x₁ x₂ hx₁ hx₂ hsepG
  refine ⟨fun h : H ↦ x h.1, freeExtension_restrict_mem hx, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · exact (hxF₁ u.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩)).trans (hxy₁ u)
  · exact (hxF₂ v.1 (Finset.mem_map.mpr ⟨v, hv, rfl⟩)).trans (hxy₂ v)

/-- Strong irreducibility is preserved and reflected by `freeExtension`. -/
theorem freeExtension_isStronglyIrreducible_iff {H : Subgroup G}
    {Y : MulSubshift A H} : (freeExtension Y).IsStronglyIrreducible ↔ Y.IsStronglyIrreducible :=
  ⟨isStronglyIrreducible_of_freeExtension, isStronglyIrreducible_freeExtension⟩

/-- Strong irreducibility is preserved and reflected by `freeExtensionOfLE`. -/
theorem freeExtensionOfLE_isStronglyIrreducible_iff {K H : Subgroup G}
    {Y : MulSubshift A K} (hKH : K ≤ H) :
    (freeExtensionOfLE Y hKH).IsStronglyIrreducible ↔ Y.IsStronglyIrreducible := by
  rw [← freeExtension_isStronglyIrreducible_iff, freeExtension_freeExtensionOfLE,
    freeExtension_isStronglyIrreducible_iff]

end FreeExtensionSI

section FinitelyGeneratedReductionSI

variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A] [Group G]

/-- Every strongly irreducible subshift `X : MulSubshift A G` over a discrete inhabited alphabet is
the free extension of a strongly irreducible subshift on a finitely generated subgroup
`Subgroup.closure (F : Set G)` for some finite subset `F : Finset G`. -/
theorem exists_finset_freeExtension_of_isStronglyIrreducible {X : MulSubshift A G}
    (hX : X.IsStronglyIrreducible) :
    ∃ (F : Finset G) (Y : MulSubshift A (Subgroup.closure (F : Set G))),
      Y.IsStronglyIrreducible ∧ X = freeExtension Y := by
  classical
  rcases MulSubshift.isStronglyIrreducible_iff.mp hX with ⟨K, hK⟩
  let H : Subgroup G := Subgroup.closure (K : Set G)
  let P_H : Set (Pattern A H) :=
    {p : Pattern A H | mapSubgroupPattern H p ∈ forbiddenPatterns (X : Set (G → A))}
  let Y : MulSubshift A H := MulSubshift.ofForbidden P_H
  have hXY : X = freeExtension Y := by
    refine le_antisymm ?_ ?_
    · rw [← X.ofForbidden_forbiddenPatterns, freeExtension_ofForbidden]
      refine MulSubshift.ofForbidden_anti ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hp
    · intro z hz
      have hsingle : ∀ (g : G) (U : Finset H),
          ∃ x ∈ X, ∀ u ∈ U, x (g * u.1) = z (g * u.1) := fun g U ↦ by
        let y : H → A := fun h : H ↦ z (g * h.1)
        have hyY : y ∈ Y := freeExtension_coset_mem hz g
        let p : Pattern A H := Pattern.fromConfig y U
        have hp_not_forb : mapSubgroupPattern H p ∉ forbiddenPatterns (X : Set (G → A)) :=
          fun hforb ↦ MulSubshift.mem_ofForbidden_iff.mp hyY p hforb 1
            (Pattern.mulOccursInAt_one_fromConfig y U)
        rw [mem_forbiddenPatterns_iff, not_not, mem_languageOn_iff] at hp_not_forb
        rcases hp_not_forb with ⟨x₀, hx₀, hx₀p⟩
        refine ⟨mulShift g⁻¹ x₀, X.mapsTo g⁻¹ hx₀, fun u hu ↦ ?_⟩
        rw [mulShift_apply, inv_mul_cancel_left]
        have hcfg := congrArg (fun q : Pattern A G ↦ q.config u.1) hx₀p
        have hu_supp : u.1 ∈ (mapSubgroupPattern H p).support :=
          Finset.mem_map.mpr ⟨u, by simpa [p] using hu, rfl⟩
        rw [Pattern.fromConfig_config_of_mem x₀ _ hu_supp,
          mapSubgroupPattern_config_coe H p u, Pattern.fromConfig_config_of_mem y U hu] at hcfg
        exact hcfg
      have hXne : (X : Set (G → A)).Nonempty := by
        obtain ⟨x, hx, _⟩ := hsingle 1 ∅
        exact ⟨x, hx⟩
      have hfin : ∀ S : Finset G, ∃ x ∈ X, ∀ s ∈ S, x s = z s := fun S ↦ by
        let ζ : G ⧸ H → G := Quotient.out
        have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
        suffices hQ : ∀ Q : Finset (G ⧸ H),
            ∃ x ∈ X, ∀ s ∈ S.filter (fun g : G ↦ (g : G ⧸ H) ∈ Q), x s = z s by
          obtain ⟨x, hx, hxz⟩ := hQ (S.image fun g : G ↦ (g : G ⧸ H))
          refine ⟨x, hx, fun s hs ↦
            hxz s (Finset.mem_filter.mpr ⟨hs, Finset.mem_image_of_mem _ hs⟩)⟩
        intro Q
        induction Q using Finset.induction_on with
        | empty =>
          obtain ⟨x₀, hx₀⟩ := hXne
          exact ⟨x₀, hx₀, fun _ hs ↦ by simp at hs⟩
        | @insert q₀ Q' hq₀ ih =>
          obtain ⟨x₁, hx₁, hx₁z⟩ := ih
          obtain ⟨x₂, hx₂, hx₂z⟩ := hsingle (ζ q₀) (cosetSlice H ζ S q₀)
          let F₁ : Finset G := S.filter fun g : G ↦ (g : G ⧸ H) ∈ Q'
          let F₂ : Finset G := S.filter fun g : G ↦ (g : G ⧸ H) = q₀
          have hsep : ∀ a ∈ F₁, ∀ b ∈ F₂, b⁻¹ * a ∉ K := fun a ha b hb hmem ↦ by
            have haQ' : (a : G ⧸ H) ∈ Q' := (Finset.mem_filter.mp ha).2
            have hbq₀ : (b : G ⧸ H) = q₀ := (Finset.mem_filter.mp hb).2
            have heq : (b : G ⧸ H) = (a : G ⧸ H) :=
              QuotientGroup.eq.mpr (Subgroup.subset_closure hmem)
            exact hq₀ (hbq₀ ▸ heq.symm ▸ haQ')
          obtain ⟨x, hx, hxx₁, hxx₂⟩ := hK F₁ F₂ x₁ x₂ hx₁ hx₂ hsep
          refine ⟨x, hx, fun s hs ↦ ?_⟩
          rcases Finset.mem_filter.mp hs with ⟨hsS, hsq⟩
          rcases Finset.mem_insert.mp hsq with hsq₀ | hsQ'
          · have hsF₂ : s ∈ F₂ := Finset.mem_filter.mpr ⟨hsS, hsq₀⟩
            rw [hxx₂ s hsF₂]
            let u : H := ⟨(ζ q₀)⁻¹ * s, hsq₀ ▸ hζ.mem_subgroup s⟩
            have hu : u ∈ cosetSlice H ζ S q₀ :=
              mem_cosetSlice_iff.mpr (by simpa [u] using hsS)
            simpa [u] using hx₂z u hu
          · have hsF₁ : s ∈ F₁ := Finset.mem_filter.mpr ⟨hsS, hsQ'⟩
            rw [hxx₁ s hsF₁, hx₁z s hsF₁]
      by_contra hzX
      obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem X.isClosed hzX
      obtain ⟨x, hxX, hxz⟩ := hfin U
      exact Set.disjoint_left.mp hdisj hxz hxX
  refine ⟨K, Y, ?_, hXY⟩
  exact freeExtension_isStronglyIrreducible_iff.mp (hXY ▸ hX)

end FinitelyGeneratedReductionSI

/-! ### 4. Sliding-block code decomposition and commutation with free extensions -/

section SlidingBlockCommutation

variable {A B G : Type*} [Group G] {H : Subgroup G}

/-- Lift a local rule `f : (U → A) → B` on a finite subgroup window `U : Finset H` to the embedded
window `U.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset G`. -/
def liftSubgroupLocalRule (U : Finset H) (f : (U → A) → B) :
    (U.map ⟨Subtype.val, Subtype.val_injective⟩ → A) → B :=
  fun w ↦ f fun u ↦ w ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩

/-- Definitional expansion of `liftSubgroupLocalRule`. -/
theorem liftSubgroupLocalRule_def (U : Finset H) (f : (U → A) → B)
    (w : U.map ⟨Subtype.val, Subtype.val_injective⟩ → A) :
    liftSubgroupLocalRule U f w = f fun u ↦ w ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ := by
  rfl

@[simp, grind =]
theorem liftSubgroupLocalRule_apply (U : Finset H) (f : (U → A) → B)
    (w : U.map ⟨Subtype.val, Subtype.val_injective⟩ → A) :
    liftSubgroupLocalRule U f w = f fun u ↦ w ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ := by
  rfl

/-- Continuity of `f` implies continuity of `liftSubgroupLocalRule U f`. -/
@[fun_prop]
theorem continuous_liftSubgroupLocalRule [TopologicalSpace A] [TopologicalSpace B]
    (U : Finset H) {f : (U → A) → B} (hf : Continuous f) :
    Continuous (liftSubgroupLocalRule U f) :=
  hf.comp <| continuous_pi fun u ↦
    continuous_apply (⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ :
      U.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- **Sliding-block decomposition on cosets**: the `G`-sliding-block code induced by a subgroup
window `U : Finset H` and local rule `f : (U → A) → B` acts coordinatewise on each coset under
`freeExtensionHomeomorph H ζ hζ`. -/
theorem mulSlidingBlockCode_mapSubgroup_freeExtensionHomeomorph [TopologicalSpace A]
    [TopologicalSpace B] (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (U : Finset H) (f : (U → A) → B) (w : (G ⧸ H) → (H → A)) :
    mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) (freeExtensionHomeomorph H ζ hζ w) =
      freeExtensionHomeomorph H ζ hζ (fun q ↦ mulSlidingBlockCode U f (w q)) := by
  funext x
  let q : G ⧸ H := (x : G ⧸ H)
  let h : H := ⟨(ζ q)⁻¹ * x, hζ.mem_subgroup x⟩
  rw [mulSlidingBlockCode_apply, liftSubgroupLocalRule_apply, freeExtensionHomeomorph_apply,
    mulSlidingBlockCode_apply]
  refine congrArg f (funext fun u ↦ ?_)
  have hxu : x * u.1.1 = ζ q * (h * u.1).1 := by
    simp only [h, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  rw [hxu, freeExtensionHomeomorph_apply_mul H ζ hζ w q (h * u.1)]

/-- Conjugated form of the cosetwise sliding-block decomposition `κ_B ∘ (φ_f^H)^(G ⧸ H) ∘ κ_A⁻¹`. -/
theorem mulSlidingBlockCode_mapSubgroup_eq_comp_freeExtensionHomeomorph [TopologicalSpace A]
    [TopologicalSpace B] (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (U : Finset H) (f : (U → A) → B) (x : G → A) :
    mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) x =
      freeExtensionHomeomorph H ζ hζ
        (fun q ↦ mulSlidingBlockCode U f ((freeExtensionHomeomorph H ζ hζ).symm x q)) := by
  simpa only [Homeomorph.apply_symm_apply] using
    mulSlidingBlockCode_mapSubgroup_freeExtensionHomeomorph ζ hζ U f
      ((freeExtensionHomeomorph H ζ hζ).symm x)

/-- **Factor commutation (carrier form)**: the image of `freeExtension Y` under a subgroup-window
sliding-block code equals the free extension of the corresponding factor subshift of `Y`. -/
theorem range_mulSlidingBlockCode_freeExtension [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] (Y : MulSubshift A H) (U : Finset H) {f : (U → A) → B}
    (hf : Continuous f) :
    mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) '' (freeExtension Y : Set (G → A)) =
      (freeExtension (Y.imageOfMorphism (fun y : Y ↦ mulSlidingBlockCode U f y.1)
          ((continuous_mulSlidingBlockCode U hf).comp continuous_subtype_val)
          (isMulShiftEquivariant_mulSlidingBlockCode Y U f)) : Set (G → B)) := by
  let ζ : G ⧸ H → G := Quotient.out
  have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
  let Z : MulSubshift B H := Y.imageOfMorphism (fun y : Y ↦ mulSlidingBlockCode U f y.1)
    ((continuous_mulSlidingBlockCode U hf).comp continuous_subtype_val)
    (isMulShiftEquivariant_mulSlidingBlockCode Y U f)
  rw [coe_freeExtension_eq_image_homeomorph Y ζ hζ, coe_freeExtension_eq_image_homeomorph Z ζ hζ,
    ← image_comp]
  have hcomp : mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) ∘ freeExtensionHomeomorph (A := A) H ζ hζ =
      freeExtensionHomeomorph (A := B) H ζ hζ ∘ (fun w q ↦ mulSlidingBlockCode U f (w q)) :=
    funext (mulSlidingBlockCode_mapSubgroup_freeExtensionHomeomorph ζ hζ U f)
  rw [hcomp, image_comp]
  congr 1
  ext v
  simp only [mem_image, mem_univ_pi, SetLike.mem_coe, Z, MulSubshift.mem_imageOfMorphism_iff]
  refine ⟨fun ⟨w, hw, hvw⟩ q ↦ ⟨⟨w q, hw q⟩, congrFun hvw q⟩, fun hv ↦ ?_⟩
  choose y hy using hv
  exact ⟨fun q ↦ (y q).1, fun q ↦ (y q).2, funext hy⟩

/-- **Factor commutation (`imageOfMorphism` form)**: taking `MulSubshift.imageOfMorphism` along a
subgroup-window sliding-block code commutes with `freeExtension`. -/
theorem imageOfMorphism_mulSlidingBlockCode_freeExtension [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace B] [T2Space B] (Y : MulSubshift A H) (U : Finset H)
    {f : (U → A) → B} (hf : Continuous f) :
    (freeExtension Y).imageOfMorphism
        (fun x : freeExtension Y ↦
          mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
            (liftSubgroupLocalRule U f) x.1)
        ((continuous_mulSlidingBlockCode _ (continuous_liftSubgroupLocalRule U hf)).comp
          continuous_subtype_val)
        (isMulShiftEquivariant_mulSlidingBlockCode (freeExtension Y) _ _) =
      freeExtension (Y.imageOfMorphism (fun y : Y ↦ mulSlidingBlockCode U f y.1)
        ((continuous_mulSlidingBlockCode U hf).comp continuous_subtype_val)
        (isMulShiftEquivariant_mulSlidingBlockCode Y U f)) := by
  apply SetLike.coe_injective
  rw [MulSubshift.coe_imageOfMorphism, ← range_mulSlidingBlockCode_freeExtension Y U hf]
  ext z
  simp only [mem_range, mem_image, SetLike.mem_coe, Subtype.exists, exists_prop]

end SlidingBlockCommutation

/-! ### 5. Functorial lifting of subshift automorphisms to free extensions -/

section FreeExtensionAut

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Functorial group homomorphism `Aut(Y) →* Aut(freeExtension Y)` acting identically via `ψ` on
every left coset of `H` in `G` (canonically defined without choosing a transversal `ζ`). -/
def freeExtensionAutHom (H : Subgroup G) (Y : MulSubshift A H) :
    MulSubshiftEquiv Y Y →* MulSubshiftEquiv (freeExtension Y) (freeExtension Y) :=
  have hmul : ∀ (ψ : MulSubshiftEquiv Y Y) (x : freeExtension Y) (g : G) (h : H),
      (ψ ⟨fun k : H ↦ x.1 (g * h.1 * k.1), freeExtension_coset_mem x.2 (g * h.1)⟩ : H → A) 1 =
        (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) h :=
    fun ψ x g h ↦ by
      have hshift :
          (⟨fun k : H ↦ x.1 (g * h.1 * k.1), freeExtension_coset_mem x.2 (g * h.1)⟩ : Y) =
            Y.restrictShift h ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ :=
        Subtype.ext <| funext fun k ↦ by
          simp only [MulSubshift.coe_restrictShift, mulShift_apply, Subgroup.coe_mul, mul_assoc]
      rw [hshift, ψ.map_restrictShift]
      simp only [MulSubshift.coe_restrictShift, mulShift_apply, mul_one]
  have hmem : ∀ (ψ : MulSubshiftEquiv Y Y) (x : freeExtension Y),
      (fun g ↦ (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1) ∈
        freeExtension Y := fun ψ x ↦
    mem_freeExtension_iff.mpr fun g ↦
      (funext (hmul ψ x g)) ▸ (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩).2
  have hcont : ∀ (ψ : MulSubshiftEquiv Y Y), Continuous fun x : freeExtension Y ↦
      (⟨fun g ↦ (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1,
        hmem ψ x⟩ : freeExtension Y) := fun ψ ↦
    Continuous.subtype_mk (continuous_pi fun g ↦ (continuous_apply (1 : H)).comp <|
      continuous_subtype_val.comp <| ψ.continuous.comp <|
        Continuous.subtype_mk (continuous_pi fun k : H ↦
          (continuous_apply (g * k.1)).comp
            (continuous_subtype_val : Continuous (Subtype.val : freeExtension Y → G → A))) _) _
  { toFun := fun ψ ↦
      MulSubshiftEquiv.ofEquiv
        { toFun := fun x ↦
            ⟨fun g ↦ (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1,
              hmem ψ x⟩
          invFun := fun x ↦
            ⟨fun g ↦ (ψ.symm ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1,
              hmem ψ.symm x⟩
          left_inv := fun x ↦ Subtype.ext <| funext fun g ↦ by
            have heq : (⟨fun k : H ↦ (ψ ⟨fun j : H ↦ x.1 (g * k.1 * j.1),
                freeExtension_coset_mem x.2 (g * k.1)⟩ : H → A) 1,
                freeExtension_coset_mem (hmem ψ x) g⟩ : Y) =
                ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ :=
              Subtype.ext (funext (hmul ψ x g))
            dsimp only
            rw [heq, ψ.symm_apply_apply]
            simp only [OneMemClass.coe_one, mul_one]
          right_inv := fun x ↦ Subtype.ext <| funext fun g ↦ by
            have heq : (⟨fun k : H ↦ (ψ.symm ⟨fun j : H ↦ x.1 (g * k.1 * j.1),
                freeExtension_coset_mem x.2 (g * k.1)⟩ : H → A) 1,
                freeExtension_coset_mem (hmem ψ.symm x) g⟩ : Y) =
                ψ.symm ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ :=
              Subtype.ext (funext (hmul ψ.symm x g))
            dsimp only
            rw [heq, ψ.apply_symm_apply]
            simp only [OneMemClass.coe_one, mul_one] }
        (hcont ψ) (hcont ψ.symm)
        (fun g₁ x ↦ Subtype.ext <| funext fun g₂ ↦
          congrArg (fun z : Y ↦ (ψ z : H → A) 1) <|
            Subtype.ext <| funext fun k ↦ congrArg x.1 (mul_assoc g₁ g₂ k.1).symm)
    map_one' := MulSubshiftEquiv.ext fun x ↦ Subtype.ext <| funext fun g ↦ by
      simp only [MulSubshiftEquiv.ofEquiv_apply, Equiv.coe_fn_mk, MulSubshiftEquiv.one_apply,
        OneMemClass.coe_one, mul_one]
    map_mul' := fun ψ₁ ψ₂ ↦ MulSubshiftEquiv.ext fun x ↦ Subtype.ext <| funext fun g ↦ by
      simp only [MulSubshiftEquiv.mul_apply, MulSubshiftEquiv.ofEquiv_apply, Equiv.coe_fn_mk]
      have heq : (⟨fun k : H ↦ (ψ₂ ⟨fun j : H ↦ x.1 (g * k.1 * j.1),
          freeExtension_coset_mem x.2 (g * k.1)⟩ : H → A) 1,
          freeExtension_coset_mem (hmem ψ₂ x) g⟩ : Y) =
          ψ₂ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ :=
        Subtype.ext (funext (hmul ψ₂ x g))
      rw [heq] }

/-- Definitional expansion of `freeExtensionAutHom H Y ψ x`. -/
theorem freeExtensionAutHom_def (H : Subgroup G) (Y : MulSubshift A H)
    (ψ : MulSubshiftEquiv Y Y) (x : freeExtension Y) :
    (freeExtensionAutHom H Y ψ x : G → A) =
      fun g ↦ (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1 := by rfl

@[simp, grind =]
theorem coe_freeExtensionAutHom_apply (H : Subgroup G) (Y : MulSubshift A H)
    (ψ : MulSubshiftEquiv Y Y) (x : freeExtension Y) (g : G) :
    (freeExtensionAutHom H Y ψ x : G → A) g =
      (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) 1 := by rfl

/-- On any left coset `gH`, `freeExtensionAutHom H Y ψ` applies `ψ` directly to the coset
configuration `k ↦ x (g * k)`. -/
theorem coe_freeExtensionAutHom_apply_mul (H : Subgroup G) (Y : MulSubshift A H)
    (ψ : MulSubshiftEquiv Y Y) (x : freeExtension Y) (g : G) (h : H) :
    (freeExtensionAutHom H Y ψ x : G → A) (g * h.1) =
      (ψ ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ : H → A) h := by
  have hshift : (⟨fun k : H ↦ x.1 (g * h.1 * k.1), freeExtension_coset_mem x.2 (g * h.1)⟩ : Y) =
      Y.restrictShift h ⟨fun k : H ↦ x.1 (g * k.1), freeExtension_coset_mem x.2 g⟩ :=
    Subtype.ext <| funext fun k ↦ by
      simp only [MulSubshift.coe_restrictShift, mulShift_apply, Subgroup.coe_mul, mul_assoc]
  rw [coe_freeExtensionAutHom_apply, hshift, ψ.map_restrictShift]
  simp only [MulSubshift.coe_restrictShift, mulShift_apply, mul_one]

/-- For every left coset choice function `ζ`, `freeExtensionAutHom H Y ψ` acts coordinatewise via
`ψ` under `freeExtensionHomeomorph H ζ hζ`. -/
theorem coe_freeExtensionAutHom_eq_homeomorph (H : Subgroup G) (Y : MulSubshift A H)
    (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) (ψ : MulSubshiftEquiv Y Y)
    (x : freeExtension Y) :
    (freeExtensionAutHom H Y ψ x : G → A) =
      freeExtensionHomeomorph H ζ hζ
        (fun q ↦ (ψ ⟨(freeExtensionHomeomorph H ζ hζ).symm x.1 q,
          freeExtensionHomeomorph_symm_mem hζ x.2 q⟩ : H → A)) := by
  apply (freeExtensionHomeomorph H ζ hζ).symm.injective
  rw [Homeomorph.symm_apply_apply]
  funext q h
  rw [freeExtensionHomeomorph_symm_apply, coe_freeExtensionAutHom_apply_mul H Y ψ x (ζ q) h]
  have hsub : (⟨fun k : H ↦ x.1 (ζ q * k.1), freeExtension_coset_mem x.2 (ζ q)⟩ : Y) =
      ⟨(freeExtensionHomeomorph H ζ hζ).symm x.1 q,
        freeExtensionHomeomorph_symm_mem hζ x.2 q⟩ :=
    Subtype.ext <| funext fun k ↦ (freeExtensionHomeomorph_symm_apply H ζ hζ x.1 q k).symm
  rw [hsub]

/-- `freeExtensionAutHom H Y` is an injective group homomorphism
`Aut(Y) ↪ Aut(freeExtension Y)`. -/
theorem freeExtensionAutHom_injective (H : Subgroup G) (Y : MulSubshift A H) :
    Injective (freeExtensionAutHom H Y) := fun ψ₁ ψ₂ heq ↦ MulSubshiftEquiv.ext fun y ↦ by
  obtain ⟨x, hx, hxy⟩ := exists_mem_freeExtension_restrict_eq y.2
  have hx1 : (fun k : H ↦ x (1 * k.1)) ∈ Y := freeExtension_coset_mem hx 1
  have h1 : (⟨fun k : H ↦ x (1 * k.1), hx1⟩ : Y) = y :=
    Subtype.ext <| funext fun k ↦ by dsimp only; rw [one_mul, hxy k]
  refine Subtype.ext <| funext fun h ↦ ?_
  have hval := congrArg (fun e : MulSubshiftEquiv (freeExtension Y) (freeExtension Y) ↦
    (e ⟨x, hx⟩ : G → A) (1 * h.1)) heq
  simpa only [coe_freeExtensionAutHom_apply_mul, h1] using hval

/-- If `ψ : MulSubshiftEquiv Y Y` is induced by a sliding-block code `mulSlidingBlockCode U f` on
`U : Finset H`, then `freeExtensionAutHom H Y ψ` is induced by the lifted sliding-block code
`mulSlidingBlockCode (U.map Subtype.val) (liftSubgroupLocalRule U f)`. -/
theorem coe_freeExtensionAutHom_of_mulSlidingBlockCode (H : Subgroup G) (Y : MulSubshift A H)
    (ψ : MulSubshiftEquiv Y Y) (U : Finset H) (f : (U → A) → A)
    (hψ : ∀ y : Y, (ψ y : H → A) = mulSlidingBlockCode U f y.1) (x : freeExtension Y) :
    (freeExtensionAutHom H Y ψ x : G → A) =
      mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) x.1 := by
  funext g
  rw [coe_freeExtensionAutHom_apply, hψ, mulSlidingBlockCode_apply, mulSlidingBlockCode_apply,
    liftSubgroupLocalRule_apply]
  simp only [one_mul]

end FreeExtensionAut

/-! ### 6. Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete nontrivial free-extension witness on `Bool` and `Multiplicative ℤ`: extending the
two-point constant subshift from `evenIntSubgroup` yields a proper nonempty SFT strictly between
`constBoolSubshift (Multiplicative ℤ)` and `⊤` that is not strongly irreducible. -/
theorem witness_nontrivial_freeExtension_evenInt :
    let Y : MulSubshift Bool evenIntSubgroup := constBoolSubshift evenIntSubgroup
    ⊥ < freeExtension Y ∧ constBoolSubshift (Multiplicative ℤ) < freeExtension Y ∧
      freeExtension Y < ⊤ ∧ (freeExtension Y).IsOfFiniteType ∧
      ¬ (freeExtension Y).IsStronglyIrreducible := by
  intro Y
  have hbot : ⊥ < freeExtension Y :=
    bot_lt_iff_ne_bot.mpr <| MulSubshift.coe_nonempty.mp <|
      freeExtension_nonempty_iff.mpr ⟨fun _ ↦ false, mem_constBoolSubshift_iff.mpr fun _ _ ↦ rfl⟩
  have hle : constBoolSubshift (Multiplicative ℤ) ≤ freeExtension Y := fun x hx ↦
    mem_freeExtension_iff.mpr fun g ↦ mem_constBoolSubshift_iff.mpr fun h₁ h₂ ↦
      mem_constBoolSubshift_iff.mp hx (g * h₁.1) (g * h₂.1)
  have hstrict : constBoolSubshift (Multiplicative ℤ) < freeExtension Y := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    let alt : Multiplicative ℤ → Bool := fun g ↦ decide (Multiplicative.toAdd g % 2 = 0)
    have halt : alt ∈ freeExtension Y := mem_freeExtension_iff.mpr fun g ↦
      mem_constBoolSubshift_iff.mpr fun h₁ h₂ ↦ by
        rcases mem_evenIntSubgroup_iff.mp h₁.2 with ⟨m₁, hm₁⟩
        rcases mem_evenIntSubgroup_iff.mp h₂.2 with ⟨m₂, hm₂⟩
        simp only [alt, toAdd_mul, hm₁, hm₂]
        exact decide_eq_decide.mpr (by omega)
    have hconst : alt ∈ constBoolSubshift (Multiplicative ℤ) := heq ▸ halt
    have h01 := mem_constBoolSubshift_iff.mp hconst 1 (Multiplicative.ofAdd (1 : ℤ))
    simp [alt] at h01
  have htop : freeExtension Y < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun heq ↦ ?_
    let delta : Multiplicative ℤ → Bool := fun g ↦ decide (g = 1)
    have hdelta : delta ∈ freeExtension Y := heq ▸ MulSubshift.mem_top delta
    have h2 : Multiplicative.ofAdd (2 : ℤ) ∈ evenIntSubgroup :=
      mem_evenIntSubgroup_iff.mpr ⟨1, rfl⟩
    have h02 := mem_constBoolSubshift_iff.mp (freeExtension_coset_mem hdelta 1) 1
      ⟨Multiplicative.ofAdd (2 : ℤ), h2⟩
    simp [delta] at h02
  let e : Multiplicative ℤ ≃* evenIntSubgroup :=
    { toFun := fun z ↦ ⟨Multiplicative.ofAdd (2 * Multiplicative.toAdd z),
        mem_evenIntSubgroup_iff.mpr ⟨_, rfl⟩⟩
      invFun := fun h ↦ Multiplicative.ofAdd (Multiplicative.toAdd h.1 / 2)
      left_inv := fun z ↦ by
        apply Multiplicative.toAdd.injective; simp
      right_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        rcases mem_evenIntSubgroup_iff.mp hg with ⟨m, hm⟩
        apply Multiplicative.toAdd.injective
        change 2 * (Multiplicative.toAdd g / 2) = Multiplicative.toAdd g
        omega
      map_mul' := fun z₁ z₂ ↦ Subtype.ext <| by
        apply Multiplicative.toAdd.injective
        change 2 * (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) =
          2 * Multiplicative.toAdd z₁ + 2 * Multiplicative.toAdd z₂
        ring }
  have hYeq : Y.comapMulEquiv e = constBoolSubshift (Multiplicative ℤ) := by
    ext x
    simp only [MulSubshift.mem_comapMulEquiv_iff, Y, mem_constBoolSubshift_iff]
    exact ⟨fun hx z₁ z₂ ↦ by simpa only [MulEquiv.symm_apply_apply] using hx (e z₁) (e z₂),
      fun hx h₁ h₂ ↦ hx (e.symm h₁) (e.symm h₂)⟩
  have hYsft : Y.IsOfFiniteType := by
    rw [← Y.comapMulEquiv_isOfFiniteType_iff e, hYeq]
    exact constBoolSubshift_multiplicative_int_isOfFiniteType
  have hinf : Infinite evenIntSubgroup :=
    e.toEquiv.infinite_iff.mp (Multiplicative.toAdd.infinite_iff.mpr inferInstance)
  have hYnsi : ¬ (freeExtension Y).IsStronglyIrreducible := by
    rw [freeExtension_isStronglyIrreducible_iff]
    exact not_isStronglyIrreducible_constBoolSubshift
  exact ⟨hbot, hstrict, htop, isOfFiniteType_freeExtension hYsft, hYnsi⟩

/-- Concrete nontrivial lifted automorphism witness via `freeExtensionAutHom`: global bit flip on
`constBoolSubshift evenIntSubgroup` lifts to a non-identity involutive automorphism of its free
extension. -/
theorem witness_nontrivial_freeExtensionAutHom :
    let Y : MulSubshift Bool evenIntSubgroup := constBoolSubshift evenIntSubgroup
    ∃ e : MulSubshiftEquiv (freeExtension Y) (freeExtension Y), e ≠ 1 ∧ e * e = 1 := by
  intro Y
  let flip : MulSubshiftEquiv Y Y :=
    MulSubshiftEquiv.ofEquiv
      { toFun := fun y ↦ ⟨fun h ↦ !(y.1 h),
          mem_constBoolSubshift_iff.mpr fun h₁ h₂ ↦
            congrArg (!·) (mem_constBoolSubshift_iff.mp y.2 h₁ h₂)⟩
        invFun := fun y ↦ ⟨fun h ↦ !(y.1 h),
          mem_constBoolSubshift_iff.mpr fun h₁ h₂ ↦
            congrArg (!·) (mem_constBoolSubshift_iff.mp y.2 h₁ h₂)⟩
        left_inv := fun y ↦ Subtype.ext <| funext fun h ↦ Bool.not_not (y.1 h)
        right_inv := fun y ↦ Subtype.ext <| funext fun h ↦ Bool.not_not (y.1 h) }
      (Continuous.subtype_mk (continuous_pi fun h : evenIntSubgroup ↦
        continuous_of_discreteTopology.comp ((continuous_apply h).comp
          (continuous_subtype_val : Continuous (Subtype.val : Y → evenIntSubgroup → Bool)))) _)
      (Continuous.subtype_mk (continuous_pi fun h : evenIntSubgroup ↦
        continuous_of_discreteTopology.comp ((continuous_apply h).comp
          (continuous_subtype_val : Continuous (Subtype.val : Y → evenIntSubgroup → Bool)))) _)
      (fun _ _ ↦ rfl)
  refine ⟨freeExtensionAutHom evenIntSubgroup Y flip, fun h ↦ ?_, ?_⟩
  · have hflip : flip = 1 :=
      freeExtensionAutHom_injective evenIntSubgroup Y (h.trans (map_one _).symm)
    have hval := congrArg (fun e : MulSubshiftEquiv Y Y ↦
      (e ⟨fun _ ↦ false, mem_constBoolSubshift_iff.mpr fun _ _ ↦ rfl⟩ : evenIntSubgroup → Bool) 1)
      hflip
    change true = false at hval
    exact Bool.noConfusion hval
  · rw [← map_mul]
    have hsq : flip * flip = 1 := MulSubshiftEquiv.ext fun y ↦ Subtype.ext <| funext fun h ↦
      Bool.not_not (y.1 h)
    rw [hsq, map_one]

end Witnesses

end Papers.arxiv_2304_07582
