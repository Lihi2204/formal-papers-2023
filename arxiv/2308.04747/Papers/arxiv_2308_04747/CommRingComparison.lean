module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.MinimalAxioms
public import Papers.arxiv_2308_04747.JoyalTierney
public import Papers.arxiv_2308_04747.TernaryRewriting
public import Papers.arxiv_2308_04747.VarietyCodescent

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Five-Way Effective Codescent Characterization in Ternary Rings and Commutative Ring Comparison

This module completes the formalization of Section 3 (Theorem 3.6) and all of Section 4 of Guram
Samsonadze and Dali Zangurashvili, *Descent in the dual category of ternary rings*
(`arXiv:2308.04747v1`), together with intended-domain joint non-vacuity witnesses on genuine
non-associative / non-ring ternary rings, under standard Lean axioms:

1. **Five-way characterization of effective codescent morphisms in ternary rings (Theorem 3.6)**:
   For any morphism `p : R ⟶ S` in `TernRingCat.{u}` (and correspondingly in
   `VarietyAlg ternaryRingVariety.{u}`), effective codescent, codescent, congruence extension
   (`HasTernCongruenceExtension`), `0`-ideal extension (`HasTernZeroIdealExtension`), and iterative
   `τ`-closure `0`-ideal extension (`HasTauIterZeroIdealExtension`) are all mutually equivalent, and
   each automatically implies injectivity / categorical monomorphicity of `p`.
2. **Non-preservation of pushouts of monomorphisms by `commRingToTernRing` (Section 4 opening)**:
   The reflective embedding `commRingToTernRing : CommRingCat.{0} ⥤ TernRingCat.{0}` fails to
   preserve the pushout of the monomorphism span `amalgamationInl₁ : ℤ →+* AmalgamationSpanA₁` and
   `amalgamationInl₂ : ℤ →+* ℚ`.
3. **Ring-theoretic `0`-ideals and `commRingToTernRing` effective codescent (Lemmas 4.1 & 4.2)**:
   Gumm–Ursini `0`-ideals of `TernaryRing.ofRing R` coincide with two-sided ideals `TwoSidedIdeal R`
   (and `Ideal R` when `R` is commutative), so `commRingToTernRing.map p` is an effective codescent
   morphism in `TernRingCat.{u}` if and only if `p.hom` satisfies `HasRingIdealExtension`.
4. **Comparison between `CommRingCat` and `TernRingCat` effective codescent (Proposition 4.3)**:
   Every effective codescent morphism in `CommRingCat.{u}` maps under `commRingToTernRing` to an
   effective codescent morphism in `TernRingCat.{u}`; the converse fails in general
   (`counterexampleCommRingHom`), and holds when `R` is a principal ideal domain or when `S` is
   projective (or flat) as an `R`-module.
5. **Essentiality of strong amalgamation in Zangurashvili's codescent criterion**:
   On the equational variety `Language.commRingClass.{u}`, `CommRingCat.{u}` is equivalent to
   `VarietyAlg Language.commRingClass.{u}`, `Language.commRingClass.{u}` is `0`-ideal-determined
   with respect to `FirstOrder.Ring.zeroFunc`, strong amalgamation fails in universe `0`, and the
   image of `counterexampleCommRingHom` in `VarietyAlg Language.commRingClass.{0}` is a monomorphism
   satisfying congruence extension and `0`-ideal extension that is neither a codescent morphism nor
   an effective codescent morphism.
6. **Non-ring Chajda–Halaš ternary ring witnesses**:
   An explicit nontrivial ternary ring `NonRingTernaryInt` on `ℤ` with
   `tern a b c = a * b + a * (a - 1) * b * (b - 1) + c` is not isomorphic in `TernRingCat.{0}` to
   `TernRingCat.ofRing R` for any associative unital ring `R` (showing `ringToTernRing` and
   `commRingToTernRing` are not essentially surjective), and its diagonal embedding into
   `NonRingTernaryInt × NonRingTernaryInt` is a proper monomorphism simultaneously satisfying all
   five equivalent conditions of Theorem 3.6.

## Main declarations

- `Papers.«arxiv-2308.04747».HasTernCongruenceExtension`,
  `Papers.«arxiv-2308.04747».HasTernZeroIdealExtension`,
  `Papers.«arxiv-2308.04747».HasTauIterZeroIdealExtension`,
  `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_varietyAlg_ternaryRingVariety_tfae`,
  `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_ternRingCat_tfae`:
  five-way equivalence of effective codescent in `VarietyAlg ternaryRingVariety.{u}` and
  `TernRingCat.{u}`.
- `Papers.«arxiv-2308.04747».not_preservesPushout_commRingToTernRing_amalgamation`,
  `Papers.«arxiv-2308.04747».exists_mono_span_not_preservesColimit_commRingToTernRing`:
  failure of `commRingToTernRing` to preserve pushouts of monomorphisms.
- `Papers.«arxiv-2308.04747».isZeroIdeal_ofRing_iff_twoSidedIdeal_of_zero_mem`,
  `Papers.«arxiv-2308.04747».isZeroIdeal_ofRing_iff_twoSidedIdeal`,
  `Papers.«arxiv-2308.04747».isZeroIdeal_ofCommRing_iff_ideal`,
  `Papers.«arxiv-2308.04747».isEffectiveCodescentMorphism_commRingToTernRing_iff`,
  `Papers.«arxiv-2308.04747».isCodescentMorphism_commRingToTernRing_iff`:
  identification of Gumm–Ursini `0`-ideals on associative/commutative rings and ideal-extension
  characterization of effective codescent in `TernRingCat`.
- `isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat`,
  `isEffectiveCodescentMorphism_commRingToTernRing_counterexampleCommRingHom`,
  `exists_commRingCat_mono_effectiveCodescent_ternRingCat_not_commRingCat`,
  `isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_pid`,
  `isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_projective`,
  `isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_flat`:
  forward preservation, general counterexample, and PID / projective / flat converses.
- `Papers.«arxiv-2308.04747».commRingCatEquivVarietyAlg`,
  `Papers.«arxiv-2308.04747».isZeroIdealDetermined_commRingClass`,
  `Papers.«arxiv-2308.04747».not_hasStrongAmalgamation_commRingClass`,
  `Papers.«arxiv-2308.04747».exists_zeroIdealDetermined_variety_mono_cep_not_codescent`:
  essentiality of strong amalgamation in `0`-ideal-determined varieties.
- `Papers.«arxiv-2308.04747».NonRingTernaryInt`,
  `Papers.«arxiv-2308.04747».isEmpty_iso_nonRingTernaryInt_ofRing`,
  `Papers.«arxiv-2308.04747».not_essSurj_ringToTernRing`,
  `Papers.«arxiv-2308.04747».not_essSurj_commRingToTernRing`,
  `Papers.«arxiv-2308.04747».nonRingTernaryDiag`,
  `Papers.«arxiv-2308.04747».nonRingTernaryDiag_fiveWay_witness`:
  non-ring Chajda–Halaš ternary ring and proper monomorphism witness.

## Source correspondence

- `main.tex`, lines 257–271 (Theorem 3.6):
  `HasTernCongruenceExtension`, `HasTernZeroIdealExtension`, `HasTauIterZeroIdealExtension`,
  `isEffectiveCodescentMorphism_varietyAlg_ternaryRingVariety_tfae`,
  `isEffectiveCodescentMorphism_ternRingCat_tfae`.
- `main.tex`, lines 275–276 (non-preservation of pushouts of
  monomorphisms by `commRingToTernRing`):
  `not_preservesPushout_commRingToTernRing_amalgamation`,
  `exists_mono_span_not_preservesColimit_commRingToTernRing`.
- `main.tex`, lines 284–290 (Lemmas 4.1 and 4.2):
  `isZeroIdeal_ofRing_iff_twoSidedIdeal_of_zero_mem`, `isZeroIdeal_ofRing_iff_twoSidedIdeal`,
  `isZeroIdeal_ofCommRing_iff_ideal`, `isEffectiveCodescentMorphism_commRingToTernRing_iff`.
- `main.tex`, lines 295–297 (Proposition 4.3):
  `isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat`,
  `exists_commRingCat_mono_effectiveCodescent_ternRingCat_not_commRingCat`,
  `isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_pid`,
  `isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_projective`.
- `main.tex`, lines 299–300 (essentiality of strong amalgamation in
  Theorem 2.4): `isZeroIdealDetermined_commRingClass`, `not_hasStrongAmalgamation_commRingClass`,
  `exists_zeroIdealDetermined_variety_mono_cep_not_codescent`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04747

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u

/-! ### 1. Five-Way Characterization of Effective Codescent in Ternary Rings (Theorem 3.6) -/

section TernaryEffectiveCodescent

/-- Congruence extension property for a morphism `p : R ⟶ S` in `TernRingCat.{u}`: every
`ternLang`-congruence `θR` on `R` is the pullback `θS.comap` of some congruence `θS` on `S`. -/
def HasTernCongruenceExtension {R S : TernRingCat.{u}} (p : R ⟶ S) : Prop :=
  ∀ θR : ternLang.Congruence R,
    ∃ θS : ternLang.Congruence S, θS.comap (ternaryRingHomEquivLangHom R S p.hom) = θR

/-- Definitional expansion of `HasTernCongruenceExtension`. -/
theorem hasTernCongruenceExtension_def {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTernCongruenceExtension p =
      (∀ θR : ternLang.Congruence R,
        ∃ θS : ternLang.Congruence S, θS.comap (ternaryRingHomEquivLangHom R S p.hom) = θR) :=
  rfl

/-- Logical equivalence characterization of `HasTernCongruenceExtension`. -/
@[simp, grind =]
theorem hasTernCongruenceExtension_iff {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTernCongruenceExtension p ↔
      ∀ θR : ternLang.Congruence R,
        ∃ θS : ternLang.Congruence S, θS.comap (ternaryRingHomEquivLangHom R S p.hom) = θR :=
  Iff.rfl

/-- `HasTernCongruenceExtension p` coincides with `SatisfiesCongruenceExtension` on the image of `p`
under `ternRingCatToVarietyAlg`. -/
theorem hasTernCongruenceExtension_iff_satisfiesCongruenceExtension {R S : TernRingCat.{u}}
    (p : R ⟶ S) :
    HasTernCongruenceExtension p ↔
      SatisfiesCongruenceExtension (ternRingCatToVarietyAlg.map p) :=
  Iff.rfl

/-- Chajda–Halaš `0`-ideal extension property for a morphism `p : R ⟶ S` in `TernRingCat.{u}`: every
nonempty `τ`-closed subset `I` of `R` is the preimage `p ⁻¹' J` of a nonempty `τ`-closed subset `J`
of `S`. -/
def HasTernZeroIdealExtension {R S : TernRingCat.{u}} (p : R ⟶ S) : Prop :=
  ∀ I : Set R, I.Nonempty → IsTauClosed I →
    ∃ J : Set S, J.Nonempty ∧ IsTauClosed J ∧ p ⁻¹' J = I

/-- Definitional expansion of `HasTernZeroIdealExtension`. -/
theorem hasTernZeroIdealExtension_def {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTernZeroIdealExtension p =
      (∀ I : Set R, I.Nonempty → IsTauClosed I →
        ∃ J : Set S, J.Nonempty ∧ IsTauClosed J ∧ p ⁻¹' J = I) :=
  rfl

/-- Logical equivalence characterization of `HasTernZeroIdealExtension`. -/
@[simp, grind =]
theorem hasTernZeroIdealExtension_iff {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTernZeroIdealExtension p ↔
      ∀ I : Set R, I.Nonempty → IsTauClosed I →
        ∃ J : Set S, J.Nonempty ∧ IsTauClosed J ∧ p ⁻¹' J = I :=
  Iff.rfl

/-- `HasTernZeroIdealExtension p` coincides with `SatisfiesZeroIdealExtension` relative to
`0 : ternLang.Constants` on `ternRingCatToVarietyAlg.map p`. -/
theorem hasTernZeroIdealExtension_iff_satisfiesZeroIdealExtension {R S : TernRingCat.{u}}
    (p : R ⟶ S) :
    HasTernZeroIdealExtension p ↔
      SatisfiesZeroIdealExtension (0 : ternLang.Constants) (ternRingCatToVarietyAlg.map p) := by
  rw [hasTernZeroIdealExtension_iff, satisfiesZeroIdealExtension_iff]
  refine ⟨fun h I hI ↦ ?_, fun h I hI_ne hI_tau ↦ ?_⟩
  · obtain ⟨hI_ne, hI_tau⟩ := (isZeroIdeal_ternaryRingVariety_iff (R := R) I).mp hI
    obtain ⟨J, hJ_ne, hJ_tau, hpre⟩ := h I hI_ne hI_tau
    exact ⟨J, (isZeroIdeal_ternaryRingVariety_iff (R := S) J).mpr ⟨hJ_ne, hJ_tau⟩, hpre⟩
  · obtain ⟨J, hJ, hpre⟩ :=
      h I ((isZeroIdeal_ternaryRingVariety_iff (R := R) I).mpr ⟨hI_ne, hI_tau⟩)
    obtain ⟨hJ_ne, hJ_tau⟩ := (isZeroIdeal_ternaryRingVariety_iff (R := S) J).mp hJ
    exact ⟨J, hJ_ne, hJ_tau, hpre⟩

/-- Iterative `τ`-closure `0`-ideal extension property for a morphism `p : R ⟶ S` in
`TernRingCat.{u}`: for every nonempty `τ`-closed subset `I` of `R`, the preimage along `p` of the
ascending union `⋃ n : ℕ, tauIter (p '' I) n` generated by `p '' I` in `S` equals `I`. -/
def HasTauIterZeroIdealExtension {R S : TernRingCat.{u}} (p : R ⟶ S) : Prop :=
  ∀ I : Set R, I.Nonempty → IsTauClosed I → p ⁻¹' (⋃ n : ℕ, tauIter (p '' I) n) = I

/-- Definitional expansion of `HasTauIterZeroIdealExtension`. -/
theorem hasTauIterZeroIdealExtension_def {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTauIterZeroIdealExtension p =
      (∀ I : Set R, I.Nonempty → IsTauClosed I → p ⁻¹' (⋃ n : ℕ, tauIter (p '' I) n) = I) :=
  rfl

/-- Logical equivalence characterization of `HasTauIterZeroIdealExtension`. -/
@[simp, grind =]
theorem hasTauIterZeroIdealExtension_iff {R S : TernRingCat.{u}} (p : R ⟶ S) :
    HasTauIterZeroIdealExtension p ↔
      ∀ I : Set R, I.Nonempty → IsTauClosed I → p ⁻¹' (⋃ n : ℕ, tauIter (p '' I) n) = I :=
  Iff.rfl

/-- Equivalence between `HasTernZeroIdealExtension` and `HasTauIterZeroIdealExtension` via
minimality of the countable `τ`-closure `⋃ n : ℕ, tauIter (p '' I) n`. -/
theorem hasTernZeroIdealExtension_iff_hasTauIterZeroIdealExtension {R S : TernRingCat.{u}}
    (p : R ⟶ S) :
    HasTernZeroIdealExtension p ↔ HasTauIterZeroIdealExtension p := by
  refine ⟨fun h I hI_ne hI_tau ↦ ?_, fun h I hI_ne hI_tau ↦ ?_⟩
  · obtain ⟨J, _, hJ_tau, hpre⟩ := h I hI_ne hI_tau
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · have himg : p '' I ⊆ J := Set.image_subset_iff.mpr hpre.symm.le
      have hsub : (⋃ n : ℕ, tauIter (p '' I) n) ⊆ J :=
        iUnion_tauIter_subset_of_isTauClosed himg hJ_tau
      exact (Set.preimage_mono hsub).trans hpre.le
    · exact subset_iUnion_tauIter (p '' I) ⟨x, hx, rfl⟩
  · exact ⟨⋃ n : ℕ, tauIter (p '' I) n, iUnion_tauIter_nonempty (hI_ne.image p),
      isTauClosed_iUnion_tauIter (p '' I), h I hI_ne hI_tau⟩

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTauIterZeroIdealExtension` has
an injective underlying map, proved by contracting the zero ideal `{0}`. -/
theorem HasTauIterZeroIdealExtension.injective {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTauIterZeroIdealExtension p) : Function.Injective p.hom := by
  intro x y hxy
  have hpre := hp ({0} : Set R) (Set.singleton_nonempty 0) (isTauClosed_singleton_zero R)
  have himg : p '' ({0} : Set R) = ({0} : Set S) := by
    rw [Set.image_singleton]
    exact congrArg Set.singleton p.hom.map_zero
  rw [himg, iUnion_tauIter_eq_self_of_isTauClosed (isTauClosed_singleton_zero S)] at hpre
  have hz_mem : TernaryRing.rquot 1 x y ∈ p ⁻¹' ({0} : Set S) := by
    change p.hom (TernaryRing.rquot 1 x y) = 0
    rw [p.hom.map_rquot, p.hom.map_one, hxy, one_rquot_self]
  rw [hpre, Set.mem_singleton_iff] at hz_mem
  calc
    x = TernaryRing.tern 1 x 0 := (TernaryRing.one_tern_zero x).symm
    _ = TernaryRing.tern 1 x (TernaryRing.rquot 1 x y) := by rw [hz_mem]
    _ = y := TernaryRing.tern_rquot 1 x y

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTauIterZeroIdealExtension` is a
monomorphism. -/
theorem HasTauIterZeroIdealExtension.mono {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTauIterZeroIdealExtension p) : Mono p :=
  (TernRingCat.mono_iff_injective p).mpr hp.injective

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTernZeroIdealExtension` has an
injective underlying map. -/
theorem HasTernZeroIdealExtension.injective {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTernZeroIdealExtension p) : Function.Injective p.hom :=
  ((hasTernZeroIdealExtension_iff_hasTauIterZeroIdealExtension p).mp hp).injective

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTernZeroIdealExtension` is a
monomorphism. -/
theorem HasTernZeroIdealExtension.mono {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTernZeroIdealExtension p) : Mono p :=
  (TernRingCat.mono_iff_injective p).mpr hp.injective

/-- Equivalence between `HasTernCongruenceExtension` and `HasTernZeroIdealExtension` in
`TernRingCat.{u}`. -/
theorem hasTernCongruenceExtension_iff_hasTernZeroIdealExtension {R S : TernRingCat.{u}}
    (p : R ⟶ S) :
    HasTernCongruenceExtension p ↔ HasTernZeroIdealExtension p := by
  rw [hasTernCongruenceExtension_iff_satisfiesCongruenceExtension,
    hasTernZeroIdealExtension_iff_satisfiesZeroIdealExtension]
  exact satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension
    isZeroIdealDetermined_ternaryRingVariety (ternRingCatToVarietyAlg.map p)

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTernCongruenceExtension` has an
injective underlying map. -/
theorem HasTernCongruenceExtension.injective {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTernCongruenceExtension p) : Function.Injective p.hom :=
  ((hasTernCongruenceExtension_iff_hasTernZeroIdealExtension p).mp hp).injective

/-- Every morphism `p : R ⟶ S` in `TernRingCat.{u}` satisfying `HasTernCongruenceExtension` is a
monomorphism. -/
theorem HasTernCongruenceExtension.mono {R S : TernRingCat.{u}} {p : R ⟶ S}
    (hp : HasTernCongruenceExtension p) : Mono p :=
  (TernRingCat.mono_iff_injective p).mpr hp.injective

private def varietyAlgEquivOfEq {L : FirstOrder.Language.{0, 0}}
    {K₁ K₂ : Set (Bundled.{u} L.Structure)} (hK : K₁ = K₂) :
    VarietyAlg K₁ ≌ VarietyAlg K₂ where
  functor :=
    { obj := fun A ↦ ⟨A.toBundled, hK ▸ A.mem⟩
      map := fun f ↦ f }
  inverse :=
    { obj := fun B ↦ ⟨B.toBundled, hK.symm ▸ B.mem⟩
      map := fun g ↦ g }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private theorem satisfiesZeroIdealExtension_iff_hasTernZeroIdealExtension_varietyAlg
    {B E : VarietyAlg ternaryRingVariety.{u}} (p : B ⟶ E) :
    SatisfiesZeroIdealExtension (0 : ternLang.Constants) p ↔
      HasTernZeroIdealExtension (varietyAlgToTernRingCat.map p) := by
  rw [satisfiesZeroIdealExtension_iff, hasTernZeroIdealExtension_iff]
  refine ⟨fun h I hI_ne hI_tau ↦ ?_, fun h I hI ↦ ?_⟩
  · obtain ⟨J, hJ, hpre⟩ :=
      h I ((isZeroIdeal_varietyAlg_ternaryRingVariety_iff B I).mpr ⟨hI_ne, hI_tau⟩)
    obtain ⟨hJ_ne, hJ_tau⟩ := (isZeroIdeal_varietyAlg_ternaryRingVariety_iff E J).mp hJ
    exact ⟨J, hJ_ne, hJ_tau, hpre⟩
  · obtain ⟨hI_ne, hI_tau⟩ := (isZeroIdeal_varietyAlg_ternaryRingVariety_iff B I).mp hI
    obtain ⟨J, hJ_ne, hJ_tau, hpre⟩ := h I hI_ne hI_tau
    exact ⟨J, (isZeroIdeal_varietyAlg_ternaryRingVariety_iff E J).mpr ⟨hJ_ne, hJ_tau⟩, hpre⟩

/-- In `VarietyAlg ternaryRingVariety.{u}`, effective codescent, codescent, congruence extension,
`0`-ideal extension, and iterative `τ`-closure `0`-ideal extension are mutually equivalent for any
morphism `p : B ⟶ E`. -/
theorem isEffectiveCodescentMorphism_varietyAlg_ternaryRingVariety_tfae
    {B E : VarietyAlg ternaryRingVariety.{u}} (p : B ⟶ E) :
    List.TFAE
      [IsEffectiveCodescentMorphism p,
       IsCodescentMorphism p,
       SatisfiesCongruenceExtension p,
       SatisfiesZeroIdealExtension (0 : ternLang.Constants) p,
       ∀ I : Set B, IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I →
         p ⁻¹' (⋃ n : ℕ, @tauIter E (varietyAlgToTernaryRing E) (p '' I) n) = I] := by
  let eqv := varietyAlgEquivOfEq trsVariety_ternSigmaPrimeTrs.{u}.symm
  have _ : eqv.functor.IsEquivalence := eqv.isEquivalence_functor
  tfae_have 1 ↔ 2 := by
    rw [← isEffectiveCodescentMorphism_map_iff_of_isEquivalence eqv.functor p,
      ← isCodescentMorphism_map_iff_of_isEquivalence eqv.functor p]
    exact isEffectiveCodescentMorphism_iff_isCodescentMorphism_trsVariety
      isConfluent_trsStep_ternSigmaPrimeTrs_nat satisfiesCondStar_ternSigmaPrimeTrs
      satisfiesCondDoubleStar_trsVariety_ternSigmaPrimeTrs satisfiesCondTripleStar_ternSigmaPrimeTrs
      (eqv.functor.map p)
  tfae_have 3 ↔ 4 :=
    satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension
      isZeroIdealDetermined_ternaryRingVariety p
  tfae_have 4 ↔ 5 := by
    rw [satisfiesZeroIdealExtension_iff_hasTernZeroIdealExtension_varietyAlg,
      hasTernZeroIdealExtension_iff_hasTauIterZeroIdealExtension]
    refine ⟨fun h I hI ↦ ?_, fun h I hI_ne hI_tau ↦ ?_⟩
    · obtain ⟨hI_ne, hI_tau⟩ := (isZeroIdeal_varietyAlg_ternaryRingVariety_iff B I).mp hI
      exact h I hI_ne hI_tau
    · exact h I ((isZeroIdeal_varietyAlg_ternaryRingVariety_iff B I).mpr ⟨hI_ne, hI_tau⟩)
  tfae_have 2 ↔ 3 :=
    (isCodescentMorphism_tfae hasStrongAmalgamation_ternaryRingVariety
      isZeroIdealDetermined_ternaryRingVariety p).out 1 2
  tfae_finish

/-- Five-way equivalence for effective codescent morphisms in `TernRingCat.{u}`: for any morphism
`p : R ⟶ S` of ternary rings, effective codescent, codescent, congruence extension, `0`-ideal
extension, and iterative `τ`-closure `0`-ideal extension are equivalent. -/
theorem isEffectiveCodescentMorphism_ternRingCat_tfae {R S : TernRingCat.{u}} (p : R ⟶ S) :
    List.TFAE
      [IsEffectiveCodescentMorphism p,
       IsCodescentMorphism p,
       HasTernCongruenceExtension p,
       HasTernZeroIdealExtension p,
       HasTauIterZeroIdealExtension p] := by
  have htfae :=
    isEffectiveCodescentMorphism_varietyAlg_ternaryRingVariety_tfae (ternRingCatToVarietyAlg.map p)
  tfae_have 1 ↔ 2 := by
    rw [← isEffectiveCodescentMorphism_map_iff_of_isEquivalence ternRingCatToVarietyAlg p,
      ← isCodescentMorphism_map_iff_of_isEquivalence ternRingCatToVarietyAlg p]
    exact htfae.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [← isCodescentMorphism_map_iff_of_isEquivalence ternRingCatToVarietyAlg p,
      hasTernCongruenceExtension_iff_satisfiesCongruenceExtension]
    exact htfae.out 2 3
  tfae_have 3 ↔ 4 := hasTernCongruenceExtension_iff_hasTernZeroIdealExtension p
  tfae_have 4 ↔ 5 := hasTernZeroIdealExtension_iff_hasTauIterZeroIdealExtension p
  tfae_finish

/-- In `TernRingCat.{u}`, a morphism is an effective codescent morphism if and only if it is a
codescent morphism. -/
theorem isEffectiveCodescentMorphism_ternRingCat_iff_isCodescentMorphism {R S : TernRingCat.{u}}
    (p : R ⟶ S) :
    IsEffectiveCodescentMorphism p ↔ IsCodescentMorphism p :=
  (isEffectiveCodescentMorphism_ternRingCat_tfae p).out 1 2

/-- In `TernRingCat.{u}`, a morphism is an effective codescent morphism if and only if it satisfies
`HasTernCongruenceExtension`. -/
theorem isEffectiveCodescentMorphism_ternRingCat_iff_hasTernCongruenceExtension
    {R S : TernRingCat.{u}} (p : R ⟶ S) :
    IsEffectiveCodescentMorphism p ↔ HasTernCongruenceExtension p :=
  (isEffectiveCodescentMorphism_ternRingCat_tfae p).out 1 3

/-- In `TernRingCat.{u}`, a morphism is an effective codescent morphism if and only if it satisfies
`HasTernZeroIdealExtension`. -/
theorem isEffectiveCodescentMorphism_ternRingCat_iff_hasTernZeroIdealExtension
    {R S : TernRingCat.{u}} (p : R ⟶ S) :
    IsEffectiveCodescentMorphism p ↔ HasTernZeroIdealExtension p :=
  (isEffectiveCodescentMorphism_ternRingCat_tfae p).out 1 4

/-- In `TernRingCat.{u}`, a morphism is an effective codescent morphism if and only if it satisfies
`HasTauIterZeroIdealExtension`. -/
theorem isEffectiveCodescentMorphism_ternRingCat_iff_hasTauIterZeroIdealExtension
    {R S : TernRingCat.{u}} (p : R ⟶ S) :
    IsEffectiveCodescentMorphism p ↔ HasTauIterZeroIdealExtension p :=
  (isEffectiveCodescentMorphism_ternRingCat_tfae p).out 1 5

end TernaryEffectiveCodescent

/-! ### 2. `commRingToTernRing` Fails to Preserve Pushouts of Monomorphisms -/

section NonPreservationOfPushouts

/-- Along the monomorphism span `m₁ = CommRingCat.ofHom amalgamationInl₁` and
`m₂ = CommRingCat.ofHom amalgamationInl₂` in `CommRingCat.{0}`, the reflective embedding
`commRingToTernRing` does not preserve the pushout colimit. -/
theorem not_preservesPushout_commRingToTernRing_amalgamation :
    let m₁ := CommRingCat.ofHom amalgamationInl₁
    let m₂ := CommRingCat.ofHom amalgamationInl₂
    Mono m₁ ∧ Mono m₂ ∧ ¬ Limits.PreservesColimit (Limits.span m₁ m₂) commRingToTernRing.{0} := by
  let m₁ := CommRingCat.ofHom amalgamationInl₁
  let m₂ := CommRingCat.ofHom amalgamationInl₂
  have hm₁ : Mono m₁ := ConcreteCategory.mono_of_injective m₁ TrivSqZeroExt.inl_injective
  have hm₂ : Mono m₂ := ConcreteCategory.mono_of_injective m₂ Int.cast_injective
  refine ⟨hm₁, hm₂, fun hPres ↦ ?_⟩
  have _ : Mono (commRingToTernRing.map m₁) := (mono_commRingToTernRing_iff m₁).mpr hm₁
  have _ : Mono (commRingToTernRing.map m₂) := (mono_commRingToTernRing_iff m₂).mpr hm₂
  have _ : Mono (Limits.pushout.inl (commRingToTernRing.map m₁) (commRingToTernRing.map m₂)) :=
    (pushout_strongAmalgamation_ternRingCat
      (commRingToTernRing.map m₁) (commRingToTernRing.map m₂)).1
  have hiso :
      Limits.pushout.inl (commRingToTernRing.map m₁) (commRingToTernRing.map m₂) ≫
        (Limits.PreservesPushout.iso commRingToTernRing.{0} m₁ m₂).hom =
      commRingToTernRing.map (Limits.pushout.inl m₁ m₂) :=
    Limits.PreservesPushout.inl_iso_hom commRingToTernRing.{0} m₁ m₂
  have hMonoMap : Mono (commRingToTernRing.map (Limits.pushout.inl m₁ m₂)) := by
    rw [← hiso]
    exact mono_comp _ _
  exact not_mono_pushout_inl_amalgamation ((mono_commRingToTernRing_iff _).mp hMonoMap)

/-- Existence of a span of monomorphisms in `CommRingCat.{0}` whose pushout is not preserved by
`commRingToTernRing`. -/
theorem exists_mono_span_not_preservesColimit_commRingToTernRing :
    ∃ (B A₁ A₂ : CommRingCat.{0}) (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂),
      Mono m₁ ∧ Mono m₂ ∧
        ¬ Limits.PreservesColimit (Limits.span m₁ m₂) commRingToTernRing.{0} := by
  obtain ⟨hm₁, hm₂, hnot⟩ := not_preservesPushout_commRingToTernRing_amalgamation
  exact ⟨CommRingCat.of ℤ, CommRingCat.of AmalgamationSpanA₁, CommRingCat.of ℚ,
    CommRingCat.ofHom amalgamationInl₁, CommRingCat.ofHom amalgamationInl₂, hm₁, hm₂, hnot⟩

/-- `commRingToTernRing.{0}` does not preserve pushout colimits (`WalkingSpan`). -/
theorem not_preservesColimitsOfShape_walkingSpan_commRingToTernRing :
    ¬ Limits.PreservesColimitsOfShape Limits.WalkingSpan commRingToTernRing.{0} := by
  intro hPres
  exact not_preservesPushout_commRingToTernRing_amalgamation.2.2 inferInstance

end NonPreservationOfPushouts

/-! ### 3. Ring-Theoretic `0`-Ideals and `commRingToTernRing` Codescent (Lemmas 4.1–4.2) -/

section RingZeroIdealsAndIdealExtension

/-- For an associative unital ring `R`, a subset `I : Set R` containing `0` is a Gumm–Ursini
`0`-ideal of `TernaryRing.ofRing R` in `ternaryRingVariety` if and only if `I` is the carrier of a
two-sided ideal `J : TwoSidedIdeal R`. -/
theorem isZeroIdeal_ofRing_iff_twoSidedIdeal_of_zero_mem {R : Type u} [Ring R] {I : Set R}
    (h0 : (0 : R) ∈ I) :
    (let _ : TernaryRing R := TernaryRing.ofRing R
     IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I) ↔
      ∃ J : TwoSidedIdeal R, (J : Set R) = I := by
  let _ : TernaryRing R := TernaryRing.ofRing R
  rw [isZeroIdeal_ternaryRingVariety_iff_of_nonempty ⟨0, h0⟩]
  exact isTauClosed_ofRing_iff_twoSidedIdeal h0

/-- Unconditional form: for an associative unital ring `R`, a subset `I : Set R` is a Gumm–Ursini
`0`-ideal of `TernaryRing.ofRing R` in `ternaryRingVariety` if and only if `I` is the carrier of a
two-sided ideal `J : TwoSidedIdeal R`. -/
theorem isZeroIdeal_ofRing_iff_twoSidedIdeal {R : Type u} [Ring R] (I : Set R) :
    (let _ : TernaryRing R := TernaryRing.ofRing R
     IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I) ↔
      ∃ J : TwoSidedIdeal R, (J : Set R) = I := by
  let _ : TernaryRing R := TernaryRing.ofRing R
  rw [isZeroIdeal_ternaryRingVariety_iff]
  exact nonempty_and_isTauClosed_ofRing_iff_twoSidedIdeal I

/-- Commutative specialization with `0 ∈ I`: a subset `I : Set R` of a commutative ring `R`
containing `0` is a Gumm–Ursini `0`-ideal of `TernaryRing.ofRing R` if and only if `I` is the
carrier of an `Ideal R`. -/
theorem isZeroIdeal_ofCommRing_iff_ideal_of_zero_mem {R : Type u} [CommRing R] {I : Set R}
    (h0 : (0 : R) ∈ I) :
    (let _ : TernaryRing R := TernaryRing.ofRing R
     IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I) ↔
      ∃ J : Ideal R, (J : Set R) = I := by
  let _ : TernaryRing R := TernaryRing.ofRing R
  rw [isZeroIdeal_ternaryRingVariety_iff_of_nonempty ⟨0, h0⟩]
  exact isTauClosed_ofCommRing_iff_ideal h0

/-- Unconditional commutative specialization: for a commutative ring `R`, a subset `I : Set R` is a
Gumm–Ursini `0`-ideal of `TernaryRing.ofRing R` if and only if `I` is the carrier of an
`Ideal R`. -/
theorem isZeroIdeal_ofCommRing_iff_ideal {R : Type u} [CommRing R] (I : Set R) :
    (let _ : TernaryRing R := TernaryRing.ofRing R
     IsZeroIdeal ternaryRingVariety.{u} (0 : ternLang.Constants) I) ↔
      ∃ J : Ideal R, (J : Set R) = I := by
  let _ : TernaryRing R := TernaryRing.ofRing R
  rw [isZeroIdeal_ternaryRingVariety_iff]
  exact nonempty_and_isTauClosed_ofCommRing_iff_ideal I

/-- For any morphism `p : R ⟶ S` in `CommRingCat.{u}`, `commRingToTernRing.map p` satisfies
`HasTernZeroIdealExtension` if and only if `p.hom` satisfies `HasRingIdealExtension`. -/
theorem hasTernZeroIdealExtension_commRingToTernRing_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    HasTernZeroIdealExtension (commRingToTernRing.map p) ↔ HasRingIdealExtension p.hom := by
  rw [hasTernZeroIdealExtension_iff, hasRingIdealExtension_iff]
  refine ⟨fun h IR ↦ ?_, fun h I hI_ne hI_tau ↦ ?_⟩
  · obtain ⟨hIR_ne, hIR_tau⟩ :=
      (nonempty_and_isTauClosed_ofCommRing_iff_ideal (R := R) (IR : Set R)).mpr ⟨IR, rfl⟩
    obtain ⟨J, hJ_ne, hJ_tau, hpre⟩ := h (IR : Set R) hIR_ne hIR_tau
    obtain ⟨JS, rfl⟩ :=
      (nonempty_and_isTauClosed_ofCommRing_iff_ideal (R := S) J).mp ⟨hJ_ne, hJ_tau⟩
    exact ⟨JS, SetLike.coe_injective hpre⟩
  · obtain ⟨IR, rfl⟩ :=
      (nonempty_and_isTauClosed_ofCommRing_iff_ideal (R := R) I).mp ⟨hI_ne, hI_tau⟩
    obtain ⟨JS, hJS⟩ := h IR
    obtain ⟨hJS_ne, hJS_tau⟩ :=
      (nonempty_and_isTauClosed_ofCommRing_iff_ideal (R := S) (JS : Set S)).mpr ⟨JS, rfl⟩
    exact ⟨(JS : Set S), hJS_ne, hJS_tau, congrArg SetLike.coe hJS⟩

/-- A morphism `p : R ⟶ S` in `CommRingCat.{u}` maps to an effective codescent morphism
`commRingToTernRing.map p` in `TernRingCat.{u}` if and only if `p.hom` satisfies the ring-theoretic
ideal extension property `HasRingIdealExtension`. -/
theorem isEffectiveCodescentMorphism_commRingToTernRing_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsEffectiveCodescentMorphism (commRingToTernRing.map p) ↔ HasRingIdealExtension p.hom :=
  (isEffectiveCodescentMorphism_ternRingCat_iff_hasTernZeroIdealExtension
    (commRingToTernRing.map p)).trans (hasTernZeroIdealExtension_commRingToTernRing_iff p)

/-- A morphism `p : R ⟶ S` in `CommRingCat.{u}` maps to a codescent morphism
`commRingToTernRing.map p` in `TernRingCat.{u}` if and only if `p.hom` satisfies
`HasRingIdealExtension`. -/
theorem isCodescentMorphism_commRingToTernRing_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsCodescentMorphism (commRingToTernRing.map p) ↔ HasRingIdealExtension p.hom :=
  (isEffectiveCodescentMorphism_ternRingCat_iff_isCodescentMorphism
    (commRingToTernRing.map p)).symm.trans (isEffectiveCodescentMorphism_commRingToTernRing_iff p)

/-- Sharp negative witness: the injective homomorphism `amalgamationInl₂ : ℤ →+* ℚ` is a
monomorphism in `TernRingCat.{0}` that fails `HasRingIdealExtension` and is therefore not an
effective codescent morphism in `TernRingCat.{0}`. -/
theorem not_isEffectiveCodescentMorphism_commRingToTernRing_amalgamationInl₂ :
    Mono (commRingToTernRing.map (CommRingCat.ofHom amalgamationInl₂)) ∧
      ¬ IsEffectiveCodescentMorphism
          (commRingToTernRing.map (CommRingCat.ofHom amalgamationInl₂)) := by
  let p : CommRingCat.of ℤ ⟶ CommRingCat.of ℚ := CommRingCat.ofHom amalgamationInl₂
  refine ⟨(mono_commRingToTernRing_iff_injective p).mpr Int.cast_injective, fun heff ↦ ?_⟩
  have hExt : HasRingIdealExtension amalgamationInl₂ :=
    (isEffectiveCodescentMorphism_commRingToTernRing_iff p).mp heff
  obtain ⟨J, hJ⟩ := hExt (Ideal.span {(2 : ℤ)})
  have h2J : (2 : ℚ) ∈ J := by
    have hmem : (2 : ℤ) ∈ J.comap amalgamationInl₂ := by
      rw [hJ]
      exact Ideal.mem_span_singleton_self (2 : ℤ)
    rwa [Ideal.mem_comap, map_ofNat] at hmem
  have h1J : (1 : ℚ) ∈ J := by
    have hmul := J.mul_mem_left (2⁻¹ : ℚ) h2J
    rwa [inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)] at hmul
  have h1Z : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    rw [← hJ, Ideal.mem_comap]
    rwa [map_one]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp h1Z
  omega

end RingZeroIdealsAndIdealExtension

/-! ### 4. Comparison of Effective Codescent Between `CommRingCat` and `TernRingCat` (Prop. 4.3) -/

section CommRingCodescentComparison

/-- Forward implication: every effective codescent morphism `p : R ⟶ S` in `CommRingCat.{u}` maps
under `commRingToTernRing` to an effective codescent morphism in `TernRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat {R S : CommRingCat.{u}}
    {p : R ⟶ S} (hp : IsEffectiveCodescentMorphism p) :
    IsEffectiveCodescentMorphism (commRingToTernRing.map p) :=
  (isEffectiveCodescentMorphism_commRingToTernRing_iff p).mpr hp.hasRingIdealExtension

/-- Forward implication for codescent morphisms from `CommRingCat.{u}` to `TernRingCat.{u}`. -/
theorem isCodescentMorphism_commRingToTernRing_of_commRingCat {R S : CommRingCat.{u}}
    {p : R ⟶ S} (hp : IsCodescentMorphism p) :
    IsCodescentMorphism (commRingToTernRing.map p) :=
  (isCodescentMorphism_commRingToTernRing_iff p).mpr
    hp.isEffectiveCodescentMorphism_commRingCat.hasRingIdealExtension

/-- `counterexampleCommRingHom` becomes an effective codescent morphism in `TernRingCat.{0}` under
`commRingToTernRing`, despite failing to be a codescent or effective codescent morphism in
`CommRingCat.{0}`. -/
theorem isEffectiveCodescentMorphism_commRingToTernRing_counterexampleCommRingHom :
    IsEffectiveCodescentMorphism (commRingToTernRing.map counterexampleCommRingHom) :=
  (isEffectiveCodescentMorphism_commRingToTernRing_iff counterexampleCommRingHom).mpr
    hasRingIdealExtension_counterexampleCommRingHom

/-- Failure of the general converse: there exists a monomorphism `p : R ⟶ S` in `CommRingCat.{0}`
whose image `commRingToTernRing.map p` is an effective codescent morphism in `TernRingCat.{0}`,
while `p` is neither an effective codescent morphism nor a codescent morphism in
`CommRingCat.{0}`. -/
theorem exists_commRingCat_mono_effectiveCodescent_ternRingCat_not_commRingCat :
    ∃ (R S : CommRingCat.{0}) (p : R ⟶ S),
      Mono p ∧
      IsEffectiveCodescentMorphism (commRingToTernRing.map p) ∧
      ¬ IsEffectiveCodescentMorphism p ∧
      ¬ IsCodescentMorphism p :=
  ⟨CommRingCat.of CounterexampleR, CommRingCat.of CounterexampleS, counterexampleCommRingHom,
    mono_counterexampleCommRingHom,
    isEffectiveCodescentMorphism_commRingToTernRing_counterexampleCommRingHom,
    not_isEffectiveCodescentMorphism_counterexampleCommRingHom,
    not_isCodescentMorphism_counterexampleCommRingHom⟩

/-- Converse over a principal ideal domain: if `R : CommRingCat.{u}` is a principal ideal domain and
`commRingToTernRing.map p` is an effective codescent morphism in `TernRingCat.{u}`, then `p` is an
effective codescent morphism in `CommRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_pid
    {R S : CommRingCat.{u}} {p : R ⟶ S} [IsDomain R] [IsPrincipalIdealRing R]
    (hp : IsEffectiveCodescentMorphism (commRingToTernRing.map p)) :
    IsEffectiveCodescentMorphism p :=
  isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_pid p
    ((isEffectiveCodescentMorphism_commRingToTernRing_iff p).mp hp)

/-- Equivalence over a principal ideal domain: for `R : CommRingCat.{u}` a principal ideal domain,
`p : R ⟶ S` is an effective codescent morphism in `CommRingCat.{u}` if and only if
`commRingToTernRing.map p` is an effective codescent morphism in `TernRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_pid
    {R S : CommRingCat.{u}} (p : R ⟶ S) [IsDomain R] [IsPrincipalIdealRing R] :
    IsEffectiveCodescentMorphism p ↔
      IsEffectiveCodescentMorphism (commRingToTernRing.map p) :=
  ⟨isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat,
    isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_pid⟩

/-- Converse under module flatness: if `p : R ⟶ S` in `CommRingCat.{u}` makes `S` a flat `R`-module
and `commRingToTernRing.map p` is an effective codescent morphism in `TernRingCat.{u}`, then `p` is
an effective codescent morphism in `CommRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_flat
    {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hFlat : let _ : Algebra R S := p.hom.toAlgebra; Module.Flat R S)
    (hp : IsEffectiveCodescentMorphism (commRingToTernRing.map p)) :
    IsEffectiveCodescentMorphism p :=
  isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_flat p hFlat
    ((isEffectiveCodescentMorphism_commRingToTernRing_iff p).mp hp)

/-- Equivalence under module flatness: when `p : R ⟶ S` makes `S` a flat `R`-module, `p` is an
effective codescent morphism in `CommRingCat.{u}` if and only if `commRingToTernRing.map p` is an
effective codescent morphism in `TernRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_flat
    {R S : CommRingCat.{u}} (p : R ⟶ S)
    (hFlat : let _ : Algebra R S := p.hom.toAlgebra; Module.Flat R S) :
    IsEffectiveCodescentMorphism p ↔
      IsEffectiveCodescentMorphism (commRingToTernRing.map p) :=
  ⟨isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat,
    isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_flat hFlat⟩

/-- Fieldhouse projective converse: if `p : R ⟶ S` in `CommRingCat.{u}` makes `S` a projective
`R`-module and `commRingToTernRing.map p` is an effective codescent morphism in `TernRingCat.{u}`,
then `p` is an effective codescent morphism in `CommRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_projective
    {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hProj : let _ : Algebra R S := p.hom.toAlgebra; Module.Projective R S)
    (hp : IsEffectiveCodescentMorphism (commRingToTernRing.map p)) :
    IsEffectiveCodescentMorphism p :=
  isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_projective p hProj
    ((isEffectiveCodescentMorphism_commRingToTernRing_iff p).mp hp)

/-- Equivalence under module projectivity: when `p : R ⟶ S` makes `S` a projective `R`-module, `p`
is an effective codescent morphism in `CommRingCat.{u}` if and only if `commRingToTernRing.map p` is
an effective codescent morphism in `TernRingCat.{u}`. -/
theorem isEffectiveCodescentMorphism_commRingCat_iff_commRingToTernRing_of_projective
    {R S : CommRingCat.{u}} (p : R ⟶ S)
    (hProj : let _ : Algebra R S := p.hom.toAlgebra; Module.Projective R S) :
    IsEffectiveCodescentMorphism p ↔
      IsEffectiveCodescentMorphism (commRingToTernRing.map p) :=
  ⟨isEffectiveCodescentMorphism_commRingToTernRing_of_commRingCat,
    isEffectiveCodescentMorphism_commRingCat_of_commRingToTernRing_of_projective hProj⟩

end CommRingCodescentComparison

/-! ### 5. Essentiality of Strong Amalgamation in Zangurashvili's Criterion -/

section EssentialityOfStrongAmalgamation

private theorem varietyAlg_commRing_axioms (A : VarietyAlg Language.commRingClass.{u}) :
    let _ : Add A := FirstOrder.Ring.addOfRingStructure A
    let _ : Mul A := FirstOrder.Ring.mulOfRingStructure A
    let _ : Neg A := FirstOrder.Ring.negOfRingStructure A
    let _ : Zero A := FirstOrder.Ring.zeroOfRingStructure A
    let _ : One A := FirstOrder.Ring.oneOfRingStructure A
    (∀ a b c : A, a + b + c = a + (b + c)) ∧
      (∀ a : A, 0 + a = a) ∧
      (∀ a : A, -a + a = 0) ∧
      (∀ a b c : A, a * b * c = a * (b * c)) ∧
      (∀ a : A, 1 * a = a) ∧
      (∀ a : A, a * 1 = a) ∧
      (∀ a b c : A, a * (b + c) = a * b + a * c) ∧
      (∀ a b c : A, (a + b) * c = a * c + b * c) ∧
      (∀ a b : A, a * b = b * a) := by
  obtain ⟨inst, hstr⟩ := mem_commRingClass_iff.mp A.mem
  have hadd (x y : A) :
      @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.addFunc ![x, y] =
        @Add.add A inst.toAdd x y := by rw [← hstr]; rfl
  have hmul (x y : A) :
      @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.mulFunc ![x, y] =
        @Mul.mul A inst.toMul x y := by rw [← hstr]; rfl
  have hneg (x : A) :
      @Language.Structure.funMap Language.ring A A.toBundled.str 1 FirstOrder.Ring.negFunc ![x] =
        @Neg.neg A inst.toNeg x := by rw [← hstr]; rfl
  have hz :
      @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.zeroFunc ![] =
        @Zero.zero A inst.toZero := by rw [← hstr]; rfl
  have h1 :
      @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.oneFunc ![] =
        @One.one A inst.toOne := by rw [← hstr]; rfl
  refine ⟨fun a b c ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b c ↦ ?_, fun a ↦ ?_, fun a ↦ ?_,
    fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_⟩
  · change Language.Structure.funMap FirstOrder.Ring.addFunc
        ![Language.Structure.funMap FirstOrder.Ring.addFunc ![a, b], c] =
      Language.Structure.funMap FirstOrder.Ring.addFunc
        ![a, Language.Structure.funMap FirstOrder.Ring.addFunc ![b, c] ]
    rw [hadd, hadd, hadd, hadd]; exact @add_assoc A inst.toAddSemigroup a b c
  · change Language.Structure.funMap FirstOrder.Ring.addFunc
        ![Language.Structure.funMap FirstOrder.Ring.zeroFunc ![], a] = a
    rw [hz, hadd]; exact @zero_add A inst.toAddZeroClass a
  · change Language.Structure.funMap FirstOrder.Ring.addFunc
        ![Language.Structure.funMap FirstOrder.Ring.negFunc ![a], a] =
      Language.Structure.funMap FirstOrder.Ring.zeroFunc ![]
    rw [hneg, hadd, hz]; exact @neg_add_cancel A inst.toAddGroup a
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![Language.Structure.funMap FirstOrder.Ring.mulFunc ![a, b], c] =
      Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![a, Language.Structure.funMap FirstOrder.Ring.mulFunc ![b, c] ]
    rw [hmul, hmul, hmul, hmul]; exact @mul_assoc A inst.toSemigroup a b c
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![Language.Structure.funMap FirstOrder.Ring.oneFunc ![], a] = a
    rw [h1, hmul]; exact @one_mul A inst.toMulOneClass a
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![a, Language.Structure.funMap FirstOrder.Ring.oneFunc ![] ] = a
    rw [h1, hmul]; exact @mul_one A inst.toMulOneClass a
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![a, Language.Structure.funMap FirstOrder.Ring.addFunc ![b, c] ] =
      Language.Structure.funMap FirstOrder.Ring.addFunc
        ![Language.Structure.funMap FirstOrder.Ring.mulFunc ![a, b],
          Language.Structure.funMap FirstOrder.Ring.mulFunc ![a, c] ]
    rw [hadd, hmul, hmul, hmul, hadd]; exact inst.left_distrib a b c
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc
        ![Language.Structure.funMap FirstOrder.Ring.addFunc ![a, b], c] =
      Language.Structure.funMap FirstOrder.Ring.addFunc
        ![Language.Structure.funMap FirstOrder.Ring.mulFunc ![a, c],
          Language.Structure.funMap FirstOrder.Ring.mulFunc ![b, c] ]
    rw [hadd, hmul, hmul, hmul, hadd]; exact inst.right_distrib a b c
  · change Language.Structure.funMap FirstOrder.Ring.mulFunc ![a, b] =
      Language.Structure.funMap FirstOrder.Ring.mulFunc ![b, a]
    rw [hmul, hmul]; exact @mul_comm A inst.toCommMagma a b

/-- Explicit `CommRing` structure extracted from `A : VarietyAlg commRingClass.{u}` via the
`Language.ring` function interpretations on `A`. -/
@[instance_reducible]
noncomputable def varietyAlgToCommRing (A : VarietyAlg Language.commRingClass.{u}) : CommRing A :=
  let _ : Add A := FirstOrder.Ring.addOfRingStructure A
  let _ : Mul A := FirstOrder.Ring.mulOfRingStructure A
  let _ : Neg A := FirstOrder.Ring.negOfRingStructure A
  let _ : Zero A := FirstOrder.Ring.zeroOfRingStructure A
  let _ : One A := FirstOrder.Ring.oneOfRingStructure A
  { Ring.ofMinimalAxioms
      (by exact (varietyAlg_commRing_axioms A).1)
      (by exact (varietyAlg_commRing_axioms A).2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.2.2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.2.2.2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.2.2.2.2.1)
      (by exact (varietyAlg_commRing_axioms A).2.2.2.2.2.2.2.1) with
    mul_comm := by exact (varietyAlg_commRing_axioms A).2.2.2.2.2.2.2.2 }

private theorem compatibleRing_toStructure_varietyAlgToCommRing
    (A : VarietyAlg Language.commRingClass.{u}) :
    (let inst := varietyAlgToCommRing A
     (@FirstOrder.Ring.compatibleRingOfRing A
       inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure) =
      A.toBundled.str := by
  apply Language.Structure.ext
  · funext n f v
    cases f
    · change @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.addFunc
          ![v 0, v 1] =
        @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.addFunc v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    · change @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.mulFunc
          ![v 0, v 1] =
        @Language.Structure.funMap Language.ring A A.toBundled.str 2 FirstOrder.Ring.mulFunc v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    · change @Language.Structure.funMap Language.ring A A.toBundled.str 1 FirstOrder.Ring.negFunc
          ![v 0] =
        @Language.Structure.funMap Language.ring A A.toBundled.str 1 FirstOrder.Ring.negFunc v
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
    · change @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.zeroFunc
          ![] =
        @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.zeroFunc v
      exact congrArg _ (Subsingleton.elim _ _)
    · change @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.oneFunc
          ![] =
        @Language.Structure.funMap Language.ring A A.toBundled.str 0 FirstOrder.Ring.oneFunc v
      exact congrArg _ (Subsingleton.elim _ _)
  · funext _ r
    exact Empty.elim r

/-- Functor `CommRingCat.{u} ⥤ VarietyAlg Language.commRingClass.{u}` equipping every commutative
ring `R` with `(FirstOrder.Ring.compatibleRingOfRing R).toStructure`. -/
def commRingCatToVarietyAlg : CommRingCat.{u} ⥤ VarietyAlg Language.commRingClass.{u} where
  obj R :=
    let _ : Language.ring.Structure R := (FirstOrder.Ring.compatibleRingOfRing R).toStructure
    VarietyAlg.of (R : Type u)
      (by exact mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing R), rfl⟩)
  map {R S} f :=
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    let _ := FirstOrder.Ring.compatibleRingOfRing S
    { toFun := f.hom
      map_fun' := fun {_} fn v ↦ by
        cases fn
        · exact f.hom.map_add (v 0) (v 1)
        · exact f.hom.map_mul (v 0) (v 1)
        · exact f.hom.map_neg (v 0)
        · exact f.hom.map_zero
        · exact f.hom.map_one
      map_rel' := fun {_} r _ ↦ Empty.elim r }
  map_id _ := by exact Language.Hom.ext fun _ ↦ rfl
  map_comp _ _ := by exact Language.Hom.ext fun _ ↦ rfl

/-- Underlying carrier of `commRingCatToVarietyAlg.obj R` is `R`. -/
theorem commRingCatToVarietyAlg_obj_coe (R : CommRingCat.{u}) :
    (commRingCatToVarietyAlg.obj R : Type u) = R :=
  rfl

/-- Pointwise evaluation of `commRingCatToVarietyAlg.map`. -/
@[simp, grind =]
theorem commRingCatToVarietyAlg_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    commRingCatToVarietyAlg.map f x = f x :=
  rfl

/-- Helper packaging a structure-preserving map between explicit `CommRing` instances as a morphism
in `CommRingCat`. -/
def commRingCatHomOfExplicit {X Y : Type u} (cX : CommRing X) (cY : CommRing Y) (f : X → Y)
    (h1 : f (@One.one X cX.toOne) = @One.one Y cY.toOne)
    (hm : ∀ a b : X, f (@Mul.mul X cX.toMul a b) = @Mul.mul Y cY.toMul (f a) (f b))
    (h0 : f (@Zero.zero X cX.toZero) = @Zero.zero Y cY.toZero)
    (ha : ∀ a b : X, f (@Add.add X cX.toAdd a b) = @Add.add Y cY.toAdd (f a) (f b)) :
    @CommRingCat.of X cX ⟶ @CommRingCat.of Y cY :=
  let _ : CommRing X := cX
  let _ : CommRing Y := cY
  CommRingCat.ofHom
    { toFun := f
      map_one' := by exact h1
      map_mul' := by exact hm
      map_zero' := by exact h0
      map_add' := by exact ha }

/-- Inverse functor `VarietyAlg Language.commRingClass.{u} ⥤ CommRingCat.{u}` equipping every model
in `Language.commRingClass.{u}` with `varietyAlgToCommRing`. -/
noncomputable def varietyAlgToCommRingCat :
    VarietyAlg Language.commRingClass.{u} ⥤ CommRingCat.{u} where
  obj A := @CommRingCat.of A (varietyAlgToCommRing A)
  map {A B} g :=
    commRingCatHomOfExplicit (varietyAlgToCommRing A) (varietyAlgToCommRing B) g
      (by
        exact (g.map_fun FirstOrder.Ring.oneFunc ![]).trans
          (congrArg (Language.Structure.funMap (L := Language.ring) FirstOrder.Ring.oneFunc)
            (Subsingleton.elim _ _)))
      (fun a b ↦ by
        exact (g.map_fun FirstOrder.Ring.mulFunc ![a, b]).trans
          (congrArg (Language.Structure.funMap (L := Language.ring) FirstOrder.Ring.mulFunc)
            (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
      (by
        exact (g.map_fun FirstOrder.Ring.zeroFunc ![]).trans
          (congrArg (Language.Structure.funMap (L := Language.ring) FirstOrder.Ring.zeroFunc)
            (Subsingleton.elim _ _)))
      (fun a b ↦ by
        exact (g.map_fun FirstOrder.Ring.addFunc ![a, b]).trans
          (congrArg (Language.Structure.funMap (L := Language.ring) FirstOrder.Ring.addFunc)
            (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
  map_id _ := by apply CommRingCat.hom_ext; ext; rfl
  map_comp _ _ := by apply CommRingCat.hom_ext; ext; rfl

/-- Underlying carrier of `varietyAlgToCommRingCat.obj A` is `A`. -/
theorem varietyAlgToCommRingCat_obj_coe (A : VarietyAlg Language.commRingClass.{u}) :
    (varietyAlgToCommRingCat.obj A : Type u) = A :=
  rfl

/-- Pointwise evaluation of `varietyAlgToCommRingCat.map`. -/
@[simp, grind =]
theorem varietyAlgToCommRingCat_map_apply {A B : VarietyAlg Language.commRingClass.{u}} (g : A ⟶ B)
    (x : A) :
    varietyAlgToCommRingCat.map g x = g x :=
  rfl

/-- Component isomorphism `R ≅ varietyAlgToCommRingCat.obj (commRingCatToVarietyAlg.obj R)` for the
unit of `commRingCatEquivVarietyAlg`. -/
noncomputable def commRingUnitIsoApp (R : CommRingCat.{u}) :
    R ≅ varietyAlgToCommRingCat.obj (commRingCatToVarietyAlg.obj R) where
  hom :=
    commRingCatHomOfExplicit (inferInstance : CommRing R)
      (varietyAlgToCommRing (commRingCatToVarietyAlg.obj R)) id
      (by rfl) (fun _ _ ↦ by rfl) (by rfl) (fun _ _ ↦ by rfl)
  inv :=
    commRingCatHomOfExplicit (varietyAlgToCommRing (commRingCatToVarietyAlg.obj R))
      (inferInstance : CommRing R) id
      (by rfl) (fun _ _ ↦ by rfl) (by rfl) (fun _ _ ↦ by rfl)
  hom_inv_id := by apply CommRingCat.hom_ext; ext; rfl
  inv_hom_id := by apply CommRingCat.hom_ext; ext; rfl

/-- Component isomorphism `commRingCatToVarietyAlg.obj (varietyAlgToCommRingCat.obj A) ≅ A` for the
counit of `commRingCatEquivVarietyAlg`. -/
noncomputable def commRingCounitIsoApp (A : VarietyAlg Language.commRingClass.{u}) :
    commRingCatToVarietyAlg.obj (varietyAlgToCommRingCat.obj A) ≅ A where
  hom :=
    { toFun := id
      map_fun' := fun {_} fn v ↦ by
        cases fn
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.addFunc ![v 0, v 1] =
            @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.addFunc (id ∘ v)
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.mulFunc ![v 0, v 1] =
            @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.mulFunc (id ∘ v)
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 1
              FirstOrder.Ring.negFunc ![v 0] =
            @Language.Structure.funMap Language.ring A A.toBundled.str 1
              FirstOrder.Ring.negFunc (id ∘ v)
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.zeroFunc ![] =
            @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.zeroFunc (id ∘ v)
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.oneFunc ![] =
            @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.oneFunc (id ∘ v)
          exact congrArg _ (Subsingleton.elim _ _)
      map_rel' := fun {_} r _ ↦ Empty.elim r }
  inv :=
    { toFun := id
      map_fun' := fun {_} fn v ↦ by
        cases fn
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.addFunc v =
            @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.addFunc ![v 0, v 1]
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.mulFunc v =
            @Language.Structure.funMap Language.ring A A.toBundled.str 2
              FirstOrder.Ring.mulFunc ![v 0, v 1]
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 1
              FirstOrder.Ring.negFunc v =
            @Language.Structure.funMap Language.ring A A.toBundled.str 1
              FirstOrder.Ring.negFunc ![v 0]
          exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.zeroFunc v =
            @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.zeroFunc ![]
          exact congrArg _ (Subsingleton.elim _ _)
        · change @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.oneFunc v =
            @Language.Structure.funMap Language.ring A A.toBundled.str 0
              FirstOrder.Ring.oneFunc ![]
          exact congrArg _ (Subsingleton.elim _ _)
      map_rel' := fun {_} r _ ↦ Empty.elim r }
  hom_inv_id := by exact Language.Hom.ext fun _ ↦ rfl
  inv_hom_id := by exact Language.Hom.ext fun _ ↦ rfl

/-- Explicit categorical equivalence `CommRingCat.{u} ≌ VarietyAlg Language.commRingClass.{u}`
acting as the identity on underlying carriers. -/
noncomputable def commRingCatEquivVarietyAlg :
    CommRingCat.{u} ≌ VarietyAlg Language.commRingClass.{u} where
  functor := commRingCatToVarietyAlg.{u}
  inverse := varietyAlgToCommRingCat.{u}
  unitIso := NatIso.ofComponents commRingUnitIsoApp fun _ ↦ by
    apply CommRingCat.hom_ext; ext; rfl
  counitIso := NatIso.ofComponents commRingCounitIsoApp fun _ ↦ by
    exact Language.Hom.ext fun _ ↦ rfl
  functor_unitIso_comp _ := by exact Language.Hom.ext fun _ ↦ rfl

/-- `commRingCatToVarietyAlg` is an equivalence of categories. -/
instance instIsEquivalenceCommRingCatToVarietyAlg :
    commRingCatToVarietyAlg.{u}.IsEquivalence :=
  commRingCatEquivVarietyAlg.{u}.isEquivalence_functor

/-- `varietyAlgToCommRingCat` is an equivalence of categories. -/
instance instIsEquivalenceVarietyAlgToCommRingCat :
    varietyAlgToCommRingCat.{u}.IsEquivalence :=
  commRingCatEquivVarietyAlg.{u}.isEquivalence_inverse

private def ringAddIdealTerm : Language.ring.Term (Fin 0 ⊕ Fin 2) :=
  Term.var (.inr 0) + Term.var (.inr 1)

private def ringMulIdealTerm : Language.ring.Term (Fin 1 ⊕ Fin 1) :=
  Term.var (.inl 0) * Term.var (.inr 0)

private theorem isZeroIdealTerm_ringAddIdealTerm :
    IsZeroIdealTerm Language.commRingClass.{u} FirstOrder.Ring.zeroFunc ringAddIdealTerm := by
  intro A hA x
  obtain ⟨inst, hstr⟩ := mem_commRingClass_iff.mp hA
  change @Term.realize Language.ring A.α A.str _
    (Sum.elim x fun _ ↦
      @Language.Structure.funMap Language.ring A.α A.str 0 FirstOrder.Ring.zeroFunc default)
    ringAddIdealTerm =
      @Language.Structure.funMap Language.ring A.α A.str 0 FirstOrder.Ring.zeroFunc default
  rw [← hstr]
  let _ : CommRing A.α := inst
  let _ := FirstOrder.Ring.compatibleRingOfRing A.α
  change ringAddIdealTerm.realize (Sum.elim x fun _ ↦ (0 : A.α)) = (0 : A.α)
  simp [ringAddIdealTerm]

private theorem isZeroIdealTerm_ringMulIdealTerm :
    IsZeroIdealTerm Language.commRingClass.{u} FirstOrder.Ring.zeroFunc ringMulIdealTerm := by
  intro A hA x
  obtain ⟨inst, hstr⟩ := mem_commRingClass_iff.mp hA
  change @Term.realize Language.ring A.α A.str _
    (Sum.elim x fun _ ↦
      @Language.Structure.funMap Language.ring A.α A.str 0 FirstOrder.Ring.zeroFunc default)
    ringMulIdealTerm =
      @Language.Structure.funMap Language.ring A.α A.str 0 FirstOrder.Ring.zeroFunc default
  rw [← hstr]
  let _ : CommRing A.α := inst
  let _ := FirstOrder.Ring.compatibleRingOfRing A.α
  change ringMulIdealTerm.realize (Sum.elim x fun _ ↦ (0 : A.α)) = (0 : A.α)
  simp [ringMulIdealTerm]

private def ringCongruenceOfIdeal {R : Type u} [CommRing R] (J : Ideal R) :
    let _ := FirstOrder.Ring.compatibleRingOfRing R
    Language.ring.Congruence R :=
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  { r := fun a b ↦ a - b ∈ J
    iseqv := by
      refine ⟨fun a ↦ by simp [J.zero_mem], fun {a b} hab ↦ ?_, fun {a b c} hab hbc ↦ ?_⟩
      · simpa only [neg_sub] using J.neg_mem hab
      · have hsum := J.add_mem hab hbc
        rwa [sub_add_sub_cancel] at hsum
    fun_equiv' := fun {_} f {x y} hxy ↦ by
      cases f
      · change (x 0 + x 1) - (y 0 + y 1) ∈ J
        have heq : (x 0 + x 1) - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) := by ring
        rw [heq]
        exact J.add_mem (hxy 0) (hxy 1)
      · change x 0 * x 1 - y 0 * y 1 ∈ J
        have heq : x 0 * x 1 - y 0 * y 1 = (x 0 - y 0) * x 1 + y 0 * (x 1 - y 1) := by ring
        rw [heq]
        exact J.add_mem (J.mul_mem_right _ (hxy 0)) (J.mul_mem_left _ (hxy 1))
      · change -x 0 - -y 0 ∈ J
        have heq : -x 0 - -y 0 = -(x 0 - y 0) := by ring
        rw [heq]
        exact J.neg_mem (hxy 0)
      · change (0 : R) - 0 ∈ J
        simp [J.zero_mem]
      · change (1 : R) - 1 ∈ J
        simp [J.zero_mem] }

private theorem zeroClass_ringCongruenceOfIdeal {R : Type u} [CommRing R] (J : Ideal R) :
    (let _ := FirstOrder.Ring.compatibleRingOfRing R
     zeroClass FirstOrder.Ring.zeroFunc (ringCongruenceOfIdeal J)) = (J : Set R) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  ext a
  change a - 0 ∈ J ↔ a ∈ J
  rw [sub_zero]

private theorem ringCongruence_iff_sub_mem_zeroClass {R : Type u} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] (θ : Language.ring.Congruence R) (a b : R) :
    θ a b ↔ a - b ∈ zeroClass FirstOrder.Ring.zeroFunc θ := by
  have hz : (FirstOrder.Ring.zeroFunc : R) = 0 := FirstOrder.Ring.CompatibleRing.funMap_zero _
  rw [mem_zeroClass_iff, hz]
  refine ⟨fun hab ↦ ?_, fun hsub ↦ ?_⟩
  · have hadd : θ (a + -b) (b + -b) := by
      have hf := θ.fun_equiv FirstOrder.Ring.addFunc (x := ![a, -b]) (y := ![b, -b]) fun i ↦ by
        fin_cases i
        · exact hab
        · exact θ.refl (-b)
      simpa only [FirstOrder.Ring.CompatibleRing.funMap_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons] using hf
    rwa [← sub_eq_add_neg, add_neg_cancel] at hadd
  · have hadd : θ (a - b + b) (0 + b) := by
      have hf := θ.fun_equiv FirstOrder.Ring.addFunc (x := ![a - b, b]) (y := ![0, b]) fun i ↦ by
        fin_cases i
        · exact hsub
        · exact θ.refl b
      simpa only [FirstOrder.Ring.CompatibleRing.funMap_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons] using hf
    rwa [sub_add_cancel, zero_add] at hadd

/-- Characterization of Gumm–Ursini `0`-ideals in `Language.commRingClass.{u}` on `[CommRing R]`: a
subset `I : Set R` is a `0`-ideal relative to `FirstOrder.Ring.zeroFunc` if and only if `I` is the
carrier of an `Ideal R`. -/
theorem isZeroIdeal_commRingClass_iff_ideal {R : Type u} [CommRing R] (I : Set R) :
    (let _ := FirstOrder.Ring.compatibleRingOfRing R
     IsZeroIdeal Language.commRingClass.{u} FirstOrder.Ring.zeroFunc I) ↔
      ∃ J : Ideal R, (J : Set R) = I := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  refine ⟨fun hI ↦ ?_, fun ⟨J, hJ⟩ ↦ ?_⟩
  · have h0 : (0 : R) ∈ I := zero_mem_of_isZeroIdeal hI
    have hadd : ∀ {x y : R}, x ∈ I → y ∈ I → x + y ∈ I := fun {x y} hx hy ↦ by
      simpa [ringAddIdealTerm] using
        hI ringAddIdealTerm isZeroIdealTerm_ringAddIdealTerm finZeroElim ![x, y]
          fun k ↦ by fin_cases k <;> assumption
    have hsmul : ∀ (c : R) {x : R}, x ∈ I → c • x ∈ I := fun c {x} hx ↦ by
      simpa [ringMulIdealTerm, smul_eq_mul] using
        hI ringMulIdealTerm isZeroIdealTerm_ringMulIdealTerm ![c] ![x]
          fun k ↦ by fin_cases k; exact hx
    exact ⟨{ carrier := I, add_mem' := hadd, zero_mem' := h0, smul_mem' := hsmul }, rfl⟩
  · subst hJ
    let A : VarietyAlg Language.commRingClass.{u} :=
      VarietyAlg.of R (mem_commRingClass_iff.mpr ⟨(inferInstance : CommRing R), rfl⟩)
    rw [← zeroClass_ringCongruenceOfIdeal J]
    exact isZeroIdeal_zeroClass Language.commRingClass.{u} FirstOrder.Ring.zeroFunc A
      (ringCongruenceOfIdeal (R := R) J)

/-- The variety `Language.commRingClass.{u}` of commutative unital rings is `0`-ideal-determined
relative to `FirstOrder.Ring.zeroFunc`. -/
theorem isZeroIdealDetermined_commRingClass :
    IsZeroIdealDetermined Language.commRingClass.{u} FirstOrder.Ring.zeroFunc := by
  intro A
  change (∀ θ₁ θ₂ : @Language.Congruence Language.ring A A.toBundled.str,
      @zeroClass Language.ring FirstOrder.Ring.zeroFunc A A.toBundled.str θ₁ =
        @zeroClass Language.ring FirstOrder.Ring.zeroFunc A A.toBundled.str θ₂ → θ₁ = θ₂) ∧
    ∀ J : Set A,
      @IsZeroIdeal Language.ring Language.commRingClass.{u} FirstOrder.Ring.zeroFunc A
        A.toBundled.str J →
      ∃ θ : @Language.Congruence Language.ring A A.toBundled.str,
        @zeroClass Language.ring FirstOrder.Ring.zeroFunc A A.toBundled.str θ = J
  rw [← compatibleRing_toStructure_varietyAlgToCommRing A]
  let inst : CommRing A := varietyAlgToCommRing A
  let compat : @FirstOrder.Ring.CompatibleRing A
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero :=
    @FirstOrder.Ring.compatibleRingOfRing A
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero
  refine ⟨fun θ₁ θ₂ hθ ↦ Congruence.ext fun a b ↦ ?_, fun I hI ↦ ?_⟩
  · rw [@ringCongruence_iff_sub_mem_zeroClass A inst compat θ₁ a b,
      @ringCongruence_iff_sub_mem_zeroClass A inst compat θ₂ a b, hθ]
  · obtain ⟨J, rfl⟩ := (@isZeroIdeal_commRingClass_iff_ideal A inst I).mp hI
    exact ⟨@ringCongruenceOfIdeal A inst J, @zeroClass_ringCongruenceOfIdeal A inst J⟩

/-- For any morphism `p : R ⟶ S` in `CommRingCat.{u}`, `commRingCatToVarietyAlg.map p` satisfies
`SatisfiesZeroIdealExtension FirstOrder.Ring.zeroFunc` if and only if `p.hom` satisfies
`HasRingIdealExtension`. -/
theorem satisfiesZeroIdealExtension_commRingCatToVarietyAlg_iff {R S : CommRingCat.{u}}
    (p : R ⟶ S) :
    SatisfiesZeroIdealExtension FirstOrder.Ring.zeroFunc (commRingCatToVarietyAlg.map p) ↔
      HasRingIdealExtension p.hom := by
  rw [satisfiesZeroIdealExtension_iff, hasRingIdealExtension_iff]
  refine ⟨fun h IR ↦ ?_, fun h I hI ↦ ?_⟩
  · obtain ⟨J, hJ, hpre⟩ :=
      h (IR : Set R) ((isZeroIdeal_commRingClass_iff_ideal (R := R) _).mpr ⟨IR, rfl⟩)
    obtain ⟨JS, rfl⟩ := (isZeroIdeal_commRingClass_iff_ideal (R := S) J).mp hJ
    exact ⟨JS, SetLike.coe_injective hpre⟩
  · obtain ⟨IR, rfl⟩ := (isZeroIdeal_commRingClass_iff_ideal (R := R) I).mp hI
    obtain ⟨JS, hJS⟩ := h IR
    exact ⟨(JS : Set S), (isZeroIdeal_commRingClass_iff_ideal (R := S) _).mpr ⟨JS, rfl⟩,
      congrArg SetLike.coe hJS⟩

/-- For any morphism `p : R ⟶ S` in `CommRingCat.{u}`, `commRingCatToVarietyAlg.map p` satisfies
`SatisfiesCongruenceExtension` if and only if `p.hom` satisfies `HasRingIdealExtension`. -/
theorem satisfiesCongruenceExtension_commRingCatToVarietyAlg_iff {R S : CommRingCat.{u}}
    (p : R ⟶ S) :
    SatisfiesCongruenceExtension (commRingCatToVarietyAlg.map p) ↔ HasRingIdealExtension p.hom :=
  (satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension isZeroIdealDetermined_commRingClass
    (commRingCatToVarietyAlg.map p)).trans
    (satisfiesZeroIdealExtension_commRingCatToVarietyAlg_iff p)

/-- `Language.commRingClass.{0}` fails binary strong amalgamation. -/
theorem not_hasBinaryStrongAmalgamation_commRingClass :
    ¬ HasBinaryStrongAmalgamation Language.commRingClass.{0} := by
  intro hBin
  let m₁ := commRingCatToVarietyAlg.map (CommRingCat.ofHom amalgamationInl₁)
  let m₂ := commRingCatToVarietyAlg.map (CommRingCat.ofHom amalgamationInl₂)
  obtain ⟨D, n₁, n₂, hn₁, _, hcomm, _⟩ :=
    hBin m₁ m₂ (fun _ _ h ↦ TrivSqZeroExt.inl_injective h) (fun _ _ h ↦ Int.cast_injective h)
  let C_ring : CommRingCat.{0} := varietyAlgToCommRingCat.obj D
  let g₁ : AmalgamationSpanA₁ →+* C_ring :=
    ((commRingUnitIsoApp (CommRingCat.of AmalgamationSpanA₁)).hom ≫
      varietyAlgToCommRingCat.map n₁).hom
  let g₂ : ℚ →+* C_ring :=
    ((commRingUnitIsoApp (CommRingCat.of ℚ)).hom ≫ varietyAlgToCommRingCat.map n₂).hom
  have hcomm_ring : g₁.comp amalgamationInl₁ = g₂.comp amalgamationInl₂ := by
    ext z
    exact DFunLike.congr_fun hcomm z
  exact not_injective_of_commutes_amalgamationSpan g₁ g₂ hcomm_ring fun _ _ h ↦ hn₁ h

/-- `Language.commRingClass.{0}` fails the strong amalgamation property. -/
theorem not_hasStrongAmalgamation_commRingClass :
    ¬ HasStrongAmalgamation Language.commRingClass.{0} :=
  fun hSA ↦ not_hasBinaryStrongAmalgamation_commRingClass (hasStrongAmalgamation_iff_binary.mp hSA)

/-- Concrete witness in `VarietyAlg Language.commRingClass.{0}` showing that the strong amalgamation
hypothesis in Zangurashvili's codescent criterion cannot be omitted: the image of
`counterexampleCommRingHom` is a monomorphism in the `0`-ideal-determined variety
`Language.commRingClass.{0}` satisfying both congruence extension and `0`-ideal extension while
failing to be a codescent or effective codescent morphism. -/
theorem commRingClass_counterexample_cep_not_codescent :
    let p := commRingCatToVarietyAlg.map counterexampleCommRingHom
    IsZeroIdealDetermined Language.commRingClass.{0} FirstOrder.Ring.zeroFunc ∧
      Mono p ∧
      SatisfiesCongruenceExtension p ∧
      SatisfiesZeroIdealExtension FirstOrder.Ring.zeroFunc p ∧
      ¬ IsCodescentMorphism p ∧
      ¬ IsEffectiveCodescentMorphism p := by
  let p := commRingCatToVarietyAlg.map counterexampleCommRingHom
  have hIEP : SatisfiesZeroIdealExtension FirstOrder.Ring.zeroFunc p :=
    (satisfiesZeroIdealExtension_commRingCatToVarietyAlg_iff counterexampleCommRingHom).mpr
      hasRingIdealExtension_counterexampleCommRingHom
  have hCEP : SatisfiesCongruenceExtension p :=
    (satisfiesCongruenceExtension_iff_satisfiesZeroIdealExtension
      isZeroIdealDetermined_commRingClass p).mpr hIEP
  have hNotCode : ¬ IsCodescentMorphism p := by
    rw [isCodescentMorphism_map_iff_of_isEquivalence commRingCatToVarietyAlg
      counterexampleCommRingHom]
    exact not_isCodescentMorphism_counterexampleCommRingHom
  have hNotEff : ¬ IsEffectiveCodescentMorphism p :=
    fun he ↦ hNotCode he.isCodescentMorphism
  exact ⟨isZeroIdealDetermined_commRingClass,
    (mono_iff_injective p).mpr (fun _ _ h ↦ counterexampleHom_injective h),
    hCEP, hIEP, hNotCode, hNotEff⟩

/-- Existential formulation of the essentiality of strong amalgamation: there exists an algebraic
language `L`, an equational `0`-ideal-determined variety `(K, z)`, and a monomorphism `p : B ⟶ E` in
`VarietyAlg K` satisfying `SatisfiesCongruenceExtension p` and `SatisfiesZeroIdealExtension z p`
that is neither a codescent morphism nor an effective codescent morphism. -/
theorem exists_zeroIdealDetermined_variety_mono_cep_not_codescent :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.IsAlgebraic)
      (K : Set (Bundled.{0} L.Structure)) (_ : IsVariety K) (z : L.Constants)
      (B E : VarietyAlg K) (p : B ⟶ E),
      IsZeroIdealDetermined K z ∧
      Mono p ∧
      SatisfiesCongruenceExtension p ∧
      SatisfiesZeroIdealExtension z p ∧
      ¬ IsCodescentMorphism p ∧
      ¬ IsEffectiveCodescentMorphism p := by
  obtain ⟨hdet, hmono, hCEP, hIEP, hNotCode, hNotEff⟩ :=
    commRingClass_counterexample_cep_not_codescent
  exact ⟨Language.ring, inferInstance, Language.commRingClass.{0}, inferInstance,
    FirstOrder.Ring.zeroFunc, _, _, commRingCatToVarietyAlg.map counterexampleCommRingHom,
    hdet, hmono, hCEP, hIEP, hNotCode, hNotEff⟩

end EssentialityOfStrongAmalgamation

/-! ### 6. Intended-Domain Non-Vacuity: Non-Ring Ternary Ring and Proper Codescent Witness -/

section NonRingTernaryRingWitnesses

/-- Componentwise `TernaryRing` structure on a binary Cartesian product `R × S` of ternary rings. -/
instance instTernaryRingProd {R S : Type*} [TernaryRing R] [TernaryRing S] :
    TernaryRing (R × S) where
  zero := 0
  one := 1
  tern a b c := (TernaryRing.tern a.1 b.1 c.1, TernaryRing.tern a.2 b.2 c.2)
  rquot a b c := (TernaryRing.rquot a.1 b.1 c.1, TernaryRing.rquot a.2 b.2 c.2)
  zero_tern x y := by exact Prod.ext (TernaryRing.zero_tern x.1 y.1) (TernaryRing.zero_tern x.2 y.2)
  tern_zero x y := by exact Prod.ext (TernaryRing.tern_zero x.1 y.1) (TernaryRing.tern_zero x.2 y.2)
  one_tern_zero x := by
    exact Prod.ext (TernaryRing.one_tern_zero x.1) (TernaryRing.one_tern_zero x.2)
  tern_one_zero x := by
    exact Prod.ext (TernaryRing.tern_one_zero x.1) (TernaryRing.tern_one_zero x.2)
  rquot_tern x y z := by
    exact Prod.ext (TernaryRing.rquot_tern x.1 y.1 z.1) (TernaryRing.rquot_tern x.2 y.2 z.2)
  tern_rquot x y z := by
    exact Prod.ext (TernaryRing.tern_rquot x.1 y.1 z.1) (TernaryRing.tern_rquot x.2 y.2 z.2)

/-- Carrier of an explicit non-ring Chajda–Halaš ternary ring over `ℤ` with nonlinear ternary
multiplication `tern a b c = a * b + a * (a - 1) * b * (b - 1) + c`. -/
@[ext]
structure NonRingTernaryInt : Type where
  /-- Underlying integer coordinate. -/
  val : ℤ
  deriving DecidableEq

/-- Zero constant `⟨0⟩` in `NonRingTernaryInt`. -/
instance instZeroNonRingTernaryInt : Zero NonRingTernaryInt := ⟨⟨0⟩⟩

/-- Unit constant `⟨1⟩` in `NonRingTernaryInt`. -/
instance instOneNonRingTernaryInt : One NonRingTernaryInt := ⟨⟨1⟩⟩

/-- Explicit Chajda–Halaš bi-ternary ring structure on `NonRingTernaryInt` whose multiplication
deforms `a * b + c` by `a * (a - 1) * b * (b - 1)` while preserving `0`-absorption, `1`-unit laws,
and unique right solvability. -/
instance instTernaryRingNonRingTernaryInt : TernaryRing NonRingTernaryInt where
  zero := 0
  one := 1
  tern a b c := ⟨a.val * b.val + a.val * (a.val - 1) * b.val * (b.val - 1) + c.val⟩
  rquot a b c := ⟨c.val - (a.val * b.val + a.val * (a.val - 1) * b.val * (b.val - 1))⟩
  zero_tern _ _ := by ext; change 0 * _ + 0 * (0 - 1) * _ * _ + _ = _; ring
  tern_zero _ _ := by ext; change _ * 0 + _ * _ * 0 * (0 - 1) + _ = _; ring
  one_tern_zero _ := by ext; change 1 * _ + 1 * (1 - 1) * _ * _ + 0 = _; ring
  tern_one_zero _ := by ext; change _ * 1 + _ * _ * 1 * (1 - 1) + 0 = _; ring
  rquot_tern _ _ _ := by ext; dsimp; ring
  tern_rquot _ _ _ := by ext; dsimp; ring

/-- `NonRingTernaryInt` is a nontrivial ternary ring (`0 ≠ 1`). -/
instance instNontrivialNonRingTernaryInt : Nontrivial NonRingTernaryInt :=
  ⟨⟨0, 1, fun h ↦ by cases h⟩⟩

/-- Every associative unital ring `R` equipped with `TernaryRing.ofRing R` satisfies the left
distributivity identity `tern a (tern 1 b c) 0 = tern 1 (tern a b 0) (tern a c 0)`. -/
theorem ofRing_tern_left_distrib {R : Type u} [Ring R] (a b c : R) :
    let _ : TernaryRing R := TernaryRing.ofRing R
    TernaryRing.tern a (TernaryRing.tern 1 b c) 0 =
      TernaryRing.tern 1 (TernaryRing.tern a b 0) (TernaryRing.tern a c 0) := by
  simp [ofRing_tern, mul_add]

/-- Failure of left distributivity in `NonRingTernaryInt`: at `a = ⟨2⟩, b = ⟨1⟩, c = ⟨1⟩`, the left
side evaluates to `⟨8⟩` whereas the right side evaluates to `⟨4⟩`. -/
theorem nonRingTernaryInt_not_left_distrib :
    TernaryRing.tern (⟨2⟩ : NonRingTernaryInt) (TernaryRing.tern 1 ⟨1⟩ ⟨1⟩) 0 ≠
      TernaryRing.tern 1 (TernaryRing.tern ⟨2⟩ ⟨1⟩ 0) (TernaryRing.tern ⟨2⟩ ⟨1⟩ 0) := by
  intro h
  have hval : (8 : ℤ) = 4 := congrArg NonRingTernaryInt.val h
  omega

/-- No injective ternary ring homomorphism exists from `NonRingTernaryInt` into
`TernaryRing.ofRing R` for any associative unital ring `R`. -/
theorem not_injective_ternaryRingHom_nonRingTernaryInt_ofRing {R : Type u} [Ring R]
    (f : @TernaryRingHom NonRingTernaryInt R _ (TernaryRing.ofRing R)) :
    ¬ Function.Injective f := by
  let _ : TernaryRing R := TernaryRing.ofRing R
  intro hf
  apply nonRingTernaryInt_not_left_distrib
  apply hf
  have hdist := ofRing_tern_left_distrib (f ⟨2⟩) (f ⟨1⟩) (f ⟨1⟩)
  simpa only [f.map_tern, f.map_one, f.map_zero] using hdist

/-- `TernRingCat.of NonRingTernaryInt` is not isomorphic in `TernRingCat.{0}` to
`TernRingCat.ofRing R` for any associative unital ring `R`. -/
theorem isEmpty_iso_nonRingTernaryInt_ofRing (R : Type) [Ring R] :
    IsEmpty (TernRingCat.of NonRingTernaryInt ≅ TernRingCat.ofRing R) := by
  refine ⟨fun e ↦ not_injective_ternaryRingHom_nonRingTernaryInt_ofRing e.hom.hom ?_⟩
  intro x y hxy
  have hinv := congrArg (fun k : TernRingCat.of NonRingTernaryInt ⟶ _ ↦ k x) e.hom_inv_id
  have hinv' := congrArg (fun k : TernRingCat.of NonRingTernaryInt ⟶ _ ↦ k y) e.hom_inv_id
  change e.inv.hom (e.hom.hom x) = x at hinv
  change e.inv.hom (e.hom.hom y) = y at hinv'
  rw [← hinv, ← hinv', hxy]

/-- The reflective embedding `ringToTernRing : RingCat.{0} ⥤ TernRingCat.{0}` is not essentially
surjective. -/
theorem not_essSurj_ringToTernRing : ¬ ringToTernRing.{0}.EssSurj := by
  intro hEss
  let hmem := hEss.mem_essImage (TernRingCat.of NonRingTernaryInt)
  exact (isEmpty_iso_nonRingTernaryInt_ofRing hmem.witness).false hmem.getIso.symm

/-- The reflective embedding `commRingToTernRing : CommRingCat.{0} ⥤ TernRingCat.{0}` is not
essentially surjective. -/
theorem not_essSurj_commRingToTernRing : ¬ commRingToTernRing.{0}.EssSurj := by
  intro hEss
  let hmem := hEss.mem_essImage (TernRingCat.of NonRingTernaryInt)
  exact (isEmpty_iso_nonRingTernaryInt_ofRing hmem.witness).false hmem.getIso.symm

/-- Diagonal embedding `x ↦ (x, x)` of `NonRingTernaryInt` into
`NonRingTernaryInt × NonRingTernaryInt` in `TernRingCat.{0}`. -/
def nonRingTernaryDiag :
    TernRingCat.of NonRingTernaryInt ⟶
      TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt) :=
  TernRingCat.ofHom
    { toFun := fun x ↦ (x, x)
      map_zero' := by rfl
      map_one' := by rfl
      map_tern' := fun _ _ _ ↦ by rfl
      map_rquot' := fun _ _ _ ↦ by rfl }

/-- Definitional expansion of `nonRingTernaryDiag` on elements. -/
@[simp, grind =]
theorem nonRingTernaryDiag_apply (x : NonRingTernaryInt) :
    nonRingTernaryDiag x = (x, x) :=
  rfl

private def nonRingTernaryFst :
    TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt) ⟶ TernRingCat.of NonRingTernaryInt :=
  TernRingCat.ofHom
    { toFun := Prod.fst
      map_zero' := by rfl
      map_one' := by rfl
      map_tern' := fun _ _ _ ↦ by rfl
      map_rquot' := fun _ _ _ ↦ by rfl }

/-- Joint intended-domain non-vacuity witness on genuine non-ring Chajda–Halaš ternary rings:
`nonRingTernaryDiag` is a proper (non-isomorphism) monomorphism between nontrivial ternary rings
neither of which is isomorphic to any associative ring, and `nonRingTernaryDiag` simultaneously
satisfies all five equivalent conditions of the ternary effective codescent characterization. -/
theorem nonRingTernaryDiag_fiveWay_witness :
    Nontrivial NonRingTernaryInt ∧
    (∀ (R : Type) [Ring R],
      IsEmpty (TernRingCat.of NonRingTernaryInt ≅ TernRingCat.ofRing R)) ∧
    (∀ (R : Type) [Ring R],
      IsEmpty (TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt) ≅ TernRingCat.ofRing R)) ∧
    Mono nonRingTernaryDiag ∧
    ¬ IsIso nonRingTernaryDiag ∧
    IsEffectiveCodescentMorphism nonRingTernaryDiag ∧
    IsCodescentMorphism nonRingTernaryDiag ∧
    HasTernCongruenceExtension nonRingTernaryDiag ∧
    HasTernZeroIdealExtension nonRingTernaryDiag ∧
    HasTauIterZeroIdealExtension nonRingTernaryDiag := by
  have _ : IsSplitMono nonRingTernaryDiag :=
    IsSplitMono.mk'
      { retraction := nonRingTernaryFst, id := by apply TernRingCat.hom_ext; ext; rfl }
  have hEff : IsEffectiveCodescentMorphism nonRingTernaryDiag :=
    IsEffectiveCodescentMorphism.of_isSplitMono nonRingTernaryDiag
  have htfae := isEffectiveCodescentMorphism_ternRingCat_tfae nonRingTernaryDiag
  have hNotIso : ¬ IsIso nonRingTernaryDiag := by
    intro hIso
    have hsec :=
      congrArg (fun k : TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt) ⟶ _ ↦
        k ((0 : NonRingTernaryInt), (1 : NonRingTernaryInt)))
        (IsIso.inv_hom_id nonRingTernaryDiag)
    change (inv nonRingTernaryDiag (0, 1), inv nonRingTernaryDiag (0, 1)) = (0, 1) at hsec
    have h01 : (0 : NonRingTernaryInt) = 1 :=
      (Prod.mk.inj hsec).1.symm.trans (Prod.mk.inj hsec).2
    exact zero_ne_one_of_nontrivial h01
  have hProdNoRing : ∀ (R : Type) [Ring R],
      IsEmpty (TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt) ≅ TernRingCat.ofRing R) := by
    intro R _
    refine ⟨fun e ↦ ?_⟩
    let _ : TernaryRing R := TernaryRing.ofRing R
    let g := e.hom.hom.comp nonRingTernaryDiag.hom
    refine not_injective_ternaryRingHom_nonRingTernaryInt_ofRing g fun x y hxy ↦ ?_
    have heq : nonRingTernaryDiag x = nonRingTernaryDiag y := by
      let P := TernRingCat.of (NonRingTernaryInt × NonRingTernaryInt)
      have hinv := congrArg (fun k : P ⟶ P ↦ k (nonRingTernaryDiag x)) e.hom_inv_id
      have hinv' := congrArg (fun k : P ⟶ P ↦ k (nonRingTernaryDiag y)) e.hom_inv_id
      change e.inv.hom (g x) = nonRingTernaryDiag x at hinv
      change e.inv.hom (g y) = nonRingTernaryDiag y at hinv'
      rw [← hinv, ← hinv', hxy]
    exact (Prod.mk.inj heq).1
  exact ⟨inferInstance, fun R _ ↦ isEmpty_iso_nonRingTernaryInt_ofRing R, hProdNoRing,
    hEff.mono, hNotIso, hEff,
    (htfae.out 1 2).mp hEff,
    (htfae.out 1 3).mp hEff,
    (htfae.out 1 4).mp hEff,
    (htfae.out 1 5).mp hEff⟩

end NonRingTernaryRingWitnesses

end Papers.arxiv_2308_04747
