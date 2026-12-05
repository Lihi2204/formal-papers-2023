module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Shahoseini, Abbas Maarefparvar, "The
   $S$-relative P\'olya groups and $S$-Ostrowski quotients of number fields", arXiv:2312.09362v1,
   https://arxiv.org/abs/2312.09362. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09362.Defs
public import Papers.arxiv_2312_09362.SCarriers
public import Papers.arxiv_2312_09362.TowerFiltration
public import Papers.arxiv_2312_09362.FreeGenerators
public import Papers.arxiv_2312_09362.AvilesCohomology
public import Papers.arxiv_2312_09362.LocalUnitsCohomology
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.RingTheory.ClassGroup.Extension
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# The $S$-BRZ Exact Sequence and Classical Specializations

This module proves Corollary 2.6, Remark 2.8, Proposition 2.9, Theorem 2.11, and Remark 2.12
(the $S$-BRZ four-term exact sequence) of Ehsan Shahoseini and Abbas Maarefparvar, *"The
$S$-relative Pólya groups and $S$-Ostrowski quotients of number fields"* (`arXiv:2312.09362v1`),
together with their $S = S_\infty$ classical specializations (Equation (2.6), Theorem 1.4 BRZ,
and Remark 1.6).

## Main results

* `Papers.«arxiv-2312.09362».sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup`:
  Corollary 2.6 (`main.tex:376-381`), identifying $\mathrm{Po}(K/F)_S$ with
  $(\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$.
* `Papers.«arxiv-2312.09362».exact_sOstrowskiToCoker_cokerToH1Principal`:
  Proposition 2.9 (`main.tex:425-435`), the short exact sequence
  $0 \to \mathrm{Ost}(K/F)_S \to \mathrm{Coker}(\epsilon_{K/F,S}) \to H^1(G, P(K)_S) \to 0$
  and its $S = S_\infty$ form.
* `Papers.«arxiv-2312.09362».exact_sBrzKerToH1SUnits_sBrzH1SUnitsToLocalH1` and
  `Papers.«arxiv-2312.09362».exact_sBrzH1SUnitsToLocalH1_sBrzLocalH1ToOstrowski`:
  Theorem 2.11 (`main.tex:464-472`), the Avilés local-$H^1$ exact sequence.
* `Papers.«arxiv-2312.09362».exact_sBrzKerToH1SUnits_sBrzH1SUnitsToRamifiedQuot` and
  `Papers.«arxiv-2312.09362».exact_sBrzH1SUnitsToRamifiedQuot_sBrzRamifiedQuotToOstrowski`:
  Remark 2.12 (`S-BRZ`, `main.tex:478-487`), together with Theorem 1.4 (`BRZ`,
  `main.tex:136-143`) and Remark 1.6 (`main.tex:205-211`).
-/

public section

namespace Papers.arxiv_2312_09362

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped DirectSum Papers.arxiv_2312_09362 nonZeroDivisors

private theorem classGroup_mk_surjective {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Surjective (ClassGroup.mk K : (FractionalIdeal R⁰ K)ˣ →* ClassGroup R) := by
  intro c
  refine ClassGroup.induction (R := R) K
    (P := fun x : ClassGroup R ↦ ∃ I : (FractionalIdeal R⁰ K)ˣ, ClassGroup.mk K I = x)
    (fun I ↦ ⟨I, rfl⟩) c

private def moduleIsoToAddEquiv {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_add' := map_add e.hom.hom

section Corollary26AndRemark28

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- Corollary 2.6 (`main.tex:376-381`): For a finite Galois extension $K/F$ and finite set of
places $S$, the $S$-relative Pólya group $\mathrm{Po}(K/F)_S$ coincides with the group of
transgressive ambiguous $S$-ideal classes $(\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$. -/
theorem sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup (S : Finset (Place F)) :
    sRelPolyaGroup F K S = sTransgressiveAmbiguousClassSubgroup F K S := by
  rw [sTransgressiveAmbiguousClassSubgroup_def]
  apply le_antisymm
  · rw [sRelPolyaGroup_le_iff]
    intro p f _ _
    let I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
      ⟨sRelOstrowskiIdeal F K S p f, (mem_fixedSubgroup_iff).mpr fun σ ↦
        smul_sRelOstrowskiIdeal F K S σ p f⟩
    refine ⟨sFractionalFixedToTransgressive F K S I,
      (sFractionalFixedToTransgressive F K S I).2, ?_⟩
    exact coe_sFractionalFixedToTransgressive_apply F K S I
  · rintro c ⟨c', hc', rfl⟩
    obtain ⟨I, hI⟩ := sFractionalFixedToTransgressive_surjective F K S ⟨c', hc'⟩
    have hIc : ClassGroup.mk K I.1 = c'.1 := by
      have h1 := congrArg (fun z : ↥(sTransgressiveAmbiguousSubgroup F K S) ↦ z.1.1) hI
      simpa using h1
    change c'.1 ∈ sRelPolyaGroup F K S
    rw [← hIc]
    have hImem : I.1 ∈ Subgroup.closure {J : sFractionalIdealsAbove F K S |
        ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ),
          Sum.inl p ∉ S ∧ 1 ≤ f ∧ J = sRelOstrowskiIdeal F K S p f} := by
      rw [← fixedSubgroup_sFractionalIdealsAbove_eq_closure F K S]
      exact I.2
    have hmap : ClassGroup.mk K I.1 ∈ (Subgroup.closure {J : sFractionalIdealsAbove F K S |
        ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ),
          Sum.inl p ∉ S ∧ 1 ≤ f ∧ J = sRelOstrowskiIdeal F K S p f}).map
        (ClassGroup.mk K : sFractionalIdealsAbove F K S →* sClassGroupAbove F K S) :=
      Subgroup.mem_map_of_mem _ hImem
    rw [MonoidHom.map_closure] at hmap
    have hle : Subgroup.closure ((ClassGroup.mk K :
        sFractionalIdealsAbove F K S →* sClassGroupAbove F K S) ''
        {J : sFractionalIdealsAbove F K S | ∃ (p : HeightOneSpectrum (𝓞 F)) (f : ℕ),
          Sum.inl p ∉ S ∧ 1 ≤ f ∧ J = sRelOstrowskiIdeal F K S p f}) ≤
        sRelPolyaGroup F K S := by
      rw [Subgroup.closure_le]
      rintro x ⟨J, ⟨p, f, hp, hf, rfl⟩, rfl⟩
      exact mk_sRelOstrowskiIdeal_mem_sRelPolyaGroup F K S hp hf
    exact hle hmap

/-- Multiplicative isomorphism $\mathrm{Po}(K/F)_S \simeq^* (\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$
from Corollary 2.6. -/
noncomputable def sRelPolyaGroupEquivTransgressive (S : Finset (Place F)) :
    ↥(sRelPolyaGroup F K S) ≃* ↥(sTransgressiveAmbiguousSubgroup F K S) :=
  (MulEquiv.subgroupCongr
    ((sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup F K S).trans
      (sTransgressiveAmbiguousClassSubgroup_def F K S))).trans
    (Subgroup.equivMapOfInjective (sTransgressiveAmbiguousSubgroup F K S)
      (fixedSubgroup (K ≃ₐ[F] K)).subtype Subtype.coe_injective).symm

@[simp]
theorem coe_sRelPolyaGroupEquivTransgressive_apply (S : Finset (Place F))
    (c : ↥(sRelPolyaGroup F K S)) :
    ((sRelPolyaGroupEquivTransgressive F K S c :
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) : sClassGroupAbove F K S) =
      c.1 := by
  let e1 := MulEquiv.subgroupCongr
    ((sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup F K S).trans
      (sTransgressiveAmbiguousClassSubgroup_def F K S))
  let e2 := Subgroup.equivMapOfInjective (sTransgressiveAmbiguousSubgroup F K S)
    (fixedSubgroup (K ≃ₐ[F] K)).subtype Subtype.coe_injective
  change ((fixedSubgroup (K ≃ₐ[F] K)).subtype (e2.symm (e1 c))) = c.1
  exact (congrArg Subtype.val (e2.apply_symm_apply (e1 c)))

/-- Equation (2.6) (`main.tex:307-309`): At $S = S_\infty$, $\mathrm{Po}(K/F)$ is canonically
isomorphic to $(\mathrm{Cl}(K)_{S_\infty})^G_{\mathrm{trans}}$. -/
noncomputable def relPolyaGroupEquivTransgressiveArchimedean :
    ↥(relPolyaGroup F K) ≃* ↥(sTransgressiveAmbiguousSubgroup F K (archimedeanPlaces F)) :=
  (sRelPolyaGroupArchimedeanEquiv F K).symm.trans
    (sRelPolyaGroupEquivTransgressive F K (archimedeanPlaces F))

/-- Remark 2.8 (`main.tex:404`): For a finite Galois extension $K/F$, the $S$-capitulation map
lands inside the transgressive ambiguous $S$-ideal classes. -/
theorem sCapitulationMap_range_le_sTransgressiveAmbiguousSubgroup (S : Finset (Place F)) :
    (sCapitulationMap F K S).range ≤ sTransgressiveAmbiguousSubgroup F K S := by
  rintro c ⟨c₀, rfl⟩
  have hmem : sCapitulationHom F K S c₀ ∈
      sTransgressiveAmbiguousClassSubgroup F K S := by
    rw [← sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup]
    exact sCapitulationHom_range_le_sRelPolyaGroup F K S ⟨c₀, rfl⟩
  rw [sTransgressiveAmbiguousClassSubgroup_def] at hmem
  rcases hmem with ⟨c', hc', hce⟩
  have heq : sCapitulationMap F K S c₀ = c' := Subtype.ext (by
    simpa [coe_sCapitulationMap_apply] using hce.symm)
  rwa [heq]

end Corollary26AndRemark28

/-! ### Proposition 2.9: Connecting `Ost(K/F)_S`, `Coker(ε_{K/F,S})`, and `H¹(G, P(K)_S)` -/

section Proposition29

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

private noncomputable def sRelPolyaGroupToFixed (S : Finset (Place F)) :
    ↥(sRelPolyaGroup F K S) →*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) where
  toFun c := ⟨c.1, sRelPolyaGroup_le_fixedSubgroup F K S c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Canonical homomorphism $\mathrm{Ost}(K/F)_S \to^* \mathrm{Coker}(\epsilon_{K/F,S})$
of Proposition 2.9 (`main.tex:428`). -/
noncomputable def sOstrowskiToCokerSCapitulation (S : Finset (Place F)) :
    sOstrowskiQuotient F K S →*
      (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
        (sCapitulationMap F K S).range) :=
  QuotientGroup.map
    ((sCapitulationHom F K S).range.subgroupOf (sRelPolyaGroup F K S))
    (sCapitulationMap F K S).range
    (sRelPolyaGroupToFixed F K S)
    (fun c hc ↦ by
      rw [Subgroup.mem_subgroupOf] at hc
      rcases hc with ⟨c₀, hc₀⟩
      refine ⟨c₀, Subtype.ext ?_⟩
      change (sCapitulationMap F K S c₀ : sClassGroupAbove F K S) = c.1
      rw [coe_sCapitulationMap_apply, hc₀])

omit [IsGalois F K] in @[simp]
theorem sOstrowskiToCokerSCapitulation_mk (S : Finset (Place F))
    (c : ↥(sRelPolyaGroup F K S)) :
    sOstrowskiToCokerSCapitulation F K S (QuotientGroup.mk c) =
      QuotientGroup.mk
        (⟨c.1, sRelPolyaGroup_le_fixedSubgroup F K S c.2⟩ :
          ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) := by
  rw [sOstrowskiToCokerSCapitulation, QuotientGroup.map_mk]
  rfl

omit [IsGalois F K] in
/-- Proposition 2.9 (`main.tex:428`): injectivity of
$\mathrm{Ost}(K/F)_S \to \mathrm{Coker}(\epsilon_{K/F,S})$. -/
theorem sOstrowskiToCokerSCapitulation_injective (S : Finset (Place F)) :
    Function.Injective (sOstrowskiToCokerSCapitulation F K S) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, sOstrowskiToCokerSCapitulation_mk, QuotientGroup.eq_one_iff] at hq
  rcases hq with ⟨c₀, hc₀⟩
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact ⟨c₀, (coe_sCapitulationMap_apply F K S c₀).symm.trans (congrArg Subtype.val hc₀)⟩

/-- Canonical homomorphism $\mathrm{Additive}(\mathrm{Coker}(\epsilon_{K/F,S})) \to^+
H^1(G, P(K)_S)$ of Proposition 2.9 (`main.tex:428`). -/
noncomputable def cokerSCapitulationToH1Principal (S : Finset (Place F)) :
    Additive (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
        (sCapitulationMap F K S).range) →+
      groupCohomology.H1 (sPrincipalIdealsRep F K S) :=
  MonoidHom.toAdditiveLeft <|
    QuotientGroup.lift (sCapitulationMap F K S).range
      (MonoidHom.toAdditiveLeft.symm (sClassFixedToH1Principal F K S))
      (fun c hc ↦ by
        change Multiplicative.ofAdd (sClassFixedToH1Principal F K S (Additive.ofMul c)) = 1
        rw [ofAdd_eq_one, ← mem_sTransgressiveAmbiguousSubgroup_iff_classFixedToH1Principal]
        exact sCapitulationMap_range_le_sTransgressiveAmbiguousSubgroup F K S hc)

@[simp]
theorem cokerSCapitulationToH1Principal_mk (S : Finset (Place F))
    (c : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
    cokerSCapitulationToH1Principal F K S (Additive.ofMul (QuotientGroup.mk c)) =
      sClassFixedToH1Principal F K S (Additive.ofMul c) := by
  rw [cokerSCapitulationToH1Principal]
  change Multiplicative.toAdd (QuotientGroup.lift (sCapitulationMap F K S).range
    (MonoidHom.toAdditiveLeft.symm (sClassFixedToH1Principal F K S)) _ (QuotientGroup.mk c)) = _
  rw [QuotientGroup.lift_mk]
  rfl

/-- Proposition 2.9 (`main.tex:428`): surjectivity of
$\mathrm{Coker}(\epsilon_{K/F,S}) \to H^1(G, P(K)_S)$. -/
theorem cokerSCapitulationToH1Principal_surjective (S : Finset (Place F)) :
    Function.Surjective (cokerSCapitulationToH1Principal F K S) := by
  intro y
  obtain ⟨c, hc⟩ := sClassFixedToH1Principal_surjective F K S y
  exact ⟨Additive.ofMul (QuotientGroup.mk c.toMul), by simpa using hc⟩

/-- Proposition 2.9 (`main.tex:425-429`): exactness of
$0 \to \mathrm{Ost}(K/F)_S \to \mathrm{Coker}(\epsilon_{K/F,S}) \to H^1(G, P(K)_S) \to 0$. -/
theorem exact_sOstrowskiToCoker_cokerToH1Principal (S : Finset (Place F)) :
    Function.Exact (sOstrowskiToCokerSCapitulation F K S).toAdditive
      (cokerSCapitulationToH1Principal F K S) := by
  intro x
  obtain ⟨q, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  rw [cokerSCapitulationToH1Principal_mk,
    ← mem_sTransgressiveAmbiguousSubgroup_iff_classFixedToH1Principal]
  constructor
  · intro hc
    let c' : ↥(sTransgressiveAmbiguousSubgroup F K S) := ⟨c, hc⟩
    let d : ↥(sRelPolyaGroup F K S) := (sRelPolyaGroupEquivTransgressive F K S).symm c'
    refine ⟨Additive.ofMul (QuotientGroup.mk d), ?_⟩
    change Additive.ofMul (sOstrowskiToCokerSCapitulation F K S (QuotientGroup.mk d)) =
      Additive.ofMul (QuotientGroup.mk c)
    rw [sOstrowskiToCokerSCapitulation_mk]
    refine congrArg Additive.ofMul (QuotientGroup.eq.mpr ?_)
    have hd_eq : (⟨d.1, sRelPolyaGroup_le_fixedSubgroup F K S d.2⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) = c := by
      ext1
      change d.1 = c.1
      have h1 : sRelPolyaGroupEquivTransgressive F K S d = c' :=
        (sRelPolyaGroupEquivTransgressive F K S).apply_symm_apply c'
      exact (coe_sRelPolyaGroupEquivTransgressive_apply F K S d).symm.trans
        (congrArg (fun z : ↥(sTransgressiveAmbiguousSubgroup F K S) ↦ z.1.1) h1)
    rw [hd_eq, inv_mul_cancel]
    exact Subgroup.one_mem _
  · rintro ⟨y, hy⟩
    obtain ⟨q₀, rfl⟩ := Additive.ofMul.surjective y
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q₀
    have hy' : (QuotientGroup.mk (⟨d.1, sRelPolyaGroup_le_fixedSubgroup F K S d.2⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
          (sCapitulationMap F K S).range) = QuotientGroup.mk c := by
      have hy0 := congrArg Additive.toMul hy
      change sOstrowskiToCokerSCapitulation F K S (QuotientGroup.mk d) = QuotientGroup.mk c at hy0
      rwa [sOstrowskiToCokerSCapitulation_mk] at hy0
    obtain ⟨c₀, hc₀⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hy')
    have hmul : (⟨d.1, sRelPolyaGroup_le_fixedSubgroup F K S d.2⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)))⁻¹ * c =
        sCapitulationMap F K S c₀ := hc₀.symm
    have hceq : c = (⟨d.1, sRelPolyaGroup_le_fixedSubgroup F K S d.2⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) *
        sCapitulationMap F K S c₀ := eq_mul_of_inv_mul_eq hmul
    rw [hceq]
    refine (sTransgressiveAmbiguousSubgroup F K S).mul_mem ?_
      (sCapitulationMap_range_le_sTransgressiveAmbiguousSubgroup F K S ⟨c₀, rfl⟩)
    have hmem : d.1 ∈ sTransgressiveAmbiguousClassSubgroup F K S := by
      rw [← sRelPolyaGroup_eq_sTransgressiveAmbiguousClassSubgroup]
      exact d.2
    rw [sTransgressiveAmbiguousClassSubgroup_def] at hmem
    rcases hmem with ⟨d', hd', hd_eq⟩
    rwa [show (⟨d.1, sRelPolyaGroup_le_fixedSubgroup F K S d.2⟩ :
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) = d' from
        Subtype.ext hd_eq.symm]

private noncomputable def sClassGroupArchimedeanEquivLocal :
    sClassGroup F (archimedeanPlaces F) ≃* ClassGroup (𝓞 F) :=
  (IsDedekindDomain.integerClassGroupEquiv F _).trans
    ((QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot)

omit [IsGalois F K] in
private theorem sClassGroupArchimedeanEquivLocal_extendedHom (c : ClassGroup (𝓞 F)) :
    sClassGroupArchimedeanEquivLocal F
        (ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F)) c) = c := by
  change QuotientGroup.quotientBot
      (QuotientGroup.quotientMulEquivOfEq _
        (IsDedekindDomain.integerClassGroupEquiv F _
          (ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F)) c))) = c
  rw [IsDedekindDomain.integerClassGroupEquiv_extendedHom]
  rfl

private noncomputable def sClassGroupAboveArchimedeanEquivLocal :
    sClassGroupAbove F K (archimedeanPlaces F) ≃* ClassGroup (𝓞 K) :=
  (IsDedekindDomain.integerClassGroupEquiv K _).trans
    ((QuotientGroup.quotientMulEquivOfEq (by
      have h : HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F (archimedeanPlaces F) : Set (HeightOneSpectrum (𝓞 F))) = ∅ := by
        simp [HeightOneSpectrum.primesAbove_empty]
      rw [h, Set.image_empty, Subgroup.closure_empty])).trans QuotientGroup.quotientBot)

omit [IsGalois F K] in
private theorem sClassGroupAboveArchimedeanEquivLocal_extendedHom (c : ClassGroup (𝓞 K)) :
    sClassGroupAboveArchimedeanEquivLocal F K
        (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)) c) = c := by
  change QuotientGroup.quotientBot
      (QuotientGroup.quotientMulEquivOfEq _
        (IsDedekindDomain.integerClassGroupEquiv K _
          (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)) c))) = c
  rw [IsDedekindDomain.integerClassGroupEquiv_extendedHom]
  rfl

omit [NumberField F] [IsGalois F K] in
private theorem ringEquivOfRingEquiv_mapAlgEquiv (σ : K ≃ₐ[F] K) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv =
      σ.toRingEquiv := by
  ext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change (algebraMap (𝓞 K) K ((NumberField.RingOfIntegers.mapAlgEquiv σ) a)) /
      (algebraMap (𝓞 K) K ((NumberField.RingOfIntegers.mapAlgEquiv σ) b)) =
    σ ((algebraMap (𝓞 K) K a) / (algebraMap (𝓞 K) K b))
  have hcoe : ∀ r : 𝓞 K, algebraMap (𝓞 K) K (NumberField.RingOfIntegers.mapAlgEquiv σ r) =
      σ (algebraMap (𝓞 K) K r) := fun _ ↦ rfl
  rw [hcoe, hcoe, map_div₀]

omit [NumberField F] [IsGalois F K] in
private theorem mem_coe_smul_fractionalIdeals_iff (σ : K ≃ₐ[F] K)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K) :
    x ∈ ((σ • I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ↔
      σ⁻¹ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  have := RingHomInvPair.of_ringEquiv
    (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
  have := RingHomInvPair.of_ringEquiv
    (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv.symm
  change x ∈ (FractionalIdeal.ringEquivOfRingEquiv K K
      (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
      (I : FractionalIdeal (𝓞 K)⁰ K)).val ↔ _
  rw [FractionalIdeal.ringEquivOfRingEquiv_apply_val, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change σ⁻¹ (IsFractionRing.ringEquivOfRingEquiv
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv y) ∈ _
    rw [ringEquivOfRingEquiv_mapAlgEquiv]
    simpa using hy
  · intro hx
    refine ⟨σ⁻¹ x, hx, ?_⟩
    change IsFractionRing.ringEquivOfRingEquiv
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv (σ⁻¹ x) = x
    rw [ringEquivOfRingEquiv_mapAlgEquiv]
    simp

omit [IsGalois F K] in
private theorem sClassGroupAboveArchimedeanEquivLocal_smul (σ : K ≃ₐ[F] K)
    (c : sClassGroupAbove F K (archimedeanPlaces F)) :
    sClassGroupAboveArchimedeanEquivLocal F K (σ • c) =
      σ • sClassGroupAboveArchimedeanEquivLocal F K c := by
  obtain ⟨d, rfl⟩ := IsDedekindDomain.integer_extendedHom_surjective K _ c
  obtain ⟨I, rfl⟩ := classGroup_mk_surjective (K := K) d
  rw [sClassGroupAboveArchimedeanEquivLocal_extendedHom, smul_classGroup_mk]
  have hmem_ext : ∀ (J : FractionalIdeal (𝓞 K)⁰ K) (z : K),
      z ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K (archimedeanPlaces F)) J ↔
        z ∈ Submodule.span ↥(sIntegersAbove F K (archimedeanPlaces F)) (J : Set K) := by
    intro J z
    change z ∈ J.extended K _ ↔ _
    rw [FractionalIdeal.mem_extended_iff]
    have him : (IsLocalization.map (S := K) K
        (algebraMap (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (FaithfulSMul.algebraMap_injective _ _)) '' (J : Set K)) = (J : Set K) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe]
      have hid : ∀ w : K, IsLocalization.map (S := K) K
          (algebraMap (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)))
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (FaithfulSMul.algebraMap_injective _ _)) w = w := by
        intro w
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) w
        have hf := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
          (algebraMap (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)))
          (FaithfulSMul.algebraMap_injective _ _)
        rw [map_div₀, IsLocalization.map_eq hf a, IsLocalization.map_eq hf b]
        rfl
      exact ⟨fun ⟨w, hw, hy⟩ ↦ by rwa [← hy, hid w], fun hy ↦ ⟨y, hy, hid y⟩⟩
    rw [him]
  have hspan_map : ∀ (τ : K ≃ₐ[F] K) (A B : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      (hAB : ∀ y : K, y ∈ (A : FractionalIdeal (𝓞 K)⁰ K) →
        τ y ∈ (B : FractionalIdeal (𝓞 K)⁰ K)) (z : K),
      z ∈ Submodule.span ↥(sIntegersAbove F K (archimedeanPlaces F))
        ((A : FractionalIdeal (𝓞 K)⁰ K) : Set K) →
      τ z ∈ Submodule.span ↥(sIntegersAbove F K (archimedeanPlaces F))
        ((B : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    intro τ A B hAB z hz
    refine Submodule.span_induction
      (fun y hy ↦ Submodule.subset_span (hAB y hy))
      (by simp)
      (fun u v _ _ hu hv ↦ by simpa [map_add] using Submodule.add_mem _ hu hv)
      (fun a u _ hu ↦ ?_) hz
    have hsmul : τ (a • u) =
        (⟨τ a.1, smul_mem_sIntegersAbove (F := F) (K := K) (archimedeanPlaces F) τ a.2⟩ :
          ↥(sIntegersAbove F K (archimedeanPlaces F))) • τ u := by
      change τ (a.1 * u) = τ a.1 * τ u
      exact map_mul τ a.1 u
    rw [hsmul]
    exact Submodule.smul_mem _ _ hu
  have hext : σ • ClassGroup.extendedHom (𝓞 K)
        ↥(sIntegersAbove F K (archimedeanPlaces F)) (ClassGroup.mk K I) =
      ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F))
        (ClassGroup.mk K (σ • I)) := by
    rw [ClassGroup.extendedHom_mk_of_isFractionRing (L := K) I,
      ClassGroup.extendedHom_mk_of_isFractionRing (L := K) (σ • I),
      smul_classGroup_mk_sIntegersAbove]
    congr 1
    ext x
    rw [mem_coe_smul_sFractionalIdealsAbove_iff]
    change σ⁻¹ x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K (archimedeanPlaces F))
        (I : FractionalIdeal (𝓞 K)⁰ K) ↔
      x ∈ FractionalIdeal.extendedHom K ↥(sIntegersAbove F K (archimedeanPlaces F))
        ((σ • I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K)
    rw [hmem_ext, hmem_ext]
    constructor
    · intro hx
      simpa using hspan_map σ I (σ • I)
        (fun y hy ↦ (mem_coe_smul_fractionalIdeals_iff F K σ I (σ y)).mpr (by simpa using hy))
        (σ⁻¹ x) hx
    · intro hx
      exact hspan_map σ⁻¹ (σ • I) I
        (fun y hy ↦ (mem_coe_smul_fractionalIdeals_iff F K σ I y).mp hy) x hx
  rw [hext, sClassGroupAboveArchimedeanEquivLocal_extendedHom]

omit [IsGalois F K] in
private theorem smul_capitulationMap (σ : K ≃ₐ[F] K) (c : ClassGroup (𝓞 F)) :
    σ • capitulationMap F K c = capitulationMap F K c := by
  let extF := ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F))
  have hcomp := congrArg (fun f ↦ f c) (sCapitulationHom_comp_extendedHom F K (archimedeanPlaces F))
  simp only [MonoidHom.comp_apply] at hcomp
  have hcap : capitulationMap F K c =
      sClassGroupAboveArchimedeanEquivLocal F K
        (sCapitulationHom F K (archimedeanPlaces F) (extF c)) := by
    rw [hcomp, sClassGroupAboveArchimedeanEquivLocal_extendedHom]
  rw [hcap, ← sClassGroupAboveArchimedeanEquivLocal_smul, smul_sCapitulationHom]

/-- Classical $S = S_\infty$ capitulation map landing in $G$-fixed classes
$\mathrm{Cl}(F) \to^* \mathrm{Cl}(K)^G$. -/
noncomputable def capitulationMapToFixed :
    ClassGroup (𝓞 F) →* ↥(fixedSubgroup (K ≃ₐ[F] K) (M := ClassGroup (𝓞 K))) :=
  (capitulationMap F K).codRestrict _ fun c ↦
    (mem_fixedSubgroup_iff).mpr fun σ ↦ smul_capitulationMap F K σ c

private noncomputable def cokerSCapitulationArchimedeanEquiv :
    (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K (archimedeanPlaces F))) ⧸
        (sCapitulationMap F K (archimedeanPlaces F)).range) ≃*
      (↥(fixedSubgroup (K ≃ₐ[F] K) (M := ClassGroup (𝓞 K))) ⧸
        (capitulationMapToFixed F K).range) := by
  let ψ : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K (archimedeanPlaces F))) ≃*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := ClassGroup (𝓞 K))) :=
    { toFun := fun c ↦ ⟨sClassGroupAboveArchimedeanEquivLocal F K c.1,
        (mem_fixedSubgroup_iff).mpr fun σ ↦ by
          rw [← sClassGroupAboveArchimedeanEquivLocal_smul, (mem_fixedSubgroup_iff).mp c.2 σ]⟩
      invFun := fun d ↦ ⟨(sClassGroupAboveArchimedeanEquivLocal F K).symm d.1,
        (mem_fixedSubgroup_iff).mpr fun σ ↦
          (sClassGroupAboveArchimedeanEquivLocal F K).injective <| by
            rw [sClassGroupAboveArchimedeanEquivLocal_smul, MulEquiv.apply_symm_apply,
              (mem_fixedSubgroup_iff).mp d.2 σ]⟩
      left_inv := fun c ↦
        Subtype.ext ((sClassGroupAboveArchimedeanEquivLocal F K).symm_apply_apply _)
      right_inv := fun d ↦
        Subtype.ext ((sClassGroupAboveArchimedeanEquivLocal F K).apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hsub : ((sCapitulationMap F K (archimedeanPlaces F)).range).map ψ.toMonoidHom =
      (capitulationMapToFixed F K).range := by
    let extF := ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F))
    have hsurj : Function.Surjective extF :=
      IsDedekindDomain.integer_extendedHom_surjective F _
    have hcomm : ∀ c : ClassGroup (𝓞 F),
        ψ (sCapitulationMap F K (archimedeanPlaces F) (extF c)) =
          capitulationMapToFixed F K c := fun c ↦ Subtype.ext <| by
      change sClassGroupAboveArchimedeanEquivLocal F K
          ((sCapitulationMap F K (archimedeanPlaces F) (extF c) :
            sClassGroupAbove F K (archimedeanPlaces F))) = capitulationMap F K c
      rw [coe_sCapitulationMap_apply]
      have h := congrArg (fun f ↦ f c)
        (sCapitulationHom_comp_extendedHom F K (archimedeanPlaces F))
      simp only [MonoidHom.comp_apply] at h
      rw [h, sClassGroupAboveArchimedeanEquivLocal_extendedHom]
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, ⟨c', rfl⟩, rfl⟩
      obtain ⟨c, rfl⟩ := hsurj c'
      exact ⟨c, (hcomm c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨sCapitulationMap F K (archimedeanPlaces F) (extF c), ⟨extF c, rfl⟩, hcomm c⟩
  exact QuotientGroup.congr _ _ ψ hsub

/-- Canonical homomorphism
$\mathrm{Ost}(K/F) \to^* \mathrm{Cl}(K)^G / \epsilon_{K/F}(\mathrm{Cl}(F))$
of Proposition 2.9 at $S = S_\infty$ (`main.tex:432`). -/
noncomputable def ostrowskiToCokerCapitulation :
    ostrowskiQuotient F K →*
      (↥(fixedSubgroup (K ≃ₐ[F] K) (M := ClassGroup (𝓞 K))) ⧸
        (capitulationMapToFixed F K).range) :=
  ((cokerSCapitulationArchimedeanEquiv F K).toMonoidHom.comp
    (sOstrowskiToCokerSCapitulation F K (archimedeanPlaces F))).comp
    (sOstrowskiQuotientArchimedeanEquiv F K).symm.toMonoidHom

/-- Canonical homomorphism
$\mathrm{Additive}(\mathrm{Cl}(K)^G / \epsilon_{K/F}(\mathrm{Cl}(F))) \to^+ H^1(G, P(K))$
of Proposition 2.9 at $S = S_\infty$ (`main.tex:432`). -/
noncomputable def cokerCapitulationToH1Principal :
    Additive (↥(fixedSubgroup (K ≃ₐ[F] K) (M := ClassGroup (𝓞 K))) ⧸
        (capitulationMapToFixed F K).range) →+
      groupCohomology.H1 (sPrincipalIdealsRep F K (archimedeanPlaces F)) :=
  (cokerSCapitulationToH1Principal F K (archimedeanPlaces F)).comp
    (MulEquiv.toAdditive (cokerSCapitulationArchimedeanEquiv F K).symm).toAddMonoidHom

omit [IsGalois F K] in
/-- Proposition 2.9 ($S = S_\infty$, `main.tex:432`): injectivity of
$\mathrm{Ost}(K/F) \to \mathrm{Cl}(K)^G / \epsilon_{K/F}(\mathrm{Cl}(F))$. -/
theorem ostrowskiToCokerCapitulation_injective :
    Function.Injective (ostrowskiToCokerCapitulation F K) :=
  (cokerSCapitulationArchimedeanEquiv F K).injective.comp
    ((sOstrowskiToCokerSCapitulation_injective F K (archimedeanPlaces F)).comp
      (sOstrowskiQuotientArchimedeanEquiv F K).symm.injective)

/-- Proposition 2.9 ($S = S_\infty$, `main.tex:432`): surjectivity of
$\mathrm{Cl}(K)^G / \epsilon_{K/F}(\mathrm{Cl}(F)) \to H^1(G, P(K))$. -/
theorem cokerCapitulationToH1Principal_surjective :
    Function.Surjective (cokerCapitulationToH1Principal F K) :=
  (cokerSCapitulationToH1Principal_surjective F K (archimedeanPlaces F)).comp
    (MulEquiv.toAdditive (cokerSCapitulationArchimedeanEquiv F K).symm).surjective

/-- Proposition 2.9 ($S = S_\infty$, `main.tex:430-434`): exactness of
$0 \to \mathrm{Ost}(K/F) \to \mathrm{Cl}(K)^G / \epsilon_{K/F}(\mathrm{Cl}(F)) \to
H^1(G, P(K)) \to 0$. -/
theorem exact_ostrowskiToCoker_cokerToH1Principal :
    Function.Exact (ostrowskiToCokerCapitulation F K).toAdditive
      (cokerCapitulationToH1Principal F K) := by
  intro x
  let e := MulEquiv.toAdditive (cokerSCapitulationArchimedeanEquiv F K).symm
  have hx : cokerCapitulationToH1Principal F K x =
      cokerSCapitulationToH1Principal F K (archimedeanPlaces F) (e x) := rfl
  rw [hx, exact_sOstrowskiToCoker_cokerToH1Principal F K (archimedeanPlaces F)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K) y, ?_⟩
    apply e.injective
    have hcomp : e ((ostrowskiToCokerCapitulation F K).toAdditive
        (MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K) y)) =
        (sOstrowskiToCokerSCapitulation F K (archimedeanPlaces F)).toAdditive y := by
      change Additive.ofMul ((cokerSCapitulationArchimedeanEquiv F K).symm
        (cokerSCapitulationArchimedeanEquiv F K
          (sOstrowskiToCokerSCapitulation F K (archimedeanPlaces F)
            ((sOstrowskiQuotientArchimedeanEquiv F K).symm
              (sOstrowskiQuotientArchimedeanEquiv F K y.toMul))))) = _
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
      rfl
    exact hcomp.trans hy
  · rintro ⟨y, hy⟩
    refine ⟨MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K).symm y, ?_⟩
    have hcomp : e ((ostrowskiToCokerCapitulation F K).toAdditive y) =
        (sOstrowskiToCokerSCapitulation F K (archimedeanPlaces F)).toAdditive
          ((MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K).symm) y) := by
      change Additive.ofMul ((cokerSCapitulationArchimedeanEquiv F K).symm
        (cokerSCapitulationArchimedeanEquiv F K
          (sOstrowskiToCokerSCapitulation F K (archimedeanPlaces F)
            ((sOstrowskiQuotientArchimedeanEquiv F K).symm y.toMul)))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    exact hcomp.symm.trans (congrArg e hy)

end Proposition29

/-! ### Theorem 2.11, Remark 2.12 (`S-BRZ`), Theorem 1.4 (`BRZ`), and Remark 1.6 -/

section SBrzAndBrz

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

omit [IsGalois F K] in
theorem ker_sCapitulationMap (S : Finset (Place F)) :
    (sCapitulationMap F K S).ker = (sCapitulationHom F K S).ker := by
  ext c
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Subtype.coe_inj, coe_sCapitulationMap_apply,
    OneMemClass.coe_one]

private noncomputable def sFractionalPreKer (S : Finset (Place F)) :
    Subgroup (sFractionalIdeals F S) :=
  ((sCapitulationHom F K S).comp (ClassGroup.mk F)).ker

omit [IsGalois F K] in
private theorem mem_sFractionalPreKer_iff (S : Finset (Place F)) (J : sFractionalIdeals F S) :
    J ∈ sFractionalPreKer F K S ↔ sCapitulationHom F K S (ClassGroup.mk F J) = 1 :=
  Iff.rfl

private noncomputable def sFractionalPreKerToSPrincipalFixed (S : Finset (Place F)) :
    ↥(sFractionalPreKer F K S) →*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) where
  toFun J := ⟨⟨sFractionalExtendedHom F K S J.1,
      mem_sPrincipalIdealsAbove_of_mk_eq_one F K (by
        have hJ := (mem_sFractionalPreKer_iff F K S J.1).mp J.2
        rwa [← sCapitulationHom_mk])⟩,
    (mem_fixedSubgroup_iff).mpr fun σ ↦ Subtype.ext (smul_sFractionalExtendedHom F K S σ J.1)⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

private noncomputable def sFractionalPreKerToKerCapitulation (S : Finset (Place F)) :
    ↥(sFractionalPreKer F K S) →* ↥(sCapitulationHom F K S).ker :=
  ((ClassGroup.mk F : sFractionalIdeals F S →* sClassGroup F S).comp
    (sFractionalPreKer F K S).subtype).codRestrict (sCapitulationHom F K S).ker fun J ↦ J.2

omit [IsGalois F K] in
private theorem sFractionalPreKerToKerCapitulation_surjective (S : Finset (Place F)) :
    Function.Surjective (sFractionalPreKerToKerCapitulation F K S) := by
  rintro ⟨c, hc⟩
  obtain ⟨J, rfl⟩ := classGroup_mk_surjective (R := ↥(sIntegers F S)) (K := F) c
  exact ⟨⟨J, hc⟩, rfl⟩

omit [IsGalois F K] in
private theorem ker_sFractionalPreKerToKerCapitulation (S : Finset (Place F)) :
    (sFractionalPreKerToKerCapitulation F K S).ker =
      (sPrincipalIdeals F S).subgroupOf (sFractionalPreKer F K S) := by
  ext J
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← Subtype.coe_inj]
  change ClassGroup.mk F J.1 = 1 ↔ J.1 ∈ sPrincipalIdeals F S
  constructor
  · intro h
    rw [ClassGroup.mk_eq_one_iff (R := ↥(sIntegers F S)) (K := F),
      FractionalIdeal.isPrincipal_iff] at h
    rcases h with ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨Units.mk0 x hx0, Units.ext (by
      rw [coe_toPrincipalIdeal]
      exact hx.symm)⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact ClassGroup.mk_toPrincipalIdeal u

private noncomputable def sBrzQuotToSPrincipalQuot (S : Finset (Place F)) :
    (↥(sFractionalPreKer F K S) ⧸ (sFractionalPreKerToKerCapitulation F K S).ker) →*
      (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ⧸
        (sPrincipalExtendedHomToFixed F K S).range) :=
  QuotientGroup.lift (sFractionalPreKerToKerCapitulation F K S).ker
    ((QuotientGroup.mk' (sPrincipalExtendedHomToFixed F K S).range).comp
      (sFractionalPreKerToSPrincipalFixed F K S))
    (fun J hJ ↦ by
      rw [ker_sFractionalPreKerToKerCapitulation, Subgroup.mem_subgroupOf] at hJ
      change QuotientGroup.mk (sFractionalPreKerToSPrincipalFixed F K S J) = 1
      rw [QuotientGroup.eq_one_iff]
      refine ⟨⟨J.1, hJ⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact coe_sPrincipalExtendedHomToFixed_apply F K S ⟨J.1, hJ⟩)

/-- Canonical embedding $\mathrm{Additive}(\mathrm{Ker}(\epsilon_{K/F,S})) \to^+ H^1(G, U_{K,S})$
in the $S$-BRZ exact sequence (Theorem 2.11 and Remark 2.12, `main.tex:468, 483`). -/
noncomputable def sBrzKerToH1SUnits (S : Finset (Place F)) :
    Additive ↥(sCapitulationHom F K S).ker →+ groupCohomology.H1 (sUnitsRepAbove F K S) :=
  let kerEquiv := QuotientGroup.quotientKerEquivOfSurjective
    (sFractionalPreKerToKerCapitulation F K S)
    (sFractionalPreKerToKerCapitulation_surjective F K S)
  MonoidHom.toAdditiveLeft <|
    (sPrincipalFixedQuotEquivH1SUnits F K S).toMonoidHom.comp
      ((sBrzQuotToSPrincipalQuot F K S).comp kerEquiv.symm.toMonoidHom)

theorem sBrzKerToH1SUnits_mk (S : Finset (Place F)) (J : sFractionalIdeals F S)
    (hJ : sCapitulationHom F K S (ClassGroup.mk F J) = 1) :
    sBrzKerToH1SUnits F K S (Additive.ofMul ⟨ClassGroup.mk F J, hJ⟩) =
      sPrincipalFixedToH1SUnits F K S (Additive.ofMul ⟨⟨sFractionalExtendedHom F K S J,
        mem_sPrincipalIdealsAbove_of_mk_eq_one F K (by
          rw [← sCapitulationHom_mk]
          exact hJ)⟩,
        (mem_fixedSubgroup_iff).mpr fun σ ↦
          Subtype.ext (smul_sFractionalExtendedHom F K S σ J)⟩) := by
  let kerEquiv := QuotientGroup.quotientKerEquivOfSurjective
    (sFractionalPreKerToKerCapitulation F K S)
    (sFractionalPreKerToKerCapitulation_surjective F K S)
  have hpre : kerEquiv (QuotientGroup.mk ⟨J, hJ⟩) = ⟨ClassGroup.mk F J, hJ⟩ := rfl
  have hsymm : kerEquiv.symm ⟨ClassGroup.mk F J, hJ⟩ = QuotientGroup.mk ⟨J, hJ⟩ :=
    kerEquiv.symm_apply_eq.mpr hpre.symm
  change Multiplicative.toAdd
      ((sPrincipalFixedQuotEquivH1SUnits F K S)
        ((sBrzQuotToSPrincipalQuot F K S) (kerEquiv.symm ⟨ClassGroup.mk F J, hJ⟩))) = _
  rw [hsymm]
  have hlift : sBrzQuotToSPrincipalQuot F K S (QuotientGroup.mk ⟨J, hJ⟩) =
      QuotientGroup.mk (sFractionalPreKerToSPrincipalFixed F K S ⟨J, hJ⟩) := by
    rw [sBrzQuotToSPrincipalQuot, QuotientGroup.lift_mk]
    rfl
  rw [hlift, sPrincipalFixedQuotEquivH1SUnits_mk, toAdd_ofAdd]
  rfl

/-- Theorem 2.11 and Remark 2.12 (`main.tex:468, 483`): injectivity of
$\mathrm{Ker}(\epsilon_{K/F,S}) \to H^1(G, U_{K,S})$. -/
theorem sBrzKerToH1SUnits_injective (S : Finset (Place F)) :
    Function.Injective (sBrzKerToH1SUnits F K S) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, hc⟩ hc0
  obtain ⟨J, rfl⟩ := classGroup_mk_surjective (R := ↥(sIntegers F S)) (K := F) c
  have hJ : sCapitulationHom F K S (ClassGroup.mk F J) = 1 := MonoidHom.mem_ker.mp hc
  rw [show (⟨ClassGroup.mk F J, hc⟩ : Additive ↥(sCapitulationHom F K S).ker) =
    Additive.ofMul ⟨ClassGroup.mk F J, hJ⟩ from rfl, sBrzKerToH1SUnits_mk] at hc0
  have hker := SetLike.ext_iff.mp (ker_sPrincipalFixedToH1SUnits F K S)
    (Additive.ofMul ⟨⟨sFractionalExtendedHom F K S J,
      mem_sPrincipalIdealsAbove_of_mk_eq_one F K (by
        rw [← sCapitulationHom_mk]
        exact hJ)⟩,
      (mem_fixedSubgroup_iff).mpr fun σ ↦
        Subtype.ext (smul_sFractionalExtendedHom F K S σ J)⟩)
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range] at hker
  obtain ⟨u, hu⟩ := hker.mp hc0
  have hu' : sFractionalExtendedHom F K S u.toMul.1 = sFractionalExtendedHom F K S J := by
    have h1 := congrArg (fun z : Additive
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ↦
      (z.toMul.1 : sFractionalIdealsAbove F K S)) hu
    simpa [coe_sPrincipalExtendedHomToFixed_apply] using h1
  have hJ_eq : u.toMul.1 = J := sFractionalExtendedHom_injective F K S hu'
  have hc1 : ClassGroup.mk F J = 1 := by
    rcases u.toMul.2 with ⟨x, hx⟩
    rw [← hJ_eq, ← hx]
    exact ClassGroup.mk_toPrincipalIdeal x
  exact congrArg Additive.ofMul (Subtype.ext hc1)

private noncomputable def sBrzH1SUnitsLift (S : Finset (Place F)) :
    (Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ⧸
        AddMonoidHom.range (sPrincipalExtendedHomToFixed F K S).toAdditive) →+
      ramifiedOutsideQuotient F K S :=
  QuotientAddGroup.lift (AddMonoidHom.range (sPrincipalExtendedHomToFixed F K S).toAdditive)
    ((sFractionalFixedToRamifiedQuot F K S).comp (sPrincipalFixedIncl F K S).toAdditive)
    (fun x hx ↦ by
      rcases hx with ⟨u, rfl⟩
      change sFractionalFixedToRamifiedQuot F K S
        (Additive.ofMul (sPrincipalFixedIncl F K S (sPrincipalExtendedHomToFixed F K S u.toMul))) =
          0
      rw [← AddMonoidHom.mem_ker, ker_sFractionalFixedToRamifiedQuot]
      refine ⟨u.toMul.1, Subtype.ext ?_⟩
      change (sFractionalExtendedHomToFixed F K S u.toMul.1).1 =
        (sPrincipalFixedIncl F K S (sPrincipalExtendedHomToFixed F K S u.toMul)).1
      rw [coe_sFractionalExtendedHomToFixed_apply, coe_sPrincipalFixedIncl_apply,
        coe_sPrincipalExtendedHomToFixed_apply])

/-- Canonical homomorphism
$H^1(G, U_{K,S}) \to^+ \bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
of Remark 2.12 (`S-BRZ`, `main.tex:483`). -/
noncomputable def sBrzH1SUnitsToRamifiedQuot (S : Finset (Place F)) :
    groupCohomology.H1 (sUnitsRepAbove F K S) →+ ramifiedOutsideQuotient F K S :=
  (sBrzH1SUnitsLift F K S).comp
    (sPrincipalFixedAddQuotEquivH1SUnits F K S).symm.toAddMonoidHom

@[simp]
theorem sBrzH1SUnitsToRamifiedQuot_sPrincipalFixedToH1SUnits (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) :
    sBrzH1SUnitsToRamifiedQuot F K S (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I)) =
      sFractionalFixedToRamifiedQuot F K S (Additive.ofMul (sPrincipalFixedIncl F K S I)) := by
  rw [sBrzH1SUnitsToRamifiedQuot, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have h_eq : (sPrincipalFixedAddQuotEquivH1SUnits F K S).symm
      (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I)) =
      QuotientAddGroup.mk (Additive.ofMul I) :=
    (sPrincipalFixedAddQuotEquivH1SUnits F K S).symm_apply_eq.mpr
      (sPrincipalFixedAddQuotEquivH1SUnits_mk F K S I).symm
  exact (congrArg (sBrzH1SUnitsLift F K S) h_eq).trans (QuotientAddGroup.lift_mk _ _ _)

/-- Remark 2.12 (`S-BRZ`, `main.tex:483`): exactness of
$\mathrm{Ker}(\epsilon_{K/F,S}) \to H^1(G, U_{K,S}) \to
\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$. -/
theorem exact_sBrzKerToH1SUnits_sBrzH1SUnitsToRamifiedQuot (S : Finset (Place F)) :
    Function.Exact (sBrzKerToH1SUnits F K S) (sBrzH1SUnitsToRamifiedQuot F K S) := by
  intro x
  obtain ⟨I, rfl⟩ := sPrincipalFixedToH1SUnits_surjective F K S x
  induction I using Additive.rec with
  | ofMul I =>
    rw [sBrzH1SUnitsToRamifiedQuot_sPrincipalFixedToH1SUnits]
    constructor
    · intro h0
      have hmem : sPrincipalFixedIncl F K S I ∈
          (sFractionalExtendedHomToFixed F K S).range := by
        have h := SetLike.ext_iff.mp (ker_sFractionalFixedToRamifiedQuot F K S)
          (Additive.ofMul (sPrincipalFixedIncl F K S I))
        exact h.mp h0
      obtain ⟨J, hJ⟩ := hmem
      have hJ_val : sFractionalExtendedHom F K S J = I.1.1 := by
        have h1 := congrArg (fun z :
            ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) ↦ z.1) hJ
        simpa [coe_sFractionalExtendedHomToFixed_apply, coe_sPrincipalFixedIncl_apply] using h1
      have hkerJ : sCapitulationHom F K S (ClassGroup.mk F J) = 1 := by
        rw [sCapitulationHom_mk, hJ_val]
        rcases I.1.2 with ⟨u, hu⟩
        rw [← hu]
        exact ClassGroup.mk_toPrincipalIdeal (R := ↥(sIntegersAbove F K S)) (K := K) u
      refine ⟨Additive.ofMul ⟨ClassGroup.mk F J, hkerJ⟩, ?_⟩
      rw [sBrzKerToH1SUnits_mk]
      congr 1
      apply congrArg Additive.ofMul
      exact Subtype.ext (Subtype.ext hJ_val)
    · rintro ⟨c, hc⟩
      obtain ⟨c₀, rfl⟩ := Additive.ofMul.surjective c
      obtain ⟨J, hJ⟩ := classGroup_mk_surjective (R := ↥(sIntegers F S)) (K := F) c₀.1
      have hJ' : sCapitulationHom F K S (ClassGroup.mk F J) = 1 := by
        rw [hJ]
        exact MonoidHom.mem_ker.mp c₀.2
      have hc₀_eq : c₀ = ⟨ClassGroup.mk F J, hJ'⟩ := Subtype.ext hJ.symm
      rw [hc₀_eq] at hc
      change sBrzKerToH1SUnits F K S (Additive.ofMul ⟨ClassGroup.mk F J, hJ'⟩) = _ at hc
      rw [sBrzKerToH1SUnits_mk] at hc
      have hdiff : Additive.ofMul I - Additive.ofMul ⟨⟨sFractionalExtendedHom F K S J,
            mem_sPrincipalIdealsAbove_of_mk_eq_one F K (by
              rw [← sCapitulationHom_mk]
              exact hJ')⟩,
            (mem_fixedSubgroup_iff).mpr fun σ ↦
              Subtype.ext (smul_sFractionalExtendedHom F K S σ J)⟩ ∈
          (sPrincipalFixedToH1SUnits F K S).ker := by
        rw [AddMonoidHom.mem_ker, map_sub, hc, sub_self]
      rw [ker_sPrincipalFixedToH1SUnits, AddMonoidHom.mem_range] at hdiff
      obtain ⟨u, hu⟩ := hdiff
      have hI_eq : I.1.1 = sFractionalExtendedHom F K S (J * u.toMul.1) := by
        have hsub : Additive.ofMul I =
            Additive.ofMul (sPrincipalExtendedHomToFixed F K S u.toMul) +
              Additive.ofMul ⟨⟨sFractionalExtendedHom F K S J, _⟩, _⟩ := eq_add_of_sub_eq hu.symm
        have hmul := congrArg (fun z : Additive
            ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ↦
          (z.toMul.1 : sFractionalIdealsAbove F K S)) hsub
        change I.1.1 = ((sPrincipalExtendedHomToFixed F K S u.toMul :
            sPrincipalIdealsAbove F K S) : sFractionalIdealsAbove F K S) *
            sFractionalExtendedHom F K S J at hmul
        rw [coe_sPrincipalExtendedHomToFixed_apply, ← map_mul, mul_comm] at hmul
        exact hmul
      have hmem : Additive.ofMul (sPrincipalFixedIncl F K S I) ∈
          (sFractionalFixedToRamifiedQuot F K S).ker := by
        rw [ker_sFractionalFixedToRamifiedQuot]
        exact ⟨J * u.toMul.1, Subtype.ext (by
          rw [coe_sFractionalExtendedHomToFixed_apply, toMul_ofMul,
            coe_sPrincipalFixedIncl_apply, hI_eq])⟩
      exact hmem

private noncomputable def sBrzQuotToOstrowski (S : Finset (Place F)) :
    (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) ⧸
        (sFractionalExtendedHomToFixed F K S).range) →*
      sOstrowskiQuotient F K S :=
  let toPolya :
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →*
        ↥(sRelPolyaGroup F K S) :=
    ((sRelPolyaGroupEquivTransgressive F K S).symm.toMonoidHom).comp
      (sFractionalFixedToTransgressive F K S)
  QuotientGroup.lift (sFractionalExtendedHomToFixed F K S).range
    ((QuotientGroup.mk' ((sCapitulationHom F K S).range.subgroupOf
      (sRelPolyaGroup F K S))).comp toPolya)
    (fun I hI ↦ by
      rcases hI with ⟨J, rfl⟩
      change QuotientGroup.mk (toPolya (sFractionalExtendedHomToFixed F K S J)) = 1
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      refine ⟨ClassGroup.mk F J, ?_⟩
      rw [sCapitulationHom_mk]
      have h1 : (toPolya (sFractionalExtendedHomToFixed F K S J)).1 =
          ClassGroup.mk K (sFractionalExtendedHom F K S J) := by
        change ((sRelPolyaGroupEquivTransgressive F K S).symm
          (sFractionalFixedToTransgressive F K S
            (sFractionalExtendedHomToFixed F K S J))).1 = _
        rw [← coe_sRelPolyaGroupEquivTransgressive_apply F K S
          ((sRelPolyaGroupEquivTransgressive F K S).symm _),
          MulEquiv.apply_symm_apply, coe_sFractionalFixedToTransgressive_apply,
          coe_sFractionalExtendedHomToFixed_apply]
      exact h1.symm)

/-- Canonical surjective homomorphism
$\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}
\to^+ \mathrm{Additive}(\mathrm{Ost}(K/F)_S)$ of Remark 2.12 (`S-BRZ`, `main.tex:483`). -/
noncomputable def sBrzRamifiedQuotToOstrowski (S : Finset (Place F)) :
    ramifiedOutsideQuotient F K S →+ Additive (sOstrowskiQuotient F K S) :=
  (MonoidHom.toAdditiveLeft (sBrzQuotToOstrowski F K S)).comp
    (cokerSFractionalExtendedHomAddEquiv F K S).symm.toAddMonoidHom

@[simp]
theorem sBrzRamifiedQuotToOstrowski_sFractionalFixedToRamifiedQuot (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :
    sBrzRamifiedQuotToOstrowski F K S (sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I)) =
      Additive.ofMul (QuotientGroup.mk
        ((sRelPolyaGroupEquivTransgressive F K S).symm
          (sFractionalFixedToTransgressive F K S I))) := by
  rw [← cokerSFractionalExtendedHomAddEquiv_mk F K S I, sBrzRamifiedQuotToOstrowski,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  change Additive.ofMul (sBrzQuotToOstrowski F K S (QuotientGroup.mk I)) = _
  rw [sBrzQuotToOstrowski, QuotientGroup.lift_mk]
  rfl

/-- Remark 2.12 (`S-BRZ`, `main.tex:483`): surjectivity of
$\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}
\to \mathrm{Ost}(K/F)_S$. -/
theorem sBrzRamifiedQuotToOstrowski_surjective (S : Finset (Place F)) :
    Function.Surjective (sBrzRamifiedQuotToOstrowski F K S) := by
  intro q
  obtain ⟨q₀, rfl⟩ := Additive.ofMul.surjective q
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q₀
  obtain ⟨I, hI⟩ := sFractionalFixedToTransgressive_surjective F K S
    (sRelPolyaGroupEquivTransgressive F K S c)
  refine ⟨sFractionalFixedToRamifiedQuot F K S (Additive.ofMul I), ?_⟩
  rw [sBrzRamifiedQuotToOstrowski_sFractionalFixedToRamifiedQuot, hI,
    MulEquiv.symm_apply_apply]

/-- Remark 2.12 (`S-BRZ`, `main.tex:483`): exactness of
$H^1(G, U_{K,S}) \to
\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}
\to \mathrm{Ost}(K/F)_S$. -/
theorem exact_sBrzH1SUnitsToRamifiedQuot_sBrzRamifiedQuotToOstrowski (S : Finset (Place F)) :
    Function.Exact (sBrzH1SUnitsToRamifiedQuot F K S) (sBrzRamifiedQuotToOstrowski F K S) := by
  intro y
  obtain ⟨I₀, hI₀⟩ := sFractionalFixedToRamifiedQuot_surjective F K S y
  rw [← hI₀]
  induction I₀ using Additive.rec with
  | ofMul I =>
    rw [sBrzRamifiedQuotToOstrowski_sFractionalFixedToRamifiedQuot]
    constructor
    · intro h0
      have h0' : QuotientGroup.mk ((sRelPolyaGroupEquivTransgressive F K S).symm
          (sFractionalFixedToTransgressive F K S I)) = (1 : sOstrowskiQuotient F K S) :=
        congrArg Additive.toMul h0
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h0'
      rcases h0' with ⟨c₀, hc₀⟩
      obtain ⟨J, rfl⟩ := classGroup_mk_surjective (R := ↥(sIntegers F S)) (K := F) c₀
      have hI_cls : ClassGroup.mk K I.1 = ClassGroup.mk K (sFractionalExtendedHom F K S J) := by
        have hval := coe_sRelPolyaGroupEquivTransgressive_apply F K S
          ((sRelPolyaGroupEquivTransgressive F K S).symm
            (sFractionalFixedToTransgressive F K S I))
        rw [MulEquiv.apply_symm_apply, coe_sFractionalFixedToTransgressive_apply] at hval
        rw [hval, ← hc₀, sCapitulationHom_mk]
      let I' : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) :=
        I * (sFractionalExtendedHomToFixed F K S J)⁻¹
      have hI'_ker : I' ∈ (sFractionalFixedToTransgressive F K S).ker := by
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change (sFractionalFixedToTransgressive F K S I' :
            ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) = 1
        rw [Subtype.ext_iff, coe_sFractionalFixedToTransgressive_apply]
        have hI'_val : I'.1 = I.1 * (sFractionalExtendedHom F K S J)⁻¹ := by
          change (I * (sFractionalExtendedHomToFixed F K S J)⁻¹).1 = _
          rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_sFractionalExtendedHomToFixed_apply]
        rw [hI'_val, map_mul, map_inv, hI_cls, mul_inv_cancel, OneMemClass.coe_one]
      rw [ker_sFractionalFixedToTransgressive] at hI'_ker
      obtain ⟨P₀, hP₀⟩ := hI'_ker
      refine ⟨sPrincipalFixedToH1SUnits F K S (Additive.ofMul P₀), ?_⟩
      rw [sBrzH1SUnitsToRamifiedQuot_sPrincipalFixedToH1SUnits, hP₀]
      have hJ_ker : Additive.ofMul (sFractionalExtendedHomToFixed F K S J) ∈
          (sFractionalFixedToRamifiedQuot F K S).ker := by
        rw [ker_sFractionalFixedToRamifiedQuot]
        exact ⟨J, rfl⟩
      have hI'_eq : Additive.ofMul I' =
          Additive.ofMul I - Additive.ofMul (sFractionalExtendedHomToFixed F K S J) := rfl
      rw [hI'_eq, map_sub, AddMonoidHom.mem_ker.mp hJ_ker, sub_zero]
    · rintro ⟨x, hx⟩
      obtain ⟨P₀, rfl⟩ := sPrincipalFixedToH1SUnits_surjective F K S x
      induction P₀ using Additive.rec with
      | ofMul P₀ =>
        rw [sBrzH1SUnitsToRamifiedQuot_sPrincipalFixedToH1SUnits] at hx
        have hdiff : Additive.ofMul I - Additive.ofMul (sPrincipalFixedIncl F K S P₀) ∈
            (sFractionalFixedToRamifiedQuot F K S).ker := by
          rw [AddMonoidHom.mem_ker, map_sub, hx, sub_self]
        rw [ker_sFractionalFixedToRamifiedQuot] at hdiff
        obtain ⟨J, hJ⟩ := hdiff
        have hI_eq : I = sFractionalExtendedHomToFixed F K S J *
            sPrincipalFixedIncl F K S P₀ := by
          have hmul : I * (sPrincipalFixedIncl F K S P₀)⁻¹ =
              sFractionalExtendedHomToFixed F K S J := congrArg Additive.toMul hJ.symm
          exact eq_mul_of_mul_inv_eq hmul
        change Additive.ofMul (QuotientGroup.mk _) = 0
        congr 1
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        refine ⟨ClassGroup.mk F J, ?_⟩
        rw [sCapitulationHom_mk]
        have h1 : ((sRelPolyaGroupEquivTransgressive F K S).symm
            (sFractionalFixedToTransgressive F K S I)).1 = ClassGroup.mk K I.1 := by
          rw [← coe_sRelPolyaGroupEquivTransgressive_apply F K S, MulEquiv.apply_symm_apply,
            coe_sFractionalFixedToTransgressive_apply]
        rw [h1, hI_eq]
        have hI_val : (sFractionalExtendedHomToFixed F K S J *
            sPrincipalFixedIncl F K S P₀).1 =
            sFractionalExtendedHom F K S J * P₀.1.1 := by
          change (sFractionalExtendedHomToFixed F K S J).1 *
            (sPrincipalFixedIncl F K S P₀).1 = _
          rw [coe_sFractionalExtendedHomToFixed_apply, coe_sPrincipalFixedIncl_apply]
        rw [hI_val, map_mul]
        rcases P₀.1.2 with ⟨u, hu⟩
        rw [← hu, ClassGroup.mk_toPrincipalIdeal, mul_one]

/-- Direct sum $\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} H^1(G_{\mathfrak{P}},
U_{K_{\mathfrak{P}}})$ in Avilés's local exact sequence (Theorem 2.11, `main.tex:468`). -/
abbrev localUnitsH1DirectSum (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :=
  ⨁ (p : {p : HeightOneSpectrum (𝓞 F) //
    p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S}),
    groupCohomology.H1 (localUnitsRep F K p.1 (P p).1)

/-- Canonical isomorphism
$\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})
\simeq^+ \bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
via Lemma 2.10 (`main.tex:439-451`). -/
noncomputable def localUnitsH1DirectSumEquivRamifiedQuot (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    localUnitsH1DirectSum F K S P ≃+ ramifiedOutsideQuotient F K S :=
  let _ := Classical.decEq {p : HeightOneSpectrum (𝓞 F) //
    p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S}
  let toFun : localUnitsH1DirectSum F K S P →+ ramifiedOutsideQuotient F K S :=
    DirectSum.toAddMonoid fun p ↦
      (DirectSum.of (fun q : {q : HeightOneSpectrum (𝓞 F) //
          q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} ↦
        ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))) p).comp
        (let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
        (localUnitH1EquivZMod F K p.1 (P p).1).toAddMonoidHom)
  let invFun : ramifiedOutsideQuotient F K S →+ localUnitsH1DirectSum F K S P :=
    DirectSum.toAddMonoid fun p ↦
      (DirectSum.of (fun q : {q : HeightOneSpectrum (𝓞 F) //
          q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} ↦
        groupCohomology.H1 (localUnitsRep F K q.1 (P q).1)) p).comp
        (let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
        (localUnitH1EquivZMod F K p.1 (P p).1).symm.toAddMonoidHom)
  { toFun with
    invFun := invFun
    left_inv := fun x ↦ by
      classical
      change invFun (toFun x) = x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of p v =>
        let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
        simp only [toFun, invFun, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂]
    right_inv := fun y ↦ by
      classical
      change toFun (invFun y) = y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of p v =>
        let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
        simp only [toFun, invFun, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂] }

private theorem localUnitsH1DirectSumEquivRamifiedQuot_of (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal})
    (q : {q : HeightOneSpectrum (𝓞 F) //
        q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S})
    (v : groupCohomology.H1 (localUnitsRep F K q.1 (P q).1)) :
    let _ := Classical.decEq {r : HeightOneSpectrum (𝓞 F) //
      r ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl r ∉ S}
    localUnitsH1DirectSumEquivRamifiedQuot F K S P (DirectSum.of _ q v) =
      DirectSum.of (fun r : {r : HeightOneSpectrum (𝓞 F) //
          r ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl r ∉ S} ↦
        ZMod (r.1.asIdeal.ramificationIdxIn (𝓞 K))) q
        (let _ : (P q).1.asIdeal.LiesOver q.1.asIdeal := (P q).2
        localUnitH1EquivZMod F K q.1 (P q).1 v) := by
  let _ := Classical.decEq {r : HeightOneSpectrum (𝓞 F) //
    r ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl r ∉ S}
  change (DirectSum.toAddMonoid (fun p ↦
    (DirectSum.of (fun q : {q : HeightOneSpectrum (𝓞 F) //
        q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} ↦
      ZMod (q.1.asIdeal.ramificationIdxIn (𝓞 K))) p).comp
      (let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
      (localUnitH1EquivZMod F K p.1 (P p).1).toAddMonoidHom))) (DirectSum.of _ q v) = _
  rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- The localization homomorphism $\lambda : H^1(G, U_{K,S}) \to^+
\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$
of Theorem 2.11 (`main.tex:468`). -/
noncomputable def sBrzH1SUnitsToLocalH1 (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    groupCohomology.H1 (sUnitsRepAbove F K S) →+ localUnitsH1DirectSum F K S P :=
  let _ := Classical.decEq {q : HeightOneSpectrum (𝓞 F) //
    q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S}
  let _ := Classical.decPred fun p : HeightOneSpectrum (𝓞 F) ↦ Sum.inl p ∉ S
  ∑ p ∈ (TauCeti.NumberField.ramifiedSupport F K).attach,
    if hp : Sum.inl p.1 ∉ S then
      let p' : {q : HeightOneSpectrum (𝓞 F) //
          q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} := ⟨p.1, p.2, hp⟩
      (DirectSum.of (fun q : {q : HeightOneSpectrum (𝓞 F) //
          q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S} ↦
        groupCohomology.H1 (localUnitsRep F K q.1 (P q).1)) p').comp
        (let _ : (P p').1.asIdeal.LiesOver p'.1.asIdeal := (P p').2
        sUnitsH1ToLocalUnitH1 F K S p'.1 hp (P p').1)
    else 0

theorem localUnitsH1DirectSumEquivRamifiedQuot_comp_sBrzH1SUnitsToLocalH1 (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    (localUnitsH1DirectSumEquivRamifiedQuot F K S P).toAddMonoidHom.comp
        (sBrzH1SUnitsToLocalH1 F K S P) =
      sBrzH1SUnitsToRamifiedQuot F K S := by
  let _ := Classical.decEq {q : HeightOneSpectrum (𝓞 F) //
    q ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl q ∉ S}
  let _ := Classical.decPred fun p : HeightOneSpectrum (𝓞 F) ↦ Sum.inl p ∉ S
  let _ := Classical.decEq {x // x ∈ TauCeti.NumberField.ramifiedSupport F K}
  ext x p
  obtain ⟨I, rfl⟩ := sPrincipalFixedToH1SUnits_surjective F K S x
  induction I using Additive.rec with
  | ofMul I =>
    let _ : (P p).1.asIdeal.LiesOver p.1.asIdeal := (P p).2
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      sBrzH1SUnitsToRamifiedQuot_sPrincipalFixedToH1SUnits,
      sFractionalFixedToRamifiedQuot_apply]
    have hlhs : localUnitsH1DirectSumEquivRamifiedQuot F K S P
        (sBrzH1SUnitsToLocalH1 F K S P (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I))) p =
        (localUnitH1EquivZMod F K p.1 (P p).1)
          (sUnitsH1ToLocalUnitH1 F K S p.1 p.2.2 (P p).1
            (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I))) := by
      dsimp only [sBrzH1SUnitsToLocalH1]
      rw [AddMonoidHom.finsetSum_apply, map_sum, DirectSum.sum_apply]
      let q₀ : {x // x ∈ TauCeti.NumberField.ramifiedSupport F K} := ⟨p.1, p.2.1⟩
      rw [Finset.sum_eq_single q₀]
      · simp only [q₀, dite_eq_left p.2.2, AddMonoidHom.comp_apply]
        rw [localUnitsH1DirectSumEquivRamifiedQuot_of, DirectSum.of_eq_same]
      · intro q _ hqp
        by_cases hqS : Sum.inl q.1 ∉ S
        · rw [dite_eq_left hqS, AddMonoidHom.comp_apply]
          have hne : (⟨q.1, q.2, hqS⟩ : {r : HeightOneSpectrum (𝓞 F) //
              r ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl r ∉ S}) ≠ p := by
            intro h
            apply hqp
            exact Subtype.ext (congrArg (fun z : {r : HeightOneSpectrum (𝓞 F) //
              r ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl r ∉ S} ↦ z.1) h)
          rw [localUnitsH1DirectSumEquivRamifiedQuot_of]
          exact DirectSum.of_eq_of_ne _ p _ (Ne.symm hne)
        · rw [dite_eq_right hqS, AddMonoidHom.zero_apply, map_zero, DirectSum.zero_apply]
      · intro hq₀
        exact absurd (Finset.mem_attach _ q₀) hq₀
    rw [hlhs, localUnitH1EquivZMod_sUnitsH1ToLocalUnitH1_sPrincipalFixedToH1SUnits]
    let Q := IsDedekindDomain.integerPrimeOverOfNotMem K
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))))
      (notMem_primesAbove_of_liesOver F K S p.1 p.2.2 (P p).1)
    have hQ : (IsDedekindDomain.integerPrimeUnder K
        (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) Q).under (𝓞 F) = p.1 := by
      rw [IsDedekindDomain.integerPrimeUnder_integerPrimeOverOfNotMem]
      exact (HeightOneSpectrum.under_eq_iff_liesOver).mpr (P p).2
    rw [← coe_sPrincipalFixedIncl_apply F K S I,
      ← sFractionalFixedBasisEquiv_symm_apply F K S (sPrincipalFixedIncl F K S I)
      ⟨p.1, p.2.2⟩ hQ]

/-- Connecting homomorphism
$\bigoplus_{\mathfrak{p} \in R_{K/F} \setminus S} H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})
\to^+ \mathrm{Additive}(\mathrm{Ost}(K/F)_S)$
of Theorem 2.11 (`main.tex:468`). -/
noncomputable def sBrzLocalH1ToOstrowski (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    localUnitsH1DirectSum F K S P →+ Additive (sOstrowskiQuotient F K S) :=
  (sBrzRamifiedQuotToOstrowski F K S).comp
    (localUnitsH1DirectSumEquivRamifiedQuot F K S P).toAddMonoidHom

/-- Theorem 2.11 (`main.tex:464-472`): surjectivity onto $\mathrm{Ost}(K/F)_S$. -/
theorem sBrzLocalH1ToOstrowski_surjective (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    Function.Surjective (sBrzLocalH1ToOstrowski F K S P) :=
  (sBrzRamifiedQuotToOstrowski_surjective F K S).comp
    (localUnitsH1DirectSumEquivRamifiedQuot F K S P).surjective

/-- Theorem 2.11 (`main.tex:464-472`): exactness at $H^1(G, U_{K,S})$ in Avilés's sequence. -/
theorem exact_sBrzKerToH1SUnits_sBrzH1SUnitsToLocalH1 (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    Function.Exact (sBrzKerToH1SUnits F K S) (sBrzH1SUnitsToLocalH1 F K S P) := by
  intro x
  have h1 : sBrzH1SUnitsToLocalH1 F K S P x = 0 ↔
      sBrzH1SUnitsToRamifiedQuot F K S x = 0 := by
    rw [← localUnitsH1DirectSumEquivRamifiedQuot_comp_sBrzH1SUnitsToLocalH1 F K S P,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff _
      (localUnitsH1DirectSumEquivRamifiedQuot F K S P).injective]
  rw [h1]
  exact exact_sBrzKerToH1SUnits_sBrzH1SUnitsToRamifiedQuot F K S x

/-- Theorem 2.11 (`main.tex:464-472`): exactness at the local-$H^1$ term in Avilés's sequence. -/
theorem exact_sBrzH1SUnitsToLocalH1_sBrzLocalH1ToOstrowski (S : Finset (Place F))
    (P : ∀ p : {p : HeightOneSpectrum (𝓞 F) //
        p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S},
      {Q : HeightOneSpectrum (𝓞 K) // Q.asIdeal.LiesOver p.1.asIdeal}) :
    Function.Exact (sBrzH1SUnitsToLocalH1 F K S P) (sBrzLocalH1ToOstrowski F K S P) := by
  intro z
  let e := localUnitsH1DirectSumEquivRamifiedQuot F K S P
  have hz : sBrzLocalH1ToOstrowski F K S P z = sBrzRamifiedQuotToOstrowski F K S (e z) := rfl
  rw [hz, exact_sBrzH1SUnitsToRamifiedQuot_sBrzRamifiedQuotToOstrowski F K S]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, e.injective ?_⟩
    rw [← localUnitsH1DirectSumEquivRamifiedQuot_comp_sBrzH1SUnitsToLocalH1 F K S P] at hx
    exact hx
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [← localUnitsH1DirectSumEquivRamifiedQuot_comp_sBrzH1SUnitsToLocalH1 F K S P]
    rfl

private noncomputable def sUnitsAboveArchimedeanEquivLocal :
    ↥(sUnitsAbove F K (archimedeanPlaces F)) ≃* (𝓞 K)ˣ :=
  (MulEquiv.subgroupCongr (by
    rw [sUnitsAbove_def, finitePlaces_archimedeanPlaces, Finset.coe_empty,
      HeightOneSpectrum.primesAbove_empty])).trans (Set.unitEmptyEquivUnits K)

private noncomputable def sUnitsRepArchimedeanIso :
    sUnitsRepAbove F K (archimedeanPlaces F) ≅ Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ :=
  let e := sUnitsAboveArchimedeanEquivLocal F K
  have heq : ∀ (σ : K ≃ₐ[F] K) (y : ↥(sUnitsAbove F K (archimedeanPlaces F))),
      e (σ • y) = σ • e y := fun σ y ↦ by
    apply Units.ext
    apply (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    have hcoe : ∀ z : ↥(sUnitsAbove F K (archimedeanPlaces F)),
        algebraMap (𝓞 K) K (e z : 𝓞 K) = ((z : Kˣ) : K) := fun z ↦ by
      change algebraMap (𝓞 K) K
        ((Set.unitEmptyEquivUnits K ⟨z.1, _⟩ : (𝓞 K)ˣ) : 𝓞 K) = ((z : Kˣ) : K)
      exact Set.algebraMap_unitEmptyEquivUnits_apply K ⟨z.1, _⟩
    have hsm : algebraMap (𝓞 K) K (((σ • e y : (𝓞 K)ˣ) : 𝓞 K)) = σ (algebraMap (𝓞 K) K (e y)) :=
      rfl
    rw [hcoe, hsm, hcoe]
    change (((σ • y : ↥(sUnitsAbove F K (archimedeanPlaces F))) : Kˣ) : K) = σ ((y : Kˣ) : K)
    rw [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove, AlgEquiv.smul_units_def]
    rfl
  let f : sUnitsRepAbove F K (archimedeanPlaces F) ⟶
      Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      e.toAdditiveLeft.toAddMonoidHom.toIntLinearMap fun σ x ↦
        congrArg Additive.ofMul (heq σ x.toMul)
  let g : Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ ⟶
      sUnitsRepAbove F K (archimedeanPlaces F) :=
    Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      e.symm.toAdditiveLeft.toAddMonoidHom.toIntLinearMap fun σ y ↦ by
        refine Additive.toMul.injective (e.injective ?_)
        change e (e.symm (σ • y.toMul)) = e (σ • e.symm y.toMul)
        rw [e.apply_symm_apply, heq, e.apply_symm_apply]
  ⟨f, g,
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
      Additive.toMul.injective (e.symm_apply_apply (Additive.toMul x)))),
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun y ↦
      Additive.toMul.injective (e.apply_symm_apply (Additive.toMul y))))⟩

private noncomputable def h1SUnitsArchimedeanEquiv :
    groupCohomology.H1 (sUnitsRepAbove F K (archimedeanPlaces F)) ≃+
      groupCohomology.H1 (Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ) :=
  moduleIsoToAddEquiv ((groupCohomology.functor ℤ (K ≃ₐ[F] K) 1).mapIso
    (sUnitsRepArchimedeanIso F K))

private noncomputable def kerSCapitulationArchimedeanEquiv :
    ↥(capitulationMap F K).ker ≃* ↥(sCapitulationHom F K (archimedeanPlaces F)).ker :=
  let extF := ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F))
  let ψ : ClassGroup (𝓞 F) ≃* sClassGroup F (archimedeanPlaces F) :=
    (sClassGroupArchimedeanEquivLocal F).symm
  { toFun := fun c ↦ ⟨ψ c.1, by
      have h1 : sCapitulationHom F K (archimedeanPlaces F) (ψ c.1) =
          (sClassGroupAboveArchimedeanEquivLocal F K).symm (capitulationMap F K c.1) := by
        have h := congrArg (fun f ↦ f c.1)
          (sCapitulationHom_comp_extendedHom F K (archimedeanPlaces F))
        simp only [MonoidHom.comp_apply] at h
        have hψ : ψ c.1 = extF c.1 := by
          apply (sClassGroupArchimedeanEquivLocal F).injective
          rw [MulEquiv.apply_symm_apply, sClassGroupArchimedeanEquivLocal_extendedHom]
        rw [hψ, h]
        apply (sClassGroupAboveArchimedeanEquivLocal F K).injective
        rw [MulEquiv.apply_symm_apply, sClassGroupAboveArchimedeanEquivLocal_extendedHom]
      rw [MonoidHom.mem_ker, h1, MonoidHom.mem_ker.mp c.2, map_one]⟩
    invFun := fun d ↦ ⟨sClassGroupArchimedeanEquivLocal F d.1, by
      have h1 : capitulationMap F K (sClassGroupArchimedeanEquivLocal F d.1) =
          sClassGroupAboveArchimedeanEquivLocal F K
            (sCapitulationHom F K (archimedeanPlaces F) d.1) := by
        obtain ⟨c, hc⟩ := IsDedekindDomain.integer_extendedHom_surjective F _ d.1
        have h := congrArg (fun f ↦ f c)
          (sCapitulationHom_comp_extendedHom F K (archimedeanPlaces F))
        simp only [MonoidHom.comp_apply] at h
        rw [← hc, sClassGroupArchimedeanEquivLocal_extendedHom, h,
          sClassGroupAboveArchimedeanEquivLocal_extendedHom]
      rw [MonoidHom.mem_ker, h1, MonoidHom.mem_ker.mp d.2, map_one]⟩
    left_inv := fun c ↦ Subtype.ext ((sClassGroupArchimedeanEquivLocal F).apply_symm_apply c.1)
    right_inv := fun d ↦ Subtype.ext ((sClassGroupArchimedeanEquivLocal F).symm_apply_apply d.1)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }

/-- Classical BRZ embedding $\mathrm{Additive}(\mathrm{Ker}(\epsilon_{K/F})) \to^+ H^1(G, U_K)$
(Theorem 1.4, `main.tex:140`). -/
noncomputable def brzKerToH1Units :
    Additive ↥(capitulationMap F K).ker →+
      groupCohomology.H1 (Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ) :=
  ((h1SUnitsArchimedeanEquiv F K).toAddMonoidHom.comp
    (sBrzKerToH1SUnits F K (archimedeanPlaces F))).comp
    (MulEquiv.toAdditive (kerSCapitulationArchimedeanEquiv F K)).toAddMonoidHom

/-- Theorem 1.4 (`BRZ`, `main.tex:136-143`): injectivity of
$\mathrm{Ker}(\epsilon_{K/F}) \to H^1(G, U_K)$. -/
theorem brzKerToH1Units_injective : Function.Injective (brzKerToH1Units F K) :=
  (h1SUnitsArchimedeanEquiv F K).injective.comp
    ((sBrzKerToH1SUnits_injective F K (archimedeanPlaces F)).comp
      (MulEquiv.toAdditive (kerSCapitulationArchimedeanEquiv F K)).injective)

/-- Classical BRZ map $H^1(G, U_K) \to^+ \bigoplus_{\mathfrak{p} \in \mathbb{P}_F}
\mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$ (Theorem 1.4, `main.tex:140`). -/
noncomputable def brzH1UnitsToAllPrimesQuot :
    groupCohomology.H1 (Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (𝓞 K)ˣ) →+ allPrimesQuotient F K :=
  (ramifiedOutsideQuotientArchimedeanEquiv F K).toAddMonoidHom.comp
    ((sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F)).comp
      (h1SUnitsArchimedeanEquiv F K).symm.toAddMonoidHom)

/-- Classical BRZ quotient map landing in
$\mathrm{Additive}(\mathrm{Po}(K/F) / \epsilon_{K/F}(\mathrm{Cl}(F)))$. -/
noncomputable def brzAllPrimesQuotToRelPolyaQuot :
    allPrimesQuotient F K →+
      Additive (↥(relPolyaGroup F K) ⧸ (capitulationMapPrime F K).range) :=
  ((MulEquiv.toAdditive (ostrowskiQuotientEquivCokerPrime F K)).toAddMonoidHom.comp
    (MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K)).toAddMonoidHom).comp
    ((sBrzRamifiedQuotToOstrowski F K (archimedeanPlaces F)).comp
      (ramifiedOutsideQuotientArchimedeanEquiv F K).symm.toAddMonoidHom)

/-- Remark 1.6 (`main.tex:205-211`): classical BRZ map landing in
$\mathrm{Additive}(\mathrm{Ost}(K/F))$. -/
noncomputable def brzAllPrimesQuotToOstrowski :
    allPrimesQuotient F K →+ Additive (ostrowskiQuotient F K) :=
  (MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K)).toAddMonoidHom.comp
    ((sBrzRamifiedQuotToOstrowski F K (archimedeanPlaces F)).comp
      (ramifiedOutsideQuotientArchimedeanEquiv F K).symm.toAddMonoidHom)

/-- Theorem 1.4 (`BRZ`, `main.tex:136-143`): surjectivity onto
$\mathrm{Po}(K/F) / \epsilon_{K/F}(\mathrm{Cl}(F))$. -/
theorem brzAllPrimesQuotToRelPolyaQuot_surjective :
    Function.Surjective (brzAllPrimesQuotToRelPolyaQuot F K) :=
  ((MulEquiv.toAdditive (ostrowskiQuotientEquivCokerPrime F K)).surjective.comp
    (MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K)).surjective).comp
    ((sBrzRamifiedQuotToOstrowski_surjective F K (archimedeanPlaces F)).comp
      (ramifiedOutsideQuotientArchimedeanEquiv F K).symm.surjective)

/-- Remark 1.6 (`main.tex:205-211`): surjectivity onto $\mathrm{Ost}(K/F)$. -/
theorem brzAllPrimesQuotToOstrowski_surjective :
    Function.Surjective (brzAllPrimesQuotToOstrowski F K) :=
  (MulEquiv.toAdditive (sOstrowskiQuotientArchimedeanEquiv F K)).surjective.comp
    ((sBrzRamifiedQuotToOstrowski_surjective F K (archimedeanPlaces F)).comp
      (ramifiedOutsideQuotientArchimedeanEquiv F K).symm.surjective)

/-- Theorem 1.4 (`BRZ`, `main.tex:136-143`): exactness at $H^1(G, U_K)$. -/
theorem exact_brzKerToH1Units_brzH1UnitsToAllPrimesQuot :
    Function.Exact (brzKerToH1Units F K) (brzH1UnitsToAllPrimesQuot F K) := by
  intro x
  let e1 := h1SUnitsArchimedeanEquiv F K
  let e2 := ramifiedOutsideQuotientArchimedeanEquiv F K
  let e0 := MulEquiv.toAdditive (kerSCapitulationArchimedeanEquiv F K)
  have h1 : brzH1UnitsToAllPrimesQuot F K x = 0 ↔
      sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F) (e1.symm x) = 0 :=
    map_eq_zero_iff e2 e2.injective
  rw [h1, exact_sBrzKerToH1SUnits_sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e0.symm c, ?_⟩
    change e1 (sBrzKerToH1SUnits F K (archimedeanPlaces F) (e0 (e0.symm c))) = x
    rw [e0.apply_symm_apply, hc, e1.apply_symm_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨e0 c, ?_⟩
    change sBrzKerToH1SUnits F K (archimedeanPlaces F) (e0 c) =
      e1.symm (e1 (sBrzKerToH1SUnits F K (archimedeanPlaces F) (e0 c)))
    rw [e1.symm_apply_apply]

/-- Theorem 1.4 (`BRZ`, `main.tex:136-143`): exactness at
$\bigoplus_{\mathfrak{p} \in \mathbb{P}_F} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
with target $\mathrm{Po}(K/F) / \epsilon_{K/F}(\mathrm{Cl}(F))$. -/
theorem exact_brzH1UnitsToAllPrimesQuot_brzAllPrimesQuotToRelPolyaQuot :
    Function.Exact (brzH1UnitsToAllPrimesQuot F K) (brzAllPrimesQuotToRelPolyaQuot F K) := by
  intro z
  let e1 := h1SUnitsArchimedeanEquiv F K
  let e2 := ramifiedOutsideQuotientArchimedeanEquiv F K
  let e3 := MulEquiv.toAdditive
    ((sOstrowskiQuotientArchimedeanEquiv F K).trans (ostrowskiQuotientEquivCokerPrime F K))
  have h1 : brzAllPrimesQuotToRelPolyaQuot F K z = 0 ↔
      sBrzRamifiedQuotToOstrowski F K (archimedeanPlaces F) (e2.symm z) = 0 := by
    change e3 (sBrzRamifiedQuotToOstrowski F K (archimedeanPlaces F) (e2.symm z)) = 0 ↔ _
    exact map_eq_zero_iff e3 e3.injective
  rw [h1, exact_sBrzH1SUnitsToRamifiedQuot_sBrzRamifiedQuotToOstrowski F K (archimedeanPlaces F)]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e1 x, ?_⟩
    change e2 (sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F) (e1.symm (e1 x))) = z
    rw [e1.symm_apply_apply, hx, e2.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨e1.symm x, ?_⟩
    change sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F) (e1.symm x) =
      e2.symm (e2 (sBrzH1SUnitsToRamifiedQuot F K (archimedeanPlaces F) (e1.symm x)))
    rw [e2.symm_apply_apply]

/-- Remark 1.6 (`main.tex:205-211`): exactness at
$\bigoplus_{\mathfrak{p} \in \mathbb{P}_F} \mathbb{Z}/e_{\mathfrak{p}}(K/F)\mathbb{Z}$
with target $\mathrm{Ost}(K/F)$. -/
theorem exact_brzH1UnitsToAllPrimesQuot_brzAllPrimesQuotToOstrowski :
    Function.Exact (brzH1UnitsToAllPrimesQuot F K) (brzAllPrimesQuotToOstrowski F K) := by
  intro z
  let e3 := MulEquiv.toAdditive (ostrowskiQuotientEquivCokerPrime F K)
  have h1 : brzAllPrimesQuotToOstrowski F K z = 0 ↔
      brzAllPrimesQuotToRelPolyaQuot F K z = 0 := by
    change _ ↔ e3 (brzAllPrimesQuotToOstrowski F K z) = 0
    exact (map_eq_zero_iff e3 e3.injective).symm
  rw [h1]
  exact exact_brzH1UnitsToAllPrimesQuot_brzAllPrimesQuotToRelPolyaQuot F K z

end SBrzAndBrz

end Papers.arxiv_2312_09362
