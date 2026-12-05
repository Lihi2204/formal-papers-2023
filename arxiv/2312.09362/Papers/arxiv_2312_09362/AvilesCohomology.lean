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
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Galois Cohomology of $S$-Arithmetic Modules (Proposition 2.1 and Remark 2.2)

This module formalizes the global Galois cohomological framework from Section 2 of Ehsan Shahoseini
and Abbas Maarefparvar, *"The $S$-relative P\'olya groups and $S$-Ostrowski quotients of number
fields"* (`arXiv:2312.09362v1`), following González-Avilés:

* Galois module representations `sUnitsRepAbove`, `fieldUnitsRep`, `sPrincipalIdealsRep`,
  `sFractionalIdealsRep`, and `sClassGroupRep`.
* The two short exact sequences `0 → U_{K,S} → Kˣ → P(K)_S → 0` (`sUnitsPrincipalShortComplex`)
  and `0 → P(K)_S → I(K)_S → Cl(K)_S → 0` (`sPrincipalClassShortComplex`).
* Vanishing of $H^1(G, I(K)_S)$ (`instSubsingletonH1SFractionalIdealsRep`).
* Proposition 2.1 (`main.tex:286-295`) and Remark 2.2 (`main.tex:298-304`): the transgression map
  `sTransgressionMap`, the transgressive ambiguous subgroup `sTransgressiveAmbiguousSubgroup`, the
  three exact sequences (2.2), (2.3), (2.4), and the connecting isomorphism
  $(P(K)_S)^G / P(F)_S \simeq H^1(G, U_{K,S})$ (`sPrincipalFixedQuotEquivH1SUnits`) together
  with its explicit 1-cocycle representative (`sPrincipalFixedToH1SUnits_eq_H1π`).

See `LocalUnitsCohomology.lean` for Lemma 2.10 and the global-to-local compatibility.
-/

public section

namespace Papers.arxiv_2312_09362

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped Papers.arxiv_2312_09362 Pointwise nonZeroDivisors

private def addToMulHom {M A : Type*} [Group M] [AddGroup A] (f : Additive M →+ A) :
    M →* Multiplicative A where
  toFun x := Multiplicative.ofAdd (f (Additive.ofMul x))
  map_one' := by simp
  map_mul' x y := by simp [ofMul_mul, map_add, ofAdd_add]

private def moduleIsoToAddEquiv {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_add' := map_add e.hom.hom

/-! ### 1. Galois Module Representations -/

section Representations

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- The $S$-units $U_{K,S}$ of $K$ above $S$ as an integral $\mathrm{Aut}(K/F)$-representation. -/
noncomputable abbrev sUnitsRepAbove (S : Finset (Place F)) : Rep ℤ (K ≃ₐ[F] K) :=
  TauCeti.ClassFieldTheory.sUnitsRep K (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))

/-- The multiplicative group $K^\times$ as an integral $\mathrm{Aut}(K/F)$-representation. -/
noncomputable abbrev fieldUnitsRep : Rep ℤ (K ≃ₐ[F] K) := Rep.ofMulDistribMulAction (K ≃ₐ[F] K) Kˣ

/-- The principal $S$-fractional ideals $P(K)_S$ as an integral
$\mathrm{Aut}(K/F)$-representation. -/
noncomputable abbrev sPrincipalIdealsRep (S : Finset (Place F)) : Rep ℤ (K ≃ₐ[F] K) :=
  Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S)

/-- The invertible $S$-fractional ideals $I(K)_S$ as an integral
$\mathrm{Aut}(K/F)$-representation. -/
noncomputable abbrev sFractionalIdealsRep (S : Finset (Place F)) : Rep ℤ (K ≃ₐ[F] K) :=
  Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (sFractionalIdealsAbove F K S)

/-- The $S$-ideal class group $\mathrm{Cl}(K)_S$ as an integral
$\mathrm{Aut}(K/F)$-representation. -/
noncomputable abbrev sClassGroupRep (S : Finset (Place F)) : Rep ℤ (K ≃ₐ[F] K) :=
  Rep.ofMulDistribMulAction (K ≃ₐ[F] K) (sClassGroupAbove F K S)

end Representations

/-! ### 2. Canonical Short Exact Sequences of $G$-Modules -/

section ShortExactSequences

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Inclusion $U_{K,S} \hookrightarrow K^\times$ as a morphism of $\mathrm{Aut}(K/F)$-modules. -/
noncomputable def sUnitsInclHom (S : Finset (Place F)) :
    sUnitsRepAbove F K S ⟶ fieldUnitsRep F K :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (sUnitsAbove F K S).subtype.toAdditive.toIntLinearMap fun σ x ↦ by
      let x' : sUnitsAbove F K S := x.toMul
      change Additive.ofMul ((σ • x' : sUnitsAbove F K S) : Kˣ) =
        Additive.ofMul (σ • (x' : Kˣ))
      rw [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove]

omit [NumberField F] in @[simp]
theorem sUnitsInclHom_apply (S : Finset (Place F)) (x : Additive (sUnitsAbove F K S)) :
    (sUnitsInclHom F K S).hom x = Additive.ofMul (x.toMul : Kˣ) := by
  simp only [sUnitsInclHom]
  rfl

private noncomputable def fieldUnitsToSPrincipalMonoidHom (S : Finset (Place F)) :
    Kˣ →* sPrincipalIdealsAbove F K S :=
  (toPrincipalIdeal (sIntegersAbove F K S) K).rangeRestrict

/-- Principal ideal map $K^\times \twoheadrightarrow P(K)_S$ as a morphism of
$\mathrm{Aut}(K/F)$-modules. -/
noncomputable def fieldUnitsToSPrincipalHom (S : Finset (Place F)) :
    fieldUnitsRep F K ⟶ sPrincipalIdealsRep F K S :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fieldUnitsToSPrincipalMonoidHom F K S).toAdditive.toIntLinearMap fun σ u ↦ by
      apply congrArg Additive.ofMul
      ext1
      ext1
      change toPrincipalIdeal (sIntegersAbove F K S) K (σ • u.toMul) =
        σ • toPrincipalIdeal (sIntegersAbove F K S) K u.toMul
      exact (smul_toPrincipalIdeal_sIntegersAbove F K S σ u.toMul).symm

omit [NumberField F] in @[simp]
theorem fieldUnitsToSPrincipalHom_apply (S : Finset (Place F)) (u : Additive Kˣ) :
    (fieldUnitsToSPrincipalHom F K S).hom u =
      Additive.ofMul ⟨toPrincipalIdeal (sIntegersAbove F K S) K u.toMul, ⟨u.toMul, rfl⟩⟩ := by
  simp only [fieldUnitsToSPrincipalHom]
  rfl

omit [NumberField F] in @[reassoc (attr := simp)]
theorem sUnitsInclHom_comp_fieldUnitsToSPrincipalHom (S : Finset (Place F)) :
    sUnitsInclHom F K S ≫ fieldUnitsToSPrincipalHom F K S = 0 := by
  ext x
  let x₀ : Additive (sUnitsAbove F K S) := x
  let x' : sUnitsAbove F K S := x₀.toMul
  change (fieldUnitsToSPrincipalHom F K S).hom ((sUnitsInclHom F K S).hom x₀) = 0
  simp only [sUnitsInclHom_apply, fieldUnitsToSPrincipalHom_apply]
  have h1 : toPrincipalIdeal (sIntegersAbove F K S) K (x' : Kˣ) = 1 :=
    (toPrincipalIdeal_sIntegersAbove_eq_one_iff F K S (x' : Kˣ)).mpr x'.2
  change Additive.ofMul (⟨toPrincipalIdeal (sIntegersAbove F K S) K (x' : Kˣ),
    ⟨(x' : Kˣ), rfl⟩⟩ : sPrincipalIdealsAbove F K S) = 0
  rw [show (⟨toPrincipalIdeal (sIntegersAbove F K S) K (x' : Kˣ),
      ⟨(x' : Kˣ), rfl⟩⟩ : sPrincipalIdealsAbove F K S) = 1 from Subtype.ext h1]
  rfl

/-- The canonical short exact sequence $0 \to U_{K,S} \to K^\times \to P(K)_S \to 0$. -/
@[expose]
noncomputable def sUnitsPrincipalShortComplex (S : Finset (Place F)) :
    ShortComplex (Rep ℤ (K ≃ₐ[F] K)) :=
  ShortComplex.mk (sUnitsInclHom F K S) (fieldUnitsToSPrincipalHom F K S)
    (sUnitsInclHom_comp_fieldUnitsToSPrincipalHom F K S)

omit [NumberField F] in @[simp]
theorem sUnitsPrincipalShortComplex_f (S : Finset (Place F)) :
    (sUnitsPrincipalShortComplex F K S).f = sUnitsInclHom F K S := rfl

omit [NumberField F] in @[simp]
theorem sUnitsPrincipalShortComplex_g (S : Finset (Place F)) :
    (sUnitsPrincipalShortComplex F K S).g = fieldUnitsToSPrincipalHom F K S := rfl

omit [NumberField F] in
/-- Exactness of $0 \to U_{K,S} \to K^\times \to P(K)_S \to 0$. -/
theorem sUnitsPrincipalShortComplex_shortExact (S : Finset (Place F)) :
    (sUnitsPrincipalShortComplex F K S).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 ?_)
    ((Rep.mono_iff_injective _).2 ?_) ((Rep.epi_iff_surjective _).2 ?_)
  · intro u
    simp only [sUnitsPrincipalShortComplex_f, sUnitsPrincipalShortComplex_g]
    constructor
    · intro hu
      have h1 : toPrincipalIdeal (sIntegersAbove F K S) K u.toMul = 1 :=
        congrArg (fun z : Additive (sPrincipalIdealsAbove F K S) ↦ z.toMul.1) hu
      exact ⟨Additive.ofMul ⟨u.toMul,
        (toPrincipalIdeal_sIntegersAbove_eq_one_iff F K S u.toMul).mp h1⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun
        (congrArg Rep.Hom.hom (sUnitsInclHom_comp_fieldUnitsToSPrincipalHom F K S)) x
  · intro _ _ hxy
    exact Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul hxy))
  · intro y
    obtain ⟨u, hu⟩ := y.toMul.2
    let u₀ : Additive Kˣ := Additive.ofMul u
    refine ⟨u₀, Additive.toMul.injective (Subtype.ext ?_)⟩
    change ((fieldUnitsToSPrincipalHom F K S).hom u₀).toMul.1 = y.toMul.1
    rw [fieldUnitsToSPrincipalHom_apply]
    exact hu

/-- Inclusion $P(K)_S \hookrightarrow I(K)_S$ as a morphism of $\mathrm{Aut}(K/F)$-modules. -/
noncomputable def sPrincipalInclHom (S : Finset (Place F)) :
    sPrincipalIdealsRep F K S ⟶ sFractionalIdealsRep F K S :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (sPrincipalIdealsAbove F K S).subtype.toAdditive.toIntLinearMap fun σ x ↦ by
      change Additive.ofMul ((σ • x.toMul : sPrincipalIdealsAbove F K S) :
        sFractionalIdealsAbove F K S) =
          Additive.ofMul (σ • (x.toMul : sFractionalIdealsAbove F K S))
      rw [coe_smul_sPrincipalIdealsAbove]

omit [NumberField F] in @[simp]
theorem sPrincipalInclHom_apply (S : Finset (Place F))
    (x : Additive (sPrincipalIdealsAbove F K S)) :
    (sPrincipalInclHom F K S).hom x = Additive.ofMul (x.toMul : sFractionalIdealsAbove F K S) := by
  simp only [sPrincipalInclHom]
  rfl

/-- Class map $I(K)_S \twoheadrightarrow \mathrm{Cl}(K)_S$ as a morphism of
$\mathrm{Aut}(K/F)$-modules. -/
noncomputable def sFractionalToClassGroupHom (S : Finset (Place F)) :
    sFractionalIdealsRep F K S ⟶ sClassGroupRep F K S :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (ClassGroup.mk K :
      sFractionalIdealsAbove F K S →* sClassGroupAbove F K S).toAdditive.toIntLinearMap
    fun σ I ↦ by
      change Additive.ofMul (ClassGroup.mk K (σ • I.toMul)) =
        Additive.ofMul (σ • ClassGroup.mk K I.toMul)
      rw [smul_classGroup_mk_sIntegersAbove]

omit [NumberField F] in @[simp]
theorem sFractionalToClassGroupHom_apply (S : Finset (Place F))
    (I : Additive (sFractionalIdealsAbove F K S)) :
    (sFractionalToClassGroupHom F K S).hom I = Additive.ofMul (ClassGroup.mk K I.toMul) := by
  simp only [sFractionalToClassGroupHom]
  rfl

omit [NumberField F] in @[reassoc (attr := simp)]
theorem sPrincipalInclHom_comp_sFractionalToClassGroupHom (S : Finset (Place F)) :
    sPrincipalInclHom F K S ≫ sFractionalToClassGroupHom F K S = 0 := by
  ext x
  let y : Additive (sPrincipalIdealsAbove F K S) := x
  rcases y.toMul.2 with ⟨u, hu⟩
  change Additive.ofMul (ClassGroup.mk K (y.toMul : sFractionalIdealsAbove F K S)) = 0
  rw [← hu, ClassGroup.mk_toPrincipalIdeal]
  rfl

/-- The canonical short exact sequence $0 \to P(K)_S \to I(K)_S \to \mathrm{Cl}(K)_S \to 0$. -/
@[expose]
noncomputable def sPrincipalClassShortComplex (S : Finset (Place F)) :
    ShortComplex (Rep ℤ (K ≃ₐ[F] K)) :=
  ShortComplex.mk (sPrincipalInclHom F K S) (sFractionalToClassGroupHom F K S)
    (sPrincipalInclHom_comp_sFractionalToClassGroupHom F K S)

omit [NumberField F] in @[simp]
theorem sPrincipalClassShortComplex_f (S : Finset (Place F)) :
    (sPrincipalClassShortComplex F K S).f = sPrincipalInclHom F K S := rfl

omit [NumberField F] in @[simp]
theorem sPrincipalClassShortComplex_g (S : Finset (Place F)) :
    (sPrincipalClassShortComplex F K S).g = sFractionalToClassGroupHom F K S := rfl

omit [NumberField F] in
theorem mem_sPrincipalIdealsAbove_of_mk_eq_one {S : Finset (Place F)}
    {I : sFractionalIdealsAbove F K S} (hI : ClassGroup.mk K I = 1) :
    I ∈ sPrincipalIdealsAbove F K S := by
  obtain ⟨x, hx⟩ := (ClassGroup.mk_eq_one_iff.mp hI).principal
  have hx' : (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.spanSingleton (sIntegersAbove F K S)⁰ x := by
    apply Subtype.coe_injective
    simp only [FractionalIdeal.val_eq_coe, hx, FractionalIdeal.coeToSubmodule_spanSingleton]
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply Units.ne_zero I
    simp [hx']
  exact ⟨Units.mk0 x hx0, toPrincipalIdeal_eq_iff.mpr hx'.symm⟩

omit [NumberField F] in
/-- Exactness of $0 \to P(K)_S \to I(K)_S \to \mathrm{Cl}(K)_S \to 0$. -/
theorem sPrincipalClassShortComplex_shortExact (S : Finset (Place F)) :
    (sPrincipalClassShortComplex F K S).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 ?_)
    ((Rep.mono_iff_injective _).2 ?_) ((Rep.epi_iff_surjective _).2 ?_)
  · intro I
    let I₀ : Additive (sFractionalIdealsAbove F K S) := I
    change (sFractionalToClassGroupHom F K S).hom I₀ = 0 ↔
      ∃ x : Additive (sPrincipalIdealsAbove F K S), (sPrincipalInclHom F K S).hom x = I₀
    simp only [sPrincipalInclHom_apply, sFractionalToClassGroupHom_apply]
    constructor
    · intro hI
      exact ⟨Additive.ofMul ⟨I₀.toMul,
        mem_sPrincipalIdealsAbove_of_mk_eq_one F K (congrArg Additive.toMul hI)⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      rcases x.toMul.2 with ⟨u, hu⟩
      change Additive.ofMul (ClassGroup.mk K (x.toMul : sFractionalIdealsAbove F K S)) = 0
      rw [← hu, ClassGroup.mk_toPrincipalIdeal]
      rfl
  · intro _ _ hxy
    exact Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul hxy))
  · intro c
    let c₀ : Additive (sClassGroupAbove F K S) := c
    obtain ⟨I, hI⟩ := ClassGroup.induction (R := ↥(sIntegersAbove F K S)) K
      (P := fun x : sClassGroupAbove F K S ↦ ∃ I : sFractionalIdealsAbove F K S,
        ClassGroup.mk K I = x)
      (fun I ↦ ⟨I, rfl⟩) c₀.toMul
    exact ⟨Additive.ofMul I, congrArg Additive.ofMul hI⟩

end ShortExactSequences

/-! ### 3. Vanishing of $H^1(G, I(K)_S)$ (Shapiro's Lemma) -/

section H1FractionalIdealsVanishing

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private noncomputable def sPrimeEquiv (S : Finset (Place F)) (σ : K ≃ₐ[F] K) :
    HeightOneSpectrum (sIntegersAbove F K S) ≃ HeightOneSpectrum (sIntegersAbove F K S) :=
  HeightOneSpectrum.equivOfRingEquiv (sIntegersAut F K S σ)

omit [NumberField F] in
@[simp]
private theorem asIdeal_sPrimeEquiv (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (P : HeightOneSpectrum (sIntegersAbove F K S)) :
    (sPrimeEquiv F K S σ P).asIdeal = Ideal.map (sIntegersAut F K S σ : _ →+* _) P.asIdeal :=
  HeightOneSpectrum.asIdeal_equivOfRingEquiv _ P

omit [NumberField F] in
private theorem sPrimeEquiv_one (S : Finset (Place F)) :
    sPrimeEquiv F K S 1 = Equiv.refl _ := by
  ext1 Q
  apply HeightOneSpectrum.ext
  rw [asIdeal_sPrimeEquiv, sIntegersAut_one]
  simp

omit [NumberField F] in
private theorem sPrimeEquiv_mul (S : Finset (Place F)) (σ τ : K ≃ₐ[F] K) :
    sPrimeEquiv F K S (σ * τ) = (sPrimeEquiv F K S τ).trans (sPrimeEquiv F K S σ) := by
  ext1 Q
  apply HeightOneSpectrum.ext
  simp only [Equiv.trans_apply, asIdeal_sPrimeEquiv, sIntegersAut_mul, Ideal.map_map]
  rfl

omit [NumberField F] in
private theorem count_smul_sFractionalIdealsAbove (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) (Q : HeightOneSpectrum (sIntegersAbove F K S)) :
    FractionalIdeal.count K (sPrimeEquiv F K S σ Q)
        ((σ • I : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.count K Q (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  let φ : sFractionalIdealsAbove F K S ≃* sFractionalIdealsAbove F K S :=
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)).toMulEquiv
  change FractionalIdeal.count K (sPrimeEquiv F K S σ Q)
      ((φ I : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) = _
  conv_lhs => rw [FractionalIdeal.finprod_unitOfPrime_zpow_count I]
  rw [MulEquiv.map_finprod]
  have h_eq : (fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
      φ (P.unitOfPrime K ^
        FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K))) =
      fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
        (sPrimeEquiv F K S σ P).unitOfPrime K ^
          FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
    ext1 P
    rw [map_zpow]
    congr 1
    ext1
    change FractionalIdeal.ringEquivOfRingEquiv K K (sIntegersAut F K S σ)
        (P.unitOfPrime K : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      ((sPrimeEquiv F K S σ P).unitOfPrime K : FractionalIdeal (sIntegersAbove F K S)⁰ K)
    rw [coe_unitOfPrime, coe_unitOfPrime, FractionalIdeal.ringEquivOfRingEquiv_coeIdeal,
      asIdeal_sPrimeEquiv]
  rw [h_eq]
  have hfin : Function.HasFiniteMulSupport fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
      (sPrimeEquiv F K S σ P).unitOfPrime K ^
        FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count
      (I : FractionalIdeal (sIntegersAbove F K S)⁰ K)
        (fun P ↦ (sPrimeEquiv F K S σ P).unitOfPrime K)
  rw [← Units.coeHom_apply, map_finprod _ hfin]
  have h_eq2 : (fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
      Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K)
        ((sPrimeEquiv F K S σ P).unitOfPrime K ^
          FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K))) =
      fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
        ((sPrimeEquiv F K S σ P).asIdeal : FractionalIdeal (sIntegersAbove F K S)⁰ K) ^
          FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
    ext1 P
    simp [coe_unitOfPrime]
  rw [h_eq2]
  have h_reidx : (∏ᶠ P : HeightOneSpectrum (sIntegersAbove F K S),
      ((sPrimeEquiv F K S σ P).asIdeal : FractionalIdeal (sIntegersAbove F K S)⁰ K) ^
        FractionalIdeal.count K P (I : FractionalIdeal (sIntegersAbove F K S)⁰ K)) =
      ∏ᶠ R : HeightOneSpectrum (sIntegersAbove F K S),
        (R.asIdeal : FractionalIdeal (sIntegersAbove F K S)⁰ K) ^
          FractionalIdeal.count K ((sPrimeEquiv F K S σ).symm R)
            (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) :=
    (finprod_congr fun P ↦ by simp).trans (finprod_comp_equiv (sPrimeEquiv F K S σ))
  rw [h_reidx, FractionalIdeal.count_finprod]
  · simp
  · exact (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors
      (I : FractionalIdeal (sIntegersAbove F K S)⁰ K))).preimage
      (sPrimeEquiv F K S σ).symm.injective.injOn

omit [NumberField F] in
private theorem count_smul_sFractionalIdealsAbove_inv (S : Finset (Place F)) (σ : K ≃ₐ[F] K)
    (I : sFractionalIdealsAbove F K S) (Q : HeightOneSpectrum (sIntegersAbove F K S)) :
    FractionalIdeal.count K Q
        ((σ • I : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
      FractionalIdeal.count K (sPrimeEquiv F K S σ⁻¹ Q)
        (I : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
  have hinv : sPrimeEquiv F K S σ (sPrimeEquiv F K S σ⁻¹ Q) = Q := by
    have h := congrArg (fun e ↦ e Q) (sPrimeEquiv_mul F K S σ σ⁻¹)
    rw [mul_inv_cancel, sPrimeEquiv_one] at h
    exact h.symm
  conv_lhs => rw [← hinv]
  exact count_smul_sFractionalIdealsAbove F K S σ I (sPrimeEquiv F K S σ⁻¹ Q)

/-- Vanishing of $H^1(G, I(K)_S)$ for any finite Galois extension $K/F$ (Shapiro's lemma). -/
scoped instance instSubsingletonH1SFractionalIdealsRep (S : Finset (Place F)) :
    Subsingleton (groupCohomology.H1 (sFractionalIdealsRep F K S)) := by
  classical
  refine Subsingleton.intro fun a b ↦ ?_
  suffices hzero : ∀ x : groupCohomology.H1 (sFractionalIdealsRep F K S), x = 0 by
    rw [hzero a, hzero b]
  intro x
  induction x using groupCohomology.H1_induction_on with
  | h c =>
    rw [groupCohomology.H1π_eq_zero_iff]
    let u : (K ≃ₐ[F] K) → sFractionalIdealsAbove F K S := fun σ ↦ (c σ).toMul
    have hcoc : ∀ σ τ : K ≃ₐ[F] K, u (σ * τ) = (σ • u τ) * u σ := fun σ τ ↦
      congrArg Additive.toMul ((groupCohomology.mem_cocycles₁_iff c).mp c.2 σ τ)
    have hu_one : u 1 = 1 :=
      congrArg Additive.toMul (groupCohomology.cocycles₁_map_one c)
    let act : (K ≃ₐ[F] K) → HeightOneSpectrum (sIntegersAbove F K S) →
        HeightOneSpectrum (sIntegersAbove F K S) := fun σ Q ↦ sPrimeEquiv F K S σ Q
    have hact_one : ∀ Q, act 1 Q = Q := fun Q ↦ by simp [act, sPrimeEquiv_one]
    have hact_mul : ∀ σ τ Q, act (σ * τ) Q = act σ (act τ Q) := fun σ τ Q ↦ by
      simp [act, sPrimeEquiv_mul]
    let v : sFractionalIdealsAbove F K S → HeightOneSpectrum (sIntegersAbove F K S) → ℤ :=
      fun I Q ↦ FractionalIdeal.count K Q (I : FractionalIdeal (sIntegersAbove F K S)⁰ K)
    have hv_one : ∀ Q, v 1 Q = 0 := fun Q ↦ FractionalIdeal.count_one K Q
    have hv_inv : ∀ I Q, v I⁻¹ Q = -v I Q := by
      intro I Q
      change FractionalIdeal.count K Q
          ((I⁻¹ : sFractionalIdealsAbove F K S) : FractionalIdeal (sIntegersAbove F K S)⁰ K) =
        -FractionalIdeal.count K Q (I : FractionalIdeal (sIntegersAbove F K S)⁰ K)
      rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv]
    have hv_mul : ∀ I J Q, v (I * J) Q = v I Q + v J Q := fun I J Q ↦
      FractionalIdeal.count_mul K Q (Units.ne_zero I) (Units.ne_zero J)
    have hv_smul : ∀ σ I Q, v (σ • I) Q = v I (act σ⁻¹ Q) := fun σ I Q ↦
      count_smul_sFractionalIdealsAbove_inv F K S σ I Q
    have hv_inv_coc : ∀ σ Q, v (u σ⁻¹) (act σ⁻¹ Q) = -v (u σ) Q := by
      intro σ Q
      have h1 : u (σ * σ⁻¹) = 1 := by rw [mul_inv_cancel, hu_one]
      have h2 := congrArg (fun I ↦ v I Q) ((hcoc σ σ⁻¹).symm.trans h1)
      rw [hv_mul, hv_smul, hv_one] at h2
      linarith
    let orbRel : Setoid (HeightOneSpectrum (sIntegersAbove F K S)) :=
      { r := fun Q₁ Q₂ ↦ ∃ σ : K ≃ₐ[F] K, act σ Q₂ = Q₁
        iseqv :=
          { refl := fun Q ↦ ⟨1, hact_one Q⟩
            symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by rw [← hσ, ← hact_mul, inv_mul_cancel, hact_one]⟩
            trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨σ * τ, by rw [hact_mul, hτ, hσ]⟩ } }
    let repQ : HeightOneSpectrum (sIntegersAbove F K S) →
        HeightOneSpectrum (sIntegersAbove F K S) :=
      fun Q ↦ Quotient.out (Quotient.mk orbRel Q)
    have hrep_eq : ∀ σ Q, repQ (act σ⁻¹ Q) = repQ Q := fun σ Q ↦
      congrArg Quotient.out (Quotient.sound ⟨σ⁻¹, rfl⟩)
    have hstab_zero : ∀ (Q₀ : HeightOneSpectrum (sIntegersAbove F K S))
        (h : K ≃ₐ[F] K), act h Q₀ = Q₀ → v (u h) Q₀ = 0 := by
      intro Q₀ h hh
      have hh_inv : act h⁻¹ Q₀ = Q₀ := by
        calc act h⁻¹ Q₀
            = act h⁻¹ (act h Q₀) := by rw [hh]
          _ = act (h⁻¹ * h) Q₀ := (hact_mul _ _ _).symm
          _ = Q₀ := by rw [inv_mul_cancel, hact_one]
      have hpow : ∀ n : ℕ, v (u (h ^ n)) Q₀ = (n : ℤ) * v (u h) Q₀ := by
        intro n
        induction n with
        | zero => simp [hu_one, hv_one]
        | succ n ih =>
          rw [pow_succ', hcoc, hv_mul, hv_smul, hh_inv, ih]
          push_cast
          ring
      obtain ⟨n, hn0, hhn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite h)
      have hzero_mul : ((n : ℤ)) * v (u h) Q₀ = 0 := by
        rw [← hpow n, hhn, hu_one, hv_one]
      exact (mul_eq_zero.mp hzero_mul).resolve_left (Nat.cast_ne_zero.mpr hn0.ne')
    have horbit_rep : ∀ Q : HeightOneSpectrum (sIntegersAbove F K S),
        ∃ τ : K ≃ₐ[F] K, act τ (repQ Q) = Q := fun Q ↦
      Quotient.exact (Quotient.out_eq (Quotient.mk orbRel Q)).symm
    choose τQ hτQ using horbit_rep
    have hτ_indep : ∀ (Q : HeightOneSpectrum (sIntegersAbove F K S)) (τ : K ≃ₐ[F] K),
        act τ (repQ Q) = Q → v (u τ) Q = v (u (τQ Q)) Q := by
      intro Q τ hτ
      let h : K ≃ₐ[F] K := (τQ Q)⁻¹ * τ
      have hh : act h (repQ Q) = repQ Q := by
        rw [hact_mul, hτ]
        nth_rw 2 [← hτQ Q]
        rw [← hact_mul, inv_mul_cancel, hact_one]
      have hinvQ : act (τQ Q)⁻¹ Q = repQ Q := by
        calc act (τQ Q)⁻¹ Q
            = act (τQ Q)⁻¹ (act (τQ Q) (repQ Q)) := by rw [hτQ Q]
          _ = act ((τQ Q)⁻¹ * τQ Q) (repQ Q) := (hact_mul _ _ _).symm
          _ = repQ Q := by rw [inv_mul_cancel, hact_one]
      rw [← mul_inv_cancel_left (τQ Q) τ, hcoc (τQ Q) h, hv_mul, hv_smul, hinvQ,
        hstab_zero (repQ Q) h hh, zero_add]
    let f : HeightOneSpectrum (sIntegersAbove F K S) → ℤ := fun Q ↦ -v (u (τQ Q)) Q
    have hf_coboundary : ∀ σ Q, f (act σ⁻¹ Q) - f Q = v (u σ) Q := by
      intro σ Q
      have hτσ : act (σ⁻¹ * τQ Q) (repQ (act σ⁻¹ Q)) = act σ⁻¹ Q := by
        rw [hrep_eq σ Q, hact_mul, hτQ Q]
      have h1 : v (u (τQ (act σ⁻¹ Q))) (act σ⁻¹ Q) = v (u (σ⁻¹ * τQ Q)) (act σ⁻¹ Q) :=
        (hτ_indep (act σ⁻¹ Q) (σ⁻¹ * τQ Q) hτσ).symm
      have hinvσ : act (σ⁻¹)⁻¹ (act σ⁻¹ Q) = Q := by
        rw [← hact_mul, inv_mul_cancel, hact_one]
      simp only [f, h1]
      rw [hcoc σ⁻¹ (τQ Q), hv_mul, hv_smul, hinvσ, hv_inv_coc]
      ring
    have hf_fin : (Function.support f).Finite := by
      have hsub : Function.support f ⊆
          ⋃ σ : K ≃ₐ[F] K, Function.support (fun Q ↦ v (u σ) Q) := by
        intro Q hQ
        exact Set.mem_iUnion.mpr ⟨τQ Q, neg_ne_zero.mp hQ⟩
      refine (Set.finite_iUnion fun σ ↦ ?_).subset hsub
      exact Filter.eventually_cofinite.mp
        (FractionalIdeal.finite_factors (u σ : FractionalIdeal (sIntegersAbove F K S)⁰ K))
    let b₀ : sFractionalIdealsAbove F K S :=
      ∏ᶠ Q : HeightOneSpectrum (sIntegersAbove F K S), Q.unitOfPrime K ^ f Q
    have hfin_b₀ : Function.HasFiniteMulSupport
        fun Q : HeightOneSpectrum (sIntegersAbove F K S) ↦ Q.unitOfPrime K ^ f Q :=
      hf_fin.subset fun Q hQ ↦ by
        by_contra h0
        exact hQ (by simp [not_not.mp h0])
    have hvb₀ : ∀ Q, v b₀ Q = f Q := by
      intro Q
      dsimp [v, b₀]
      rw [← Units.coeHom_apply, map_finprod _ hfin_b₀]
      have h_eq : (fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
          Units.coeHom (FractionalIdeal (sIntegersAbove F K S)⁰ K) (P.unitOfPrime K ^ f P)) =
          fun P : HeightOneSpectrum (sIntegersAbove F K S) ↦
            (P.asIdeal : FractionalIdeal (sIntegersAbove F K S)⁰ K) ^ f P := by
        ext1 P
        simp [coe_unitOfPrime]
      rw [h_eq, FractionalIdeal.count_finprod]
      exact Filter.eventually_cofinite.mpr hf_fin
    refine ⟨Additive.ofMul b₀, funext fun σ ↦ Additive.toMul.injective ?_⟩
    change (σ • b₀) * b₀⁻¹ = u σ
    apply FractionalIdeal.units_ext_count
    intro Q
    change v ((σ • b₀) * b₀⁻¹) Q = v (u σ) Q
    rw [hv_mul, hv_inv, hv_smul, hvb₀ (act σ⁻¹ Q), hvb₀ Q]
    exact hf_coboundary σ Q

end H1FractionalIdealsVanishing

/-! ### 4. Proposition 2.1, Remark 2.2, and $(P(K)_S)^G / P(F)_S \simeq H^1(G, U_{K,S})$ -/

section Proposition21

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private def addEquivInvariants (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M] :
    Additive ↥(fixedSubgroup G (M := M)) ≃+ (Rep.ofMulDistribMulAction G M).ρ.invariants where
  toFun x := ⟨Additive.ofMul x.toMul.1, fun σ ↦
    congrArg Additive.ofMul ((mem_fixedSubgroup_iff).mp x.toMul.2 σ)⟩
  invFun y := Additive.ofMul ⟨y.1.toMul, (mem_fixedSubgroup_iff).mpr fun σ ↦
    congrArg Additive.toMul (y.2 σ)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def h0EquivFixed (G M : Type) [Group G] [CommGroup M]
    [MulDistribMulAction G M] :
    Additive ↥(fixedSubgroup G (M := M)) ≃+ groupCohomology.H0 (Rep.ofMulDistribMulAction G M) :=
  (addEquivInvariants G M).trans
    (moduleIsoToAddEquiv (groupCohomology.H0Iso (Rep.ofMulDistribMulAction G M)).symm)

private theorem h0EquivFixed_naturality {G M N : Type} [Group G] [CommGroup M] [CommGroup N]
    [MulDistribMulAction G M] [MulDistribMulAction G N] (f : M →* N)
    (hf : ∀ (σ : G) (m : M), f (σ • m) = σ • f m)
    (φ : Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N)
    (hφ : ∀ m : M, φ.hom (Additive.ofMul m) = Additive.ofMul (f m))
    (x : ↥(fixedSubgroup G (M := M))) :
    (groupCohomology.map (.id G) φ 0).hom (h0EquivFixed G M (Additive.ofMul x)) =
      h0EquivFixed G N (Additive.ofMul ⟨f x.1, (mem_fixedSubgroup_iff).mpr fun σ ↦ by
        rw [← hf, (mem_fixedSubgroup_iff).mp x.2 σ]⟩) := by
  have hnat := groupCohomology.map_id_comp_H0Iso_hom_apply φ
    (h0EquivFixed G M (Additive.ofMul x))
  have hinj : Function.Injective
      (groupCohomology.H0Iso (Rep.ofMulDistribMulAction G N)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [hnat]
  dsimp [h0EquivFixed, moduleIsoToAddEquiv]
  simp only [Iso.inv_hom_id_apply]
  ext1
  exact hφ x.1

/-- Connecting homomorphism $(\mathrm{Cl}(K)_S)^G \to H^1(G, P(K)_S)$ from
$0 \to P(K)_S \to I(K)_S \to \mathrm{Cl}(K)_S \to 0$. -/
noncomputable def sClassFixedToH1Principal (S : Finset (Place F)) :
    Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) →+
      groupCohomology.H1 (sPrincipalIdealsRep F K S) :=
  (groupCohomology.δ (sPrincipalClassShortComplex_shortExact F K S) 0 1 rfl).hom.toAddMonoidHom.comp
    (h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S)).toAddMonoidHom

/-- Connecting homomorphism $H^1(G, P(K)_S) \to H^2(G, U_{K,S})$ from
$0 \to U_{K,S} \to K^\times \to P(K)_S \to 0$. -/
noncomputable def sH1PrincipalToH2Units (S : Finset (Place F)) :
    groupCohomology.H1 (sPrincipalIdealsRep F K S) →+
      groupCohomology.H2 (sUnitsRepAbove F K S) :=
  (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 1 2 rfl).hom.toAddMonoidHom

/-- Induced map $H^2(G, U_{K,S}) \to H^2(G, K^\times)$ from $U_{K,S} \hookrightarrow K^\times$. -/
noncomputable def sH2UnitsToH2FieldUnits (S : Finset (Place F)) :
    groupCohomology.H2 (sUnitsRepAbove F K S) →+ groupCohomology.H2 (fieldUnitsRep F K) :=
  (groupCohomology.map (.id (K ≃ₐ[F] K)) (sUnitsInclHom F K S) 2).hom.toAddMonoidHom

/-- The transgression map $\mathrm{trans}_{K/F,S} : (\mathrm{Cl}(K)_S)^G \to H^2(G, U_{K,S})$
(`main.tex:301`). -/
noncomputable def sTransgressionMap (S : Finset (Place F)) :
    Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) →+
      groupCohomology.H2 (sUnitsRepAbove F K S) :=
  (sH1PrincipalToH2Units F K S).comp (sClassFixedToH1Principal F K S)

omit [NumberField F] in
theorem sTransgressionMap_def (S : Finset (Place F)) :
    sTransgressionMap F K S =
      (sH1PrincipalToH2Units F K S).comp (sClassFixedToH1Principal F K S) := by
  simp only [sTransgressionMap]

omit [NumberField F] in @[simp]
theorem sTransgressionMap_apply (S : Finset (Place F))
    (c : Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
    sTransgressionMap F K S c = sH1PrincipalToH2Units F K S (sClassFixedToH1Principal F K S c) := by
  simp only [sTransgressionMap, AddMonoidHom.comp_apply]

/-- The group of transgressive ambiguous $S$-ideal classes $(\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$
as a subgroup of $(\mathrm{Cl}(K)_S)^G$ (`main.tex:303`). -/
noncomputable def sTransgressiveAmbiguousSubgroup (S : Finset (Place F)) :
    Subgroup ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) where
  carrier := {c | sTransgressionMap F K S (Additive.ofMul c) = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change sTransgressionMap F K S (Additive.ofMul (a * b)) = 0
    rw [ofMul_mul, map_add, ha, hb, add_zero]
  inv_mem' {a} ha := by
    change sTransgressionMap F K S (Additive.ofMul a⁻¹) = 0
    rw [ofMul_inv, map_neg, ha, neg_zero]

/-- The group of transgressive ambiguous $S$-ideal classes $(\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$
embedded in $\mathrm{Cl}(K)_S$. -/
noncomputable def sTransgressiveAmbiguousClassSubgroup (S : Finset (Place F)) :
    Subgroup (sClassGroupAbove F K S) :=
  (sTransgressiveAmbiguousSubgroup F K S).map (fixedSubgroup (K ≃ₐ[F] K)).subtype

omit [NumberField F] in
theorem sTransgressiveAmbiguousClassSubgroup_def (S : Finset (Place F)) :
    sTransgressiveAmbiguousClassSubgroup F K S =
      (sTransgressiveAmbiguousSubgroup F K S).map (fixedSubgroup (K ≃ₐ[F] K)).subtype := by
  simp only [sTransgressiveAmbiguousClassSubgroup]

omit [NumberField F] in
@[simp]
theorem mem_sTransgressiveAmbiguousSubgroup_iff (S : Finset (Place F))
    (c : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
    c ∈ sTransgressiveAmbiguousSubgroup F K S ↔
      sTransgressionMap F K S (Additive.ofMul c) = 0 :=
  Iff.rfl

/-- Proposition 2.1, Eq. (2.4) (`main.tex:293`): injectivity of
$H^1(G, P(K)_S) \to H^2(G, U_{K,S})$. -/
theorem sH1PrincipalToH2Units_injective (S : Finset (Place F)) :
    Function.Injective (sH1PrincipalToH2Units F K S) := by
  have hzero : Limits.IsZero (groupCohomology (fieldUnitsRep F K) 1) := by
    simpa only [Rep.ofAlgebraAutOnUnits] using
      ModuleCat.isZero_of_subsingleton (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits F K))
  have hmono : Mono (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 1 2 rfl) :=
    groupCohomology.mono_δ_of_isZero (sUnitsPrincipalShortComplex_shortExact F K S) 1 hzero
  exact (ModuleCat.mono_iff_injective _).1 hmono

omit [NumberField F] in
/-- Proposition 2.1, Eq. (2.4) (`main.tex:293`): exactness of
$H^1(G, P(K)_S) \to H^2(G, U_{K,S}) \to H^2(G, K^\times)$. -/
theorem exact_sH1PrincipalToH2Units_sH2UnitsToH2FieldUnits (S : Finset (Place F)) :
    Function.Exact (sH1PrincipalToH2Units F K S) (sH2UnitsToH2FieldUnits F K S) := by
  have hzero := (groupCohomology.mapShortComplex₁
    (i := 1) (j := 2) (sUnitsPrincipalShortComplex_shortExact F K S) rfl).zero
  have hex := groupCohomology.mapShortComplex₁_exact
    (i := 1) (j := 2) (sUnitsPrincipalShortComplex_shortExact F K S) rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro y
  exact ⟨fun hy ↦ hex y hy, fun ⟨x, hx⟩ ↦ hx ▸ LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom hzero) x⟩

omit [NumberField F] in
theorem ker_sH2UnitsToH2FieldUnits (S : Finset (Place F)) :
    (sH2UnitsToH2FieldUnits F K S).ker = (sH1PrincipalToH2Units F K S).range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  exact exact_sH1PrincipalToH2Units_sH2UnitsToH2FieldUnits F K S y

theorem mem_sTransgressiveAmbiguousSubgroup_iff_classFixedToH1Principal
    (S : Finset (Place F)) (c : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
    c ∈ sTransgressiveAmbiguousSubgroup F K S ↔
      sClassFixedToH1Principal F K S (Additive.ofMul c) = 0 := by
  rw [mem_sTransgressiveAmbiguousSubgroup_iff, sTransgressionMap_apply]
  exact ⟨fun h ↦ (sH1PrincipalToH2Units_injective F K S) (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Proposition 2.1, Eq. (2.3) (`main.tex:291`): surjectivity of
$(\mathrm{Cl}(K)_S)^G \to H^1(G, P(K)_S)$. -/
theorem sClassFixedToH1Principal_surjective (S : Finset (Place F)) :
    Function.Surjective (sClassFixedToH1Principal F K S) := by
  have hzero : Limits.IsZero (groupCohomology (sFractionalIdealsRep F K S) 1) :=
    ModuleCat.isZero_of_subsingleton _
  have hepi : Epi (groupCohomology.δ (sPrincipalClassShortComplex_shortExact F K S) 0 1 rfl) :=
    groupCohomology.epi_δ_of_isZero (sPrincipalClassShortComplex_shortExact F K S) 0 hzero
  have hsurj : Function.Surjective
      (groupCohomology.δ (sPrincipalClassShortComplex_shortExact F K S) 0 1 rfl).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  exact hsurj.comp (h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S)).surjective

/-- Proposition 2.1, Eq. (2.3) (`main.tex:291`): exactness of
$0 \to (\mathrm{Cl}(K)_S)^G_{\mathrm{trans}} \to (\mathrm{Cl}(K)_S)^G \to H^1(G, P(K)_S) \to 0$. -/
theorem exact_transgressive_sClassFixedToH1Principal (S : Finset (Place F)) :
    Function.Exact (sTransgressiveAmbiguousSubgroup F K S).subtype.toAdditive
      (sClassFixedToH1Principal F K S) := by
  intro c
  change sClassFixedToH1Principal F K S (Additive.ofMul c.toMul) = 0 ↔
    c ∈ Set.range ⇑(sTransgressiveAmbiguousSubgroup F K S).subtype.toAdditive
  rw [← mem_sTransgressiveAmbiguousSubgroup_iff_classFixedToH1Principal F K S c.toMul]
  exact ⟨fun hc ↦ ⟨Additive.ofMul ⟨c.toMul, hc⟩, rfl⟩, fun ⟨x, hx⟩ ↦
    (congrArg Additive.toMul hx : x.toMul.1 = c.toMul) ▸ x.toMul.2⟩

/-- Inclusion $(P(K)_S)^G \hookrightarrow (I(K)_S)^G$. -/
noncomputable def sPrincipalFixedIncl (S : Finset (Place F)) :
    ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) →*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) where
  toFun I := ⟨I.1.1, (mem_fixedSubgroup_iff).mpr fun σ ↦
    congrArg Subtype.val ((mem_fixedSubgroup_iff).mp I.2 σ)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [NumberField F] in @[simp]
theorem coe_sPrincipalFixedIncl_apply (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) :
    ((sPrincipalFixedIncl F K S I : sFractionalIdealsAbove F K S) :
      sFractionalIdealsAbove F K S) = I.1.1 := by
  simp only [sPrincipalFixedIncl, MonoidHom.coe_mk, OneHom.coe_mk]

omit [NumberField F] in
/-- Proposition 2.1, Eq. (2.2) (`main.tex:289`): injectivity of
$(P(K)_S)^G \to (I(K)_S)^G$. -/
theorem sPrincipalFixedIncl_injective (S : Finset (Place F)) :
    Function.Injective (sPrincipalFixedIncl F K S) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) h))

/-- Canonical map $(I(K)_S)^G \to (\mathrm{Cl}(K)_S)^G$ induced by ideal class projection. -/
noncomputable def sFractionalFixedToClassFixed (S : Finset (Place F)) :
    ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →*
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) where
  toFun I := ⟨ClassGroup.mk K I.1, (mem_fixedSubgroup_iff).mpr fun σ ↦ by
    rw [smul_classGroup_mk_sIntegersAbove, (mem_fixedSubgroup_iff).mp I.2 σ]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

omit [NumberField F] in
private theorem sFractionalFixedToClassFixed_mem_transgressive (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :
    sFractionalFixedToClassFixed F K S I ∈ sTransgressiveAmbiguousSubgroup F K S := by
  rw [mem_sTransgressiveAmbiguousSubgroup_iff, sTransgressionMap_apply]
  have hnat := h0EquivFixed_naturality
    (ClassGroup.mk K : sFractionalIdealsAbove F K S →* sClassGroupAbove F K S)
    (fun σ J ↦ (smul_classGroup_mk_sIntegersAbove F K S σ J).symm)
    (sFractionalToClassGroupHom F K S) (fun _ ↦ rfl) I
  have hzero := (groupCohomology.mapShortComplex₃
    (i := 0) (j := 1) (sPrincipalClassShortComplex_shortExact F K S) rfl).zero
  have hnat' : (groupCohomology.map (.id (K ≃ₐ[F] K))
      (sFractionalToClassGroupHom F K S) 0).hom
      (h0EquivFixed (K ≃ₐ[F] K) (sFractionalIdealsAbove F K S) (Additive.ofMul I)) =
      h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S)
        (Additive.ofMul (sFractionalFixedToClassFixed F K S I)) := hnat
  have h0 : sClassFixedToH1Principal F K S
      (Additive.ofMul (sFractionalFixedToClassFixed F K S I)) = 0 := by
    change (groupCohomology.δ (sPrincipalClassShortComplex_shortExact F K S) 0 1 rfl).hom
        (h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S)
          (Additive.ofMul (sFractionalFixedToClassFixed F K S I))) = 0
    rw [← hnat']
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hzero) _
  rw [h0, map_zero]

/-- Canonical map $(I(K)_S)^G \to (\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$ (`main.tex:289`). -/
noncomputable def sFractionalFixedToTransgressive (S : Finset (Place F)) :
    ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S)) →*
      ↥(sTransgressiveAmbiguousSubgroup F K S) :=
  (sFractionalFixedToClassFixed F K S).codRestrict (sTransgressiveAmbiguousSubgroup F K S)
    (sFractionalFixedToClassFixed_mem_transgressive F K S)

omit [NumberField F] in @[simp]
theorem coe_sFractionalFixedToTransgressive_apply (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sFractionalIdealsAbove F K S))) :
    ((sFractionalFixedToTransgressive F K S I :
      ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S))) :
      sClassGroupAbove F K S) = ClassGroup.mk K I.1 := by
  simp only [sFractionalFixedToTransgressive, MonoidHom.codRestrict_apply,
    sFractionalFixedToClassFixed, MonoidHom.coe_mk, OneHom.coe_mk]

/-- Proposition 2.1, Eq. (2.2) (`main.tex:289`): surjectivity of
$(I(K)_S)^G \to (\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$. -/
theorem sFractionalFixedToTransgressive_surjective (S : Finset (Place F)) :
    Function.Surjective (sFractionalFixedToTransgressive F K S) := by
  rintro ⟨c, hc⟩
  have hc0 : sClassFixedToH1Principal F K S (Additive.ofMul c) = 0 :=
    (mem_sTransgressiveAmbiguousSubgroup_iff_classFixedToH1Principal F K S c).mp hc
  have hex := groupCohomology.mapShortComplex₃_exact
    (i := 0) (j := 1) (sPrincipalClassShortComplex_shortExact F K S) rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S) (Additive.ofMul c)) hc0
  obtain ⟨I, hI⟩ := (h0EquivFixed (K ≃ₐ[F] K) (sFractionalIdealsAbove F K S)).surjective y
  refine ⟨I.toMul, Subtype.ext ?_⟩
  have hnat := h0EquivFixed_naturality
    (ClassGroup.mk K : sFractionalIdealsAbove F K S →* sClassGroupAbove F K S)
    (fun σ J ↦ (smul_classGroup_mk_sIntegersAbove F K S σ J).symm)
    (sFractionalToClassGroupHom F K S) (fun _ ↦ rfl) I.toMul
  have hy' : (groupCohomology.map (.id (K ≃ₐ[F] K))
      (sFractionalToClassGroupHom F K S) 0).hom y =
      h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S) (Additive.ofMul c) := hy
  rw [← hI] at hy'
  exact congrArg Additive.toMul
    ((h0EquivFixed (K ≃ₐ[F] K) (sClassGroupAbove F K S)).injective (hnat.symm.trans hy'))

omit [NumberField F] in
/-- Proposition 2.1, Eq. (2.2) (`main.tex:289`): kernel of
$(I(K)_S)^G \to (\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$ equals the range of
$(P(K)_S)^G \to (I(K)_S)^G$. -/
theorem ker_sFractionalFixedToTransgressive (S : Finset (Place F)) :
    (sFractionalFixedToTransgressive F K S).ker = (sPrincipalFixedIncl F K S).range := by
  ext I
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, Subtype.ext_iff]
  change ClassGroup.mk K I.1 = 1 ↔ ∃ x : ↥(fixedSubgroup (K ≃ₐ[F] K)
    (M := sPrincipalIdealsAbove F K S)), x.1.1 = I.1
  refine ⟨fun h1 ↦ ⟨⟨⟨I.1, mem_sPrincipalIdealsAbove_of_mk_eq_one F K h1⟩,
    (mem_fixedSubgroup_iff).mpr fun σ ↦ Subtype.ext ((mem_fixedSubgroup_iff).mp I.2 σ)⟩, rfl⟩, ?_⟩
  rintro ⟨⟨⟨_, ⟨u, rfl⟩⟩, _⟩, hJI⟩
  dsimp at hJI
  rw [← hJI]
  exact ClassGroup.mk_toPrincipalIdeal (R := ↥(sIntegersAbove F K S)) (K := K) u

omit [NumberField F] in
theorem exact_sPrincipalFixedIncl_sFractionalFixedToTransgressive (S : Finset (Place F)) :
    Function.Exact (sPrincipalFixedIncl F K S).toAdditive
      (sFractionalFixedToTransgressive F K S).toAdditive := by
  intro I
  have h : I.toMul ∈ (sPrincipalFixedIncl F K S).range ↔
      I.toMul ∈ (sFractionalFixedToTransgressive F K S).ker := by
    rw [ker_sFractionalFixedToTransgressive]
  rw [MonoidHom.mem_range, MonoidHom.mem_ker] at h
  change Additive.ofMul (sFractionalFixedToTransgressive F K S I.toMul) = 0 ↔
    ∃ x : Additive _, Additive.ofMul (sPrincipalFixedIncl F K S x.toMul) = I
  have h1 : Additive.ofMul (sFractionalFixedToTransgressive F K S I.toMul) = 0 ↔
      sFractionalFixedToTransgressive F K S I.toMul = 1 :=
    ⟨fun hz ↦ congrArg Additive.toMul hz, fun h1 ↦ congrArg Additive.ofMul h1⟩
  rw [h1]
  exact h.symm.trans ⟨fun ⟨x, hx⟩ ↦ ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x.toMul, congrArg Additive.toMul hx⟩⟩

private theorem sFractionalExtendedHom_toPrincipalIdeal (S : Finset (Place F)) (x : Fˣ) :
    sFractionalExtendedHom F K S (toPrincipalIdeal (sIntegers F S) F x) =
      toPrincipalIdeal (sIntegersAbove F K S) K (Units.map (algebraMap F K : F →* K) x) := by
  ext1
  rw [sFractionalExtendedHom_def]
  change FractionalIdeal.extendedHom K ↥(sIntegersAbove F K S)
      (toPrincipalIdeal (sIntegers F S) F x : FractionalIdeal (sIntegers F S)⁰ F) =
    (toPrincipalIdeal (sIntegersAbove F K S) K (Units.map (algebraMap F K : F →* K) x) :
      FractionalIdeal (sIntegersAbove F K S)⁰ K)
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.extendedHom_spanSingleton K (sIntegersAbove F K S) (x : F)]
  congr 1
  exact (DFunLike.congr_fun
    (IsLocalization.algebraMap_eq_map_map_submonoid (sIntegers F S)⁰ ↥(sIntegersAbove F K S) F K)
    (x : F)).symm

/-- Extension homomorphism $P(F)_S \to^* P(K)_S$ of principal $S$-fractional ideals. -/
noncomputable def sPrincipalExtendedHom (S : Finset (Place F)) :
    sPrincipalIdeals F S →* sPrincipalIdealsAbove F K S where
  toFun I := ⟨sFractionalExtendedHom F K S I.1, by
    rcases I.2 with ⟨x, hx⟩
    rw [← hx, sFractionalExtendedHom_toPrincipalIdeal]
    exact ⟨Units.map (algebraMap F K : F →* K) x, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Extension homomorphism $P(F)_S \to^* (P(K)_S)^G$ landing in $G$-fixed principal
$S$-fractional ideals. -/
noncomputable def sPrincipalExtendedHomToFixed (S : Finset (Place F)) :
    sPrincipalIdeals F S →* ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) :=
  (sPrincipalExtendedHom F K S).codRestrict (fixedSubgroup (K ≃ₐ[F] K)) fun I ↦
    (mem_fixedSubgroup_iff).mpr fun σ ↦ Subtype.ext (smul_sFractionalExtendedHom F K S σ I.1)

@[simp]
theorem coe_sPrincipalExtendedHomToFixed_apply (S : Finset (Place F))
    (I : sPrincipalIdeals F S) :
    ((sPrincipalExtendedHomToFixed F K S I : sPrincipalIdealsAbove F K S) :
      sFractionalIdealsAbove F K S) = sFractionalExtendedHom F K S I.1 := by
  simp only [sPrincipalExtendedHomToFixed, MonoidHom.codRestrict_apply]
  rfl

/-- Connecting homomorphism $(P(K)_S)^G \to H^1(G, U_{K,S})$ from
$0 \to U_{K,S} \to K^\times \to P(K)_S \to 0$. -/
noncomputable def sPrincipalFixedToH1SUnits (S : Finset (Place F)) :
    Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) →+
      groupCohomology.H1 (sUnitsRepAbove F K S) :=
  (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 0 1 rfl).hom.toAddMonoidHom.comp
    (h0EquivFixed (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S)).toAddMonoidHom

/-- Surjectivity of $(P(K)_S)^G \to H^1(G, U_{K,S})$ by Hilbert's Theorem 90. -/
theorem sPrincipalFixedToH1SUnits_surjective (S : Finset (Place F)) :
    Function.Surjective (sPrincipalFixedToH1SUnits F K S) := by
  have hzero : Limits.IsZero (groupCohomology (fieldUnitsRep F K) 1) := by
    simpa only [Rep.ofAlgebraAutOnUnits] using
      ModuleCat.isZero_of_subsingleton (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits F K))
  have hepi : Epi (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 0 1 rfl) :=
    groupCohomology.epi_δ_of_isZero (sUnitsPrincipalShortComplex_shortExact F K S) 0 hzero
  have hsurj : Function.Surjective
      (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 0 1 rfl).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  exact hsurj.comp (h0EquivFixed (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S)).surjective

private theorem units_fixed_iff_mem_range_algebraMap [IsGalois F K] (u : Kˣ) :
    (∀ σ : K ≃ₐ[F] K, σ • u = u) ↔ ∃ x : Fˣ, Units.map (algebraMap F K : F →* K) x = u := by
  constructor
  · intro hu
    have hfix : (u : K) ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ congrArg Units.val (hu σ)
    rw [IsGalois.fixedField_top] at hfix
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hfix
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact u.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  · rintro ⟨x, rfl⟩ σ
    exact Units.ext (σ.commutes (x : F))

/-- Kernel of $(P(K)_S)^G \to H^1(G, U_{K,S})$ equals the image of $P(F)_S \to (P(K)_S)^G$. -/
theorem ker_sPrincipalFixedToH1SUnits [IsGalois F K] (S : Finset (Place F)) :
    (sPrincipalFixedToH1SUnits F K S).ker =
      AddMonoidHom.range (sPrincipalExtendedHomToFixed F K S).toAdditive := by
  ext I
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change sPrincipalFixedToH1SUnits F K S (Additive.ofMul I.toMul) = 0 ↔
    ∃ x : Additive ↥(sPrincipalIdeals F S),
      Additive.ofMul (sPrincipalExtendedHomToFixed F K S x.toMul) = I
  have hzero := (groupCohomology.mapShortComplex₃
    (i := 0) (j := 1) (sUnitsPrincipalShortComplex_shortExact F K S) rfl).zero
  have hex := groupCohomology.mapShortComplex₃_exact
    (i := 0) (j := 1) (sUnitsPrincipalShortComplex_shortExact F K S) rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have h_ex : sPrincipalFixedToH1SUnits F K S (Additive.ofMul I.toMul) = 0 ↔
      ∃ y : groupCohomology.H0 (fieldUnitsRep F K),
        (groupCohomology.map (.id (K ≃ₐ[F] K)) (fieldUnitsToSPrincipalHom F K S) 0).hom y =
          h0EquivFixed (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) (Additive.ofMul I.toMul) := by
    refine ⟨fun h0 ↦ hex _ h0, fun ⟨y, hy⟩ ↦ ?_⟩
    change (groupCohomology.δ (sUnitsPrincipalShortComplex_shortExact F K S) 0 1 rfl).hom
      (h0EquivFixed (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) (Additive.ofMul I.toMul)) = 0
    rw [← hy]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hzero) y
  rw [h_ex]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := (h0EquivFixed (K ≃ₐ[F] K) Kˣ).surjective y
    have hnat := h0EquivFixed_naturality (fieldUnitsToSPrincipalMonoidHom F K S)
      (fun σ v ↦ Subtype.ext (smul_toPrincipalIdeal_sIntegersAbove F K S σ v).symm)
      (fieldUnitsToSPrincipalHom F K S) (fun _ ↦ rfl) u.toMul
    have heq : (⟨fieldUnitsToSPrincipalMonoidHom F K S u.toMul.1, _⟩ :
        ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) = I.toMul :=
      congrArg Additive.toMul ((h0EquivFixed (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S)).injective
        (hnat.symm.trans hy))
    obtain ⟨x, hx⟩ := (units_fixed_iff_mem_range_algebraMap F K u.toMul.1).mp
      ((mem_fixedSubgroup_iff).mp u.toMul.2)
    refine ⟨Additive.ofMul ⟨toPrincipalIdeal (sIntegers F S) F x, ⟨x, rfl⟩⟩,
      congrArg Additive.ofMul (Subtype.ext (Subtype.ext ?_))⟩
    have h1 : toPrincipalIdeal (sIntegersAbove F K S) K u.toMul.1 = I.toMul.1.1 :=
      congrArg (fun z : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ↦ z.1.1)
        heq
    change ((sPrincipalExtendedHomToFixed F K S
      ⟨toPrincipalIdeal (sIntegers F S) F x, ⟨x, rfl⟩⟩ : sPrincipalIdealsAbove F K S) :
        sFractionalIdealsAbove F K S) = I.toMul.1.1
    rw [coe_sPrincipalExtendedHomToFixed_apply, sFractionalExtendedHom_toPrincipalIdeal, hx, h1]
  · rintro ⟨x, hJ⟩
    have hJ' : sPrincipalExtendedHomToFixed F K S x.toMul = I.toMul :=
      congrArg Additive.toMul hJ
    obtain ⟨a, ha⟩ := x.toMul.2
    have hJ'' : sPrincipalExtendedHomToFixed F K S
        ⟨toPrincipalIdeal (sIntegers F S) F a, ⟨a, rfl⟩⟩ = I.toMul := by
      have hx_eq : x.toMul = ⟨toPrincipalIdeal (sIntegers F S) F a, ⟨a, rfl⟩⟩ :=
        Subtype.ext ha.symm
      rwa [← hx_eq]
    rw [← hJ'']
    let u : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := Kˣ)) :=
      ⟨Units.map (algebraMap F K : F →* K) a, (mem_fixedSubgroup_iff).mpr fun σ ↦
        Units.ext (σ.commutes (a : F))⟩
    refine ⟨h0EquivFixed (K ≃ₐ[F] K) Kˣ (Additive.ofMul u), ?_⟩
    have hnat := h0EquivFixed_naturality (fieldUnitsToSPrincipalMonoidHom F K S)
      (fun σ v ↦ Subtype.ext (smul_toPrincipalIdeal_sIntegersAbove F K S σ v).symm)
      (fieldUnitsToSPrincipalHom F K S) (fun _ ↦ rfl) u
    rw [hnat]
    congr 1
    apply congrArg Additive.ofMul
    ext1
    ext1
    exact (sFractionalExtendedHom_toPrincipalIdeal F K S a).symm

/-- Canonical isomorphism
$(P(K)_S)^G / P(F)_S \simeq^* \mathrm{Multiplicative}(H^1(G, U_{K,S}))$. -/
noncomputable def sPrincipalFixedQuotEquivH1SUnits [IsGalois F K] (S : Finset (Place F)) :
    (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ⧸
      (sPrincipalExtendedHomToFixed F K S).range) ≃*
      Multiplicative (groupCohomology.H1 (sUnitsRepAbove F K S)) :=
  (QuotientGroup.quotientMulEquivOfEq (Subgroup.ext fun x ↦ by
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    have h := SetLike.ext_iff.mp (ker_sPrincipalFixedToH1SUnits F K S) (Additive.ofMul x)
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range] at h
    change (∃ y, sPrincipalExtendedHomToFixed F K S y = x) ↔
      Multiplicative.ofAdd (sPrincipalFixedToH1SUnits F K S (Additive.ofMul x)) = 1
    rw [ofAdd_eq_one, h]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.toMul, congrArg Additive.toMul hy⟩⟩)).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (addToMulHom (sPrincipalFixedToH1SUnits F K S))
      (fun y ↦ ⟨(sPrincipalFixedToH1SUnits_surjective F K S y.toAdd).choose,
        Multiplicative.toAdd.injective
          (sPrincipalFixedToH1SUnits_surjective F K S y.toAdd).choose_spec⟩))

@[simp]
theorem sPrincipalFixedQuotEquivH1SUnits_mk [IsGalois F K] (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) :
    sPrincipalFixedQuotEquivH1SUnits F K S (QuotientGroup.mk I) =
      Multiplicative.ofAdd (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I)) := by
  simp only [sPrincipalFixedQuotEquivH1SUnits, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- Canonical additive isomorphism
$\mathrm{Additive}((P(K)_S)^G) / P(F)_S \simeq^+ H^1(G, U_{K,S})$. -/
noncomputable def sPrincipalFixedAddQuotEquivH1SUnits [IsGalois F K] (S : Finset (Place F)) :
    (Additive ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)) ⧸
      AddMonoidHom.range (sPrincipalExtendedHomToFixed F K S).toAdditive) ≃+
      groupCohomology.H1 (sUnitsRepAbove F K S) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_sPrincipalFixedToH1SUnits F K S).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (sPrincipalFixedToH1SUnits F K S) (sPrincipalFixedToH1SUnits_surjective F K S))

theorem sPrincipalFixedAddQuotEquivH1SUnits_mk [IsGalois F K] (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) :
    sPrincipalFixedAddQuotEquivH1SUnits F K S (QuotientAddGroup.mk (Additive.ofMul I)) =
      sPrincipalFixedToH1SUnits F K S (Additive.ofMul I) := by
  simp only [sPrincipalFixedAddQuotEquivH1SUnits, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

omit [NumberField F] in
/-- For a $G$-fixed principal $S$-fractional ideal $I = (\alpha)$, $\sigma(\alpha)\alpha^{-1}$ is an
$S$-unit for every $\sigma \in \mathrm{Aut}(K/F)$. -/
theorem smul_mul_inv_mem_sUnitsAbove_of_fixed (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)))
    (α : Kˣ) (hα : I.1.1 = toPrincipalIdeal (sIntegersAbove F K S) K α) (σ : K ≃ₐ[F] K) :
    σ • α * α⁻¹ ∈ sUnitsAbove F K S := by
  rw [← toPrincipalIdeal_sIntegersAbove_eq_one_iff]
  have hfix : σ • I.1.1 = I.1.1 := congrArg Subtype.val ((mem_fixedSubgroup_iff).mp I.2 σ)
  rw [map_mul, map_inv, ← smul_toPrincipalIdeal_sIntegersAbove, ← hα, hfix, mul_inv_cancel]

omit [NumberField F] in
/-- Explicit 1-cocycle representative for the image of $I = (\alpha) \in (P(K)_S)^G$ in
$H^1(G, U_{K,S})$. -/
theorem sPrincipalFixedToH1SUnits_eq_H1π (S : Finset (Place F))
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S)))
    (α : Kˣ) (hα : I.1.1 = toPrincipalIdeal (sIntegersAbove F K S) K α) :
    sPrincipalFixedToH1SUnits F K S (Additive.ofMul I) =
      groupCohomology.H1π (sUnitsRepAbove F K S)
        ⟨fun σ ↦ Additive.ofMul ⟨σ • α * α⁻¹,
          smul_mul_inv_mem_sUnitsAbove_of_fixed F K S I α hα σ⟩,
          groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
            (sUnitsPrincipalShortComplex_shortExact F K S)
            (y := (Additive.ofMul α : fieldUnitsRep F K)) (by
              ext σ
              let y : fieldUnitsRep F K := Additive.ofMul α
              change Additive.ofMul (σ • α * α⁻¹) = (fieldUnitsRep F K).ρ σ y - y
              rw [sub_eq_add_neg]
              change Additive.ofMul (σ • α * α⁻¹) = Additive.ofMul (σ • α) + -Additive.ofMul α
              rw [← ofMul_inv, ← ofMul_mul])⟩ := by
  let y : fieldUnitsRep F K := Additive.ofMul α
  let c : (K ≃ₐ[F] K) → sUnitsRepAbove F K S := fun σ ↦
    Additive.ofMul ⟨σ • α * α⁻¹, smul_mul_inv_mem_sUnitsAbove_of_fixed F K S I α hα σ⟩
  have hy : (sUnitsPrincipalShortComplex F K S).g.hom y =
      (addEquivInvariants (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) (Additive.ofMul I)).1 :=
    congrArg Additive.ofMul (Subtype.ext hα.symm)
  have hx : (sUnitsPrincipalShortComplex F K S).f.hom ∘ c =
      groupCohomology.d₀₁ (sUnitsPrincipalShortComplex F K S).X₂ y := by
    ext σ
    change Additive.ofMul (σ • α * α⁻¹) = (fieldUnitsRep F K).ρ σ y - y
    rw [sub_eq_add_neg]
    change Additive.ofMul (σ • α * α⁻¹) = Additive.ofMul (σ • α) + -Additive.ofMul α
    rw [← ofMul_inv, ← ofMul_mul]
  exact groupCohomology.δ₀_apply (sUnitsPrincipalShortComplex_shortExact F K S)
    (addEquivInvariants (K ≃ₐ[F] K) (sPrincipalIdealsAbove F K S) (Additive.ofMul I)) y hy c hx

end Proposition21

end Papers.arxiv_2312_09362
