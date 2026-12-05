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
public import Papers.arxiv_2312_09362.AvilesCohomology
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.SInteger.Factorization
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Local Unit Cohomology and Global-to-Local Compatibility (Lemma 2.10)

This module formalizes Lemma 2.10 (`main.tex:439-451`, `[Aviles, Lemma 2.2]`) from Ehsan
Shahoseini and Abbas Maarefparvar, *"The $S$-relative Pólya groups and $S$-Ostrowski quotients of
number fields"* (`arXiv:2312.09362v1`), together with the compatibility between the global
connecting map $(P(K)_S)^G \to H^1(G, U_{K,S})$, localization $H^1(G, U_{K,S}) \to
H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$, and the local isomorphism
$H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}}) \simeq \mathbb{Z}/e_{\mathfrak{p}(K/F)}\mathbb{Z}$.

## Main declarations

* `Papers.«arxiv-2312.09362».localUnitsRep`: the local unit group
  $U_{K_{\mathfrak{P}}} = \mathcal{O}_{K_{\mathfrak{P}}}^\times$ as a
  $G_{\mathfrak{P}}$-representation.
* `Papers.«arxiv-2312.09362».localUnitH1EquivZMod` and
  `Papers.«arxiv-2312.09362».zmodEquivLocalUnitH1`: Lemma 2.10 (`main.tex:439-451`),
  $\mathbb{Z}/e_{\mathfrak{p}(K/F)}\mathbb{Z} \simeq^+
  H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$.
* `Papers.«arxiv-2312.09362».sUnitsH1ToLocalUnitH1`: the localization map
  $H^1(G, U_{K,S}) \to H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$.
* `Papers.«arxiv-2312.09362».localUnitH1EquivZMod_sUnitsH1ToLocalUnitH1_sPrincipalFixedToH1SUnits`:
  valuation compatibility on $(P(K)_S)^G$.
-/

public section

namespace Papers.arxiv_2312_09362

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Papers.arxiv_2312_09362 Pointwise nonZeroDivisors

private def moduleIsoToAddEquiv' {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_add' := map_add e.hom.hom

private theorem h0IsoOfIsTrivial_hom_inv {G : Type} [Group G] (A : Rep ℤ G) [A.IsTrivial]
    (x : A) :
    (groupCohomology.H0IsoOfIsTrivial A).hom
        ((groupCohomology.H0IsoOfIsTrivial A).inv x) = x :=
  LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (Iso.inv_hom_id (groupCohomology.H0IsoOfIsTrivial A))) x

private def addEquivInvariants' (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M] :
    Additive ↥(fixedSubgroup G (M := M)) ≃+ (Rep.ofMulDistribMulAction G M).ρ.invariants where
  toFun x := ⟨Additive.ofMul x.toMul.1, fun σ ↦
    congrArg Additive.ofMul ((mem_fixedSubgroup_iff).mp x.toMul.2 σ)⟩
  invFun y := Additive.ofMul ⟨y.1.toMul, (mem_fixedSubgroup_iff).mpr fun σ ↦
    congrArg Additive.toMul (y.2 σ)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def h0EquivFixed' (G M : Type) [Group G] [CommGroup M]
    [MulDistribMulAction G M] :
    Additive ↥(fixedSubgroup G (M := M)) ≃+ groupCohomology.H0 (Rep.ofMulDistribMulAction G M) :=
  (addEquivInvariants' G M).trans
    (moduleIsoToAddEquiv' (groupCohomology.H0Iso (Rep.ofMulDistribMulAction G M)).symm)

section Lemma210

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- The local unit group $U_{K_{\mathfrak{P}}} = \mathcal{O}_{K_{\mathfrak{P}}}^\times$ as an
integral $\mathrm{Aut}(K_{\mathfrak{P}}/F_{\mathfrak{p}})$-representation. -/
noncomputable abbrev localUnitsRep (p : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] :
    Rep ℤ (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K) :=
  Rep.ofMulDistribMulAction _ (TauCeti.unitFiltration (P.adicCompletion K) 0)

omit [NumberField F] [NumberField K] in
private theorem under_eq_of_liesOver (p : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] : P.under (𝓞 F) = p :=
  HeightOneSpectrum.ext (Ideal.LiesOver.over (P := P.asIdeal) (p := p.asIdeal)).symm

omit [NumberField F] [NumberField K] in
/-- For $\mathfrak{p} \notin S$ and $\mathfrak{P} \mid \mathfrak{p}$, $\mathfrak{P}$ does not lie
above any finite prime in $S$. -/
theorem notMem_primesAbove_of_liesOver (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F))
    (hp : Sum.inl p ∉ S) (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    P ∉ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
      (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
  rw [mem_primesAbove_iff, under_eq_of_liesOver F K p P, Finset.mem_coe, mem_finitePlaces_iff]
  exact hp

/-- Canonical connecting homomorphism $\mathbb{Z} \to^+ H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$
from the local valuation exact sequence `TauCeti.unitsValuationSequence`. -/
noncomputable def localUnitCohomologyConnecting (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    ℤ →+ groupCohomology.H1 (localUnitsRep F K p P) :=
  (groupCohomology.δ (TauCeti.unitsValuationSequence_shortExact
    (p.adicCompletion F) (P.adicCompletion K)) 0 1 rfl).hom.toAddMonoidHom.comp
    (moduleIsoToAddEquiv' (groupCohomology.H0IsoOfIsTrivial
      (Rep.trivial ℤ (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K)
        ℤ)).symm).toAddMonoidHom

theorem localUnitCohomologyConnecting_surjective [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    Function.Surjective (localUnitCohomologyConnecting F K p P) := by
  have : IsGalois (p.adicCompletion F) (P.adicCompletion K) :=
    HeightOneSpectrum.isGalois_adicCompletion p P
  have hzero : Limits.IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K)
        (P.adicCompletion K)ˣ) 1) := by
    simpa only [Rep.ofAlgebraAutOnUnits] using ModuleCat.isZero_of_subsingleton
      (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits (p.adicCompletion F) (P.adicCompletion K)))
  have hepi : Epi (groupCohomology.δ (TauCeti.unitsValuationSequence_shortExact
      (p.adicCompletion F) (P.adicCompletion K)) 0 1 rfl) :=
    groupCohomology.epi_δ_of_isZero _ 0 hzero
  have hsurj : Function.Surjective (groupCohomology.δ (TauCeti.unitsValuationSequence_shortExact
      (p.adicCompletion F) (P.adicCompletion K)) 0 1 rfl).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  exact hsurj.comp (moduleIsoToAddEquiv' (groupCohomology.H0IsoOfIsTrivial _).symm).surjective

private theorem localUnitsValuation_h0_apply [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal]
    (x₀ : (p.adicCompletion F)ˣ) :
    (groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial ℤ (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K) ℤ)).hom
        ((groupCohomology.map
          (.id (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K))
          (TauCeti.unitsValuationHom (p.adicCompletion F) (P.adicCompletion K)) 0).hom
          (h0EquivFixed' (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K)
            (P.adicCompletion K)ˣ (Additive.ofMul
              ⟨Units.map (algebraMap (p.adicCompletion F) (P.adicCompletion K) :
                p.adicCompletion F →* P.adicCompletion K) x₀,
                (mem_fixedSubgroup_iff).mpr fun τ ↦ Units.ext (τ.commutes x₀)⟩))) =
      ((p.asIdeal.ramificationIdxIn (𝓞 K) : ℕ) : ℤ) *
        (TauCeti.normalizedValuation (p.adicCompletion F) x₀).toAdd := by
  let K_p := p.adicCompletion F
  let L_P := P.adicCompletion K
  let u : ↥(fixedSubgroup (L_P ≃ₐ[K_p] L_P) (M := L_Pˣ)) :=
    ⟨Units.map (algebraMap K_p L_P : K_p →* L_P) x₀, (mem_fixedSubgroup_iff).mpr fun τ ↦
      Units.ext (τ.commutes x₀)⟩
  have hc := groupCohomology.map_H0Iso_hom_f_apply (.id (L_P ≃ₐ[K_p] L_P))
    (TauCeti.unitsValuationHom K_p L_P)
    (h0EquivFixed' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul u))
  have hlhs : (groupCohomology.H0IsoOfIsTrivial
      (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).hom
      ((groupCohomology.map (.id (L_P ≃ₐ[K_p] L_P))
        (TauCeti.unitsValuationHom K_p L_P) 0).hom
        (h0EquivFixed' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul u))) =
      (TauCeti.unitsValuationHom K_p L_P).hom
        (addEquivInvariants' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul u)).1 := by
    refine hc.trans (congrArg (TauCeti.unitsValuationHom K_p L_P).hom ?_)
    exact congrArg Subtype.val (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (Iso.inv_hom_id (groupCohomology.H0Iso _)))
      (addEquivInvariants' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul u)))
  rw [hlhs, TauCeti.unitsValuationHom_apply]
  change (TauCeti.normalizedValuation L_P
    (Units.map (algebraMap K_p L_P : K_p →* L_P) x₀)).toAdd = _
  rw [TauCeti.toAdd_normalizedValuation_algebraMap,
    HeightOneSpectrum.ramificationIndex_adicCompletion p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx (A := 𝓞 F) (B := 𝓞 K)
      (G := K ≃ₐ[F] K) p.asIdeal P.asIdeal]

theorem ker_localUnitCohomologyConnecting [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    (localUnitCohomologyConnecting F K p P).ker =
      (Int.castAddHom (ZMod (p.asIdeal.ramificationIdxIn (𝓞 K)))).ker := by
  have : IsGalois (p.adicCompletion F) (P.adicCompletion K) :=
    HeightOneSpectrum.isGalois_adicCompletion p P
  let K_p := p.adicCompletion F
  let L_P := P.adicCompletion K
  let hSeq := TauCeti.unitsValuationSequence_shortExact K_p L_P
  ext n
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Int.coe_castAddHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzero := (groupCohomology.mapShortComplex₃ (i := 0) (j := 1) hSeq rfl).zero
  have hex := groupCohomology.mapShortComplex₃_exact (i := 0) (j := 1) hSeq rfl
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have h_ex : localUnitCohomologyConnecting F K p P n = 0 ↔
      ∃ y : groupCohomology.H0 (Rep.ofMulDistribMulAction (L_P ≃ₐ[K_p] L_P) L_Pˣ),
        (groupCohomology.map (.id (L_P ≃ₐ[K_p] L_P))
          (TauCeti.unitsValuationHom K_p L_P) 0).hom y =
          (groupCohomology.H0IsoOfIsTrivial
            (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).inv n := by
    refine ⟨fun h0 ↦ hex _ h0, fun ⟨y, hy⟩ ↦ ?_⟩
    change (groupCohomology.δ hSeq 0 1 rfl).hom
      ((groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).inv n) = 0
    rw [← hy]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hzero) y
  rw [h_ex]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := (h0EquivFixed' (L_P ≃ₐ[K_p] L_P) L_Pˣ).surjective y
    have hfix : (u.toMul.1 : L_P) ∈ IntermediateField.fixedField (⊤ : Subgroup (L_P ≃ₐ[K_p] L_P)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun τ _ ↦
        congrArg Units.val ((mem_fixedSubgroup_iff).mp u.toMul.2 τ)
    rw [IsGalois.fixedField_top] at hfix
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hfix
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact u.toMul.1.ne_zero hx.symm
    let x₀ : (p.adicCompletion F)ˣ := Units.mk0 x hx0
    let u₀ : ↥(fixedSubgroup (L_P ≃ₐ[K_p] L_P) (M := L_Pˣ)) :=
      ⟨Units.map (algebraMap K_p L_P : K_p →* L_P) x₀, (mem_fixedSubgroup_iff).mpr fun τ ↦
        Units.ext (τ.commutes x₀)⟩
    have hu_eq : u = Additive.ofMul u₀ :=
      congrArg Additive.ofMul (Subtype.ext (Units.ext hx.symm))
    have hval := localUnitsValuation_h0_apply F K p P x₀
    change (groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).hom
        ((groupCohomology.map (.id (L_P ≃ₐ[K_p] L_P))
          (TauCeti.unitsValuationHom K_p L_P) 0).hom
          (h0EquivFixed' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul u₀))) = _ at hval
    rw [← hu_eq, hy, h0IsoOfIsTrivial_hom_inv] at hval
    exact ⟨Multiplicative.toAdd (TauCeti.normalizedValuation (p.adicCompletion F) x₀), hval⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨x₀, hx₀⟩ :=
      TauCeti.normalizedValuation_surjective (K := p.adicCompletion F) (Multiplicative.ofAdd k)
    refine ⟨h0EquivFixed' (L_P ≃ₐ[K_p] L_P) L_Pˣ (Additive.ofMul
      ⟨Units.map (algebraMap K_p L_P : K_p →* L_P) x₀,
        (mem_fixedSubgroup_iff).mpr fun τ ↦ Units.ext (τ.commutes x₀)⟩), ?_⟩
    have hinj : Function.Injective (groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [localUnitsValuation_h0_apply F K p P x₀, hx₀, toAdd_ofAdd, h0IsoOfIsTrivial_hom_inv]

/-- Lemma 2.10 (`main.tex:439-451`, `[Aviles, Lemma 2.2]`): canonical isomorphism
$H^1(G_{\mathfrak{P}},
  U_{K_{\mathfrak{P}}}) \simeq^+ \mathbb{Z}/e_{\mathfrak{p}(K/F)}\mathbb{Z}$. -/
noncomputable def localUnitH1EquivZMod [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    groupCohomology.H1 (localUnitsRep F K p P) ≃+ ZMod (p.asIdeal.ramificationIdxIn (𝓞 K)) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective
    (localUnitCohomologyConnecting F K p P)
    (localUnitCohomologyConnecting_surjective F K p P)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (ker_localUnitCohomologyConnecting F K p P)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective
        (Int.castAddHom (ZMod (p.asIdeal.ramificationIdxIn (𝓞 K)))) ZMod.intCast_surjective))

@[simp]
theorem localUnitH1EquivZMod_connecting [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] (n : ℤ) :
    localUnitH1EquivZMod F K p P (localUnitCohomologyConnecting F K p P n) =
      (n : ZMod (p.asIdeal.ramificationIdxIn (𝓞 K))) := by
  dsimp [localUnitH1EquivZMod]
  have hsymm : (QuotientAddGroup.quotientKerEquivOfSurjective
      (localUnitCohomologyConnecting F K p P)
      (localUnitCohomologyConnecting_surjective F K p P)).symm
      (localUnitCohomologyConnecting F K p P n) = QuotientAddGroup.mk n :=
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (localUnitCohomologyConnecting F K p P)
      (localUnitCohomologyConnecting_surjective F K p P)).symm_apply_apply (QuotientAddGroup.mk n)
  rw [hsymm, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- Lemma 2.10 (`main.tex:439-451`): canonical isomorphism
$\mathbb{Z}/e_{\mathfrak{p}(K/F)}\mathbb{Z} \simeq^+ H^1(G_{\mathfrak{P}},
  U_{K_{\mathfrak{P}}})$. -/
noncomputable def zmodEquivLocalUnitH1 [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    ZMod (p.asIdeal.ramificationIdxIn (𝓞 K)) ≃+ groupCohomology.H1 (localUnitsRep F K p P) :=
  (localUnitH1EquivZMod F K p P).symm

/-- Lemma 2.10 (`main.tex:439-451`) for a ramified finite prime $\mathfrak{p} \in R_{K/F}$. -/
noncomputable def zmodEquivLocalUnitH1OfRamified [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (_hp : p ∈ TauCeti.NumberField.ramifiedSupport F K) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] :
    ZMod (p.asIdeal.ramificationIdxIn (𝓞 K)) ≃+ groupCohomology.H1 (localUnitsRep F K p P) :=
  zmodEquivLocalUnitH1 F K p P

/-- Embedding of the local Galois group $G_{\mathfrak{P}}$ into $\mathrm{Aut}(K/F)$ via the
decomposition group of $\mathfrak{P}$. -/
noncomputable def decompositionResHom [IsGalois F K] (p : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal] :
    (P.adicCompletion K ≃ₐ[p.adicCompletion F] P.adicCompletion K) →* (K ≃ₐ[F] K) :=
  (MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal).subtype.comp
    (HeightOneSpectrum.decompositionEquiv p P).symm.toMonoidHom

private noncomputable def sUnitsToLocalUnitsMonoidHom (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] :
    sUnitsAbove F K S →* TauCeti.unitFiltration (P.adicCompletion K) 0 where
  toFun a :=
    ⟨Units.map (algebraMap K (P.adicCompletion K) : K →* P.adicCompletion K) a.1,
      (HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff P a.1).mpr
        ((Set.mem_unit_iff _ K).mp a.2 P (notMem_primesAbove_of_liesOver F K S p hp P))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

omit [NumberField F] in
@[simp]
private theorem coe_sUnitsToLocalUnitsMonoidHom (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] (a : sUnitsAbove F K S) :
    ((sUnitsToLocalUnitsMonoidHom F K S p hp P a :
      TauCeti.unitFiltration (P.adicCompletion K) 0) : (P.adicCompletion K)ˣ) =
      Units.map (algebraMap K (P.adicCompletion K) : K →* P.adicCompletion K) a.1 :=
  rfl

/-- Restriction morphism from $U_{K,S}$ (restricted along the decomposition group embedding) to
$U_{K_{\mathfrak{P}}}$. -/
noncomputable def sUnitsToLocalUnitsMap [IsGalois F K] (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] :
    Rep.res (decompositionResHom F K p P) (sUnitsRepAbove F K S) ⟶ localUnitsRep F K p P :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (sUnitsToLocalUnitsMonoidHom F K S p hp P).toAdditive.toIntLinearMap fun τ a ↦ by
      refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
      let σ : MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal :=
        (HeightOneSpectrum.decompositionEquiv p P).symm τ
      let a₀ : sUnitsAbove F K S := a.toMul
      let ga₀ : sUnitsAbove F K S :=
        (((sUnitsRepAbove F K S).ρ (decompositionResHom F K p P τ)) a).toMul
      have hτ : τ = HeightOneSpectrum.decompositionHom p P σ := by
        rw [← HeightOneSpectrum.coe_decompositionEquiv]
        exact ((HeightOneSpectrum.decompositionEquiv p P).apply_symm_apply τ).symm
      have hL : (((sUnitsToLocalUnitsMonoidHom F K S p hp P ga₀ :
            TauCeti.unitFiltration (P.adicCompletion K) 0) : (P.adicCompletion K)ˣ) :
            P.adicCompletion K) =
          algebraMap K (P.adicCompletion K) ((σ : K ≃ₐ[F] K) (a₀.1 : K)) := by
        rw [coe_sUnitsToLocalUnitsMonoidHom]
        change algebraMap K (P.adicCompletion K)
          (((((σ : K ≃ₐ[F] K) • a₀ : sUnitsAbove F K S) : Kˣ) : K)) = _
        rw [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove]
        rfl
      have hR : (((τ • sUnitsToLocalUnitsMonoidHom F K S p hp P a₀ :
          TauCeti.unitFiltration (P.adicCompletion K) 0) : (P.adicCompletion K)ˣ) :
            P.adicCompletion K) =
          τ (algebraMap K (P.adicCompletion K) (a₀.1 : K)) := by
        rw [AlgEquiv.coe_smul_unitFiltration, coe_sUnitsToLocalUnitsMonoidHom]
        rfl
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [hτ, HeightOneSpectrum.decompositionHom_algebraMap]

/-- Localization homomorphism $H^1(G, U_{K,S}) \to^+ H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$
(`main.tex:468`). -/
noncomputable def sUnitsH1ToLocalUnitH1 [IsGalois F K] (S : Finset (Place F))
    (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S) (P : HeightOneSpectrum (𝓞 K))
    [P.asIdeal.LiesOver p.asIdeal] :
    groupCohomology.H1 (sUnitsRepAbove F K S) →+ groupCohomology.H1 (localUnitsRep F K p P) :=
  (groupCohomology.map (decompositionResHom F K p P)
    (sUnitsToLocalUnitsMap F K S p hp P) 1).hom.toAddMonoidHom

/-- Compatibility of the global connecting map $(P(K)_S)^G \to H^1(G, U_{K,S})$, localization
$H^1(G, U_{K,S}) \to H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}})$, and the local isomorphism
$H^1(G_{\mathfrak{P}}, U_{K_{\mathfrak{P}}}) \simeq \mathbb{Z}/e_{\mathfrak{p}(K/F)}\mathbb{Z}$. -/
theorem localUnitH1EquivZMod_sUnitsH1ToLocalUnitH1_sPrincipalFixedToH1SUnits [IsGalois F K]
    (S : Finset (Place F)) (p : HeightOneSpectrum (𝓞 F)) (hp : Sum.inl p ∉ S)
    (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal]
    (I : ↥(fixedSubgroup (K ≃ₐ[F] K) (M := sPrincipalIdealsAbove F K S))) :
    localUnitH1EquivZMod F K p P
        (sUnitsH1ToLocalUnitH1 F K S p hp P (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I))) =
      (FractionalIdeal.count K
        (IsDedekindDomain.integerPrimeOverOfNotMem K
          (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
            (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))))
          (notMem_primesAbove_of_liesOver F K S p hp P))
        (I.1.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) :
        ZMod (p.asIdeal.ramificationIdxIn (𝓞 K))) := by
  rcases I.1.2 with ⟨α, hα⟩
  have hα' : I.1.1 = toPrincipalIdeal (sIntegersAbove F K S) K α := hα.symm
  let c₀ : groupCohomology.cocycles₁ (sUnitsRepAbove F K S) :=
    ⟨fun σ ↦ Additive.ofMul ⟨σ • α * α⁻¹, smul_mul_inv_mem_sUnitsAbove_of_fixed F K S I α hα' σ⟩,
      groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ (sUnitsPrincipalShortComplex_shortExact F K S)
        (y := (Additive.ofMul α : fieldUnitsRep F K)) (by
          ext σ
          let x : Additive (sUnitsAbove F K S) := Additive.ofMul
            ⟨σ • α * α⁻¹, smul_mul_inv_mem_sUnitsAbove_of_fixed F K S I α hα' σ⟩
          let y : fieldUnitsRep F K := Additive.ofMul α
          refine (sUnitsInclHom_apply F K S x).trans ?_
          change Additive.ofMul (σ • α * α⁻¹) = (fieldUnitsRep F K).ρ σ y - y
          rw [sub_eq_add_neg]
          change Additive.ofMul (σ • α * α⁻¹) = Additive.ofMul (σ • α) + -Additive.ofMul α
          rw [← ofMul_inv, ← ofMul_mul])⟩
  have hc_h1 : sUnitsH1ToLocalUnitH1 F K S p hp P
      (sPrincipalFixedToH1SUnits F K S (Additive.ofMul I)) =
      groupCohomology.H1π (localUnitsRep F K p P)
        (groupCohomology.mapCocycles₁ (decompositionResHom F K p P)
          (sUnitsToLocalUnitsMap F K S p hp P) c₀) := by
    rw [sPrincipalFixedToH1SUnits_eq_H1π F K S I α hα']
    exact groupCohomology.H1π_comp_map_apply (decompositionResHom F K p P)
      (sUnitsToLocalUnitsMap F K S p hp P) c₀
  let K_p := p.adicCompletion F
  let L_P := P.adicCompletion K
  let β : L_Pˣ := Units.map (algebraMap K L_P : K →* L_P) α
  let β₀ : (TauCeti.unitsValuationSequence K_p L_P).X₂ := Additive.ofMul β
  let n : ℤ := (TauCeti.normalizedValuation L_P β).toAdd
  let z : ↥(Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ).ρ.invariants := ⟨n, fun _ ↦ rfl⟩
  let c_loc : groupCohomology.cocycles₁ (localUnitsRep F K p P) :=
    groupCohomology.mapCocycles₁ (decompositionResHom F K p P)
      (sUnitsToLocalUnitsMap F K S p hp P) c₀
  have hy : (TauCeti.unitsValuationSequence K_p L_P).g.hom β₀ = z.1 := by
    rw [TauCeti.unitsValuationSequence_g]
    exact TauCeti.unitsValuationHom_apply K_p L_P β₀
  have hx : (TauCeti.unitsValuationSequence K_p L_P).f.hom ∘
      (c_loc : (L_P ≃ₐ[K_p] L_P) → (TauCeti.unitsValuationSequence K_p L_P).X₁) =
      groupCohomology.d₀₁ (TauCeti.unitsValuationSequence K_p L_P).X₂ β₀ := by
    ext τ
    dsimp only [Function.comp_apply]
    let σ : MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal :=
      (HeightOneSpectrum.decompositionEquiv p P).symm τ
    let uσ : sUnitsAbove F K S := ⟨(σ : K ≃ₐ[F] K) • α * α⁻¹,
      smul_mul_inv_mem_sUnitsAbove_of_fixed F K S I α hα' (σ : K ≃ₐ[F] K)⟩
    have hL : ((TauCeti.unitsValuationSequence K_p L_P).f.hom (c_loc τ) : Additive L_Pˣ) =
        Additive.ofMul ((sUnitsToLocalUnitsMonoidHom F K S p hp P uσ :
          TauCeti.unitFiltration L_P 0) : L_Pˣ) := by
      rw [TauCeti.unitsValuationSequence_f]
      change (TauCeti.unitFiltrationZeroIncl K_p L_P).hom (c_loc τ) = _
      dsimp only [c_loc]
      rw [groupCohomology.coe_mapCocycles₁]
      exact TauCeti.unitFiltrationZeroIncl_apply K_p L_P _
    have hR : (groupCohomology.d₀₁ (TauCeti.unitsValuationSequence K_p L_P).X₂ β₀ τ :
          Additive L_Pˣ) =
        Additive.ofMul (τ • β * β⁻¹) := by
      change (TauCeti.unitsValuationSequence K_p L_P).X₂.ρ τ β₀ - β₀ = _
      rw [sub_eq_add_neg]
      change Additive.ofMul (τ • β) + -Additive.ofMul β = _
      rw [← ofMul_inv, ← ofMul_mul]
    have hτ : τ = HeightOneSpectrum.decompositionHom p P σ := by
      rw [← HeightOneSpectrum.coe_decompositionEquiv]
      exact ((HeightOneSpectrum.decompositionEquiv p P).apply_symm_apply τ).symm
    have hτ_alg : τ (algebraMap K L_P (α : K)) =
        algebraMap K L_P ((σ : K ≃ₐ[F] K) (α : K)) := by
      rw [hτ, HeightOneSpectrum.decompositionHom_algebraMap]
    refine hL.trans (Eq.trans (congrArg Additive.ofMul (Units.ext ?_)) hR.symm)
    rw [coe_sUnitsToLocalUnitsMonoidHom, Units.coe_map, MonoidHom.coe_ofClass]
    simp only [uσ, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
      MonoidHom.coe_ofClass, AlgEquiv.smul_units_def, map_mul, map_inv₀, hτ_alg, β]
    rfl
  have hδ := groupCohomology.δ₀_apply
    (TauCeti.unitsValuationSequence_shortExact K_p L_P) z β₀ hy
    (c_loc : (L_P ≃ₐ[K_p] L_P) → (TauCeti.unitsValuationSequence K_p L_P).X₁) hx
  have hconn : groupCohomology.H1π (localUnitsRep F K p P) c_loc =
      localUnitCohomologyConnecting F K p P n := by
    have hL : groupCohomology.H1π (localUnitsRep F K p P) c_loc =
        groupCohomology.H1π (TauCeti.unitsValuationSequence K_p L_P).X₁
          ⟨(c_loc : (L_P ≃ₐ[K_p] L_P) → (TauCeti.unitsValuationSequence K_p L_P).X₁), c_loc.2⟩ :=
      rfl
    have h1 : localUnitCohomologyConnecting F K p P n =
        (groupCohomology.δ (TauCeti.unitsValuationSequence_shortExact K_p L_P) 0 1 rfl).hom
          ((groupCohomology.H0IsoOfIsTrivial
            (Rep.trivial ℤ (L_P ≃ₐ[K_p] L_P) ℤ)).inv n) := rfl
    rw [h1, groupCohomology.H0IsoOfIsTrivial_inv_apply]
    exact hL.trans hδ.symm
  rw [hc_h1]
  change localUnitH1EquivZMod F K p P (groupCohomology.H1π (localUnitsRep F K p P) c_loc) = _
  rw [hconn, localUnitH1EquivZMod_connecting]
  have hcount : (n : ℤ) = FractionalIdeal.count K
      (IsDedekindDomain.integerPrimeOverOfNotMem K
        (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))))
        (notMem_primesAbove_of_liesOver F K S p hp P))
      (I.1.1 : FractionalIdeal (sIntegersAbove F K S)⁰ K) := by
    have hn_eq : (n : ℤ) = -WithZero.log (P.valuation K (α : K)) := by
      have hlog := congrArg WithZero.log (P.coe_normalizedValuation_unitsMap_algebraMap α)
      rw [WithZero.log_inv] at hlog
      exact hlog
    rw [hn_eq, hα', ← IsDedekindDomain.valuation_integerPrimeOverOfNotMem (R := 𝓞 K) K
      (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))))
      (notMem_primesAbove_of_liesOver F K S p hp P) (α : K),
      ← FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation
        (A := ↥(sIntegersAbove F K S))]
  exact congrArg Int.cast hcount

end Lemma210

end Papers.arxiv_2312_09362
