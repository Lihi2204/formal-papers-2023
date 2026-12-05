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
public import Papers.arxiv_2312_09362.SBrzSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import PaperLib.NumberTheory.ClassFieldTheory.PrincipalIdealTheorem
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.OrdinaryUnits
import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Archimedean
import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Units
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

/-!
# Applications of the $S$-BRZ Sequence: Iwasawa–Khare–Prasad, Tannaka, and $S$-Hilbert 94

This module formalizes all remaining results in Section 2 of Ehsan Shahoseini and Abbas
Maarefparvar, *"The $S$-relative Pólya groups and $S$-Ostrowski quotients of number fields"*
(`arXiv:2312.09362v1`), namely Theorems 2.13, 2.15, 2.16, and 2.17, together with the true
cohomological companion to Corollary 2.14 (which is refuted in `Counterexamples.lean`).

## Main results

* `Papers.«arxiv-2312.09362».sKerSCapitulationEquivH1SUnits`,
  `Papers.«arxiv-2312.09362».isSOstrowskiExtension_of_isUnramifiedOutside`:
  Theorem 2.13 (`main.tex:503-510`), generalizing Iwasawa–Khare–Prasad to $S$-integers.
* `Papers.«arxiv-2312.09362».cokerSCapitulationEquivH1Principal_of_isUnramifiedOutside`,
  `Papers.«arxiv-2312.09362».cokerSCapitulationEquivKerH2_of_isUnramifiedOutside`:
  true cohomological companion to Corollary 2.14 (`main.tex:516-530`), identifying
  $\mathrm{Coker}(\epsilon_{K/F,S})$ with $\mathrm{Ker}(H^2(G, U_{K,S}) \to H^2(G, K^\times))$.
* `Papers.«arxiv-2312.09362».h1SUnitsEquivSClassGroup`:
  Theorem 2.15 (`main.tex:534-540`), generalizing Iwasawa's isomorphism to ray class fields
  and $S$-ideal class groups.
* `Papers.«arxiv-2312.09362».rayClassGalToH1SUnits`,
  `Papers.«arxiv-2312.09362».rayClassGalToH1SUnits_surjective`:
  Theorem 2.16 (`main.tex:554-560`), generalizing Tannaka's surjection to ray class fields.
* `Papers.«arxiv-2312.09362».sHilbert94`:
  Theorem 2.17 (`main.tex:582-609`), the $S$-unit generalization of Hilbert's Theorem 94.
-/

public section

namespace Papers.arxiv_2312_09362

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.TateCohomology
open scoped AdicCompletionExtension Papers.arxiv_2312_09362 Pointwise nonZeroDivisors

private def moduleIsoToAddEquiv' {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_add' := map_add e.hom.hom

/-! ### Theorem 2.13 and True Companion to Corollary 2.14 -/

section Theorem213AndCompanion214

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

omit [IsGalois F K] in
private theorem subsingleton_ramifiedOutsideQuotient_of_isUnramifiedOutside
    {S : Finset (Place F)} (h : IsUnramifiedOutside F K S) :
    Subsingleton (ramifiedOutsideQuotient F K S) := by
  have hempty : IsEmpty {p : HeightOneSpectrum (𝓞 F) //
      p ∈ TauCeti.NumberField.ramifiedSupport F K ∧ Sum.inl p ∉ S} :=
    ⟨fun p ↦ p.2.2 ((mem_finitePlaces_iff F).mp (((isUnramifiedOutside_iff F K S).mp h).1 p.2.1))⟩
  refine ⟨fun x y ↦ ?_⟩
  ext p
  exact hempty.elim p

/-- Theorem 2.13 (`main.tex:503-510`, first isomorphism): if $K/F$ is unramified outside $S$, then
$\mathrm{Additive}(\mathrm{Ker}(\epsilon_{K/F,S})) \simeq^+ H^1(G, U_{K,S})$. -/
noncomputable def sKerSCapitulationEquivH1SUnits (S : Finset (Place F))
    (h : IsUnramifiedOutside F K S) :
    Additive ↥(sCapitulationMap F K S).ker ≃+ groupCohomology.H1 (sUnitsRepAbove F K S) := by
  have : Subsingleton (ramifiedOutsideQuotient F K S) :=
    subsingleton_ramifiedOutsideQuotient_of_isUnramifiedOutside F K h
  have hbij : Function.Bijective (sBrzKerToH1SUnits F K S) := by
    refine ⟨sBrzKerToH1SUnits_injective F K S, fun y ↦ ?_⟩
    have hy0 : sBrzH1SUnitsToRamifiedQuot F K S y = 0 := Subsingleton.elim _ _
    exact (exact_sBrzKerToH1SUnits_sBrzH1SUnitsToRamifiedQuot F K S y).mp hy0
  exact (MulEquiv.toAdditive (MulEquiv.subgroupCongr (ker_sCapitulationMap F K S))).trans
    (AddEquiv.ofBijective (sBrzKerToH1SUnits F K S) hbij)

/-- Multiplicative version of Theorem 2.13 (`main.tex:503-510`):
$\mathrm{Ker}(\epsilon_{K/F,S}) \simeq^* \mathrm{Multiplicative}(H^1(G, U_{K,S}))$. -/
noncomputable def sKerSCapitulationMulEquivH1SUnits (S : Finset (Place F))
    (h : IsUnramifiedOutside F K S) :
    ↥(sCapitulationMap F K S).ker ≃* Multiplicative (groupCohomology.H1 (sUnitsRepAbove F K S)) :=
  MulEquiv.toAdditive.symm (sKerSCapitulationEquivH1SUnits F K S h)

/-- Theorem 2.13 (`main.tex:503-510`, second statement): if $K/F$ is unramified outside $S$, then
$\mathrm{Ost}(K/F)_S$ is trivial. -/
theorem subsingleton_sOstrowskiQuotient_of_isUnramifiedOutside (S : Finset (Place F))
    (h : IsUnramifiedOutside F K S) : Subsingleton (sOstrowskiQuotient F K S) := by
  have : Subsingleton (ramifiedOutsideQuotient F K S) :=
    subsingleton_ramifiedOutsideQuotient_of_isUnramifiedOutside F K h
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨ya, hya⟩ := sBrzRamifiedQuotToOstrowski_surjective F K S (Additive.ofMul a)
  obtain ⟨yb, hyb⟩ := sBrzRamifiedQuotToOstrowski_surjective F K S (Additive.ofMul b)
  have hy : ya = yb := Subsingleton.elim ya yb
  exact Additive.ofMul.injective (hya.symm.trans (by rw [hy, hyb]))

/-- Theorem 2.13 (`main.tex:503-510`): if $K/F$ is unramified outside $S$, then $K/F$ is
$S$-Ostrowski. -/
theorem isSOstrowskiExtension_of_isUnramifiedOutside (S : Finset (Place F))
    (h : IsUnramifiedOutside F K S) : IsSOstrowskiExtension F K S := by
  rw [isSOstrowskiExtension_iff_sRelPolyaGroup_le, ← Subgroup.subgroupOf_eq_top,
    ← QuotientGroup.subsingleton_iff]
  exact subsingleton_sOstrowskiQuotient_of_isUnramifiedOutside F K S h

/-- True companion to Corollary 2.14 (`main.tex:516-530`): if $K/F$ is unramified outside $S$,
then $\mathrm{Coker}(\epsilon_{K/F,S}) \simeq H^1(G, P(K)_S)$. -/
noncomputable def cokerSCapitulationEquivH1Principal_of_isUnramifiedOutside
    (S : Finset (Place F)) (h : IsUnramifiedOutside F K S) :
    Additive (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
        (sCapitulationMap F K S).range) ≃+
      groupCohomology.H1 (sPrincipalIdealsRep F K S) := by
  have : Subsingleton (sOstrowskiQuotient F K S) :=
    subsingleton_sOstrowskiQuotient_of_isUnramifiedOutside F K S h
  refine AddEquiv.ofBijective (cokerSCapitulationToH1Principal F K S)
    ⟨?_, cokerSCapitulationToH1Principal_surjective F K S⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := (exact_sOstrowskiToCoker_cokerToH1Principal F K S x).mp hx
  have hy0 : y = 0 := Subsingleton.elim y 0
  rw [← hy, hy0, map_zero]

/-- True cohomological companion to Corollary 2.14 (`main.tex:516-530`): $H^1(G, P(K)_S)$ is
isomorphic to $\mathrm{Ker}(H^2(G, U_{K,S}) \to H^2(G, K^\times))$, explaining the exact
obstruction where the paper's proof of Corollary 2.14 assumes $H^2(G, K^\times) = 0$. -/
noncomputable def h1PrincipalEquivKerH2 (S : Finset (Place F)) :
    groupCohomology.H1 (sPrincipalIdealsRep F K S) ≃+
      (sH2UnitsToH2FieldUnits F K S).ker :=
  AddEquiv.ofBijective
    ((sH1PrincipalToH2Units F K S).codRestrict (sH2UnitsToH2FieldUnits F K S).ker fun x ↦ by
      rw [AddMonoidHom.mem_ker]
      exact (exact_sH1PrincipalToH2Units_sH2UnitsToH2FieldUnits F K S _).mpr ⟨x, rfl⟩)
    ⟨fun x y hxy ↦ sH1PrincipalToH2Units_injective F K S (congrArg Subtype.val hxy), by
      rintro ⟨z, hz⟩
      rw [AddMonoidHom.mem_ker] at hz
      obtain ⟨x, hx⟩ := (exact_sH1PrincipalToH2Units_sH2UnitsToH2FieldUnits F K S z).mp hz
      exact ⟨x, Subtype.ext hx⟩⟩

/-- True sharp form of Corollary 2.14 (`main.tex:516-530`): if $K/F$ is unramified outside $S$,
then $\mathrm{Coker}(\epsilon_{K/F,S}) \simeq \mathrm{Ker}(H^2(G, U_{K,S}) \to H^2(G, K^\times))$.
See `Counterexamples.lean` (`corollary_2_14_false`) for why the full $H^2(G, U_{K,S})$ fails. -/
noncomputable def cokerSCapitulationEquivKerH2_of_isUnramifiedOutside
    (S : Finset (Place F)) (h : IsUnramifiedOutside F K S) :
    Additive (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
        (sCapitulationMap F K S).range) ≃+
      (sH2UnitsToH2FieldUnits F K S).ker :=
  (cokerSCapitulationEquivH1Principal_of_isUnramifiedOutside F K S h).trans
    (h1PrincipalEquivKerH2 F K S)

end Theorem213AndCompanion214

/-! ### Theorems 2.15 and 2.16: Iwasawa and Tannaka for Ray Class Fields -/

section Theorems215And216

variable (F : Type) [Field F] [NumberField F]

private theorem sCapitulationHom_eq_one_of_nonempty_algHom_rayClassField
    (K : Type) [Field K] [NumberField K] [Algebra F K] (𝔪 : Modulus F)
    (hsub : Nonempty (TauCeti.ClassFieldTheory.rayClassField 𝔪 →ₐ[F] K))
    (S : Finset (Place F)) :
    sCapitulationHom F K S = 1 := by
  obtain ⟨φ⟩ := hsub
  have hHilb : Nonempty (TauCeti.ClassFieldTheory.hilbertClassField F →ₐ[F] K) :=
    ⟨φ.comp (IntermediateField.inclusion
      (TauCeti.ClassFieldTheory.hilbertClassField_le_rayClassField 𝔪))⟩
  have hcap1 : capitulationMap F K = 1 := by
    rw [capitulationMap_def]
    exact ClassFieldTheory.extendedHom_eq_one_of_nonempty_algHom_hilbertClassField K hHilb
  ext c
  obtain ⟨c₀, rfl⟩ := IsDedekindDomain.integer_extendedHom_surjective F _ c
  have hcomp := congrArg (fun f ↦ f c₀) (sCapitulationHom_comp_extendedHom F K S)
  simp only [MonoidHom.comp_apply] at hcomp
  rw [hcomp, hcap1, MonoidHom.one_apply, map_one, MonoidHom.one_apply]

/-- Theorem 2.15 (`main.tex:534-540`, generalizing Iwasawa): if $F^{\mathfrak{m}} \subseteq K$
and $K/F$ is unramified outside $S$, then
$H^1(\mathrm{Gal}(K/F), U_{K,S}) \simeq \mathrm{Cl}(F)_S$. -/
noncomputable def h1SUnitsEquivSClassGroup
    (K : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (𝔪 : Modulus F) (S : Finset (Place F))
    (hsub : Nonempty (TauCeti.ClassFieldTheory.rayClassField 𝔪 →ₐ[F] K))
    (hunr : IsUnramifiedOutside F K S) :
    groupCohomology.H1 (sUnitsRepAbove F K S) ≃+ Additive (sClassGroup F S) := by
  have hker : (sCapitulationMap F K S).ker = ⊤ := by
    rw [ker_sCapitulationMap,
      sCapitulationHom_eq_one_of_nonempty_algHom_rayClassField F K 𝔪 hsub S, MonoidHom.ker_one]
  exact (sKerSCapitulationEquivH1SUnits F K S hunr).symm.trans
    (MulEquiv.toAdditive ((MulEquiv.subgroupCongr hker).trans Subgroup.topEquiv))

/-- Multiplicative version of Theorem 2.15 (`main.tex:534-540`). -/
noncomputable def mulH1SUnitsEquivSClassGroup
    (K : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (𝔪 : Modulus F) (S : Finset (Place F))
    (hsub : Nonempty (TauCeti.ClassFieldTheory.rayClassField 𝔪 →ₐ[F] K))
    (hunr : IsUnramifiedOutside F K S) :
    Multiplicative (groupCohomology.H1 (sUnitsRepAbove F K S)) ≃* sClassGroup F S :=
  MulEquiv.toAdditive.symm (h1SUnitsEquivSClassGroup F K 𝔪 S hsub hunr)

/-- Theorem 2.16 (`main.tex:554-560`, generalizing Tannaka): canonical homomorphism from
$\mathrm{Gal}(F^{\mathfrak{m}}/F)$ to
$\mathrm{Multiplicative}(H^1(\mathrm{Gal}(F^{\mathfrak{m}}/F), U_{F^{\mathfrak{m}},S}))$
when $S = \mathrm{supp}(\mathfrak{m}) \cup S_\infty$. -/
noncomputable def rayClassGalToH1SUnits (𝔪 : Modulus F) (S : Finset (Place F))
    (hS_arch : archimedeanPlaces F ⊆ S) (hS_fin : finitePlaces F S = 𝔪.support) :
    Gal(TauCeti.ClassFieldTheory.rayClassField 𝔪 / F) →*
      Multiplicative (groupCohomology.H1
        (sUnitsRepAbove F ↥(TauCeti.ClassFieldTheory.rayClassField 𝔪) S)) :=
  have hunr : IsUnramifiedOutside F ↥(TauCeti.ClassFieldTheory.rayClassField 𝔪) S := by
    rw [isUnramifiedOutside_iff_ramifiedSupport_subset _ _ hS_arch, hS_fin]
    exact (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField
      𝔪).ramifiedSupport_subset_support
  (mulH1SUnitsEquivSClassGroup F ↥(TauCeti.ClassFieldTheory.rayClassField 𝔪) 𝔪 S
    ⟨AlgEquiv.refl.toAlgHom⟩ hunr).symm.toMonoidHom.comp
    ((ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F S)).comp
      ((TauCeti.GlobalNumberFields.rayClassToClassGroup 𝔪).comp
        (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).symm.toMonoidHom))

/-- Theorem 2.16 (`main.tex:554-560`): surjectivity of the Tannaka-style homomorphism
$\mathrm{Gal}(F^{\mathfrak{m}}/F) \twoheadrightarrow
H^1(\mathrm{Gal}(F^{\mathfrak{m}}/F), U_{F^{\mathfrak{m}},S})$. -/
theorem rayClassGalToH1SUnits_surjective (𝔪 : Modulus F) (S : Finset (Place F))
    (hS_arch : archimedeanPlaces F ⊆ S) (hS_fin : finitePlaces F S = 𝔪.support) :
    Function.Surjective (rayClassGalToH1SUnits F 𝔪 S hS_arch hS_fin) := by
  have hunr : IsUnramifiedOutside F ↥(TauCeti.ClassFieldTheory.rayClassField 𝔪) S := by
    rw [isUnramifiedOutside_iff_ramifiedSupport_subset _ _ hS_arch, hS_fin]
    exact (TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField
      𝔪).ramifiedSupport_subset_support
  exact (mulH1SUnitsEquivSClassGroup F ↥(TauCeti.ClassFieldTheory.rayClassField 𝔪) 𝔪 S
    ⟨AlgEquiv.refl.toAlgHom⟩ hunr).symm.surjective.comp
    ((IsDedekindDomain.integer_extendedHom_surjective F _).comp
      ((TauCeti.GlobalNumberFields.rayClassToClassGroup_surjective 𝔪).comp
        (TauCeti.ClassFieldTheory.rayClassArtinEquiv 𝔪).symm.surjective))

end Theorems215And216

/-! ### Theorem 2.17: Generalization of Hilbert's Theorem 94 for $S$-Integers -/

section Theorem217

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Incidence relation stating that a place $w$ of $K$ lies above a place $v$ of $F$. -/
inductive PlaceLiesOver : Place F → Place K → Prop
  | finite {p : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 K)}
      (h : P.asIdeal.LiesOver p.asIdeal) : PlaceLiesOver (Sum.inl p) (Sum.inl P)
  | infinite {v : InfinitePlace F} {w : InfinitePlace K}
      (h : w.LiesOver v) : PlaceLiesOver (Sum.inr v) (Sum.inr w)

/-- Decomposition subgroup $G_w \le \mathrm{Gal}(K/F)$ of a place $w$ of $K$. -/
noncomputable def placeDecompositionGroup : Place K → Subgroup (K ≃ₐ[F] K)
  | Sum.inl P => MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal
  | Sum.inr w => MulAction.stabilizer (K ≃ₐ[F] K) w

private theorem valuation_eq_one_of_valuation_algebraMap_eq_one
    (p : HeightOneSpectrum (𝓞 F)) (P : HeightOneSpectrum (𝓞 K)) [P.asIdeal.LiesOver p.asIdeal]
    {a : F} (ha : P.valuation K (algebraMap F K a) = 1) : p.valuation F a = 1 := by
  rw [← HeightOneSpectrum.valuation_liesOver K p P a] at ha
  have hmap_ne : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal ≠ ⊥ := by
    intro hbot
    have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
    exact p.ne_bot ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)
  have hle : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal ≤ P.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr ‹P.asIdeal.LiesOver p.asIdeal›.over.le
  have hne : P.asIdeal.ramificationIdx (𝓞 F) ≠ 0 := by
    have : P.asIdeal.IsPrime := P.isPrime
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal P.asIdeal p.ne_bot]
    exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap_ne P.isPrime hle
  have hval0 : p.valuation F a ≠ 0 := by
    intro h0
    rw [h0, zero_pow hne] at ha
    exact zero_ne_one ha
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hval0
  rw [← hu] at ha ⊢
  rw [← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at ha
  have hadd : P.asIdeal.ramificationIdx (𝓞 F) • Multiplicative.toAdd u = 0 := by
    simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd ha
  have hu0 : u = 1 := Multiplicative.toAdd.injective (smul_eq_zero.mp hadd |>.resolve_left hne)
  rw [hu0, WithZero.coe_one]

/-- Norm homomorphism $N_{K/F} : U_{K,S} \to^* U_{F,S}$ for a finite Galois extension $K/F$. -/
noncomputable def sUnitsNormHom [IsGalois F K] (S : Finset (Place F)) :
    ↥(sUnitsAbove F K S) →* ↥(sUnits F S) where
  toFun u := ⟨Units.map (Algebra.norm F : K →* F) (u : Kˣ), by
    rw [sUnits_def, Set.mem_unit_iff]
    intro p hp
    obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) p
    have : P.asIdeal.LiesOver p.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hP
    have hP_notMem : P ∉ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
      rwa [mem_primesAbove_iff, hP]
    refine valuation_eq_one_of_valuation_algebraMap_eq_one F K p P ?_
    change P.valuation K (algebraMap F K (Algebra.norm F ((u : Kˣ) : K))) = 1
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    let v : Kˣ := ((σ • u : ↥(sUnitsAbove F K S)) : Kˣ)
    have hσu : v ∈ (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))).unit K := (σ • u).2
    rw [Set.mem_unit_iff] at hσu
    have hval := hσu P hP_notMem
    simpa [v, TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove, AlgEquiv.smul_units_def]
      using hval⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' _ _ := Subtype.ext (Units.ext (by simp [map_mul]))

private theorem mem_sUnits_of_algebraMap_mem_sUnitsAbove
    (S : Finset (Place F)) {a : Fˣ}
    (ha : Units.map (algebraMap F K : F →* K) a ∈ sUnitsAbove F K S) :
    a ∈ sUnits F S := by
  rw [sUnits_def, Set.mem_unit_iff]
  intro p hp
  obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) p
  have : P.asIdeal.LiesOver p.asIdeal := (HeightOneSpectrum.under_eq_iff_liesOver).mp hP
  have hP_notMem : P ∉ HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
      (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
    rwa [mem_primesAbove_iff, hP]
  rw [sUnitsAbove_def, Set.mem_unit_iff] at ha
  have hval := ha P hP_notMem
  have hval' : P.valuation K (algebraMap F K (a : F)) = 1 := by simpa using hval
  rw [← HeightOneSpectrum.valuation_liesOver K p P (a : F)] at hval'
  have hmap_ne : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal ≠ ⊥ := by
    intro hbot
    have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)
    exact p.ne_bot ((Ideal.map_eq_bot_iff_of_injective hinj).mp hbot)
  have hle : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) p.asIdeal ≤ P.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr ‹P.asIdeal.LiesOver p.asIdeal›.over.le
  have hne : P.asIdeal.ramificationIdx (𝓞 F) ≠ 0 := by
    have : P.asIdeal.IsPrime := P.isPrime
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal P.asIdeal p.ne_bot]
    exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap_ne P.isPrime hle
  have h0 : p.valuation F (a : F) ≠ 0 := by
    intro h
    rw [h, zero_pow hne] at hval'
    exact zero_ne_one hval'
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hu] at hval' ⊢
  rw [← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hval'
  have hadd : P.asIdeal.ramificationIdx (𝓞 F) • Multiplicative.toAdd u = 0 := by
    simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hval'
  have hu0 : u = 1 := Multiplicative.toAdd.injective (smul_eq_zero.mp hadd |>.resolve_left hne)
  rw [hu0, WithZero.coe_one]

private theorem algebraMap_mem_sUnitsAbove_of_mem_sUnits
    (S : Finset (Place F)) {a : Fˣ} (ha : a ∈ sUnits F S) :
    Units.map (algebraMap F K : F →* K) a ∈ sUnitsAbove F K S := by
  rw [sUnitsAbove_def, Set.mem_unit_iff]
  intro P hP
  have hp : P.under (𝓞 F) ∉ (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))) := by
    rwa [mem_primesAbove_iff] at hP
  rw [sUnits_def, Set.mem_unit_iff] at ha
  have hval := ha (P.under (𝓞 F)) hp
  change P.valuation K (algebraMap F K (a : F)) = 1
  rw [← HeightOneSpectrum.valuation_liesOver K (P.under (𝓞 F)) P (a : F), hval, one_pow]

private noncomputable def sUnitsInvariantsHom (S : Finset (Place F)) :
    Additive ↥(sUnits F S) →+ (sUnitsRepAbove F K S).ρ.invariants where
  toFun a := ⟨Additive.ofMul ⟨Units.map (algebraMap F K : F →* K) a.toMul.1,
      algebraMap_mem_sUnitsAbove_of_mem_sUnits F K S a.toMul.2⟩,
    fun σ ↦ Additive.toMul.injective (Subtype.ext (Units.ext (by
      change σ (algebraMap F K (a.toMul.1 : F)) = algebraMap F K (a.toMul.1 : F)
      exact AlgEquiv.commutes σ (a.toMul.1 : F))))⟩
  map_zero' := Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext (by
    change algebraMap F K (1 : F) = 1
    exact map_one _))))
  map_add' _ _ := Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext (by
    change algebraMap F K (_ * _) = algebraMap F K _ * algebraMap F K _
    exact map_mul _ _ _))))

private noncomputable def sUnitsInvariantsEquiv [IsGalois F K] (S : Finset (Place F)) :
    (sUnitsRepAbove F K S).ρ.invariants ≃+ Additive ↥(sUnits F S) :=
  (AddEquiv.ofBijective (sUnitsInvariantsHom F K S)
    ⟨fun a b hab ↦ Additive.toMul.injective (Subtype.ext (Units.ext (by
        have h1 := congrArg (fun z : (sUnitsRepAbove F K S).ρ.invariants ↦
          (((Additive.toMul z.1 : ↥(sUnitsAbove F K S)) : Kˣ) : K)) hab
        exact (algebraMap F K).injective h1))),
      fun y ↦ by
        let y₀ : ↥(sUnitsAbove F K S) :=
          Additive.toMul (α := ↥(sUnitsAbove F K S)) y.1
        have hfix : ((y₀ : Kˣ) : K) ∈
            IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) := by
          rw [IntermediateField.mem_fixedField_iff]
          intro σ _
          have hyσ := congrArg (fun z : sUnitsRepAbove F K S ↦
            (((Additive.toMul (α := ↥(sUnitsAbove F K S)) z :
              ↥(sUnitsAbove F K S)) : Kˣ) : K)) (y.2 σ)
          change (((σ • y₀ : ↥(sUnitsAbove F K S)) : Kˣ) : K) = _ at hyσ
          rwa [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove,
            AlgEquiv.smul_units_def] at hyσ
        rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
        obtain ⟨a, ha⟩ := hfix
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, map_zero] at ha
          exact (y₀ : Kˣ).ne_zero ha.symm
        let aᵤ : Fˣ := Units.mk0 a ha0
        have ha_unit : Units.map (algebraMap F K : F →* K) aᵤ = y₀ := Units.ext ha
        have ha_sUnit : aᵤ ∈ sUnits F S :=
          mem_sUnits_of_algebraMap_mem_sUnitsAbove F K S (ha_unit.symm ▸ y₀.2)
        refine ⟨Additive.ofMul ⟨aᵤ, ha_sUnit⟩, Subtype.ext ?_⟩
        exact Additive.toMul.injective (Subtype.ext ha_unit)⟩).symm

private theorem norm_mem_invariants_sUnitsRep (S : Finset (Place F))
    (x : sUnitsRepAbove F K S) :
    (sUnitsRepAbove F K S).ρ.norm x ∈ (sUnitsRepAbove F K S).ρ.invariants := by
  intro σ
  have hnorm_sum : (sUnitsRepAbove F K S).ρ.norm x =
      ∑ τ : K ≃ₐ[F] K, (sUnitsRepAbove F K S).ρ τ x := by
    rw [Representation.norm, LinearMap.sum_apply]
  rw [hnorm_sum, map_sum]
  refine Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) _ _ fun τ ↦ ?_
  change (sUnitsRepAbove F K S).ρ σ ((sUnitsRepAbove F K S).ρ τ x) =
    (sUnitsRepAbove F K S).ρ (σ * τ) x
  rw [map_mul, mul_apply_eq_comp]

private theorem sUnitsInvariantsEquiv_norm [IsGalois F K] (S : Finset (Place F))
    (x : sUnitsRepAbove F K S) :
    sUnitsInvariantsEquiv F K S ⟨(sUnitsRepAbove F K S).ρ.norm x,
        norm_mem_invariants_sUnitsRep F K S x⟩ =
      Additive.ofMul (sUnitsNormHom F K S (Additive.toMul x)) := by
  apply (sUnitsInvariantsEquiv F K S).symm.injective
  rw [AddEquiv.symm_apply_apply]
  ext1
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  have hnorm : ((Additive.toMul (α := ↥(sUnitsAbove F K S))
      ((sUnitsRepAbove F K S).ρ.norm x) : ↥(sUnitsAbove F K S)) : Kˣ) =
      ∏ σ : K ≃ₐ[F] K, σ • ((Additive.toMul (α := ↥(sUnitsAbove F K S)) x :
        ↥(sUnitsAbove F K S)) : Kˣ) := by
    let g : (K ≃ₐ[F] K) → Additive ↥(sUnitsAbove F K S) :=
      fun σ ↦ ((sUnitsRepAbove F K S).ρ σ x : Additive ↥(sUnitsAbove F K S))
    have hsum : Additive.toMul (α := ↥(sUnitsAbove F K S))
          ((sUnitsRepAbove F K S).ρ.norm x) =
        Additive.toMul (∑ σ : K ≃ₐ[F] K, g σ) := by
      have h0 : (sUnitsRepAbove F K S).ρ.norm x =
          ∑ σ : K ≃ₐ[F] K, (sUnitsRepAbove F K S).ρ σ x := by
        rw [Representation.norm, LinearMap.sum_apply]
      exact congrArg (Additive.toMul (α := ↥(sUnitsAbove F K S))) h0
    rw [hsum, toMul_sum]
    push_cast
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    exact TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove σ _
  have hsymm : (((Additive.toMul (α := ↥(sUnitsAbove F K S))
      ((sUnitsInvariantsEquiv F K S).symm
        (Additive.ofMul (sUnitsNormHom F K S
          (Additive.toMul (α := ↥(sUnitsAbove F K S)) x)))).1 :
        ↥(sUnitsAbove F K S)) : Kˣ) : K) =
      algebraMap F K ((sUnitsNormHom F K S
        (Additive.toMul (α := ↥(sUnitsAbove F K S)) x) : Fˣ) : F) := by
    have hcoe : (sUnitsInvariantsEquiv F K S).symm =
        AddEquiv.ofBijective (sUnitsInvariantsHom F K S) _ :=
      AddEquiv.symm_symm _
    rw [hcoe]
    rfl
  have hcoe : (((Additive.toMul (α := ↥(sUnitsAbove F K S))
      ((sUnitsRepAbove F K S).ρ.norm x) : ↥(sUnitsAbove F K S)) : Kˣ) : K) =
      ∏ σ : K ≃ₐ[F] K, σ (((Additive.toMul (α := ↥(sUnitsAbove F K S)) x :
        ↥(sUnitsAbove F K S)) : Kˣ) : K) := by
    rw [hnorm, ← Units.coeHom_apply, map_prod]
    rfl
  have hnormK : (((Additive.toMul (α := ↥(sUnitsAbove F K S))
      ((sUnitsRepAbove F K S).ρ.norm x) : ↥(sUnitsAbove F K S)) : Kˣ) : K) =
      algebraMap F K ((sUnitsNormHom F K S
        (Additive.toMul (α := ↥(sUnitsAbove F K S)) x) : Fˣ) : F) := by
    rw [hcoe, ← Algebra.norm_eq_prod_automorphisms]
    rfl
  exact hnormK.trans hsymm.symm

private theorem natCard_tateCohomology_zero_sUnitsRep [IsGalois F K] (S : Finset (Place F)) :
    Nat.card (tateCohomology (sUnitsRepAbove F K S) 0) =
      Nat.card (↥(sUnits F S) ⧸ (sUnitsNormHom F K S).range) := by
  let e0 : tateCohomology (sUnitsRepAbove F K S) 0 ≃+
      ((sUnitsRepAbove F K S).ρ.invariants ⧸
        (LinearMap.range (sUnitsRepAbove F K S).ρ.norm).submoduleOf
          (sUnitsRepAbove F K S).ρ.invariants) :=
    moduleIsoToAddEquiv' (H0IsoNormQuotient (sUnitsRepAbove F K S))
  let ψ := sUnitsInvariantsEquiv F K S
  let N₁ := (LinearMap.range (sUnitsRepAbove F K S).ρ.norm).submoduleOf
    (sUnitsRepAbove F K S).ρ.invariants
  let N₂ : AddSubgroup (Additive ↥(sUnits F S)) := (sUnitsNormHom F K S).range.toAddSubgroup
  have hmap : N₁.toAddSubgroup.map ψ.toAddMonoidHom = N₂ := by
    ext a
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, AddEquiv.coe_toAddMonoidHom, N₁,
      N₂]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y.1 ∈ LinearMap.range (sUnitsRepAbove F K S).ρ.norm at hy
      obtain ⟨x, hx⟩ := hy
      have hx' : y = ⟨(sUnitsRepAbove F K S).ρ.norm x,
          norm_mem_invariants_sUnitsRep F K S x⟩ := Subtype.ext hx.symm
      rw [hx', sUnitsInvariantsEquiv_norm]
      exact ⟨Additive.toMul x, rfl⟩
    · rintro ⟨x, hx⟩
      let x' : sUnitsRepAbove F K S := Additive.ofMul x
      refine ⟨⟨(sUnitsRepAbove F K S).ρ.norm x', norm_mem_invariants_sUnitsRep F K S x'⟩,
        ⟨x', rfl⟩, ?_⟩
      exact (sUnitsInvariantsEquiv_norm F K S x').trans (by
        change Additive.ofMul (sUnitsNormHom F K S x) = a
        rw [hx]
        rfl)
  let e1 : ((sUnitsRepAbove F K S).ρ.invariants ⧸ N₁) ≃+
      (Additive ↥(sUnits F S) ⧸ N₂) :=
    QuotientAddGroup.congr N₁.toAddSubgroup N₂ ψ hmap
  let e2 : (Additive ↥(sUnits F S) ⧸ N₂) ≃ (↥(sUnits F S) ⧸ (sUnitsNormHom F K S).range) :=
    { toFun := fun q ↦ Quotient.liftOn q (fun a ↦ QuotientGroup.mk (Additive.toMul a))
        (fun a b hab ↦ QuotientGroup.eq.mpr (by
          have h := (QuotientAddGroup.leftRel_apply).mp hab
          exact h))
      invFun := fun q ↦ Quotient.liftOn q (fun a ↦ QuotientAddGroup.mk (Additive.ofMul a))
        (fun a b hab ↦ QuotientAddGroup.eq.mpr (by
          have h := (QuotientGroup.leftRel_apply).mp hab
          exact h))
      left_inv := fun q ↦ QuotientAddGroup.induction_on q fun _ ↦ rfl
      right_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦ rfl }
  exact Nat.card_congr (e0.toEquiv.trans (e1.toEquiv.trans e2))

private theorem natCard_tateCohomology_negOne_sUnitsRep [IsCyclic (K ≃ₐ[F] K)]
    (S : Finset (Place F)) :
    Nat.card (tateCohomology (sUnitsRepAbove F K S) (-1)) =
      Nat.card (groupCohomology.H1 (sUnitsRepAbove F K S)) := by
  have hmod : Nat.card (tateCohomology (sUnitsRepAbove F K S) (-1)) =
      Nat.card (tateCohomology (sUnitsRepAbove F K S) 1) :=
    Rep.FiniteCyclicGroup.natCard_tateCohomology_eq_of_modEq (sUnitsRepAbove F K S) (-1) 1
      (by decide)
  have e1 : tateCohomology (sUnitsRepAbove F K S) 1 ≃+
      groupCohomology.H1 (sUnitsRepAbove F K S) :=
    moduleIsoToAddEquiv' ((TateCohomology.isoGroupCohomology (R := ℤ) (G := K ≃ₐ[F] K) 1).app
      (sUnitsRepAbove F K S))
  exact hmod.trans (Nat.card_congr e1.toEquiv)

/-- Theorem 2.17 (`main.tex:582-609`, generalization of Hilbert's Theorem 94 for $S$-integers):
for a finite cyclic extension $K/F$ unramified outside $S$ with $S_\infty \subseteq S$,
$$\left(\prod_{v \in S} |G_w|\right) \cdot |\mathrm{Ker}(\epsilon_{K/F,S})| =
  (U_{F,S} : N_{K/F}(U_{K,S})) \cdot [K : F].$$ -/
theorem sHilbert94 [IsGalois F K] [IsCyclic (K ≃ₐ[F] K)] (S : Finset (Place F))
    (hS : archimedeanPlaces F ⊆ S) (hunr : IsUnramifiedOutside F K S)
    (w : ∀ v : S, {w : Place K // PlaceLiesOver F K v.1 w}) :
    (∏ v : S, Nat.card (placeDecompositionGroup F K (w v).1)) *
        Nat.card (sCapitulationMap F K S).ker =
      Nat.card (↥(sUnits F S) ⧸ (sUnitsNormHom F K S).range) * Module.finrank F K := by
  classical
  let eS : InfinitePlace F ⊕ ↥(finitePlaces F S) ≃ ↥S :=
    { toFun := fun
        | Sum.inl v₀ => ⟨Sum.inr v₀, (archimedeanPlaces_subset_iff F).mp hS v₀⟩
        | Sum.inr p => ⟨Sum.inl p.1, (mem_finitePlaces_iff F).mp p.2⟩
      invFun := fun
        | ⟨Sum.inl p, hp⟩ => Sum.inr ⟨p, (mem_finitePlaces_iff F).mpr hp⟩
        | ⟨Sum.inr v₀, _⟩ => Sum.inl v₀
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, _⟩ => rfl }
  let w_fin : ∀ p : finitePlaces F S,
      {P : HeightOneSpectrum (𝓞 K) // P.asIdeal.LiesOver p.1.asIdeal} := fun p ↦
    match h : (w (eS (Sum.inr p))).1 with
    | Sum.inl P => ⟨P, by
        have hp := (w (eS (Sum.inr p))).2
        rw [h] at hp
        cases hp with
        | finite hP => exact hP⟩
    | Sum.inr _ => False.elim <| by
        have hp := (w (eS (Sum.inr p))).2
        rw [h] at hp
        cases hp
  have hw_fin : ∀ p : finitePlaces F S, (w (eS (Sum.inr p))).1 = Sum.inl (w_fin p).1 := by
    intro p
    dsimp [w_fin]
    split
    · next P hP => exact hP
    · next hbot =>
      exfalso
      have hp := (w (eS (Sum.inr p))).2
      rw [hbot] at hp
      cases hp
  let w_inf : ∀ v₀ : InfinitePlace F, {w₀ : InfinitePlace K // w₀.LiesOver v₀} := fun v₀ ↦
    match h : (w (eS (Sum.inl v₀))).1 with
    | Sum.inr w₀ => ⟨w₀, by
        have hv := (w (eS (Sum.inl v₀))).2
        rw [h] at hv
        cases hv with
        | infinite hw => exact hw⟩
    | Sum.inl _ => False.elim <| by
        have hv := (w (eS (Sum.inl v₀))).2
        rw [h] at hv
        cases hv
  have hw_inf : ∀ v₀ : InfinitePlace F, (w (eS (Sum.inl v₀))).1 = Sum.inr (w_inf v₀).1 := by
    intro v₀
    dsimp [w_inf]
    split
    · next w₀ hw₀ => exact hw₀
    · next hbot =>
      exfalso
      have hv := (w (eS (Sum.inl v₀))).2
      rw [hbot] at hv
      cases hv
  have hfin_card : ∀ p : finitePlaces F S,
      Nat.card (placeDecompositionGroup F K (w (eS (Sum.inr p))).1) =
        Module.finrank (p.1.adicCompletion F) ((w_fin p).1.adicCompletion K) := by
    intro p
    let _ : (w_fin p).1.asIdeal.LiesOver p.1.asIdeal := (w_fin p).2
    rw [hw_fin p]
    exact HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion p.1 (w_fin p).1
  have hinf_card : ∀ v₀ : InfinitePlace F,
      (Nat.card (placeDecompositionGroup F K (w (eS (Sum.inl v₀))).1) : ℚ) =
        if v₀.IsUnramifiedIn K then 1 else 2 := by
    intro v₀
    let _ : (w_inf v₀).1.LiesOver v₀ := (w_inf v₀).2
    rw [hw_inf v₀]
    change (Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) (w_inf v₀).1) : ℚ) = _
    rw [NumberField.InfinitePlace.card_stabilizer_eq_finrank_completion v₀ (w_inf v₀).1,
      NumberField.InfinitePlace.finrank_completion_eq_ite v₀ (w_inf v₀).1]
    split_ifs <;> norm_num
  have hprod_split :
      (∏ v : S, (Nat.card (placeDecompositionGroup F K (w v).1) : ℚ)) =
        (∏ v₀ : InfinitePlace F, (if v₀.IsUnramifiedIn K then 1 else 2 : ℚ)) *
          ∏ p : finitePlaces F S,
            (Module.finrank (p.1.adicCompletion F) ((w_fin p).1.adicCompletion K) : ℚ) := by
    rw [← Fintype.prod_equiv eS
        (fun z ↦ (Nat.card (placeDecompositionGroup F K (w (eS z)).1) : ℚ))
        (fun v ↦ (Nat.card (placeDecompositionGroup F K (w v).1) : ℚ)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun v₀ _ ↦ hinf_card v₀
    · exact Finset.prod_congr rfl fun p _ ↦ by rw [hfin_card p]
  have hQ_rhs :
      TauCeti.TateCohomology.herbrandQuotient (sUnitsRepAbove F K S) =
        (∏ v : S, (Nat.card (placeDecompositionGroup F K (w v).1) : ℚ)) /
          (Module.finrank F K : ℚ) := by
    change TauCeti.TateCohomology.herbrandQuotient
        (TauCeti.ClassFieldTheory.sUnitsRep K
          (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))) = _
    rw [TauCeti.ClassFieldTheory.herbrandQuotient_sUnitsRep (finitePlaces F S) w_fin,
      TauCeti.ClassFieldTheory.herbrandQuotient_sUnitsRep_empty,
      TauCeti.ClassFieldTheory.herbrandQuotient_units,
      ← TauCeti.ClassFieldTheory.herbrandQuotient_ofMulAction_infinitePlace,
      TauCeti.ClassFieldTheory.herbrandQuotient_ofMulAction_infinitePlace_eq_prod,
      hprod_split, div_mul_eq_mul_div]
  have hcard_ker : Nat.card ↥(sCapitulationMap F K S).ker =
      Nat.card (groupCohomology.H1 (sUnitsRepAbove F K S)) :=
    Nat.card_congr (sKerSCapitulationEquivH1SUnits F K S hunr).toEquiv
  have hQ_lhs :
      TauCeti.TateCohomology.herbrandQuotient (sUnitsRepAbove F K S) =
        (Nat.card (↥(sUnits F S) ⧸ (sUnitsNormHom F K S).range) : ℚ) /
          (Nat.card (sCapitulationMap F K S).ker : ℚ) := by
    rw [TauCeti.TateCohomology.herbrandQuotient_def, natCard_tateCohomology_zero_sUnitsRep,
      natCard_tateCohomology_negOne_sUnitsRep, hcard_ker]
  have hfin_pos : (Module.finrank F K : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hker_pos : (Nat.card (sCapitulationMap F K S).ker : ℚ) ≠ 0 := by
    have : Finite (tateCohomology (sUnitsRepAbove F K S) (-1)) :=
      TauCeti.ClassFieldTheory.finite_tateCohomology_negOne_sUnitsRep (K := F) (L := K)
        (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))
    have hcard : Nat.card (sCapitulationMap F K S).ker =
        Nat.card (tateCohomology (sUnitsRepAbove F K S) (-1)) := by
      rw [natCard_tateCohomology_negOne_sUnitsRep, hcard_ker]
    rw [hcard]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hrat :
      ((∏ v : S, Nat.card (placeDecompositionGroup F K (w v).1)) *
          Nat.card (sCapitulationMap F K S).ker : ℚ) =
        (Nat.card (↥(sUnits F S) ⧸ (sUnitsNormHom F K S).range) * Module.finrank F K : ℚ) := by
    have heq := hQ_rhs.symm.trans hQ_lhs
    rw [div_eq_div_iff hfin_pos hker_pos] at heq
    simpa [Nat.cast_mul, Nat.cast_prod] using heq
  rw [← Nat.cast_mul, ← Nat.cast_mul] at hrat
  exact Nat.cast_injective hrat

end Theorem217

end Papers.arxiv_2312_09362
