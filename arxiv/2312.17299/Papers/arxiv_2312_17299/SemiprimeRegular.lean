module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymur Bavula, "The minimal primes of
   localizations of rings", arXiv:2312.17299 (arXiv:2312.17299v1),
   https://arxiv.org/abs/2312.17299v1, DOI: https://doi.org/10.1016/j.jpaa.2024.107776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.OreLocalization.LargestQuotientRing
public import Papers.arxiv_2312_17299.Defs

/-!
# Minimal Primes of Semiprime Rings at Regular and Semiprime-Associator Denominator Sets

Formalization of the irredundant-prime characterization and the regular and semiprime-associator
localization theorems of Section 3 (`main.tex:1492-1508`, `2183-2299`) of V. V. Bavula, *The
minimal primes of localizations of rings* (`arXiv:2312.17299v1`): uniqueness of irredundant sets of
prime ideals in semiprime rings, the minimal-prime bijection and quotient ring/module isomorphisms
for $S^{-1}R$ at $S \in \mathrm{Den}_l(R, 0)$ and for $Q_l(R)$, and the generalization to
$S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime $\mathfrak{a}$.

## Main declarations

`isIrredundant_prime_iff_eq_minimalPrimes`, `existsUnique_isIrredundant_prime`,
`isSemiprimeRing_oreLoc_of_isRegular`, `isSemiprimeRing_oreLocalization`,
`minimalPrimesSemiprimeRegEquiv`, `minimalPrimes_oreLocalization_eq`,
`ncard_minimalPrimes_oreLocalization`, `isLeftDenominatorSet_map_quotient_minimalPrime`,
`quotientOreEquivOfMinimalPrime`, `quotientModuleEquivOfMinimalPrime`,
`isSemiprimeRing_largestLeftQuotientRing`, `minimalPrimesLargestLeftEquiv`,
`map_largestLeftOre_le_quotient`, `largestLeftQuotientQuotHom`,
`quotientLargestLeftToQuotientHom`, `quotientLargestLeftToQuotientHom_injective`,
`oreEquivQuotientLeftAssIdeal`, `isSemiprimeRing_of_isSemiprime_leftAssIdeal`,
`minimalPrimesSemiprimeAssQuotEquiv`, `minimalPrimesSemiprimeAssEquiv`,
`quotientOreEquivOfLeftAssMinimalPrime`.

## Source correspondence (`main.tex`)

-  (`main.tex:2189-2197`): `isIrredundant_prime_iff_eq_minimalPrimes`,
  `existsUnique_isIrredundant_prime`.
-  (`main.tex:1492-1503`, `2206-2248`): `isSemiprimeRing_oreLocalization`,
  `annihilator_minimalPrimeCompl_and_self`, `disjoint_minimalPrime_of_leftAssIdeal_eq_bot`,
  `isRegularSubmonoid_map_quotient_minimalPrime`, `isLeftDenominatorSet_map_quotient_minimalPrime`,
  `rightSTorsion_quotient_minimalPrime_eq_zero`, `mapLeftIdeal_isTwoSided_of_isRegular`,
  `mapTwoSidedIdeal_isPrime_of_isRegular`, `quotientOreEquivOfMinimalPrime`,
  `quotientModuleEquivOfMinimalPrime`, `isIrredundant_image_minimalPrimes_of_isRegular`,
  `minimalPrimes_oreLocalization_eq`, `minimalPrimesSemiprimeRegEquiv`,
  `ncard_minimalPrimes_oreLocalization`.
-  (`main.tex:2255-2279`): `isSemiprimeRing_largestLeftQuotientRing`,
  `minimalPrimes_largestLeftQuotientRing_eq`, `minimalPrimesLargestLeftEquiv`,
  `ncard_minimalPrimes_largestLeftQuotientRing`, `isLeftDenominatorSetWithAss_map_largestLeftOre`,
  `quotientLargestLeftOreEquiv`, `map_largestLeftOre_le_quotient`,
  `quotientLargestLeftToQuotientHom`, `quotientLargestLeftToQuotientHom_injective`.
-  (`main.tex:2284-2298`): `oreEquivQuotientLeftAssIdeal`,
  `isSemiprimeRing_of_isSemiprime_leftAssIdeal`, `minimalPrimes_eq_of_isSemiprime_leftAssIdeal`,
  `minimalPrimesSemiprimeAssQuotEquiv`, `minimalPrimesSemiprimeAssEquiv`,
  `ncard_minimalPrimes_of_isSemiprime_leftAssIdeal`,
  `isLeftDenominatorSetWithAss_of_leftAssMinimalPrime`, `quotientOreEquivOfLeftAssMinimalPrime`.

## Formalization notes

None in the statements formalized in this module (`arXiv:2312.17299v1`).
-/

public section
namespace Papers.arxiv_2312_17299
open scoped nonZeroDivisors
open OreLocalization

private lemma mem_sInf_twoSidedIdeal_iff {A : Type*} [NonUnitalRing A]
    {T : Set (TwoSidedIdeal A)} {x : A} : x ∈ sInf T ↔ ∀ I ∈ T, x ∈ I := by
  have h : ∀ J : TwoSidedIdeal A, x ∈ J ↔ TwoSidedIdeal.span {x} ≤ J := fun J ↦ by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff]; rfl
  simp only [h, le_sInf_iff]

section IrredundantPrimes
variable {R : Type*} [Ring R] [IsSemiprimeRing R]
  (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
include hfin
/-- `Q` is an irredundant set of prime ideals iff `Q = (⊥ : TwoSidedIdeal R).minimalPrimes`. -/
theorem isIrredundant_prime_iff_eq_minimalPrimes {Q : Set (TwoSidedIdeal R)} :
    (TwoSidedIdeal.IsIrredundant Q ∧ ∀ P ∈ Q, P.IsPrime) ↔
      Q = (⊥ : TwoSidedIdeal R).minimalPrimes :=
  ⟨fun ⟨hQ, hQp⟩ ↦ IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant hQ hQp,
    fun h ↦ h ▸ ⟨IsSemiprimeRing.isIrredundant_minimalPrimes hfin,
      fun _ hP ↦ TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP⟩⟩
/-- `(⊥ : TwoSidedIdeal R).minimalPrimes` is the unique irredundant set of prime ideals of `R`. -/
theorem existsUnique_isIrredundant_prime :
    ∃! Q : Set (TwoSidedIdeal R), TwoSidedIdeal.IsIrredundant Q ∧ ∀ P ∈ Q, P.IsPrime :=
  ⟨(⊥ : TwoSidedIdeal R).minimalPrimes,
    (isIrredundant_prime_iff_eq_minimalPrimes hfin).mpr rfl,
    fun _ hQ ↦ (isIrredundant_prime_iff_eq_minimalPrimes hfin).mp hQ⟩
end IrredundantPrimes

section SharedIrredundantHelpers
variable {R : Type*} [Ring R]
private lemma mapTwoSidedIdeal_bot_eq (S : Submonoid R) [OreSet S]
    (h2 : (mapLeftIdeal S (⊥ : TwoSidedIdeal R).asIdeal).IsTwoSided) :
    mapTwoSidedIdeal S (⊥ : TwoSidedIdeal R) h2 = ⊥ := by
  ext w; rw [mem_mapTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot]
  exact ⟨fun ⟨_, _, ha, hw⟩ ↦ by rw [hw, ha, OreLocalization.zero_oreDiv'],
    fun hw ↦ ⟨0, 1, rfl, by rw [hw, OreLocalization.zero_oreDiv']⟩⟩
private lemma nontrivial_of_mem_minimalPrimes {I P : TwoSidedIdeal R} (hP : P ∈ I.minimalPrimes) :
    Nontrivial R :=
  ⟨⟨1, 0, fun h10 ↦ (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top <|
    eq_top_iff.mpr fun r _ ↦ by
      have hr : r = 0 := by rw [← mul_one r, h10, mul_zero]
      exact hr ▸ P.zero_mem⟩⟩
private lemma isRegularSubmonoid_map_of_quotient {S : Submonoid R} {P : TwoSidedIdeal R}
    (hreg : ∀ s ∈ S, TwoSidedIdeal.Quotient.mk P s ∈ (R ⧸ P)⁰) :
    IsRegularSubmonoid (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) := by
  rw [isRegularSubmonoid_iff]; intro x hx
  rcases Submonoid.mem_map.mp hx with ⟨s, hs, rfl⟩
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]; exact hreg s hs
private lemma mapLeftIdeal_isTwoSided_of_quotient_regular {S : Submonoid R} [OreSet S]
    {P : TwoSidedIdeal R} (hreg : ∀ s ∈ S, TwoSidedIdeal.Quotient.mk P s ∈ (R ⧸ P)⁰) :
    (mapLeftIdeal S P.asIdeal).IsTwoSided := by
  rw [mapLeftIdeal_isTwoSided_iff_forall_mul_mem]; intro r s hs hrs
  have hrP : r ∈ P := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp <|
    (mem_nonZeroDivisors_iff.mp (hreg s hs)).2 (TwoSidedIdeal.Quotient.mk P r)
      (by rwa [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem])
  exact ⟨1, S.one_mem, by simpa using hrP⟩
private lemma saturate_eq_self_of_quotient_regular {S : Submonoid R} [OreSet S]
    {P : TwoSidedIdeal R} (hreg : ∀ s ∈ S, TwoSidedIdeal.Quotient.mk P s ∈ (R ⧸ P)⁰) :
    saturateTwoSidedIdeal S P = P := by
  refine le_antisymm (fun r hr ↦ ?_) (le_saturateTwoSidedIdeal S P)
  rcases mem_saturateTwoSidedIdeal_iff.mp hr with ⟨s, hs, hsr⟩
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp <|
    (mem_nonZeroDivisors_iff.mp (hreg s hs)).1 (TwoSidedIdeal.Quotient.mk P r)
      (by rwa [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem])
private lemma isIrredundant_image_of_contract {S : Submonoid R} [OreSet S]
    {𝓣 : Set (TwoSidedIdeal R)} (hfin : 𝓣.Finite)
    (h2 : ∀ P ∈ 𝓣, (mapLeftIdeal S P.asIdeal).IsTwoSided)
    (hcon : ∀ P (hP : P ∈ 𝓣), contractTwoSidedIdeal S (mapTwoSidedIdeal S P (h2 P hP)) = P)
    (hsInf : ∀ r : R, (∀ P ∈ 𝓣, r ∈ P) → ∀ s : S, (r /ₒ s : R[S⁻¹]) = 0)
    (hcompl : ∀ P ∈ 𝓣, ∃ y : R, (∀ P' ∈ 𝓣 \ {P}, y ∈ P') ∧
      (numeratorRingHom (S := S) y : R[S⁻¹]) ≠ 0) :
    TwoSidedIdeal.IsIrredundant
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ 𝓣, Q = mapTwoSidedIdeal S P (h2 P hP)} := by
  classical
  set 𝓜 : Set (TwoSidedIdeal R[S⁻¹]) :=
    {Q | ∃ P, ∃ hP : P ∈ 𝓣, Q = mapTwoSidedIdeal S P (h2 P hP)}
  have _ : Finite 𝓣 := hfin.to_subtype
  have h𝓜_eq : 𝓜 = Set.range fun P : 𝓣 ↦ mapTwoSidedIdeal S P.1 (h2 P.1 P.2) := by
    ext Q; simp [𝓜, eq_comm]
  rw [TwoSidedIdeal.isIrredundant_iff]
  refine ⟨h𝓜_eq ▸ Set.finite_range _, le_bot_iff.mp fun w hw ↦ ?_, fun Q hQ hbot ↦ ?_⟩
  · induction w using OreLocalization.ind with | _ r s =>
    refine (TwoSidedIdeal.mem_bot R[S⁻¹]).mpr (hsInf r (fun P hP ↦ ?_) s)
    have hwP : r /ₒ s ∈ mapTwoSidedIdeal S P (h2 P hP) :=
      mem_sInf_twoSidedIdeal_iff.mp hw _ ⟨P, hP, rfl⟩
    have hcan : (numeratorRingHom (S := S) s.1 : R[S⁻¹]) * (r /ₒ s) = numeratorRingHom r :=
      OreLocalization.mul_cancel
    exact hcon P hP ▸ mem_contractTwoSidedIdeal_iff.mpr
      (hcan ▸ (mapTwoSidedIdeal S P (h2 P hP)).mul_mem_left _ _ hwP)
  · rcases hQ with ⟨P, hP, rfl⟩
    obtain ⟨y, hyP', hy0⟩ := hcompl P hP
    have hy_mem : (numeratorRingHom (S := S) y : R[S⁻¹]) ∈
        sInf (𝓜 \ {mapTwoSidedIdeal S P (h2 P hP)}) := by
      rw [mem_sInf_twoSidedIdeal_iff]; rintro Q' ⟨⟨P', hP', rfl⟩, hneQ⟩
      have hneP : P' ≠ P := fun heq ↦ hneQ (by subst heq; rfl)
      exact (mem_mapTwoSidedIdeal_iff S _ _).mpr ⟨y, 1, hyP' P' ⟨hP', hneP⟩, rfl⟩
    exact hy0 ((TwoSidedIdeal.mem_bot R[S⁻¹]).mp (hbot ▸ hy_mem))
private noncomputable def minimalPrimesContractEquiv {S : Submonoid R} [OreSet S]
    {𝓣 : Set (TwoSidedIdeal R)} (h2 : ∀ P ∈ 𝓣, (mapLeftIdeal S P.asIdeal).IsTwoSided)
    (hcon : ∀ P (hP : P ∈ 𝓣), contractTwoSidedIdeal S (mapTwoSidedIdeal S P (h2 P hP)) = P)
    (heq : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ 𝓣, Q = mapTwoSidedIdeal S P (h2 P hP)}) :
    𝓣 ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes where
  toFun P := ⟨mapTwoSidedIdeal S P.1 (h2 P.1 P.2), heq.symm ▸ ⟨P.1, P.2, rfl⟩⟩
  invFun Q := ⟨contractTwoSidedIdeal S Q.1, by
    rcases (Set.ext_iff.mp heq Q.1).mp Q.2 with ⟨P, hP, hQeq⟩; rwa [hQeq, hcon P hP]⟩
  left_inv P := Subtype.ext (hcon P.1 P.2)
  right_inv Q := Subtype.ext (mapTwoSidedIdeal_contractTwoSidedIdeal S Q.1)
/-- Left $R[S^{-1}]$-module isomorphism $S^{-1}R / S^{-1}P \simeq_{S^{-1}R} S^{-1}(R / P)$. -/
noncomputable def quotientModuleEquivOfMinimalPrime {S : Submonoid R} [OreSet S]
    (P : TwoSidedIdeal R) : (R[S⁻¹] ⧸ mapLeftIdeal S P.asIdeal) ≃ₗ[R[S⁻¹]] (R ⧸ P.asIdeal)[S⁻¹] :=
  quotientMapLeftIdealLinearEquiv S P.asIdeal
@[simp] theorem quotientModuleEquivOfMinimalPrime_mk_oreDiv {S : Submonoid R} [OreSet S]
    (P : TwoSidedIdeal R) (r : R) (s : S) :
    quotientModuleEquivOfMinimalPrime P (Submodule.Quotient.mk (r /ₒ s)) =
      (Submodule.Quotient.mk r : R ⧸ P.asIdeal) /ₒ s := by
  unfold quotientModuleEquivOfMinimalPrime; exact quotientMapLeftIdealLinearEquiv_mk_oreDiv S _ r s
end SharedIrredundantHelpers

section RegularSemiprimeLocalization
variable {R : Type*} [Ring R] [IsSemiprimeRing R]
/-- Left Ore localization of a semiprime ring at any regular Ore submonoid (`S ≤ R⁰`) is
semiprime. -/
theorem isSemiprimeRing_oreLoc_of_isRegular {S : Submonoid R} [OreSet S]
    (hreg : IsRegularSubmonoid S) : IsSemiprimeRing R[S⁻¹] := by
  rw [isSemiprimeRing_iff_isSemiprime_bot, TwoSidedIdeal.isSemiprime_iff]; intro J hJJ
  have hbot : contractTwoSidedIdeal S (⊥ : TwoSidedIdeal R[S⁻¹]) = ⊥ := eq_bot_iff.mpr fun r hr ↦ by
    rcases numeratorRingHom_eq_zero_iff.mp
      ((TwoSidedIdeal.mem_bot _).mp (mem_contractTwoSidedIdeal_iff.mp hr)) with ⟨s, hsr⟩
    exact (TwoSidedIdeal.mem_bot R).mpr
      ((mem_nonZeroDivisors_iff.mp (isRegularSubmonoid_iff.mp hreg s.2)).1 r hsr)
  have hJ0 : contractTwoSidedIdeal S J = ⊥ := le_bot_iff.mp <|
    IsSemiprimeRing.isSemiprime_bot.le_of_mul_self_le <|
      (contractTwoSidedIdeal_mul_le S J J).trans ((contractTwoSidedIdeal_mono S hJJ).trans hbot.le)
  rw [← mapTwoSidedIdeal_contractTwoSidedIdeal S J]
  have h2 : (mapLeftIdeal S (⊥ : TwoSidedIdeal R).asIdeal).IsTwoSided := by
    rw [TwoSidedIdeal.bot_asIdeal, mapLeftIdeal_bot]; infer_instance
  have heq : mapTwoSidedIdeal S (contractTwoSidedIdeal S J)
      (mapLeftIdeal_contractTwoSidedIdeal_isTwoSided S J) =
      mapTwoSidedIdeal S (⊥ : TwoSidedIdeal R) h2 := by ext w; simp [hJ0, mem_mapTwoSidedIdeal_iff]
  rw [heq, mapTwoSidedIdeal_bot_eq]
/-- Localization of a semiprime ring `R` at $S \in \mathrm{Den}_l(R, 0)$ is a semiprime ring. -/
theorem isSemiprimeRing_oreLocalization {S : Submonoid R} [OreSet S] (hS : IsLeftDenominatorSet S)
    (ha : leftAssocIdeal hS.satisfiesLeftOre = ⊥) : IsSemiprimeRing R[S⁻¹] :=
  isSemiprimeRing_oreLoc_of_isRegular (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha)
/-- Annihilator identities $\mathfrak{p}^c \ne 0$, $\mathrm{ann}_R(\mathfrak{p}^c) = \mathfrak{p}$,
and $\mathrm{ann}_R(\mathfrak{p}) = \mathfrak{p}^c$ for $\mathfrak{p} \in \min(R)$. -/
theorem annihilator_minimalPrimeCompl_and_self (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
    {P : TwoSidedIdeal R} (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    P.minimalPrimeCompl ≠ ⊥ ∧ P.minimalPrimeCompl.annihilator = P ∧
      P.annihilator = P.minimalPrimeCompl :=
  ⟨TwoSidedIdeal.minimalPrimeCompl_ne_bot hfin hP,
    TwoSidedIdeal.annihilator_minimalPrimeCompl hfin hP,
    TwoSidedIdeal.annihilator_eq_minimalPrimeCompl hP⟩

section RegularSubmonoidSteps
variable {S : Submonoid R} (hreg : IsRegularSubmonoid S)
  (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite) {P : TwoSidedIdeal R}
include hreg hfin
/-- Every minimal prime `P` of `R` (`|\min(R)| < ∞`) is disjoint from any regular `S ≤ R⁰`. -/
theorem disjoint_minimalPrime_of_isRegular (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    Disjoint (P : Set R) (S : Set R) :=
  (TwoSidedIdeal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hfin hP).mono_right
    (isRegularSubmonoid_iff.mp hreg)
/-- For regular `S ≤ R⁰` and `P ∈ \min(R)`, $\pi_P(S)$ consists of regular elements of `R ⧸ P`. -/
theorem isRegularSubmonoid_map_quotient_minimalPrime
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    IsRegularSubmonoid (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) :=
  isRegularSubmonoid_map_of_quotient fun s hs ↦
    TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes hfin hP s
      (isRegularSubmonoid_iff.mp hreg hs)
/-- Vanishing of right $S$-torsion $\mathrm{tor}_{r, S}(R / P) = \{0\}$ for `S ≤ R⁰` and
`P ∈ \min(R)`. -/
theorem rightSTorsion_quotient_minimalPrime_eq_zero (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    rightSTorsion S (R ⧸ P) = {0} := by
  rw [Set.eq_singleton_iff_unique_mem]; refine ⟨zero_mem_rightSTorsion S _, fun q hq ↦ ?_⟩
  obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P q
  rcases (mem_rightSTorsion_quotient_mk_iff S P).mp hq with ⟨s, hs, hrs⟩
  exact (mem_nonZeroDivisors_iff.mp (TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes hfin hP
    s (isRegularSubmonoid_iff.mp hreg hs))).2 _
    (by rwa [← map_mul, TwoSidedIdeal.Quotient.eq_zero_iff_mem])
end RegularSubmonoidSteps

section RegularOreSteps
variable {S : Submonoid R} [OreSet S] (hreg : IsRegularSubmonoid S)
  (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
include hreg hfin
/-- For any regular Ore submonoid `S ≤ R⁰` and `P ∈ \min(R)`, $S^{-1}P$ is two-sided in `R[S⁻¹]`. -/
theorem mapLeftIdeal_isTwoSided_of_isRegular {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) : (mapLeftIdeal S P.asIdeal).IsTwoSided :=
  mapLeftIdeal_isTwoSided_of_quotient_regular fun s hs ↦
    TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes hfin hP s
      (isRegularSubmonoid_iff.mp hreg hs)
/-- Every minimal prime `P` is $S$-saturated ($\sigma_S^{-1}(S^{-1}P) = P$) for regular `S ≤ R⁰`. -/
theorem saturate_minimalPrime_eq_self {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) : saturateTwoSidedIdeal S P = P :=
  saturate_eq_self_of_quotient_regular fun s hs ↦
    TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes hfin hP s
      (isRegularSubmonoid_iff.mp hreg hs)
/-- Contraction of $S^{-1}P$ along `numeratorRingHom` recovers `P` for regular `S ≤ R⁰`. -/
theorem contract_mapTwoSidedIdeal_minimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    contractTwoSidedIdeal S
        (mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular hreg hfin hP)) = P := by
  rw [contractTwoSidedIdeal_mapTwoSidedIdeal, saturate_minimalPrime_eq_self hreg hfin hP]
/-- For any regular Ore submonoid `S ≤ R⁰` and `P ∈ \min(R)`, $S^{-1}P$ is prime in `R[S⁻¹]`. -/
theorem mapTwoSidedIdeal_isPrime_of_isRegular {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular hreg hfin hP)).IsPrime :=
  mapTwoSidedIdeal_isPrime_of_saturate_eq (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP)
    (saturate_minimalPrime_eq_self hreg hfin hP) _
/-- `{S⁻¹P | P ∈ \min(R)}` is an irredundant set of ideals of `R[S⁻¹]` when `S ≤ R⁰`. -/
theorem isIrredundant_image_minimalPrimes_of_isRegular :
    TwoSidedIdeal.IsIrredundant
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
        Q = mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular hreg hfin hP)} := by
  refine isIrredundant_image_of_contract hfin
    (fun _ hP ↦ mapLeftIdeal_isTwoSided_of_isRegular hreg hfin hP)
    (fun _ hP ↦ contract_mapTwoSidedIdeal_minimalPrime hreg hfin hP)
    (fun r hr s ↦ ?_) (fun P hP ↦ ?_)
  · have hr0 : r = 0 := (TwoSidedIdeal.mem_bot R).mp <|
      (TwoSidedIdeal.sInf_minimalPrimes_bot_eq_bot (R := R)) ▸ mem_sInf_twoSidedIdeal_iff.mpr hr
    rw [hr0, OreLocalization.zero_oreDiv']
  · have hne := TwoSidedIdeal.minimalPrimeCompl_ne_bot hfin hP
    obtain ⟨y, hyc, hy0⟩ : ∃ y ∈ P.minimalPrimeCompl, y ≠ 0 := by
      by_contra! hz; exact hne (le_bot_iff.mp fun z hzm ↦ (TwoSidedIdeal.mem_bot R).mpr (hz z hzm))
    refine ⟨y, fun P' hP' ↦ mem_sInf_twoSidedIdeal_iff.mp hyc P' hP', fun h0 ↦ hy0 ?_⟩
    rcases numeratorRingHom_eq_zero_iff.mp h0 with ⟨s, hsy⟩
    exact (mem_nonZeroDivisors_iff.mp (isRegularSubmonoid_iff.mp hreg s.2)).1 y hsy
/-- Description of `(⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes` for any regular Ore `S ≤ R⁰`. -/
theorem minimalPrimes_oreLoc_eq_of_isRegular :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
        Q = mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular hreg hfin hP)} := by
  have _ : IsSemiprimeRing R[S⁻¹] := isSemiprimeRing_oreLoc_of_isRegular hreg
  exact (IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant
    (isIrredundant_image_minimalPrimes_of_isRegular hreg hfin)
    fun _ ⟨P, hP, hQ⟩ ↦ hQ ▸ mapTwoSidedIdeal_isPrime_of_isRegular hreg hfin hP).symm
end RegularOreSteps

section DenomZeroMain
variable {S : Submonoid R} (hS : IsLeftDenominatorSet S)
  (ha : leftAssocIdeal hS.satisfiesLeftOre = ⊥)
  (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
include hS ha hfin
/-- Every `P ∈ \min(R)` (`|\min(R)| < ∞`) is disjoint from any $S \in \mathrm{Den}_l(R, 0)$. -/
theorem disjoint_minimalPrime_of_leftAssIdeal_eq_bot {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) : Disjoint (P : Set R) (S : Set R) :=
  disjoint_minimalPrime_of_isRegular (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP
/-- For $S \in \mathrm{Den}_l(R, 0)$ and `P ∈ \min(R)`, $\pi_P(S)$ is a left denominator set. -/
theorem isLeftDenominatorSet_map_quotient_of_minimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    IsLeftDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) :=
  (isLeftDenominatorSetWithAss_iff.mp <|
    (isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid hS
      (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top).mpr
      (isRegularSubmonoid_map_quotient_minimalPrime
        (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP)).1
/-- For $S \in \mathrm{Den}_l(R, 0)$ and `P ∈ \min(R)`, $\pi_P(S) \in \mathrm{Den}_l(R / P, 0)$. -/
theorem isLeftDenominatorSet_map_quotient_minimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    IsLeftDenominatorSetWithAss (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) ⊥ :=
  (isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid hS
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top).mpr
    (isRegularSubmonoid_map_quotient_minimalPrime
      (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP)

variable [OreSet S]
/-- Quotient ring isomorphism $\pi_P(S)^{-1}(R / P) \simeq+* S^{-1}R / S^{-1}P$. -/
noncomputable def quotientOreEquivOfMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    @OreLocalization (R ⧸ P) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom P))
        (isLeftDenominatorSet_map_quotient_of_minimalPrime hS ha hfin hP).oreSet (R ⧸ P) _
      ≃+* R[S⁻¹] ⧸ mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular
        (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP) :=
  (quotientMapTwoSidedIdealEquiv P _
    (isLeftDenominatorSet_map_quotient_of_minimalPrime hS ha hfin hP)).symm
@[simp] theorem quotientOreEquivOfMinimalPrime_oreDiv {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) (r : R) (s : S) :
    quotientOreEquivOfMinimalPrime hS ha hfin hP
        (@OreLocalization.oreDiv (R ⧸ P) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom P))
          (isLeftDenominatorSet_map_quotient_of_minimalPrime hS ha hfin hP).oreSet (R ⧸ P) _
          (TwoSidedIdeal.Quotient.mk P r)
          ⟨TwoSidedIdeal.Quotient.mk P s.1, Submonoid.mem_map.mpr ⟨s.1, s.2, by simp⟩⟩) =
      TwoSidedIdeal.Quotient.mk _ (r /ₒ s) := by
  unfold quotientOreEquivOfMinimalPrime; exact quotientMapTwoSidedIdealEquiv_symm_oreDiv P _ _ r s
/-- $\min(S^{-1}R) = \{S^{-1}\mathfrak{p} \mid \mathfrak{p} \in \min(R)\}$ for
$S \in \mathrm{Den}_l(R, 0)$. -/
theorem minimalPrimes_oreLocalization_eq :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
        Q = mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_isRegular
          (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP)} :=
  minimalPrimes_oreLoc_eq_of_isRegular (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin
/-- Explicit bijection $\min(R) \simeq \min(S^{-1}R)$ for $S \in \mathrm{Den}_l(R, 0)$. -/
noncomputable def minimalPrimesSemiprimeRegEquiv :
    (⊥ : TwoSidedIdeal R).minimalPrimes ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes :=
  minimalPrimesContractEquiv
    (fun _ hP ↦ mapLeftIdeal_isTwoSided_of_isRegular
      (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP)
    (fun _ hP ↦ contract_mapTwoSidedIdeal_minimalPrime
      (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin hP)
    (minimalPrimes_oreLocalization_eq hS ha hfin)
@[simp] theorem minimalPrimesSemiprimeRegEquiv_apply (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (minimalPrimesSemiprimeRegEquiv hS ha hfin P : TwoSidedIdeal R[S⁻¹]) =
      mapTwoSidedIdeal S P.1 (mapLeftIdeal_isTwoSided_of_isRegular
        (hS.leftAssocIdeal_eq_bot_iff_isRegularSubmonoid.mp ha) hfin P.2) := by
  unfold minimalPrimesSemiprimeRegEquiv minimalPrimesContractEquiv; rfl
@[simp] theorem minimalPrimesSemiprimeRegEquiv_symm_apply
    (Q : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes) :
    ((minimalPrimesSemiprimeRegEquiv hS ha hfin).symm Q : TwoSidedIdeal R) =
      contractTwoSidedIdeal S Q.1 := by
  unfold minimalPrimesSemiprimeRegEquiv minimalPrimesContractEquiv; rfl
/-- Cardinality equality $|\min(S^{-1}R)| = |\min(R)|$ for $S \in \mathrm{Den}_l(R, 0)$. -/
theorem ncard_minimalPrimes_oreLocalization :
    ((⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes).ncard =
      ((⊥ : TwoSidedIdeal R).minimalPrimes).ncard :=
  Set.ncard_congr' (minimalPrimesSemiprimeRegEquiv hS ha hfin).symm
end DenomZeroMain
end RegularSemiprimeLocalization

section LargestLeftQuotientSemiprime
private noncomputable def unitsHomOfMap {A B : Type*} [Ring A] [Ring B] (S : Submonoid A)
    (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) : S →* Bˣ where
  toFun s := (hf s).unit
  map_one' := Units.ext f.map_one
  map_mul' x y := Units.ext (f.map_mul x.1 y.1)
private lemma coe_unitsHomOfMap {A B : Type*} [Ring A] [Ring B] (S : Submonoid A)
    (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) (s : S) :
    ((unitsHomOfMap S f hf s : Bˣ) : B) = f s.1 := (hf s).unit_spec
private noncomputable def liftOreOfUnits {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) : A[S⁻¹] →+* B :=
  universalHom f (unitsHomOfMap S f hf) fun s ↦ (coe_unitsHomOfMap S f hf s).symm
private lemma liftOreOfUnits_numeratorRingHom {A B : Type*} [Ring A] [Ring B] {S : Submonoid A}
    [OreSet S] (f : A →+* B) (hf : ∀ s : S, IsUnit (f s.1)) (a : A) :
    liftOreOfUnits f hf (numeratorRingHom a) = f a :=
  universalHom_commutes f (unitsHomOfMap S f hf) _

variable {R : Type*} [Ring R] [IsSemiprimeRing R]
/-- The largest left quotient ring $Q_l(R)$ of any semiprime ring $R$ is a semiprime ring. -/
theorem isSemiprimeRing_largestLeftQuotientRing : IsSemiprimeRing (LargestLeftQuotientRing R) :=
  isSemiprimeRing_oreLoc_of_isRegular largestLeftOreSubmonoid_isRegularSubmonoid

section FiniteMinimalPrimes
variable (hfin : (⊥ : TwoSidedIdeal R).minimalPrimes.Finite)
include hfin
/-- $\min(Q_l(R)) = \{S_l(R)^{-1}\mathfrak{p} \mid \mathfrak{p} \in \min(R)\}$ for
$|\min(R)| < \infty$. -/
theorem minimalPrimes_largestLeftQuotientRing_eq :
    (⊥ : TwoSidedIdeal (LargestLeftQuotientRing R)).minimalPrimes =
      {Q : TwoSidedIdeal (LargestLeftQuotientRing R) | ∃ P,
        ∃ hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes,
        Q = mapTwoSidedIdeal (largestLeftOreSubmonoid R) P
          (mapLeftIdeal_isTwoSided_of_isRegular
            largestLeftOreSubmonoid_isRegularSubmonoid hfin hP)} :=
  minimalPrimes_oreLoc_eq_of_isRegular largestLeftOreSubmonoid_isRegularSubmonoid hfin
/-- Explicit bijection $\min(R) \simeq \min(Q_l(R))$, $\mathfrak{p} \mapsto
S_l(R)^{-1}\mathfrak{p}$. -/
noncomputable def minimalPrimesLargestLeftEquiv :
    (⊥ : TwoSidedIdeal R).minimalPrimes ≃
      (⊥ : TwoSidedIdeal (LargestLeftQuotientRing R)).minimalPrimes :=
  minimalPrimesContractEquiv
    (fun _ hP ↦ mapLeftIdeal_isTwoSided_of_isRegular
      largestLeftOreSubmonoid_isRegularSubmonoid hfin hP)
    (fun _ hP ↦ contract_mapTwoSidedIdeal_minimalPrime
      largestLeftOreSubmonoid_isRegularSubmonoid hfin hP)
    (minimalPrimes_largestLeftQuotientRing_eq hfin)
@[simp] theorem minimalPrimesLargestLeftEquiv_apply (P : (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (minimalPrimesLargestLeftEquiv hfin P : TwoSidedIdeal (LargestLeftQuotientRing R)) =
      mapTwoSidedIdeal (largestLeftOreSubmonoid R) P.1
        (mapLeftIdeal_isTwoSided_of_isRegular
          largestLeftOreSubmonoid_isRegularSubmonoid hfin P.2) := by
  unfold minimalPrimesLargestLeftEquiv minimalPrimesContractEquiv; rfl
@[simp] theorem minimalPrimesLargestLeftEquiv_symm_apply
    (Q : (⊥ : TwoSidedIdeal (LargestLeftQuotientRing R)).minimalPrimes) :
    ((minimalPrimesLargestLeftEquiv hfin).symm Q : TwoSidedIdeal R) =
      contractTwoSidedIdeal (largestLeftOreSubmonoid R) Q.1 := by
  unfold minimalPrimesLargestLeftEquiv minimalPrimesContractEquiv; rfl
/-- Cardinality equality $|\min(Q_l(R))| = |\min(R)|$ when $|\min(R)| < \infty$. -/
theorem ncard_minimalPrimes_largestLeftQuotientRing :
    ((⊥ : TwoSidedIdeal (LargestLeftQuotientRing R)).minimalPrimes).ncard =
      ((⊥ : TwoSidedIdeal R).minimalPrimes).ncard :=
  Set.ncard_congr' (minimalPrimesLargestLeftEquiv hfin).symm
/-- For $\mathfrak{p} \in \min(R)$, $\pi_{\mathfrak{p}}(S_l(R))$ is a left denominator set of
$R / \mathfrak{p}$. -/
theorem isLeftDenominatorSet_map_largestLeftOre {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    IsLeftDenominatorSet ((largestLeftOreSubmonoid R).map (TwoSidedIdeal.Quotient.mkRingHom P)) :=
  let _ : Nontrivial R := nontrivial_of_mem_minimalPrimes hP
  isLeftDenominatorSet_map_quotient_of_minimalPrime
    isLeftDenominatorSet_largestLeftOreSubmonoid leftAssocIdeal_largestLeftOreSubmonoid hfin hP
/-- For $\mathfrak{p} \in \min(R)$,
$\pi_{\mathfrak{p}}(S_l(R)) \in \mathrm{Den}_l(R / \mathfrak{p}, 0)$. -/
theorem isLeftDenominatorSetWithAss_map_largestLeftOre {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    IsLeftDenominatorSetWithAss
      ((largestLeftOreSubmonoid R).map (TwoSidedIdeal.Quotient.mkRingHom P)) ⊥ :=
  let _ : Nontrivial R := nontrivial_of_mem_minimalPrimes hP
  isLeftDenominatorSet_map_quotient_minimalPrime
    isLeftDenominatorSet_largestLeftOreSubmonoid leftAssocIdeal_largestLeftOreSubmonoid hfin hP
/-- Quotient ring isomorphism
$\pi_{\mathfrak{p}}(S_l(R))^{-1}(R / \mathfrak{p}) \simeq+* Q_l(R) / S_l(R)^{-1}\mathfrak{p}$. -/
noncomputable def quotientLargestLeftOreEquiv {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    @OreLocalization (R ⧸ P) _
        ((largestLeftOreSubmonoid R).map (TwoSidedIdeal.Quotient.mkRingHom P))
        (isLeftDenominatorSet_map_largestLeftOre hfin hP).oreSet (R ⧸ P) _
      ≃+* LargestLeftQuotientRing R ⧸ mapTwoSidedIdeal (largestLeftOreSubmonoid R) P
        (mapLeftIdeal_isTwoSided_of_isRegular largestLeftOreSubmonoid_isRegularSubmonoid hfin hP) :=
  (quotientMapTwoSidedIdealEquiv P _ (isLeftDenominatorSet_map_largestLeftOre hfin hP)).symm
/-- Inclusion $\pi_{\mathfrak{p}}(S_l(R)) \le S_l(R / \mathfrak{p})$ for
$\mathfrak{p} \in \min(R)$. -/
theorem map_largestLeftOre_le_quotient {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    (largestLeftOreSubmonoid R).map (TwoSidedIdeal.Quotient.mkRingHom P) ≤
      largestLeftOreSubmonoid (R ⧸ P) :=
  le_largestLeftOreSubmonoid (isLeftDenominatorSet_map_largestLeftOre hfin hP)
    (isRegularSubmonoid_map_quotient_minimalPrime
      largestLeftOreSubmonoid_isRegularSubmonoid hfin hP)
/-- Canonical ring homomorphism $\pi'_{\mathfrak{p}} : Q_l(R) \to+* Q_l(R / \mathfrak{p})$. -/
noncomputable def largestLeftQuotientQuotHom {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    LargestLeftQuotientRing R →+* LargestLeftQuotientRing (R ⧸ P) :=
  liftOreOfUnits ((largestLeftQuotientRingHom (R := R ⧸ P)).comp
    (TwoSidedIdeal.Quotient.mkRingHom P)) fun s ↦ isUnit_largestLeftQuotientRingHom_iff.mpr
      (map_largestLeftOre_le_quotient hfin hP (Submonoid.mem_map_of_mem _ s.2))
@[simp] theorem largestLeftQuotientQuotHom_hom {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) (r : R) :
    largestLeftQuotientQuotHom hfin hP (largestLeftQuotientRingHom r) =
      largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk P r) := by
  rw [largestLeftQuotientRingHom_def]; unfold largestLeftQuotientQuotHom
  rw [liftOreOfUnits_numeratorRingHom]
  simp only [RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom]
/-- Kernel characterization $\ker \pi'_{\mathfrak{p}} = S_l(R)^{-1}\mathfrak{p}$. -/
theorem largestLeftQuotientQuotHom_eq_zero_iff {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) (q : LargestLeftQuotientRing R) :
    largestLeftQuotientQuotHom hfin hP q = 0 ↔
      q ∈ mapTwoSidedIdeal (largestLeftOreSubmonoid R) P
        (mapLeftIdeal_isTwoSided_of_isRegular
          largestLeftOreSubmonoid_isRegularSubmonoid hfin hP) := by
  have h2P := mapLeftIdeal_isTwoSided_of_isRegular
    largestLeftOreSubmonoid_isRegularSubmonoid hfin hP
  induction q using OreLocalization.ind with | _ r s =>
  have hcan : largestLeftQuotientRingHom (s : R) * (r /ₒ s : LargestLeftQuotientRing R) =
      largestLeftQuotientRingHom r := OreLocalization.mul_cancel
  have hs_u : IsUnit (largestLeftQuotientQuotHom hfin hP (largestLeftQuotientRingHom (s : R))) := by
    rw [largestLeftQuotientQuotHom_hom, isUnit_largestLeftQuotientRingHom_iff]
    exact map_largestLeftOre_le_quotient hfin hP
      (Submonoid.mem_map.mpr ⟨s.1, s.2, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom P) s.1⟩)
  have hiff : largestLeftQuotientQuotHom hfin hP (r /ₒ s) = 0 ↔ r ∈ P :=
    ⟨fun h0 ↦ by
      have hr0 : largestLeftQuotientQuotHom hfin hP (largestLeftQuotientRingHom r) = 0 := by
        rw [← hcan, map_mul, h0, mul_zero]
      rw [largestLeftQuotientQuotHom_hom] at hr0
      exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
        (largestLeftQuotientRingHom_injective (hr0.trans (map_zero _).symm)),
    fun hrP ↦ hs_u.mul_right_eq_zero.mp <| by
      rw [← map_mul, hcan, largestLeftQuotientQuotHom_hom,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hrP, map_zero]⟩
  rw [hiff]
  refine ⟨fun hrP ↦ (mem_mapTwoSidedIdeal_iff _ P h2P).mpr ⟨r, s, hrP, rfl⟩, fun hmem ↦ ?_⟩
  exact contract_mapTwoSidedIdeal_minimalPrime largestLeftOreSubmonoid_isRegularSubmonoid hfin hP ▸
    mem_contractTwoSidedIdeal_iff.mpr (hcan ▸ (mapTwoSidedIdeal _ P h2P).mul_mem_left _ _ hmem)
/-- Canonical ring homomorphism $Q_l(R) / S_l(R)^{-1}\mathfrak{p} \to+* Q_l(R / \mathfrak{p})$. -/
noncomputable def quotientLargestLeftToQuotientHom {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    LargestLeftQuotientRing R ⧸ mapTwoSidedIdeal (largestLeftOreSubmonoid R) P
        (mapLeftIdeal_isTwoSided_of_isRegular largestLeftOreSubmonoid_isRegularSubmonoid hfin hP)
      →+* LargestLeftQuotientRing (R ⧸ P) where
  toFun := TwoSidedIdeal.Quotient.lift _ (largestLeftQuotientQuotHom hfin hP).toNonUnitalRingHom
    fun _ hq ↦ (largestLeftQuotientQuotHom_eq_zero_iff hfin hP _).mpr hq
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one _, TwoSidedIdeal.Quotient.lift_mk]
    exact (largestLeftQuotientQuotHom hfin hP).map_one
  map_mul' := map_mul (TwoSidedIdeal.Quotient.lift _ _ _)
  map_zero' := map_zero (TwoSidedIdeal.Quotient.lift _ _ _)
  map_add' := map_add (TwoSidedIdeal.Quotient.lift _ _ _)
@[simp] theorem quotientLargestLeftToQuotientHom_mk {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) (q : LargestLeftQuotientRing R) :
    quotientLargestLeftToQuotientHom hfin hP (TwoSidedIdeal.Quotient.mk _ q) =
      largestLeftQuotientQuotHom hfin hP q := by
  unfold quotientLargestLeftToQuotientHom; exact TwoSidedIdeal.Quotient.lift_mk _ _ _ q
/-- `quotientLargestLeftToQuotientHom` is injective and commutes with $R \to R / \mathfrak{p}$. -/
theorem quotientLargestLeftToQuotientHom_injective {P : TwoSidedIdeal R}
    (hP : P ∈ (⊥ : TwoSidedIdeal R).minimalPrimes) :
    Function.Injective (quotientLargestLeftToQuotientHom hfin hP) ∧
      ∀ r : R, quotientLargestLeftToQuotientHom hfin hP
          (TwoSidedIdeal.Quotient.mk _ (largestLeftQuotientRingHom r)) =
        largestLeftQuotientRingHom (TwoSidedIdeal.Quotient.mk P r) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun r ↦ by simp⟩
  obtain ⟨q, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
    ((largestLeftQuotientQuotHom_eq_zero_iff hfin hP q).mp
      ((quotientLargestLeftToQuotientHom_mk hfin hP q).symm.trans hx))
end FiniteMinimalPrimes
end LargestLeftQuotientSemiprime

section SemiprimeAssLocalization
variable {R : Type*} [Ring R] {S : Submonoid R} (hS : IsLeftDenominatorSet S)
/-- Canonical ring isomorphism $S^{-1}R \simeq+* \bar{S}^{-1}\bar{R}$ where
$\mathfrak{a} = \mathrm{ass}_l(S)$ and $\bar{R} = R / \mathfrak{a}$. -/
noncomputable def oreEquivQuotientLeftAssIdeal :
    @OreLocalization R _ S hS.oreSet R _ ≃+*
      @OreLocalization (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _
        (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
        hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
        (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _ :=
  hS.quotientEquiv

variable [hsp : (leftAssocIdeal hS.satisfiesLeftOre).IsSemiprime]
include hS hsp
/-- If $S \in \mathrm{Den}_l(R, \mathfrak{a})$ and $\mathfrak{a}$ is semiprime, both $S^{-1}R$ and
$\bar{S}^{-1}\bar{R}$ are semiprime rings. -/
theorem isSemiprimeRing_of_isSemiprime_leftAssIdeal [OreSet S] :
    IsSemiprimeRing R[S⁻¹] ∧
      IsSemiprimeRing
        (@OreLocalization (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _
          (S.map (TwoSidedIdeal.Quotient.mkRingHom (leftAssocIdeal hS.satisfiesLeftOre)))
          hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
          (R ⧸ leftAssocIdeal hS.satisfiesLeftOre) _) := by
  let _ := hS.map_quotient_leftAssocIdeal_isLeftDenominatorSet.oreSet
  refine ⟨?_,
    isSemiprimeRing_oreLoc_of_isRegular hS.map_quotient_leftAssocIdeal_isRegularSubmonoid⟩
  rw [isSemiprimeRing_iff_isSemiprime_bot, TwoSidedIdeal.isSemiprime_iff]; intro J hJJ
  have hJ_le : contractTwoSidedIdeal S J ≤ leftAssocIdeal hS.satisfiesLeftOre :=
    hsp.le_of_mul_self_le <| (contractTwoSidedIdeal_mul_le S J J).trans
      ((contractTwoSidedIdeal_mono S hJJ).trans (contractTwoSidedIdeal_bot hS.isLeftOreSet).le)
  rw [← mapTwoSidedIdeal_contractTwoSidedIdeal S J, le_bot_iff]
  ext w; rw [mem_mapTwoSidedIdeal_iff, TwoSidedIdeal.mem_bot]
  refine ⟨fun ⟨r, s, hr, hw⟩ ↦ ?_, fun hw ↦
    ⟨0, 1, (contractTwoSidedIdeal S J).zero_mem, by rw [hw, OreLocalization.zero_oreDiv']⟩⟩
  rcases mem_leftTorsionSet_iff_exists_mem.mp
    ((mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mp (hJ_le hr)) with ⟨t, ht, htr⟩
  have hexp : (r /ₒ s : R[S⁻¹]) = (t * r) /ₒ (⟨t, ht⟩ * s) := by
    simpa [Submonoid.smul_def] using OreLocalization.expand' r s ⟨t, ht⟩
  rw [hw, hexp, htr, OreLocalization.zero_oreDiv']

section FiniteAssMinimalPrimes
variable (hfin : (⊥ : TwoSidedIdeal (R ⧸ leftAssocIdeal hS.satisfiesLeftOre)).minimalPrimes.Finite)
include hfin
private lemma regular_mod_leftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    ∀ s ∈ S, TwoSidedIdeal.Quotient.mk P s ∈ (R ⧸ P)⁰ := by
  set a := leftAssocIdeal hS.satisfiesLeftOre
  let Pbar := (TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P, hP⟩).1
  have hcomap : Pbar.comap (TwoSidedIdeal.Quotient.mk a) = P := by
    change (P.map (TwoSidedIdeal.Quotient.mk a)).comap (TwoSidedIdeal.Quotient.mk a) = P
    rw [TwoSidedIdeal.comap_map_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective a),
      TwoSidedIdeal.Quotient.ker_mk, sup_of_le_left (TwoSidedIdeal.le_of_mem_minimalPrimes hP)]
  have hmem : ∀ u : R, TwoSidedIdeal.Quotient.mk Pbar (TwoSidedIdeal.Quotient.mk a u) = 0 ↔
      TwoSidedIdeal.Quotient.mk P u = 0 := fun u ↦ by
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.mem_comap, hcomap,
      TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  intro s hs
  have hsbar := TwoSidedIdeal.isRegular_quotient_of_mem_minimalPrimes hfin
    (TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P, hP⟩).2 _ <|
    isRegularSubmonoid_iff.mp hS.map_quotient_leftAssocIdeal_isRegularSubmonoid
      (Submonoid.mem_map.mpr ⟨s, hs, congrFun (TwoSidedIdeal.Quotient.coe_mkRingHom a) s⟩)
  rw [mem_nonZeroDivisors_iff]; refine ⟨fun q hsq ↦ ?_, fun q hqs ↦ ?_⟩ <;>
    obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P q
  · exact (hmem r).mp <| (mem_nonZeroDivisors_iff.mp hsbar).1 _ <| by
      rw [← map_mul, ← map_mul, hmem]; rwa [← map_mul] at hsq
  · exact (hmem r).mp <| (mem_nonZeroDivisors_iff.mp hsbar).2 _ <| by
      rw [← map_mul, ← map_mul, hmem]; rwa [← map_mul] at hqs
/-- For $S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime $\mathfrak{a}$ and
$P \in \min(\mathfrak{a})$, $\pi_P(S)$ is a left denominator set of $R / P$. -/
theorem isLeftDenominatorSet_of_leftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    IsLeftDenominatorSet (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) :=
  (isLeftDenominatorSetWithAss_iff.mp <|
    (isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid hS
      (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top).mpr
      (isRegularSubmonoid_map_of_quotient (regular_mod_leftAssMinimalPrime hS hfin hP))).1
/-- For $S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime $\mathfrak{a}$ and
$P \in \min(\mathfrak{a})$, $\pi_P(S) \in \mathrm{Den}_l(R / P, 0)$. -/
theorem isLeftDenominatorSetWithAss_of_leftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    IsLeftDenominatorSetWithAss (S.map (TwoSidedIdeal.Quotient.mkRingHom P)) ⊥ :=
  (isLeftDenominatorSet_map_quotient_eq_bot_iff_isRegularSubmonoid hS
    (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP).ne_top).mpr
    (isRegularSubmonoid_map_of_quotient (regular_mod_leftAssMinimalPrime hS hfin hP))

variable [OreSet S]
/-- $S^{-1}P$ is two-sided in `R[S⁻¹]` for $S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime
$\mathfrak{a}$ and $P \in \min(\mathfrak{a})$. -/
theorem mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    (mapLeftIdeal S P.asIdeal).IsTwoSided :=
  mapLeftIdeal_isTwoSided_of_quotient_regular (regular_mod_leftAssMinimalPrime hS hfin hP)
private lemma contract_mapTwoSidedIdeal_leftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    contractTwoSidedIdeal S
      (mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP)) = P := by
  rw [contractTwoSidedIdeal_mapTwoSidedIdeal,
    saturate_eq_self_of_quotient_regular (regular_mod_leftAssMinimalPrime hS hfin hP)]
/-- Explicit description of $\min(S^{-1}R)$ for $S \in \mathrm{Den}_l(R, \mathfrak{a})$ with
semiprime $\mathfrak{a}$. -/
theorem minimalPrimes_eq_of_isSemiprime_leftAssIdeal :
    (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes =
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P,
        ∃ hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes,
        Q = mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP)} := by
  have _ : IsSemiprimeRing R[S⁻¹] := (isSemiprimeRing_of_isSemiprime_leftAssIdeal hS).1
  set a := leftAssocIdeal hS.satisfiesLeftOre
  have hsInf_a : sInf a.minimalPrimes = a :=
    (TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes a).symm.trans
      (TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp hsp)
  have hirr : TwoSidedIdeal.IsIrredundant
      {Q : TwoSidedIdeal R[S⁻¹] | ∃ P, ∃ hP : P ∈ a.minimalPrimes,
        Q = mapTwoSidedIdeal S P (mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP)} := by
    refine isIrredundant_image_of_contract
      ((TwoSidedIdeal.minimalPrimes_finite_iff_quotient a).mpr hfin)
      (fun _ hP ↦ mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP)
      (fun _ hP ↦ contract_mapTwoSidedIdeal_leftAssMinimalPrime hS hfin hP)
      (fun r hr s ↦ ?_) (fun P hP ↦ ?_)
    · rcases mem_leftTorsionSet_iff_exists_mem.mp
        ((mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mp
          (hsInf_a ▸ mem_sInf_twoSidedIdeal_iff.mpr hr)) with ⟨t, ht, htr⟩
      have hexp : (r /ₒ s : R[S⁻¹]) = (t * r) /ₒ (⟨t, ht⟩ * s) := by
        simpa [Submonoid.smul_def] using OreLocalization.expand' r s ⟨t, ht⟩
      rw [hexp, htr, OreLocalization.zero_oreDiv']
    · let Pbar := (TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P, hP⟩).1
      have hne := TwoSidedIdeal.minimalPrimeCompl_ne_bot hfin
        (TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P, hP⟩).2
      obtain ⟨q, hqc, hq0⟩ : ∃ q ∈ Pbar.minimalPrimeCompl, q ≠ 0 := by
        by_contra! hz
        exact hne (le_bot_iff.mp fun z hzm ↦ (TwoSidedIdeal.mem_bot _).mpr (hz z hzm))
      obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective a q
      refine ⟨y, fun P' ⟨hP', hneP⟩ ↦ ?_, fun h0 ↦ hq0 ?_⟩
      · have hne_bar : (TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P', hP'⟩).1 ≠ Pbar :=
          fun heq ↦ hneP <| congr_arg Subtype.val
            ((TwoSidedIdeal.quotientMinimalPrimesEquiv a).injective (Subtype.ext heq))
        have hybar : TwoSidedIdeal.Quotient.mk a y ∈ P'.map (TwoSidedIdeal.Quotient.mk a) := by
          rw [← TwoSidedIdeal.quotientMinimalPrimesEquiv_apply a ⟨P', hP'⟩]
          exact mem_sInf_twoSidedIdeal_iff.mp hqc _
            ⟨(TwoSidedIdeal.quotientMinimalPrimesEquiv a ⟨P', hP'⟩).2, hne_bar⟩
        have hc : (P'.map (TwoSidedIdeal.Quotient.mk a)).comap (TwoSidedIdeal.Quotient.mk a) = P' :=
          by rw [TwoSidedIdeal.comap_map_of_surjective _ (TwoSidedIdeal.Quotient.mk_surjective a),
              TwoSidedIdeal.Quotient.ker_mk,
              sup_of_le_left (TwoSidedIdeal.le_of_mem_minimalPrimes hP')]
        exact hc ▸ (TwoSidedIdeal.mem_comap _).mpr hybar
      · exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
          ((mem_leftAssocIdeal_iff hS.satisfiesLeftOre).mpr (numeratorRingHom_eq_zero_iff.mp h0))
  exact (IsSemiprimeRing.eq_minimalPrimes_of_isIrredundant hirr fun _ ⟨P, hP, hQ⟩ ↦ hQ ▸
    mapTwoSidedIdeal_isPrime_of_saturate_eq (TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP)
      (saturate_eq_self_of_quotient_regular (regular_mod_leftAssMinimalPrime hS hfin hP)) _).symm
/-- Bijection $\min(\mathfrak{a}) \simeq \min(S^{-1}R)$ for $S \in \mathrm{Den}_l(R, \mathfrak{a})$
with semiprime $\mathfrak{a}$. -/
noncomputable def minimalPrimesSemiprimeAssEquiv :
    (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes ≃ (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes :=
  minimalPrimesContractEquiv
    (fun _ hP ↦ mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP)
    (fun _ hP ↦ contract_mapTwoSidedIdeal_leftAssMinimalPrime hS hfin hP)
    (minimalPrimes_eq_of_isSemiprime_leftAssIdeal hS hfin)
@[simp] theorem minimalPrimesSemiprimeAssEquiv_apply
    (P : (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    (minimalPrimesSemiprimeAssEquiv hS hfin P : TwoSidedIdeal R[S⁻¹]) =
      mapTwoSidedIdeal S P.1 (mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin P.2) := by
  unfold minimalPrimesSemiprimeAssEquiv minimalPrimesContractEquiv; rfl
@[simp] theorem minimalPrimesSemiprimeAssEquiv_symm_apply
    (Q : (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes) :
    ((minimalPrimesSemiprimeAssEquiv hS hfin).symm Q : TwoSidedIdeal R) =
      contractTwoSidedIdeal S Q.1 := by
  unfold minimalPrimesSemiprimeAssEquiv minimalPrimesContractEquiv; rfl
/-- Bijection $\min(R / \mathfrak{a}) \simeq \min(S^{-1}R)$ for
$S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime $\mathfrak{a}$. -/
noncomputable def minimalPrimesSemiprimeAssQuotEquiv :
    (⊥ : TwoSidedIdeal (R ⧸ leftAssocIdeal hS.satisfiesLeftOre)).minimalPrimes ≃
      (⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes :=
  (TwoSidedIdeal.quotientMinimalPrimesEquiv (leftAssocIdeal hS.satisfiesLeftOre)).symm.trans
    (minimalPrimesSemiprimeAssEquiv hS hfin)
/-- Cardinality equalities $|\min(S^{-1}R)| = |\min(R / \mathfrak{a})| = |\min(\mathfrak{a})|$. -/
theorem ncard_minimalPrimes_of_isSemiprime_leftAssIdeal :
    ((⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes).ncard =
        ((⊥ : TwoSidedIdeal (R ⧸ leftAssocIdeal hS.satisfiesLeftOre)).minimalPrimes).ncard ∧
      ((⊥ : TwoSidedIdeal R[S⁻¹]).minimalPrimes).ncard =
        (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes.ncard :=
  ⟨Set.ncard_congr' (minimalPrimesSemiprimeAssQuotEquiv hS hfin).symm,
    Set.ncard_congr' (minimalPrimesSemiprimeAssEquiv hS hfin).symm⟩
/-- Quotient ring isomorphism $\pi_P(S)^{-1}(R / P) \simeq+* S^{-1}R / S^{-1}P$ for
$S \in \mathrm{Den}_l(R, \mathfrak{a})$ with semiprime $\mathfrak{a}$ and
$P \in \min(\mathfrak{a})$. -/
noncomputable def quotientOreEquivOfLeftAssMinimalPrime {P : TwoSidedIdeal R}
    (hP : P ∈ (leftAssocIdeal hS.satisfiesLeftOre).minimalPrimes) :
    @OreLocalization (R ⧸ P) _ (S.map (TwoSidedIdeal.Quotient.mkRingHom P))
        (isLeftDenominatorSet_of_leftAssMinimalPrime hS hfin hP).oreSet (R ⧸ P) _
      ≃+* R[S⁻¹] ⧸ mapTwoSidedIdeal S P
        (mapLeftIdeal_isTwoSided_of_leftAssMinimalPrime hS hfin hP) :=
  (quotientMapTwoSidedIdealEquiv P _
    (isLeftDenominatorSet_of_leftAssMinimalPrime hS hfin hP)).symm
end FiniteAssMinimalPrimes
end SemiprimeAssLocalization

end Papers.arxiv_2312_17299
