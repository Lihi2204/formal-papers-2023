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
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum

/-!
# Tower Filtrations and Specializations of Relative Pólya Groups and Ostrowski Quotients

This module formalizes Remark 1.3, the specializations in Definition 1.5, Remark 2.4, and the
specialization in Definition 2.7 of Ehsan Shahoseini and Abbas Maarefparvar, *"The $S$-relative
Pólya groups and $S$-Ostrowski quotients of number fields"* (`arXiv:2312.09362v1`).

## Main declarations

* `Papers.«arxiv-2312.09362».relPolyaGroup_rat_eq`, `relPolyaGroup_self_eq_top`: the base and top
  specializations $\mathrm{Po}(K/\mathbb{Q}) = \mathrm{Po}(K)$ and
  $\mathrm{Po}(K/K) = \mathrm{Cl}(K)$.
* `Papers.«arxiv-2312.09362».relPolyaGroup_le_of_isGalois`, `relPolyaGroup_tower_antitone`,
  `relPolyaGroup_filtration`, `relPolyaGroup_quotient_filtration`: tower inclusions and
  $n$-step filtrations of $\mathrm{Po}(M/K)$ and $\mathrm{Cl}(K)/\mathrm{Po}(K/F)$ along towers
  of intermediate fields when $K/M$ is Galois.
* `Papers.«arxiv-2312.09362».decompositionSubfield`, `inertiaSubfield`, and their filtration
  theorems for the decomposition and inertia subfields $K_Z \subseteq K_T$ of a prime.
* `Papers.«arxiv-2312.09362».ostrowskiQuotient_rat_equiv`, `isOstrowskiExtension_self`,
  `isPolyaField_iff_isOstrowskiExtension_rat`: the specializations
  $\mathrm{Ost}(K/\mathbb{Q}) \simeq \mathrm{Po}(K)$ and triviality of $\mathrm{Ost}(K/K)$.
* `Papers.«arxiv-2312.09362».literalSRelPolyaGroup_antitone`,
  `literalSRelPolyaGroup_archimedeanPlaces`, `literalSRelPolyaGroup_le_relPolyaGroup`,
  `sRelPolyaGroupArchimedeanEquiv`, `sClassGroupAboveTransition`, `sRelPolyaGroup_map_of_subset`:
  antitonicity and transition maps for $S$-relative Pólya groups.
* `Papers.«arxiv-2312.09362».sOstrowskiQuotientArchimedeanEquiv`,
  `isSOstrowskiExtension_archimedeanPlaces_iff`: identification
  $\mathrm{Ost}(K/F)_{S_\infty} \simeq \mathrm{Ost}(K/F)$.

## Source correspondence

* `main.tex` (`arXiv:2312.09362v1`):
  - Remark 1.3 (`main.tex:120-131`)
  - Definition 1.5 specializations (`main.tex:202`)
  - Remark 2.4 (`main.tex:328-338`)
  - Definition 2.7 specialization (`main.tex:397`)
-/

public section

namespace Papers.arxiv_2312_09362

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors Pointwise

/-! ### Remark 1.3: Base, Self, and Galois Tower Filtrations -/

section BaseAndSelf

private theorem ideal_absNorm_map_ringEquiv {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [CommRing S] [IsDedekindDomain S] [Infinite S] (e : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.map (e : R →+* S)) = Ideal.absNorm I := by
  let q := Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact (Nat.card_congr q.toEquiv).symm

private theorem ideal_map_isMaximal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} (hI : I.IsMaximal) :
    (I.map (e : R →+* S)).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  exact (Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl).symm.toMulEquiv.isField
    (Field.toIsField (R ⧸ I))

private theorem ideal_rat_eq_iff_absNorm_eq (I J : Ideal (𝓞 ℚ)) :
    I = J ↔ Ideal.absNorm I = Ideal.absNorm J := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hmap : I.map (e : 𝓞 ℚ →+* ℤ) = J.map (e : 𝓞 ℚ →+* ℤ) := by
    rw [← Int.ideal_span_absNorm_eq_self (I.map (e : 𝓞 ℚ →+* ℤ)),
      ← Int.ideal_span_absNorm_eq_self (J.map (e : 𝓞 ℚ →+* ℤ)),
      ideal_absNorm_map_ringEquiv e I, ideal_absNorm_map_ringEquiv e J, h]
  have hmap2 := congrArg (Ideal.map (e.symm : ℤ →+* 𝓞 ℚ)) hmap
  simpa [Ideal.map_map] using hmap2

private theorem absNorm_heightOneSpectrum_rat_prime (p : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm p.asIdeal).Prime := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := p.asIdeal.map (e : 𝓞 ℚ →+* ℤ)
  have hImax : I.IsMaximal := ideal_map_isMaximal_of_ringEquiv e p.isMaximal
  have hIprime : I.IsPrime := hImax.isPrime
  have hIne : I ≠ ⊥ := by
    intro hbot
    have hbot' := congrArg (Ideal.map (e.symm : ℤ →+* 𝓞 ℚ)) hbot
    simp only [I, Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id, Ideal.map_bot] at hbot'
    exact p.ne_bot hbot'
  have hspan : Ideal.span {(I.absNorm : ℤ)} = I := Int.ideal_span_absNorm_eq_self I
  have hnz : (I.absNorm : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hspan
    exact hIne hspan.symm
  rw [← hspan] at hIprime
  have hpint : Prime (I.absNorm : ℤ) := (Ideal.span_singleton_prime hnz).mp hIprime
  have hpnat : (I.absNorm).Prime := Int.prime_iff_natAbs_prime.mp hpint
  simpa [I, ideal_absNorm_map_ringEquiv] using hpnat

private theorem exists_heightOneSpectrum_rat_absNorm_eq {q : ℕ} (hq : q.Prime) :
    ∃ p : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm p.asIdeal = q := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hqint : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hIprime : I.IsPrime := (Ideal.span_singleton_prime hqint.ne_zero).mpr hqint
  have hIne : I ≠ ⊥ := by
    intro hbot
    have hmem : (q : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span rfl
    exact hqint.ne_zero (Ideal.mem_bot.mp hmem)
  have hImax : I.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hIne hIprime
  let J : Ideal (𝓞 ℚ) := I.map (e.symm : ℤ →+* 𝓞 ℚ)
  have hJmax : J.IsMaximal := ideal_map_isMaximal_of_ringEquiv e.symm hImax
  have hJne : J ≠ ⊥ := by
    intro hbot
    have hbot' := congrArg (Ideal.map (e : 𝓞 ℚ →+* ℤ)) hbot
    simp only [J, Ideal.map_map, RingEquiv.comp_symm, Ideal.map_id, Ideal.map_bot] at hbot'
    exact hIne hbot'
  refine ⟨⟨J, hJmax.isPrime, hJne⟩, ?_⟩
  change Ideal.absNorm (I.map (e.symm : ℤ →+* 𝓞 ℚ)) = q
  rw [ideal_absNorm_map_ringEquiv e.symm I, Ideal.absNorm_apply]
  exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv).trans (Nat.card_zmod q)

/-- Over $\mathbb{Q}$, the relative Ostrowski ideal $\Pi_{\mathfrak{p}^f}(K/\mathbb{Q})$ equals
the absolute Ostrowski ideal $\Pi_{p^f}(K)$ where $p = N(\mathfrak{p})$. -/
theorem relOstrowskiIdeal_rat_eq (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 ℚ)) (f : ℕ) :
    relOstrowskiIdeal ℚ K p f = ostrowskiIdeal K (Ideal.absNorm p.asIdeal) f := by
  rw [relOstrowskiIdeal_def, ostrowskiIdeal_def]
  congr 1
  ext1 P
  have hiff : Ideal.relNorm (𝓞 ℚ) P.asIdeal = p.asIdeal ^ f ↔
      Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
    rw [ideal_rat_eq_iff_absNorm_eq, Ideal.absNorm_relNorm (𝓞 ℚ) (𝓞 K) P.asIdeal,
      map_pow Ideal.absNorm p.asIdeal f]
  simp only [hiff]

/-- Remark 1.3 (`main.tex:121`): $\mathrm{Po}(K/\mathbb{Q}) = \mathrm{Po}(K)$. -/
theorem relPolyaGroup_rat_eq (K : Type*) [Field K] [NumberField K] :
    relPolyaGroup ℚ K = polyaGroup K := by
  rw [relPolyaGroup_def, polyaGroup_def]
  congr 1
  ext c
  constructor
  · rintro ⟨p, f, hf, rfl⟩
    refine ⟨Ideal.absNorm p.asIdeal, f, absNorm_heightOneSpectrum_rat_prime p, hf, ?_⟩
    rw [relOstrowskiIdeal_rat_eq]
  · rintro ⟨q, f, hq, hf, rfl⟩
    obtain ⟨p, rfl⟩ := exists_heightOneSpectrum_rat_absNorm_eq hq
    exact ⟨p, f, hf, congrArg (ClassGroup.mk K) (relOstrowskiIdeal_rat_eq K p f).symm⟩

attribute [local instance] FractionRing.liftAlgebra

private theorem relNorm_eq_pow_inertiaDeg_of_numberField {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (P : HeightOneSpectrum (𝓞 K)) :
    Ideal.relNorm (𝓞 F) P.asIdeal = (P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) := by
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : (P.under (𝓞 F)).asIdeal.IsMaximal := (P.under (𝓞 F)).isMaximal
  exact Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal (P.under (𝓞 F)).asIdeal

private theorem relNorm_eq_comap_of_ringEquiv {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (e : F ≃+* K)
    (he : ∀ x : F, algebraMap F K x = e x) (P : HeightOneSpectrum (𝓞 K)) :
    Ideal.relNorm (𝓞 F) P.asIdeal =
      P.asIdeal.comap (NumberField.RingOfIntegers.mapRingEquiv e).toRingHom := by
  let eO : 𝓞 F ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv e
  have h : Ideal.relNorm (𝓞 F) P.asIdeal =
      (P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) :=
    relNorm_eq_pow_inertiaDeg_of_numberField P
  have halg : algebraMap (𝓞 F) (𝓞 K) = eO.toRingHom := by
    ext x
    change algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) x) = algebraMap (𝓞 K) K (eO x)
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K, he,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.mapRingEquiv_apply]
  have hunder : (P.under (𝓞 F)).asIdeal = P.asIdeal.comap eO.toRingHom := by
    rw [← halg]
    rfl
  have hmap : (P.under (𝓞 F)).asIdeal = P.asIdeal.map eO.symm.toRingHom := by
    rw [hunder]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eO.symm.toRingHom eO.symm.surjective]
    exact ⟨fun hx ↦ ⟨eO x, hx, eO.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by
      rw [← hyx]
      change eO (eO.symm y) ∈ P.asIdeal
      rw [eO.apply_symm_apply]
      exact hy⟩
  have habs_under : Ideal.absNorm (P.under (𝓞 F)).asIdeal = Ideal.absNorm P.asIdeal := by
    rw [hmap]
    exact ideal_absNorm_map_ringEquiv eO.symm P.asIdeal
  have habs_pow : Ideal.absNorm P.asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) =
      Ideal.absNorm P.asIdeal ^ 1 := by
    calc
      Ideal.absNorm P.asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F)
          = Ideal.absNorm (P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) := by
            rw [habs_under]
      _ = Ideal.absNorm ((P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F)) :=
            (map_pow Ideal.absNorm _ _).symm
      _ = Ideal.absNorm (Ideal.relNorm (𝓞 F) P.asIdeal) := by rw [← h]
      _ = Ideal.absNorm P.asIdeal ^ 1 := by
            rw [Ideal.absNorm_relNorm, pow_one]
  have hpos : 0 < Ideal.absNorm P.asIdeal := by
    have : NeZero P.asIdeal := ⟨P.ne_bot⟩
    rw [Ideal.absNorm_apply]
    exact @Nat.card_pos (𝓞 K ⧸ P.asIdeal) ⟨0⟩ inferInstance
  have hne1 : Ideal.absNorm P.asIdeal ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top
  have hdeg : P.asIdeal.inertiaDeg (𝓞 F) = 1 :=
    Nat.pow_right_injective (by omega : 1 < Ideal.absNorm P.asIdeal) habs_pow
  rw [h, hunder, hdeg, pow_one]

private theorem relOstrowskiIdeal_eq_of_ringEquiv {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (e : F ≃+* K)
    (he : ∀ x : F, algebraMap F K x = e x) (p : HeightOneSpectrum (𝓞 F)) :
    relOstrowskiIdeal F K p 1 =
      (HeightOneSpectrum.equivOfRingEquiv
        (NumberField.RingOfIntegers.mapRingEquiv e) p).unitOfPrime K := by
  let eO : 𝓞 F ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv e
  let q : HeightOneSpectrum (𝓞 K) := HeightOneSpectrum.equivOfRingEquiv eO p
  have hq_as : q.asIdeal = p.asIdeal.map eO.toRingHom :=
    HeightOneSpectrum.asIdeal_equivOfRingEquiv eO p
  rw [relOstrowskiIdeal_def, finprod_eq_single _ q]
  · split_ifs with h
    · rfl
    · exfalso
      apply h
      rw [relNorm_eq_comap_of_ringEquiv e he q, hq_as, pow_one]
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ eO.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  · intro P hP
    split_ifs with h
    · exfalso
      apply hP
      apply HeightOneSpectrum.ext
      rw [relNorm_eq_comap_of_ringEquiv e he P, pow_one] at h
      rw [hq_as]
      ext x
      rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
      constructor
      · intro hxP
        refine ⟨eO.symm x, ?_, eO.apply_symm_apply x⟩
        rw [← h, Ideal.mem_comap]
        change eO (eO.symm x) ∈ P.asIdeal
        rwa [eO.apply_symm_apply]
      · rintro ⟨y, hy, rfl⟩
        rw [← h, Ideal.mem_comap] at hy
        exact hy
    · rfl

/-- For any height-one prime $\mathfrak{p}$ of $\mathcal{O}_K$,
$\Pi_{\mathfrak{p}^1}(K/K) = \mathfrak{p}$. -/
theorem relOstrowskiIdeal_self_one (K : Type*) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) :
    relOstrowskiIdeal K K p 1 = p.unitOfPrime K := by
  rw [relOstrowskiIdeal_eq_of_ringEquiv (RingEquiv.refl K) (fun _ ↦ rfl) p]
  congr 1

/-- Remark 1.3 (`main.tex:121`): $\mathrm{Po}(K/K) = \mathrm{Cl}(K)$. -/
theorem relPolyaGroup_self_eq_top (K : Type*) [Field K] [NumberField K] :
    relPolyaGroup K K = ⊤ := by
  rw [eq_top_iff]
  intro c _
  refine ClassGroup.induction K (fun I ↦ ?_) c
  have hfac : I = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      v.unitOfPrime K ^ FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.finprod_unitOfPrime_zpow_count I
  have hsupp : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      v.unitOfPrime K ^ FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) :=
    FractionalIdeal.hasFiniteMulSupport_zpow_count
      (I : FractionalIdeal (𝓞 K)⁰ K) (fun v ↦ v.unitOfPrime K)
  rw [hfac, finprod_eq_prod _ hsupp, map_prod]
  refine Subgroup.prod_mem _ fun v _ ↦ ?_
  rw [map_zpow]
  refine (relPolyaGroup K K).zpow_mem ?_ _
  rw [← relOstrowskiIdeal_self_one K v]
  exact mk_relOstrowskiIdeal_mem_relPolyaGroup K K v le_rfl

end BaseAndSelf

section GaloisTower

attribute [local instance] FractionRing.liftAlgebra

private theorem relNorm_tower_eq_pow_of_isGalois (F M K : Type*) [Field F] [NumberField F]
    [Field M] [NumberField M] [Field K] [NumberField K]
    [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K] [IsGalois M K]
    (P : HeightOneSpectrum (𝓞 K)) :
    Ideal.relNorm (𝓞 M) P.asIdeal =
        (P.under (𝓞 M)).asIdeal ^ ((P.under (𝓞 M)).asIdeal.inertiaDegIn (𝓞 K)) ∧
      Ideal.relNorm (𝓞 F) P.asIdeal =
        ((P.under (𝓞 M)).under (𝓞 F)).asIdeal ^
          ((P.under (𝓞 M)).asIdeal.inertiaDeg (𝓞 F) *
            (P.under (𝓞 M)).asIdeal.inertiaDegIn (𝓞 K)) := by
  have hMK : Ideal.relNorm (𝓞 M) P.asIdeal =
      (P.under (𝓞 M)).asIdeal ^ ((P.under (𝓞 M)).asIdeal.inertiaDegIn (𝓞 K)) := by
    rw [relNorm_eq_pow_inertiaDeg_of_numberField,
      Ideal.inertiaDegIn_eq_inertiaDeg (P.under (𝓞 M)).asIdeal P.asIdeal (K ≃ₐ[M] K)]
  refine ⟨hMK, ?_⟩
  rw [← Ideal.relNorm_relNorm (𝓞 F) (𝓞 M) P.asIdeal, hMK, map_pow,
    relNorm_eq_pow_inertiaDeg_of_numberField, ← pow_mul]

private theorem heightOneSpectrum_pow_eq_pow_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p₁ p₂ : HeightOneSpectrum R} {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    p₁.asIdeal ^ k₁ = p₂.asIdeal ^ k₂ ↔ p₁ = p₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hle : p₁.asIdeal ^ k₁ ≤ p₂.asIdeal := h ▸ Ideal.pow_le_self (by omega)
  have hp12 : p₁.asIdeal ≤ p₂.asIdeal := fun x hx ↦
    p₂.isPrime.mem_of_pow_mem k₁ (hle (Ideal.pow_mem_pow hx k₁))
  have hp : p₁ = p₂ := HeightOneSpectrum.ext (p₁.isMaximal.eq_of_le p₂.isPrime.ne_top hp12)
  subst hp
  exact ⟨rfl, (Ideal.pow_right_strictAnti (I := p₁.asIdeal)
    p₁.ne_bot p₁.isPrime.ne_top).injective h⟩

private theorem finprod_ite_mem_eq_prod {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Finset α) (f : α → M) :
    (∏ᶠ x : α, if x ∈ s then f x else 1) = ∏ x ∈ s, f x := by
  rw [finprod_eq_prod_of_mulSupport_subset (fun x ↦ if x ∈ s then f x else 1) (s := s)
    fun x hx ↦ by
      rw [Function.mem_mulSupport] at hx
      split_ifs at hx with hxs
      · exact hxs
      · exact absurd rfl hx]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  split_ifs
  · rfl

private theorem relOstrowskiIdeal_eq_prod_of_mem_iff {A B : Type*} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B]
    (r : HeightOneSpectrum (𝓞 A)) (k : ℕ) (S : Finset (HeightOneSpectrum (𝓞 B)))
    (hS : ∀ P : HeightOneSpectrum (𝓞 B), P ∈ S ↔ Ideal.relNorm (𝓞 A) P.asIdeal = r.asIdeal ^ k) :
    relOstrowskiIdeal A B r k = ∏ P ∈ S, P.unitOfPrime B := by
  classical
  rw [relOstrowskiIdeal_def]
  have hcongr : (fun P : HeightOneSpectrum (𝓞 B) ↦
      if Ideal.relNorm (𝓞 A) P.asIdeal = r.asIdeal ^ k then P.unitOfPrime B else 1) =
      fun P : HeightOneSpectrum (𝓞 B) ↦ if P ∈ S then P.unitOfPrime B else 1 := by
    ext1 P
    simp [hS P]
  rw [hcongr, finprod_ite_mem_eq_prod]

/-- In a tower $F \subseteq M \subseteq K$ with $K/M$ Galois, every relative Ostrowski ideal
$\Pi_{\mathfrak{p}^f}(K/F)$ decomposes as a product of relative Ostrowski ideals over $M$
indexed by primes $\mathfrak{q}$ of $\mathcal{O}_M$ above $\mathfrak{p}$ with
$f_{\mathfrak{q}(M/F)} f_{\mathfrak{q}(K/M)} = f$. -/
theorem relOstrowskiIdeal_eq_prod_of_isGalois (F M K : Type*) [Field F] [NumberField F]
    [Field M] [NumberField M] [Field K] [NumberField K]
    [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K] [IsGalois M K]
    (p : HeightOneSpectrum (𝓞 F)) {f : ℕ} (hf : 1 ≤ f) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 M)),
      (∀ q ∈ S, q.under (𝓞 F) = p ∧
        q.asIdeal.inertiaDeg (𝓞 F) * q.asIdeal.inertiaDegIn (𝓞 K) = f) ∧
      relOstrowskiIdeal F K p f =
        ∏ q ∈ S, relOstrowskiIdeal M K q (q.asIdeal.inertiaDegIn (𝓞 K)) := by
  classical
  let _ := (finite_setOf_relNorm_eq F K p f).fintype
  let S_P := (finite_setOf_relNorm_eq F K p f).toFinset
  have hS_P : ∀ P : HeightOneSpectrum (𝓞 K),
      P ∈ S_P ↔ Ideal.relNorm (𝓞 F) P.asIdeal = p.asIdeal ^ f := fun _ ↦
    Set.mem_toFinset
  refine ⟨S_P.image (fun P ↦ P.under (𝓞 M)), fun q hq ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hq with ⟨P₀, hP₀, rfl⟩
    obtain ⟨_, hP₀_tower⟩ := relNorm_tower_eq_pow_of_isGalois F M K P₀
    exact (heightOneSpectrum_pow_eq_pow_iff hf).mp (hP₀_tower.symm.trans ((hS_P P₀).mp hP₀))
  · rw [relOstrowskiIdeal_eq_prod_of_mem_iff p f S_P hS_P]
    refine (Finset.prod_image' (s := S_P)
      (g := fun P : HeightOneSpectrum (𝓞 K) ↦ P.under (𝓞 M))
      (f := fun q ↦ relOstrowskiIdeal M K q (q.asIdeal.inertiaDegIn (𝓞 K)))
      (h := fun P ↦ P.unitOfPrime K) fun P₀ hP₀ ↦ ?_).symm
    set q := P₀.under (𝓞 M)
    obtain ⟨_, hP₀_tower⟩ := relNorm_tower_eq_pow_of_isGalois F M K P₀
    have hdegK_pos : 1 ≤ q.asIdeal.inertiaDegIn (𝓞 K) :=
      Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (K ≃ₐ[M] K))
    obtain ⟨hq_under, hdeg_eq⟩ :=
      (heightOneSpectrum_pow_eq_pow_iff hf).mp (hP₀_tower.symm.trans ((hS_P P₀).mp hP₀))
    let f_q := q.asIdeal.inertiaDegIn (𝓞 K)
    let _ := (finite_setOf_relNorm_eq M K q f_q).fintype
    let S_Q := (finite_setOf_relNorm_eq M K q f_q).toFinset
    have hS_Q : ∀ P : HeightOneSpectrum (𝓞 K),
        P ∈ S_Q ↔ Ideal.relNorm (𝓞 M) P.asIdeal = q.asIdeal ^ f_q := fun _ ↦
      Set.mem_toFinset
    rw [relOstrowskiIdeal_eq_prod_of_mem_iff q f_q S_Q hS_Q]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext P
    rw [Finset.mem_filter, hS_P, hS_Q]
    obtain ⟨hP_MK, hP_FK⟩ := relNorm_tower_eq_pow_of_isGalois F M K P
    constructor
    · intro hnorm
      obtain ⟨hunder, _⟩ :=
        (heightOneSpectrum_pow_eq_pow_iff hdegK_pos).mp (hP_MK.symm.trans hnorm)
      refine ⟨?_, hunder⟩
      rw [hP_FK, hunder, hq_under, hdeg_eq]
    · rintro ⟨_, hunder⟩
      rw [hP_MK, hunder]

/-- Remark 1.3 (`main.tex:122`): For a tower $F \subseteq M \subseteq K$ of number fields with
$K/M$ Galois, $\mathrm{Po}(K/F) \le \mathrm{Po}(K/M)$. -/
theorem relPolyaGroup_le_of_isGalois (F M K : Type*) [Field F] [NumberField F]
    [Field M] [NumberField M] [Field K] [NumberField K]
    [Algebra F M] [Algebra M K] [Algebra F K] [IsScalarTower F M K] [IsGalois M K] :
    relPolyaGroup F K ≤ relPolyaGroup M K := by
  rw [relPolyaGroup_le_iff]
  intro p f hf
  obtain ⟨S, _, hprod⟩ := relOstrowskiIdeal_eq_prod_of_isGalois F M K p hf
  rw [hprod, map_prod]
  refine Subgroup.prod_mem _ fun q _ ↦ ?_
  exact mk_relOstrowskiIdeal_mem_relPolyaGroup M K q
    (Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (K ≃ₐ[M] K)))

private theorem relNorm_map_ringEquiv_eq {E₁ E₂ K : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [Field K] [NumberField K]
    [Algebra E₁ K] [Algebra E₂ K] (e : E₁ ≃+* E₂)
    (he : ∀ x : E₁, algebraMap E₂ K (e x) = algebraMap E₁ K x)
    (I : Ideal (𝓞 K)) :
    (Ideal.relNorm (𝓞 E₁) I).map (NumberField.RingOfIntegers.mapRingEquiv e).toRingHom =
      Ideal.relNorm (𝓞 E₂) I := by
  rw [Ideal.map_relNorm]
  congr 1
  ext y
  simp only [Set.mem_image, Function.comp_apply, SetLike.mem_coe]
  have hint : ∀ x : 𝓞 K,
      NumberField.RingOfIntegers.mapRingEquiv e (Algebra.intNorm (𝓞 E₁) (𝓞 K) x) =
        Algebra.intNorm (𝓞 E₂) (𝓞 K) x := fun x ↦ by
    apply NumberField.RingOfIntegers.coe_injective
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.mapRingEquiv_apply,
      NumberField.RingOfIntegers.coe_eq_algebraMap,
      Algebra.algebraMap_intNorm (K := E₁) (L := K),
      Algebra.algebraMap_intNorm (K := E₂) (L := K)]
    exact Algebra.norm_eq_of_ringEquiv e (RingHom.ext he) (algebraMap (𝓞 K) K x)
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hint x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hint x⟩

private theorem relPolyaGroup_congr {E₁ E₂ K : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [Field K] [NumberField K]
    [Algebra E₁ K] [Algebra E₂ K] (e : E₁ ≃+* E₂)
    (he : ∀ x : E₁, algebraMap E₂ K (e x) = algebraMap E₁ K x) :
    relPolyaGroup E₁ K = relPolyaGroup E₂ K := by
  let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := NumberField.RingOfIntegers.mapRingEquiv e
  let π : HeightOneSpectrum (𝓞 E₁) ≃ HeightOneSpectrum (𝓞 E₂) :=
    HeightOneSpectrum.equivOfRingEquiv eO
  have host : ∀ (p : HeightOneSpectrum (𝓞 E₁)) (f : ℕ),
      relOstrowskiIdeal E₁ K p f = relOstrowskiIdeal E₂ K (π p) f := by
    intro p f
    rw [relOstrowskiIdeal_def, relOstrowskiIdeal_def]
    congr 1
    ext1 P
    have hiff : Ideal.relNorm (𝓞 E₁) P.asIdeal = p.asIdeal ^ f ↔
        Ideal.relNorm (𝓞 E₂) P.asIdeal = (π p).asIdeal ^ f := by
      have has : (π p).asIdeal = Ideal.map eO.toRingHom p.asIdeal :=
        HeightOneSpectrum.asIdeal_equivOfRingEquiv eO p
      rw [← relNorm_map_ringEquiv_eq e he P.asIdeal, has, ← Ideal.map_pow]
      constructor
      · intro h
        rw [h]
      · intro h
        have h' := congrArg (Ideal.map eO.symm.toRingHom) h
        simpa [eO, Ideal.map_map] using h'
    simp only [hiff]
  rw [relPolyaGroup_def, relPolyaGroup_def]
  congr 1
  ext c
  constructor
  · rintro ⟨p, f, hf, rfl⟩
    exact ⟨π p, f, hf, congrArg (ClassGroup.mk K) (host p f)⟩
  · rintro ⟨q, f, hf, rfl⟩
    refine ⟨π.symm q, f, hf, ?_⟩
    rw [host (π.symm q) f, π.apply_symm_apply]

/-- For the bottom intermediate field $\bot \le K/F$, $\mathrm{Po}(K/\bot) = \mathrm{Po}(K/F)$. -/
theorem relPolyaGroup_bot_eq (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] :
    relPolyaGroup (⊥ : IntermediateField F K) K = relPolyaGroup F K :=
  relPolyaGroup_congr (IntermediateField.botEquiv F K).toRingEquiv fun x ↦ by
    obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv F K).symm.surjective x
    simp

/-- For the top intermediate field $\top \le K/F$, $\mathrm{Po}(K/\top) = \mathrm{Cl}(K)$. -/
theorem relPolyaGroup_top_eq (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] :
    relPolyaGroup (⊤ : IntermediateField F K) K = ⊤ := by
  have hcongr : relPolyaGroup (⊤ : IntermediateField F K) K = relPolyaGroup K K :=
    relPolyaGroup_congr IntermediateField.topEquiv.toRingEquiv fun _ ↦ rfl
  exact hcongr.trans (relPolyaGroup_self_eq_top K)

/-- Remark 1.3 (`main.tex:122`): For intermediate fields $M_1 \le M_2$ of a finite extension
$K/F$ such that $K/M_2$ is Galois, $\mathrm{Po}(K/M_1) \le \mathrm{Po}(K/M_2)$. -/
theorem relPolyaGroup_tower_antitone {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K]
    {M₁ M₂ : IntermediateField F K} (h : M₁ ≤ M₂) [IsGalois M₂ K] :
    relPolyaGroup M₁ K ≤ relPolyaGroup M₂ K := by
  let : Algebra M₁ M₂ := RingHom.toAlgebra (IntermediateField.inclusion h)
  have : IsScalarTower M₁ M₂ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact relPolyaGroup_le_of_isGalois M₁ M₂ K

private theorem isGalois_top_of_intermediate_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    {M₁ M₂ : IntermediateField F K} (h : M₁ ≤ M₂) [IsGalois M₁ K] :
    IsGalois M₂ K := by
  let : Algebra M₁ M₂ := RingHom.toAlgebra (IntermediateField.inclusion h)
  have : IsScalarTower M₁ M₂ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IsGalois.tower_top_of_isGalois M₁ M₂ K

/-- Remark 1.3 (`main.tex:122-129`): An $n$-step tower $F = M_0 \subseteq M_1 \subseteq \dots
\subseteq M_n = K$ of intermediate fields of $K/F$ with $K/M_1$ Galois (when $n \ge 1$) induces
the filtration $\mathrm{Po}(K/F) \le \mathrm{Po}(K/M_i) \le \mathrm{Po}(K/M_j) \le
\mathrm{Po}(K/M_n) = \mathrm{Cl}(K)$. -/
theorem relPolyaGroup_filtration {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {n : ℕ}
    (M : Fin (n + 1) → IntermediateField F K) (hM : Monotone M)
    (h0 : M 0 = ⊥) (hn : M (Fin.last n) = ⊤)
    (hgal : ∀ hn1 : 1 ≤ n, IsGalois (M ⟨1, Nat.lt_succ_of_le hn1⟩) K) :
    (∀ i : Fin (n + 1), relPolyaGroup F K ≤ relPolyaGroup (M i) K) ∧
      (∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → relPolyaGroup (M i) K ≤ relPolyaGroup (M j) K) ∧
      relPolyaGroup (M (Fin.last n)) K = ⊤ := by
  have hmono : ∀ ⦃i j : Fin (n + 1)⦄, i ≤ j → relPolyaGroup (M i) K ≤ relPolyaGroup (M j) K := by
    intro i j hij
    by_cases hj : (j : ℕ) = 0
    · have hij_eq : i = j := Fin.ext (le_antisymm (Fin.le_def.mp hij) (hj ▸ Nat.zero_le _))
      rw [hij_eq]
    · have hn1 : 1 ≤ n := by omega
      let i₁ : Fin (n + 1) := ⟨1, Nat.lt_succ_of_le hn1⟩
      have : IsGalois (M i₁) K := hgal hn1
      have h1j : i₁ ≤ j := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero hj)
      have : IsGalois (M j) K := isGalois_top_of_intermediate_le (hM h1j)
      exact relPolyaGroup_tower_antitone (hM hij)
  refine ⟨fun i ↦ ?_, hmono, ?_⟩
  · have hbot : relPolyaGroup F K = relPolyaGroup (M 0) K := by
      rw [h0, relPolyaGroup_bot_eq]
    rw [hbot]
    exact hmono (Fin.zero_le i)
  · rw [hn, relPolyaGroup_top_eq]

/-- The subgroup of $\mathrm{Cl}(K)/\mathrm{Po}(K/F)$ induced by $\mathrm{Po}(K/M)$ for an
intermediate field $M$ of $K/F$. -/
noncomputable def quotientFiltrationSubgroup {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (M : IntermediateField F K) :
    Subgroup (ClassGroup (𝓞 K) ⧸ relPolyaGroup F K) :=
  (relPolyaGroup M K).map (QuotientGroup.mk' (relPolyaGroup F K))

theorem quotientFiltrationSubgroup_def {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (M : IntermediateField F K) :
    quotientFiltrationSubgroup M =
      (relPolyaGroup M K).map (QuotientGroup.mk' (relPolyaGroup F K)) := by
  simp only [quotientFiltrationSubgroup]

/-- Remark 1.3 (`main.tex:129`): Induced filtration of subgroups of
$\mathrm{Cl}(K) / \mathrm{Po}(K/F)$ along a tower with $K/M_1$ Galois (when $n \ge 1$). -/
theorem relPolyaGroup_quotient_filtration {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {n : ℕ}
    (M : Fin (n + 1) → IntermediateField F K) (hM : Monotone M)
    (h0 : M 0 = ⊥) (hn : M (Fin.last n) = ⊤)
    (hgal : ∀ hn1 : 1 ≤ n, IsGalois (M ⟨1, Nat.lt_succ_of_le hn1⟩) K) :
    quotientFiltrationSubgroup (M 0) = ⊥ ∧
      Monotone (fun i ↦ quotientFiltrationSubgroup (M i)) ∧
      quotientFiltrationSubgroup (M (Fin.last n)) = ⊤ := by
  refine ⟨?_, fun i j hij ↦ Subgroup.map_mono
      ((relPolyaGroup_filtration M hM h0 hn hgal).2.1 hij), ?_⟩
  · rw [quotientFiltrationSubgroup_def, h0, relPolyaGroup_bot_eq]
    exact QuotientGroup.map_mk'_self (relPolyaGroup F K)
  · rw [quotientFiltrationSubgroup_def, hn, relPolyaGroup_top_eq]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

/-! ### Decomposition and Inertia Subfield Filtration (`main.tex:129-131`) -/

/-- The decomposition subfield $K_Z = K^{Z(\mathfrak{P}/\mathfrak{p})}$ of a prime ideal
$\mathfrak{P}$ of $\mathcal{O}_K$ in a Galois extension $K/F$. -/
noncomputable def decompositionSubfield (F K : Type*) [Field F] [Field K] [Algebra F K]
    (P : HeightOneSpectrum (𝓞 K)) : IntermediateField F K :=
  IntermediateField.fixedField (MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal)

theorem decompositionSubfield_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    decompositionSubfield F K P =
      IntermediateField.fixedField (MulAction.stabilizer (K ≃ₐ[F] K) P.asIdeal) := by
  simp only [decompositionSubfield]

/-- The inertia subfield $K_T = K^{T(\mathfrak{P}/\mathfrak{p})}$ of a prime ideal
$\mathfrak{P}$ of $\mathcal{O}_K$ in a Galois extension $K/F$. -/
noncomputable def inertiaSubfield (F K : Type*) [Field F] [Field K] [Algebra F K]
    (P : HeightOneSpectrum (𝓞 K)) : IntermediateField F K :=
  IntermediateField.fixedField (Ideal.inertia (K ≃ₐ[F] K) P.asIdeal)

theorem inertiaSubfield_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    inertiaSubfield F K P =
      IntermediateField.fixedField (Ideal.inertia (K ≃ₐ[F] K) P.asIdeal) := by
  simp only [inertiaSubfield]

/-- Since $T(\mathfrak{P}/\mathfrak{p}) \le Z(\mathfrak{P}/\mathfrak{p})$, Galois
correspondence gives $K_Z \le K_T$. -/
theorem decompositionSubfield_le_inertiaSubfield (F K : Type*) [Field F] [Field K] [Algebra F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    decompositionSubfield F K P ≤ inertiaSubfield F K P :=
  IntermediateField.fixedField_le (Ideal.inertia_le_stabilizer P.asIdeal)

/-- Remark 1.3 (`main.tex:130-131`): $\mathrm{Po}(K/F) \le \mathrm{Po}(K/K_Z)$. -/
theorem relPolyaGroup_le_decompositionSubfield (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    relPolyaGroup F K ≤ relPolyaGroup (decompositionSubfield F K P) K :=
  relPolyaGroup_le_of_isGalois F (decompositionSubfield F K P) K

/-- Remark 1.3 (`main.tex:130-131`): $\mathrm{Po}(K/K_Z) \le \mathrm{Po}(K/K_T)$. -/
theorem relPolyaGroup_decompositionSubfield_le_inertiaSubfield (F K : Type*) [Field F]
    [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    relPolyaGroup (decompositionSubfield F K P) K ≤
      relPolyaGroup (inertiaSubfield F K P) K :=
  relPolyaGroup_tower_antitone (decompositionSubfield_le_inertiaSubfield F K P)

/-- Remark 1.3 (`main.tex:130-131`): $\mathrm{Po}(K/K_T) \le \mathrm{Po}(K/K)$. -/
theorem relPolyaGroup_inertiaSubfield_le_self (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (P : HeightOneSpectrum (𝓞 K)) :
    relPolyaGroup (inertiaSubfield F K P) K ≤ relPolyaGroup K K :=
  relPolyaGroup_le_of_isGalois (inertiaSubfield F K P) K K

/-- Remark 1.3 (`main.tex:130-131`): Combined filtration
$\mathrm{Po}(K/F) \le \mathrm{Po}(K/K_Z) \le \mathrm{Po}(K/K_T) \le \mathrm{Po}(K/K) =
\mathrm{Cl}(K)$ for the decomposition and inertia subfields. -/
theorem relPolyaGroup_decomposition_inertia_filtration (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (P : HeightOneSpectrum (𝓞 K)) :
    relPolyaGroup F K ≤ relPolyaGroup (decompositionSubfield F K P) K ∧
      relPolyaGroup (decompositionSubfield F K P) K ≤
        relPolyaGroup (inertiaSubfield F K P) K ∧
      relPolyaGroup (inertiaSubfield F K P) K ≤ relPolyaGroup K K ∧
      relPolyaGroup K K = ⊤ :=
  ⟨relPolyaGroup_le_decompositionSubfield F K P,
    relPolyaGroup_decompositionSubfield_le_inertiaSubfield F K P,
    relPolyaGroup_inertiaSubfield_le_self F K P,
    relPolyaGroup_self_eq_top K⟩

end GaloisTower

/-! ### Definition 1.5 Specializations (`main.tex:202`) -/

section OstrowskiSpecializations

private theorem subsingleton_classGroup_rat : Subsingleton (ClassGroup (𝓞 ℚ)) := by
  have hpir : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)
      Rat.ringOfIntegersEquiv.symm.surjective
  exact TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp hpir

private theorem range_capitulationMap_rat_eq_bot (K : Type*) [Field K] [NumberField K] :
    (capitulationMap ℚ K).range = ⊥ := by
  have hsub : Subsingleton (ClassGroup (𝓞 ℚ)) := subsingleton_classGroup_rat
  rw [eq_bot_iff]
  rintro x ⟨c, rfl⟩
  rw [Subsingleton.elim c 1, map_one]
  exact Subgroup.one_mem _

/-- Definition 1.5 (`main.tex:202`): $\mathrm{Ost}(K/\mathbb{Q}) \simeq^* \mathrm{Po}(K)$. -/
noncomputable def ostrowskiQuotient_rat_equiv (K : Type*) [Field K] [NumberField K] :
    ostrowskiQuotient ℚ K ≃* ↥(polyaGroup K) :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [range_capitulationMap_rat_eq_bot K, Subgroup.bot_subgroupOf])).trans
    (QuotientGroup.quotientBot.trans (MulEquiv.subgroupCongr (relPolyaGroup_rat_eq K)))

/-- Definition 1.5 (`main.tex:202`): $K$ is a Pólya field iff $K/\mathbb{Q}$ is Ostrowski. -/
theorem isPolyaField_iff_isOstrowskiExtension_rat (K : Type*) [Field K] [NumberField K] :
    IsPolyaField K ↔ IsOstrowskiExtension ℚ K := by
  rw [isPolyaField_iff_polyaGroup_eq_bot, isOstrowskiExtension_iff_relPolyaGroup_le,
    range_capitulationMap_rat_eq_bot K, relPolyaGroup_rat_eq K, le_bot_iff]

/-- Definition 1.5 (`main.tex:202`): Every number field $K$ is $K$-Ostrowski
($\mathrm{Ost}(K/K) = 0$). -/
theorem isOstrowskiExtension_self (K : Type*) [Field K] [NumberField K] :
    IsOstrowskiExtension K K := by
  rw [isOstrowskiExtension_iff_relPolyaGroup_le, capitulationMap_self,
    MonoidHom.range_eq_top.mpr Function.surjective_id]
  exact le_top

end OstrowskiSpecializations

/-! ### Remark 2.4 and Definition 2.7 Specializations (`main.tex:328-338, 397`) -/

section SPolyaRemarkAndSpecialization

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- Remark 2.4 (`main.tex:329-332`): For $S_1 \subseteq S_2$,
$\mathrm{Po}(K/F)_{S_2} \le \mathrm{Po}(K/F)_{S_1}$ in $\mathrm{Cl}(K)$. -/
theorem literalSRelPolyaGroup_antitone {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    literalSRelPolyaGroup F K S₂ ≤ literalSRelPolyaGroup F K S₁ := by
  rw [literalSRelPolyaGroup_def, literalSRelPolyaGroup_def]
  exact Subgroup.closure_mono fun c ⟨p, f, hp, hf, hc⟩ ↦ ⟨p, f, fun hp₁ ↦ hp (h hp₁), hf, hc⟩

/-- Remark 2.4 (`main.tex:333`): At $S = S_\infty$, the literal $S$-relative Pólya group equals
$\mathrm{Po}(K/F)$. -/
theorem literalSRelPolyaGroup_archimedeanPlaces :
    literalSRelPolyaGroup F K (archimedeanPlaces F) = relPolyaGroup F K := by
  rw [literalSRelPolyaGroup_def, relPolyaGroup_def]
  congr 1
  ext c
  simp

/-- Remark 2.4 (`main.tex:333-337`): For any finite set of places $S$,
$\mathrm{Po}(K/F)_S \le \mathrm{Po}(K/F)$, so $\mathrm{Po}(K/F)_{S_\infty} = \mathrm{Po}(K/F)$
is the maximal element. -/
theorem literalSRelPolyaGroup_le_relPolyaGroup (S : Finset (Place F)) :
    literalSRelPolyaGroup F K S ≤ relPolyaGroup F K := by
  rw [literalSRelPolyaGroup_def, relPolyaGroup_def]
  exact Subgroup.closure_mono fun c ⟨p, f, _, hf, hc⟩ ↦ ⟨p, f, hf, hc⟩

private noncomputable def sClassGroupAboveArchimedeanEquiv' :
    sClassGroupAbove F K (archimedeanPlaces F) ≃* ClassGroup (𝓞 K) :=
  (IsDedekindDomain.integerClassGroupEquiv K _).trans
    ((QuotientGroup.quotientMulEquivOfEq (by
      have h : HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
          (finitePlaces F (archimedeanPlaces F) : Set (HeightOneSpectrum (𝓞 F))) = ∅ := by
        simp [HeightOneSpectrum.primesAbove_empty]
      rw [h, Set.image_empty, Subgroup.closure_empty])).trans QuotientGroup.quotientBot)

private theorem sClassGroupAboveArchimedeanEquiv'_extendedHom (c : ClassGroup (𝓞 K)) :
    sClassGroupAboveArchimedeanEquiv' F K
        (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)) c) = c := by
  change QuotientGroup.quotientBot
      (QuotientGroup.quotientMulEquivOfEq _
        (IsDedekindDomain.integerClassGroupEquiv K _
          (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F)) c))) = c
  rw [IsDedekindDomain.integerClassGroupEquiv_extendedHom]
  rfl

private theorem sRelPolyaGroup_archimedeanPlaces_map_aux :
    (sRelPolyaGroup F K (archimedeanPlaces F)).map
        (sClassGroupAboveArchimedeanEquiv' F K).toMonoidHom =
      relPolyaGroup F K := by
  rw [sRelPolyaGroup_eq_map_literalSRelPolyaGroup, Subgroup.map_map]
  have hcomp : (sClassGroupAboveArchimedeanEquiv' F K).toMonoidHom.comp
      (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K (archimedeanPlaces F))) =
      MonoidHom.id (ClassGroup (𝓞 K)) := by
    ext c
    exact sClassGroupAboveArchimedeanEquiv'_extendedHom F K c
  rw [hcomp, Subgroup.map_id]
  exact literalSRelPolyaGroup_archimedeanPlaces F K

/-- Remark 2.4 (`main.tex:333`): Canonical isomorphism
$\mathrm{Po}(K/F)_{S_\infty} \simeq^* \mathrm{Po}(K/F)$. -/
noncomputable def sRelPolyaGroupArchimedeanEquiv :
    ↥(sRelPolyaGroup F K (archimedeanPlaces F)) ≃* ↥(relPolyaGroup F K) :=
  ((sClassGroupAboveArchimedeanEquiv' F K).subgroupMap
    (sRelPolyaGroup F K (archimedeanPlaces F))).trans
    (MulEquiv.subgroupCongr (sRelPolyaGroup_archimedeanPlaces_map_aux F K))

omit [NumberField F] in
/-- Inclusion $\mathcal{O}_{K,S_1} \le \mathcal{O}_{K,S_2}$ for $S_1 \subseteq S_2$. -/
theorem sIntegersAbove_mono {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    sIntegersAbove F K S₁ ≤ sIntegersAbove F K S₂ := by
  intro x hx P hP
  refine hx P fun hP₁ ↦ hP ?_
  rw [mem_primesAbove_iff] at hP₁ ⊢
  exact finitePlaces_mono F h hP₁

/-- Canonical transition homomorphism $\mathrm{Cl}(K)_{S_1} \to^* \mathrm{Cl}(K)_{S_2}$
induced by the ring inclusion $\mathcal{O}_{K,S_1} \hookrightarrow \mathcal{O}_{K,S_2}$ for
$S_1 \subseteq S_2$. -/
noncomputable def sClassGroupAboveTransition {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    sClassGroupAbove F K S₁ →* sClassGroupAbove F K S₂ :=
  let _ : Algebra ↥(sIntegersAbove F K S₁) ↥(sIntegersAbove F K S₂) :=
    RingHom.toAlgebra (Subalgebra.inclusion (sIntegersAbove_mono F K h))
  have : Module.IsTorsionFree ↥(sIntegersAbove F K S₁) ↥(sIntegersAbove F K S₂) :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} hrx ↦ by
      have h0 : r.1 * x.1 = 0 := congrArg Subtype.val hrx
      rcases mul_eq_zero.mp h0 with hr | hx
      · exact Or.inl (Subtype.ext hr)
      · exact Or.inr (Subtype.ext hx)
  ClassGroup.extendedHom ↥(sIntegersAbove F K S₁) ↥(sIntegersAbove F K S₂)

omit [NumberField F] in
theorem sClassGroupAboveTransition_comp_extendedHom {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    (sClassGroupAboveTransition F K h).comp
        (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S₁)) =
      ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S₂) := by
  ext c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  simp only [MonoidHom.comp_apply, sClassGroupAboveTransition, ClassGroup.extendedHom_mk0]
  congr 1
  ext1
  simp only [Ideal.map_map]
  rfl

omit [NumberField F] in
/-- Remark 2.4: For $S_1 \subseteq S_2$, the transition homomorphism
$\mathrm{Cl}(K)_{S_1} \to^* \mathrm{Cl}(K)_{S_2}$ is surjective. -/
theorem sClassGroupAboveTransition_surjective {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    Function.Surjective (sClassGroupAboveTransition F K h) := by
  have hsurj : Function.Surjective
      (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S₂)) :=
    IsDedekindDomain.integer_extendedHom_surjective K _
  rw [← sClassGroupAboveTransition_comp_extendedHom F K h] at hsurj
  exact Function.Surjective.of_comp hsurj

/-- Remark 2.4 (`main.tex:329-332`): For $S_1 \subseteq S_2$, the canonical transition homomorphism
$\mathrm{Cl}(K)_{S_1} \to^* \mathrm{Cl}(K)_{S_2}$ maps $\mathrm{Po}(K/F)_{S_1}$ onto
$\mathrm{Po}(K/F)_{S_2}$. -/
theorem sRelPolyaGroup_map_of_subset {S₁ S₂ : Finset (Place F)} (h : S₁ ⊆ S₂) :
    (sRelPolyaGroup F K S₁).map (sClassGroupAboveTransition F K h) = sRelPolyaGroup F K S₂ := by
  rw [sRelPolyaGroup_eq_map_literalSRelPolyaGroup F K S₁, Subgroup.map_map,
    sClassGroupAboveTransition_comp_extendedHom F K h]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, literalSRelPolyaGroup_def, Subgroup.closure_le]
    rintro c ⟨p, f, _, hf, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    by_cases hp₂ : Sum.inl p ∈ S₂
    · have hker : ClassGroup.mk K (relOstrowskiIdeal F K p f) ∈
          (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove F K S₂)).ker := by
        rw [IsDedekindDomain.ker_integer_extendedHom]
        refine ClassGroup.mk_mem_closure_of_count_eq_zero fun P hP ↦ ?_
        rw [count_relOstrowskiIdeal]
        split_ifs with hnorm
        · exfalso
          apply hP
          rw [mem_primesAbove_iff, SetLike.mem_coe, mem_finitePlaces_iff]
          have hle : p.asIdeal ^ f ≤ (P.under (𝓞 F)).asIdeal :=
            hnorm ▸ Ideal.relNorm_le_comap (𝓞 F) P.asIdeal
          have hp_le : p.asIdeal ≤ (P.under (𝓞 F)).asIdeal := fun x hx ↦
            (P.under (𝓞 F)).isPrime.mem_of_pow_mem f (hle (Ideal.pow_mem_pow hx f))
          have heq : p = P.under (𝓞 F) :=
            HeightOneSpectrum.ext (p.isMaximal.eq_of_le (P.under (𝓞 F)).isPrime.ne_top hp_le)
          rwa [← heq]
        · rfl
      rw [MonoidHom.mem_ker.mp hker]
      exact (sRelPolyaGroup F K S₂).one_mem
    · rw [← classGroup_mk_sRelOstrowskiIdeal F K S₂ p f]
      exact mk_sRelOstrowskiIdeal_mem_sRelPolyaGroup F K S₂ hp₂ hf
  · rw [sRelPolyaGroup_eq_map_literalSRelPolyaGroup F K S₂]
    exact Subgroup.map_mono (literalSRelPolyaGroup_antitone F K h)

private theorem range_sCapitulationHom_archimedeanPlaces_map :
    ((sCapitulationHom F K (archimedeanPlaces F)).range).map
        (sClassGroupAboveArchimedeanEquiv' F K).toMonoidHom =
      (capitulationMap F K).range := by
  let extF := ClassGroup.extendedHom (𝓞 F) ↥(sIntegers F (archimedeanPlaces F))
  have hsurj : Function.Surjective extF :=
    IsDedekindDomain.integer_extendedHom_surjective F _
  have hcomm : ∀ c : ClassGroup (𝓞 F),
      sClassGroupAboveArchimedeanEquiv' F K
          (sCapitulationHom F K (archimedeanPlaces F) (extF c)) =
        capitulationMap F K c := fun c ↦ by
    have h := congrArg (fun f ↦ f c)
      (sCapitulationHom_comp_extendedHom F K (archimedeanPlaces F))
    simp only [MonoidHom.comp_apply] at h
    rw [h, sClassGroupAboveArchimedeanEquiv'_extendedHom]
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y, ⟨c', rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj c'
    exact ⟨c, (hcomm c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨sCapitulationHom F K (archimedeanPlaces F) (extF c), ⟨extF c, rfl⟩, hcomm c⟩

/-- Definition 2.7 (`main.tex:397`): Canonical identification
$\mathrm{Ost}(K/F)_{S_\infty} \simeq^* \mathrm{Ost}(K/F)$. -/
noncomputable def sOstrowskiQuotientArchimedeanEquiv :
    sOstrowskiQuotient F K (archimedeanPlaces F) ≃* ostrowskiQuotient F K := by
  let φ := sClassGroupAboveArchimedeanEquiv' F K
  let ψ := sRelPolyaGroupArchimedeanEquiv F K
  have hrange := range_sCapitulationHom_archimedeanPlaces_map F K
  have hsub : ((sCapitulationHom F K (archimedeanPlaces F)).range.subgroupOf
      (sRelPolyaGroup F K (archimedeanPlaces F))).map ψ.toMonoidHom =
      (capitulationMap F K).range.subgroupOf (relPolyaGroup F K) := by
    ext b
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
    have hψ_val : ∀ a : ↥(sRelPolyaGroup F K (archimedeanPlaces F)),
        (ψ a : ClassGroup (𝓞 K)) = φ a.1 := fun _ ↦ rfl
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hψ_val a, ← hrange]
      exact Subgroup.mem_map_of_mem _ ha
    · intro hb
      refine ⟨ψ.symm b, ?_, ψ.apply_symm_apply b⟩
      have hmem : (ψ (ψ.symm b) : ClassGroup (𝓞 K)) ∈
          ((sCapitulationHom F K (archimedeanPlaces F)).range).map φ.toMonoidHom := by
        rw [ψ.apply_symm_apply, hrange]
        exact hb
      rw [hψ_val, Subgroup.mem_map] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have heqy : (ψ.symm b).1 = y := φ.injective hy_eq.symm
      rwa [heqy]
  exact QuotientGroup.congr _ _ ψ hsub

/-- Definition 2.7 (`main.tex:397`): $K/F$ is $S_\infty$-Ostrowski iff $K/F$ is Ostrowski. -/
theorem isSOstrowskiExtension_archimedeanPlaces_iff :
    IsSOstrowskiExtension F K (archimedeanPlaces F) ↔ IsOstrowskiExtension F K := by
  rw [isSOstrowskiExtension_iff_sRelPolyaGroup_le, isOstrowskiExtension_iff_relPolyaGroup_le]
  let φ := sClassGroupAboveArchimedeanEquiv' F K
  rw [← sRelPolyaGroup_archimedeanPlaces_map_aux F K,
    ← range_sCapitulationHom_archimedeanPlaces_map F K]
  exact ⟨fun h ↦ Subgroup.map_mono h, fun h x hx ↦ by
    have hmem : φ x ∈ (sRelPolyaGroup F K (archimedeanPlaces F)).map φ.toMonoidHom :=
      Subgroup.mem_map_of_mem _ hx
    obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp (h hmem)
    rwa [← φ.injective hy_eq]⟩

end SPolyaRemarkAndSpecialization

end Papers.arxiv_2312_09362
