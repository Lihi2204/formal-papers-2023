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
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Cyclotomic.Gaussian.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.Multiquadratic.MinusFive.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import TauCeti.NumberTheory.Multiquadratic.MinusFive.ClassNumber
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.RingTheory.Norm.Units

/-!
# Source-Note Counterexamples and Non-Vacuity Witnesses

This module provides formal counterexamples on genuine number-field carriers for the three source
discrepancies in Ehsan Shahoseini and Abbas Maarefparvar, *"The $S$-relative Pólya groups and
$S$-Ostrowski quotients of number fields"* (`arXiv:2312.09362v1`), together with joint non-vacuity
witnesses for the standing and local hypotheses of Section 2.

## Main results

* `Papers.«arxiv-2312.09362».nonvacuity_galois_S_extension` and
  `Papers.«arxiv-2312.09362».nonvacuity_ramified_outside_S_extension`: non-vacuity witnesses for
  finite cyclic/Galois extensions unramified outside $S$ and extensions ramified outside $S$.
* `Papers.arxiv_2312_09362.corollary_2_14_false` and
  `Papers.arxiv_2312_09362.corollary_2_14_false_mul`: formal refutation of Corollary 2.14
  (`main.tex:516-518`) under all standing and local hypotheses, via $K = \mathbb{Q}(i)$,
  $F = \mathbb{Q}$, and $S = \{S_\infty, (2)\}$, where $\mathrm{Coker}(\epsilon_{K/\mathbb{Q},S})$
  is trivial while $H^2(G, U_{K,S})$ contains the nontrivial class of the $-1$ cocycle.
* `Papers.arxiv_2312_09362.theorem_2_5_literal_not_linearIndependent` and
  `Papers.arxiv_2312_09362.theorem_2_5_literal_not_linearIndependent_cyclotomic4`: counterexample
  to the literal statement of Theorem 2.5 (`main.tex:344-350`), showing that
  including all $f \ge 1$ introduces the trivial ideal $\Pi_{\mathfrak{p}^{f_{\mathfrak{p}}+1}} =
  1$.
* `Papers.arxiv_2312_09362.def_2_3_literal_ne_transgressive_on_sqrt_neg_five`: counterexample
  showing that on $K = \mathbb{Q}(\sqrt{-5})$, $F = \mathbb{Q}$, and
  $S = \{S_\infty, (3)\}$, the literal $\mathrm{Cl}(K)$-ambient subgroup of Definition 2.3
  (`main.tex:319-324`) has order $2$ whereas $\mathrm{Cl}(K)_S$ is trivial.
-/

public section

namespace Papers.arxiv_2312_09362

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped Papers.arxiv_2312_09362 nonZeroDivisors

/-! ### Helper Lemmas on Rational Primes and Cyclotomic Fields -/

section CyclotomicHelpers

private theorem isCyclotomicExtension_cyclotomic4 :
    IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  exact Algebra.algebra_ext _ _ fun q ↦ by simp

private theorem heightOneSpectrum_rat_eq_of_absNorm_eq
    {v w : HeightOneSpectrum (𝓞 ℚ)} (h : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal) :
    v = w := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private theorem isUnramifiedOutside_cyclotomic4
    {p₂ : HeightOneSpectrum (𝓞 ℚ)} (hp₂ : Ideal.absNorm p₂.asIdeal = 2) :
    IsUnramifiedOutside ℚ (CyclotomicField 4 ℚ)
      ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂)) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  rw [isUnramifiedOutside_iff_ramifiedSupport_subset ℚ (CyclotomicField 4 ℚ)
    (Finset.subset_cons _)]
  intro v hv
  obtain ⟨P, hram⟩ := TauCeti.NumberField.mem_ramifiedSupport_iff_exists.mp hv
  let _ : P.1.IsPrime := P.2.1
  let _ : P.1.LiesOver v.asIdeal := P.2.2
  have h4mem : (4 : 𝓞 ℚ) ∈ v.asIdeal := by
    by_contra h4
    have hunr := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem
      (CyclotomicField 4 ℚ) 4 h4 P.1
    have heq1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := 𝓞 ℚ) (p := P.1)
    omega
  have hdvd : Ideal.absNorm v.asIdeal ∣ 4 :=
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v (n := 4)).mp h4mem
  have hvprime : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  have hv2 : Ideal.absNorm v.asIdeal = 2 := by
    have hp4 : Ideal.absNorm v.asIdeal ∣ 2 ^ 2 := by simpa using hdvd
    exact (Nat.prime_dvd_prime_iff_eq hvprime Nat.prime_two).mp (hvprime.dvd_of_dvd_pow hp4)
  have hveq : v = p₂ := heightOneSpectrum_rat_eq_of_absNorm_eq (hv2.trans hp₂.symm)
  rw [mem_finitePlaces_iff, hveq]
  exact Finset.mem_cons_self _ _

private theorem isPrincipalIdealRing_cyclotomic4 :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 4 ℚ)) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField 4 ℚ)
    (Set.mem_singleton 4) (by norm_num : (4 : ℕ) ≠ 0)
  let ζ₀ : 𝓞 (CyclotomicField 4 ℚ) := hζ.toInteger
  have hζ₀ : IsPrimitiveRoot ζ₀ 4 := hζ.toInteger_isPrimitiveRoot
  have hsq : ζ₀ ^ 2 = -1 := hζ₀.sq_eq_neg_one
  let φ : GaussianInt →+* 𝓞 (CyclotomicField 4 ℚ) :=
    Zsqrtd.lift ⟨ζ₀, by simpa [sq] using hsq⟩
  have hsurj : Function.Surjective φ := by
    rw [← RingHom.range_eq_top, eq_top_iff]
    have hadj : Algebra.adjoin ℤ ({ζ₀} : Set (𝓞 (CyclotomicField 4 ℚ))) = ⊤ :=
      IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (n := 4) hζ
    intro x _
    have hx : x ∈ Algebra.adjoin ℤ ({ζ₀} : Set (𝓞 (CyclotomicField 4 ℚ))) := by
      rw [hadj]; trivial
    refine Algebra.adjoin_induction
      (fun y hy ↦ ?_) (fun n ↦ ⟨(n : GaussianInt), map_intCast φ n⟩)
      (fun a b _ _ ha hb ↦ ?_) (fun a b _ _ ha hb ↦ ?_) hx
    · rw [Set.mem_singleton_iff] at hy
      subst y
      refine ⟨Zsqrtd.sqrtd, ?_⟩
      simp [φ]
    · rcases ha with ⟨u, rfl⟩
      rcases hb with ⟨v, rfl⟩
      exact ⟨u + v, map_add φ u v⟩
    · rcases ha with ⟨u, rfl⟩
      rcases hb with ⟨v, rfl⟩
      exact ⟨u * v, map_mul φ u v⟩
  exact IsPrincipalIdealRing.of_surjective φ hsurj

private theorem subsingleton_classGroup_cyclotomic4 :
    Subsingleton (ClassGroup (𝓞 (CyclotomicField 4 ℚ))) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp isPrincipalIdealRing_cyclotomic4

end CyclotomicHelpers

/-! ### Standing and Local Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Standing and local hypothesis non-vacuity witness: $K = \mathbb{Q}(\zeta_4)$ over
$F = \mathbb{Q}$ with $S = S_\infty \cup \{(2)\}$ is a nontrivial finite cyclic Galois extension
containing all archimedean places and unramified outside $S$. -/
theorem nonvacuity_galois_S_extension :
    ∃ (S : Finset (Place ℚ)),
      archimedeanPlaces ℚ ⊆ S ∧
      IsUnramifiedOutside ℚ (CyclotomicField 4 ℚ) S ∧
      IsCyclic (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) ∧
      Nontrivial (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  obtain ⟨p₂, hp₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  refine ⟨(archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂),
    Finset.subset_cons _, isUnramifiedOutside_cyclotomic4 hp₂, ?_, ?_⟩
  · exact isCyclic_of_prime_card (p := 2) (by
      rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
      decide)
  · refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
    decide

/-- Non-vacuity witness for extensions ramified outside $S$: for $K = \mathbb{Q}(\zeta_4)$ over
$\mathbb{Q}$ and $S = S_\infty$, the prime $(2)$ lies in $R_{K/\mathbb{Q}} \setminus S$. -/
theorem nonvacuity_ramified_outside_S_extension :
    archimedeanPlaces ℚ ⊆ archimedeanPlaces ℚ ∧
      (∃ p ∈ TauCeti.NumberField.ramifiedSupport ℚ (CyclotomicField 4 ℚ),
        p ∉ finitePlaces ℚ (archimedeanPlaces ℚ)) ∧
      ¬ IsUnramifiedOutside ℚ (CyclotomicField 4 ℚ) (archimedeanPlaces ℚ) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  obtain ⟨p₂, hp₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  have hram2 : p₂ ∈ TauCeti.NumberField.ramifiedSupport ℚ (CyclotomicField 4 ℚ) := by
    rw [TauCeti.NumberField.mem_ramifiedSupport_iff_exists]
    obtain ⟨P⟩ := (inferInstance : Nonempty (p₂.asIdeal.primesOver (𝓞 (CyclotomicField 4 ℚ))))
    let Q : Ideal (𝓞 (CyclotomicField 4 ℚ)) := P.1
    let _ : Q.IsPrime := P.2.1
    let _ : Q.LiesOver p₂.asIdeal := P.2.2
    obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField 4 ℚ)
      (Set.mem_singleton 4) (by norm_num : (4 : ℕ) ≠ 0)
    let ζ₀ : 𝓞 (CyclotomicField 4 ℚ) := hζ.toInteger
    have hζ₀ : IsPrimitiveRoot ζ₀ 4 := hζ.toInteger_isPrimitiveRoot
    have hsq : ζ₀ ^ 2 = -1 := hζ₀.sq_eq_neg_one
    have htwo_eq : (2 : 𝓞 (CyclotomicField 4 ℚ)) = -ζ₀ ^ 3 * (ζ₀ - 1) ^ 2 := by
      have h3 : ζ₀ ^ 3 = -ζ₀ := by
        calc
          ζ₀ ^ 3 = ζ₀ ^ 2 * ζ₀ := by ring
          _ = -1 * ζ₀ := by rw [hsq]
          _ = -ζ₀ := by ring
      symm
      calc
        -ζ₀ ^ 3 * (ζ₀ - 1) ^ 2 = ζ₀ * (ζ₀ ^ 2 - 2 * ζ₀ + 1) := by rw [h3]; ring
        _ = ζ₀ * (-1 - 2 * ζ₀ + 1) := by rw [hsq]
        _ = -2 * ζ₀ ^ 2 := by ring
        _ = 2 := by rw [hsq]; ring
    have h2mem : (2 : 𝓞 (CyclotomicField 4 ℚ)) ∈ Q := by
      have hdvd2 : Ideal.absNorm p₂.asIdeal ∣ 2 := by rw [hp₂]
      simpa only [map_ofNat] using (Ideal.mem_of_liesOver Q p₂.asIdeal (2 : 𝓞 ℚ)).mp
        ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd p₂ (n := 2)).mpr hdvd2)
    have hsub_mem : ζ₀ - 1 ∈ Q := by
      have hprod : ζ₀ ^ 3 * (ζ₀ - 1) ^ 2 ∈ Q := by
        have hneg : -(ζ₀ ^ 3 * (ζ₀ - 1) ^ 2) ∈ Q := by
          have h2' : -(ζ₀ ^ 3 * (ζ₀ - 1) ^ 2) = 2 := by rw [← neg_mul, ← htwo_eq]
          rw [h2']
          exact h2mem
        exact Q.neg_mem_iff.mp hneg
      rcases P.2.1.mem_or_mem hprod with hunit | hpow
      · exfalso
        have h1 : (1 : 𝓞 (CyclotomicField 4 ℚ)) ∈ Q := by
          have hmul : ζ₀ ^ 3 * ζ₀ = 1 := by
            simpa [← pow_succ] using hζ₀.pow_eq_one
          simpa [hmul] using Q.mul_mem_right ζ₀ hunit
        exact P.2.1.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
      · exact P.2.1.mem_of_pow_mem 2 hpow
    have hle_pow : Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} ≤ Q ^ 2 := by
      rw [Ideal.span_singleton_le_iff_mem, htwo_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hsub_mem 2)
    have hp₂_span : p₂.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
      rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self p₂.asIdeal, hp₂]
      norm_num
    have hmap_eq : p₂.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) =
        Ideal.span {(2 : 𝓞 (CyclotomicField 4 ℚ))} := by
      rw [hp₂_span, Ideal.map_span, Set.image_singleton, map_ofNat]
    have hne_bot : p₂.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) ≠ ⊥ := by
      rw [hmap_eq]
      simp
    have hdvd : Q ^ 2 ∣ p₂.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) :=
      Ideal.dvd_iff_le.mpr (hmap_eq ▸ hle_pow)
    have h2le : 2 ≤ P.1.ramificationIdx (𝓞 ℚ) := by
      change 2 ≤ Q.ramificationIdx (𝓞 ℚ)
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
        (R := 𝓞 ℚ) (S := 𝓞 (CyclotomicField 4 ℚ)) (p := p₂.asIdeal) (q := Q) hne_bot]
      have hfm : FiniteMultiplicity Q
          (p₂.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ)))) :=
        Ideal.finiteMultiplicity P.2.1.ne_top hne_bot
      exact hfm.pow_dvd_iff_le_multiplicity.mp hdvd
    exact ⟨P, by omega⟩
  have hne : ∃ p ∈ TauCeti.NumberField.ramifiedSupport ℚ (CyclotomicField 4 ℚ),
      p ∉ finitePlaces ℚ (archimedeanPlaces ℚ) :=
    ⟨p₂, hram2, by simp⟩
  refine ⟨Finset.Subset.refl _, hne, fun hunr ↦ ?_⟩
  rw [isUnramifiedOutside_iff_ramifiedSupport_subset ℚ (CyclotomicField 4 ℚ)
    (Finset.Subset.refl _)] at hunr
  rcases hne with ⟨v, hv₁, hv₂⟩
  exact hv₂ (hunr hv₁)

end NonVacuity

/-! ### Formal Refutation of Corollary 2.14 (`main.tex:516-518`) -/

section Corollary214Disproof

private def involCocycleFun (G M : Type*) [Group G] [DecidableEq G] [CommGroup M] (ε : M) :
    G × G → M :=
  fun p ↦ if p.1 ≠ 1 ∧ p.2 ≠ 1 then ε else 1

private theorem isMulCocycle₂_involCocycleFun_of_card_two
    {G M : Type*} [Group G] [DecidableEq G] [Fintype G] [CommGroup M] [MulDistribMulAction G M]
    (hcard : Fintype.card G = 2) (ε : M) (hfix : ∀ g : G, g • ε = ε) :
    groupCohomology.IsMulCocycle₂ (involCocycleFun G M ε) := by
  have huniv : ∃ σ : G, σ ≠ 1 ∧ ∀ g : G, g = 1 ∨ g = σ := by
    have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨σ, hσ⟩ := exists_ne (1 : G)
    refine ⟨σ, hσ, fun g ↦ ?_⟩
    have hsub : ({1, σ} : Finset G) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hσ.symm, hcard])
    have hg : g ∈ ({1, σ} : Finset G) := by rw [hsub]; exact Finset.mem_univ g
    simpa using hg
  obtain ⟨σ, hσ, hall⟩ := huniv
  have hσ2 : σ * σ = 1 := by
    rcases hall (σ * σ) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one σ).symm)) hσ
  intro g h j
  rcases hall g with rfl | rfl <;> rcases hall h with rfl | rfl <;> rcases hall j with rfl | rfl <;>
    simp [involCocycleFun, hσ, hσ2, hfix]

/-- For $K = \mathbb{Q}(\zeta_4)$ over $\mathbb{Q}$ and $S = S_\infty \cup \{(2)\}$, both
$\mathrm{Cl}(K)_S$ and $\mathrm{Coker}(\epsilon_{K/\mathbb{Q},S})$ are trivial. -/
theorem subsingleton_sClassGroupAbove_cyclotomic4
    {p₂ : HeightOneSpectrum (𝓞 ℚ)} :
    Subsingleton (sClassGroupAbove ℚ (CyclotomicField 4 ℚ)
        ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂))) ∧
      Subsingleton
        (↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
            (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ)
              ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂)))) ⧸
          (sCapitulationMap ℚ (CyclotomicField 4 ℚ)
            ((archimedeanPlaces ℚ).cons (Sum.inl p₂)
              (mem_archimedeanPlaces_inl ℚ p₂))).range) := by
  let _ : Subsingleton (ClassGroup (𝓞 (CyclotomicField 4 ℚ))) :=
    subsingleton_classGroup_cyclotomic4
  have hsurj := IsDedekindDomain.integer_extendedHom_surjective (CyclotomicField 4 ℚ)
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))
      (finitePlaces ℚ ((archimedeanPlaces ℚ).cons (Sum.inl p₂)
        (mem_archimedeanPlaces_inl ℚ p₂)) :
        Set (HeightOneSpectrum (𝓞 ℚ))))
  have hsub : Subsingleton (sClassGroupAbove ℚ (CyclotomicField 4 ℚ)
      ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂))) :=
    hsurj.subsingleton
  have _ : Subsingleton
      ↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
        (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ)
          ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂)))) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hsubQ : Subsingleton
      (↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
          (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ)
            ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂)))) ⧸
        (sCapitulationMap ℚ (CyclotomicField 4 ℚ)
          ((archimedeanPlaces ℚ).cons (Sum.inl p₂)
            (mem_archimedeanPlaces_inl ℚ p₂))).range) :=
    ⟨fun a b ↦ QuotientGroup.induction_on a fun x ↦
      QuotientGroup.induction_on b fun y ↦
        congrArg QuotientGroup.mk (Subsingleton.elim x y)⟩
  exact ⟨hsub, hsubQ⟩

/-- For $K = \mathbb{Q}(\zeta_4)$ over $\mathbb{Q}$ and $S = S_\infty \cup \{(2)\}$, the second
Galois cohomology group $H^2(\mathrm{Gal}(K/\mathbb{Q}), U_{K,S})$ is nontrivial, because the
$-1$ cocycle is not a coboundary ($-1 \notin N_{K/\mathbb{Q}}(K^\times)$). -/
theorem not_subsingleton_H2_sUnitsRepAbove_cyclotomic4
    (p₂ : HeightOneSpectrum (𝓞 ℚ)) :
    ¬ Subsingleton
      (groupCohomology.H2
        (TauCeti.ClassFieldTheory.sUnitsRep (CyclotomicField 4 ℚ)
          (finitePlaces ℚ ((archimedeanPlaces ℚ).cons (Sum.inl p₂)
            (mem_archimedeanPlaces_inl ℚ p₂)) :
            Set (HeightOneSpectrum (𝓞 ℚ))))) := by
  classical
  let K := CyclotomicField 4 ℚ
  let _ : IsCyclotomicExtension {4} ℚ K := isCyclotomicExtension_cyclotomic4
  let _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  let S : Finset (Place ℚ) :=
    (archimedeanPlaces ℚ).cons (Sum.inl p₂) (mem_archimedeanPlaces_inl ℚ p₂)
  let G := K ≃ₐ[ℚ] K
  let M := sUnitsAbove ℚ K S
  have hcard : Fintype.card G = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.Rat.finrank 4 K]
    decide
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : G)
  have hall : ∀ g : G, g = 1 ∨ g = σ := by
    intro g
    have hsub : ({1, σ} : Finset G) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [Finset.card_pair hσ.symm, hcard])
    have hg : g ∈ ({1, σ} : Finset G) := by rw [hsub]; exact Finset.mem_univ g
    simpa using hg
  have hσ2 : σ * σ = 1 := by
    rcases hall (σ * σ) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one σ).symm)) hσ
  let ε : M := ⟨-1, (Set.mem_unit_iff _ K).mpr fun P _ ↦ by simp⟩
  have hfix : ∀ g : G, g • ε = ε := fun g ↦
    Subtype.ext <| Units.ext <| by
      change (((g • ε : M) : Kˣ) : K) = (-1 : K)
      rw [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove, AlgEquiv.smul_units_def]
      simp [ε]
  let c : G × G → M := involCocycleFun G M ε
  have hc : groupCohomology.IsMulCocycle₂ c :=
    isMulCocycle₂_involCocycleFun_of_card_two hcard ε hfix
  let z : groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction G M) :=
    groupCohomology.cocyclesOfIsMulCocycle₂ hc
  intro hsub
  have hz0 : groupCohomology.H2π (Rep.ofMulDistribMulAction G M) z = 0 := Subsingleton.elim _ _
  rw [groupCohomology.H2π_eq_zero_iff] at hz0
  have hcob : groupCohomology.IsMulCoboundary₂ c := by
    have hmem : (z : G × G → Additive M) ∈
        groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G M) := hz0
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂ (M := M)
      (Additive.ofMul ∘ c) hmem
  obtain ⟨b, hb⟩ := hcob
  have hb11 : b 1 = 1 := by
    have h11 := hb 1 1
    have hc11 : c (1, 1) = 1 := by simp [c, involCocycleFun]
    have h11' : (1 : G) • b 1 / b (1 * 1) * b 1 = c (1, 1) := h11
    rw [one_smul, one_mul, div_eq_mul_inv, mul_inv_cancel, one_mul] at h11'
    exact h11'.trans hc11
  have hbσσ := hb σ σ
  rw [hσ2, hb11, div_one] at hbσσ
  have hcσσ : c (σ, σ) = ε := by simp [c, involCocycleFun, hσ]
  rw [hcσσ] at hbσσ
  have hval : σ ((b σ : Kˣ) : K) * ((b σ : Kˣ) : K) = -1 := by
    have h1 := congrArg (fun u : M ↦ ((u : Kˣ) : K)) hbσσ
    change (((σ • b σ : M) : Kˣ) : K) * (((b σ : M) : Kˣ) : K) = (-1 : K) at h1
    rw [TauCeti.GlobalNumberFields.coe_smul_unit_primesAbove, AlgEquiv.smul_units_def] at h1
    exact h1
  have hnorm : Algebra.norm ℚ ((b σ : Kˣ) : K) = -1 := by
    apply (algebraMap ℚ K).injective
    rw [Algebra.norm_eq_prod_automorphisms ℚ ((b σ : Kˣ) : K)]
    have huniv_eq : (Finset.univ : Finset G) = {1, σ} :=
      (Finset.eq_univ_of_card _ (by simp [Finset.card_pair hσ.symm, hcard])).symm
    rw [huniv_eq, Finset.prod_pair hσ.symm, AlgEquiv.one_apply, mul_comm, hval, map_neg, map_one]
  have hmem_norm : (-1 : ℚˣ) ∈ TauCeti.normGroup ℚ K :=
    (TauCeti.mem_normGroup_iff (K := ℚ) (L := K)).mpr
      ⟨(b σ : Kˣ), by simpa using hnorm⟩
  have hnot_norm : (-1 : ℚˣ) ∉ TauCeti.normGroup ℚ K := by
    rw [TauCeti.ClassFieldTheory.mem_normGroup_Qi_iff]
    norm_num
  exact hnot_norm hmem_norm

/-- **Formal Refutation of Corollary 2.14 (`main.tex:516-518`)** (additive isomorphism form):
under all standing and local hypotheses of Corollary 2.14 ($K/F$ finite cyclic Galois,
$S_\infty \subseteq S$, $K/F$ unramified outside $S$), $H^2(G, U_{K,S})$ need not be isomorphic
to $\mathrm{Coker}(\epsilon_{K/F,S})$. -/
theorem corollary_2_14_false :
    ¬ (∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra F K] [IsGalois F K],
      IsCyclic (K ≃ₐ[F] K) →
      ∀ S : Finset (Place F),
        archimedeanPlaces F ⊆ S →
        IsUnramifiedOutside F K S →
        Nonempty
          (Additive
              (↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
                (sCapitulationMap F K S).range) ≃+
            groupCohomology.H2
              (TauCeti.ClassFieldTheory.sUnitsRep K
                (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F)))))) := by
  intro hAll
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  obtain ⟨p₂, hp₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  let S : Finset (Place ℚ) := (archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp)
  have hcyc : IsCyclic (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) :=
    isCyclic_of_prime_card (p := 2) (by
      rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
      decide)
  obtain ⟨e⟩ := hAll ℚ (CyclotomicField 4 ℚ) hcyc S (Finset.subset_cons _)
    (isUnramifiedOutside_cyclotomic4 hp₂)
  have _ : Subsingleton
      (↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
          (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ) S)) ⧸
        (sCapitulationMap ℚ (CyclotomicField 4 ℚ) S).range) :=
    (subsingleton_sClassGroupAbove_cyclotomic4 (p₂ := p₂)).2
  have _ : Subsingleton (Additive
      (↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
          (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ) S)) ⧸
        (sCapitulationMap ℚ (CyclotomicField 4 ℚ) S).range)) := inferInstance
  exact not_subsingleton_H2_sUnitsRepAbove_cyclotomic4 p₂ e.symm.toEquiv.subsingleton

/-- **Formal Refutation of Corollary 2.14 (`main.tex:516-518`)** (multiplicative isomorphism
form). -/
theorem corollary_2_14_false_mul :
    ¬ (∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
      [Algebra F K] [IsGalois F K],
      IsCyclic (K ≃ₐ[F] K) →
      ∀ S : Finset (Place F),
        archimedeanPlaces F ⊆ S →
        IsUnramifiedOutside F K S →
        Nonempty
          ((↥(fixedSubgroup (K ≃ₐ[F] K) (M := sClassGroupAbove F K S)) ⧸
                (sCapitulationMap F K S).range) ≃*
            Multiplicative
              (groupCohomology.H2
                (TauCeti.ClassFieldTheory.sUnitsRep K
                  (finitePlaces F S : Set (HeightOneSpectrum (𝓞 F))))))) := by
  intro hAll
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  obtain ⟨p₂, hp₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  let S : Finset (Place ℚ) := (archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp)
  have hcyc : IsCyclic (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ) :=
    isCyclic_of_prime_card (p := 2) (by
      rw [IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]
      decide)
  obtain ⟨e⟩ := hAll ℚ (CyclotomicField 4 ℚ) hcyc S (Finset.subset_cons _)
    (isUnramifiedOutside_cyclotomic4 hp₂)
  have _ : Subsingleton
      (↥(fixedSubgroup (CyclotomicField 4 ℚ ≃ₐ[ℚ] CyclotomicField 4 ℚ)
          (M := sClassGroupAbove ℚ (CyclotomicField 4 ℚ) S)) ⧸
        (sCapitulationMap ℚ (CyclotomicField 4 ℚ) S).range) :=
    (subsingleton_sClassGroupAbove_cyclotomic4 (p₂ := p₂)).2
  have hsubMult : Subsingleton
      (Multiplicative
        (groupCohomology.H2
          (TauCeti.ClassFieldTheory.sUnitsRep (CyclotomicField 4 ℚ)
            (finitePlaces ℚ S : Set (HeightOneSpectrum (𝓞 ℚ)))))) :=
    e.symm.toEquiv.subsingleton
  exact not_subsingleton_H2_sUnitsRepAbove_cyclotomic4 p₂
    ⟨fun x y ↦ Multiplicative.ofAdd.injective (hsubMult.elim _ _)⟩

end Corollary214Disproof

/-! ### Counterexamples for Literal Theorem 2.5 and Definition 2.3 -/

section LiteralStatementCounterexamples

/-- For any finite Galois extension $K/F$ and prime $\mathfrak{p}$ of $\mathcal{O}_F$, taking
$f = f_{\mathfrak{p}}(K/F) + 1$ gives $\Pi_{\mathfrak{p}^f}(K/F) = 1$. -/
theorem relOstrowskiIdeal_inertiaDegIn_add_one (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (p : HeightOneSpectrum (𝓞 F)) :
    relOstrowskiIdeal F K p (p.asIdeal.inertiaDegIn (𝓞 K) + 1) = 1 := by
  apply FractionalIdeal.units_ext_count
  intro P
  rw [count_relOstrowskiIdeal, Units.val_one, FractionalIdeal.count_one]
  split_ifs with h
  · exfalso
    have : P.asIdeal.IsMaximal := P.isMaximal
    have : (P.under (𝓞 F)).asIdeal.IsMaximal := (P.under (𝓞 F)).isMaximal
    have hpow : (P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) =
        p.asIdeal ^ (p.asIdeal.inertiaDegIn (𝓞 K) + 1) := by
      rw [← Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal (P.under (𝓞 F)).asIdeal, h]
    have hle : (P.under (𝓞 F)).asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) ≤ p.asIdeal :=
      hpow ▸ Ideal.pow_le_self (by omega)
    have hunder_le : (P.under (𝓞 F)).asIdeal ≤ p.asIdeal := fun x hx ↦
      p.isPrime.mem_of_pow_mem _ (hle (Ideal.pow_mem_pow hx _))
    have hunder : P.under (𝓞 F) = p :=
      HeightOneSpectrum.ext ((P.under (𝓞 F)).isMaximal.eq_of_le p.isPrime.ne_top hunder_le)
    have hdeg_eq : P.asIdeal.inertiaDeg (𝓞 F) = p.asIdeal.inertiaDegIn (𝓞 K) + 1 := by
      have hp_pow : p.asIdeal ^ P.asIdeal.inertiaDeg (𝓞 F) =
          p.asIdeal ^ (p.asIdeal.inertiaDegIn (𝓞 K) + 1) := by
        simpa [hunder] using hpow
      exact (Ideal.pow_right_strictAnti (I := p.asIdeal) p.ne_bot p.isPrime.ne_top).injective hp_pow
    have : P.asIdeal.LiesOver p.asIdeal :=
      { over := (congrArg HeightOneSpectrum.asIdeal hunder).symm }
    have hgal_deg := Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal P.asIdeal (K ≃ₐ[F] K)
    omega
  · rfl

/-- **Counterexample to literal Theorem 2.5 (`main.tex:344-350`)**: whenever there is at
least one prime $\mathfrak{p} \notin S$, the literal indexed family
$\{\Pi_{\mathfrak{p}^f}(K/F) : \mathfrak{p} \in \mathbb{P}_F \setminus S,\, f \ge 1\}$ in
$(I(K)_S)^G$ contains the identity element $1 = \Pi_{\mathfrak{p}^{f_{\mathfrak{p}}+1}}(K/F)$
and is therefore not $\mathbb{Z}$-linearly independent. -/
theorem theorem_2_5_literal_not_linearIndependent (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (S : Finset (Place F)) {p : HeightOneSpectrum (𝓞 F)} (hp : Sum.inl p ∉ S) :
    (0 : Additive (sFractionalIdealsAbove F K S)) ∈
        {x : Additive (sFractionalIdealsAbove F K S) |
          ∃ (q : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl q ∉ S ∧ 1 ≤ f ∧
            x = Additive.ofMul (sRelOstrowskiIdeal F K S q f)} ∧
      ¬ LinearIndependent ℤ
        (Subtype.val :
          {x : Additive (sFractionalIdealsAbove F K S) |
            ∃ (q : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl q ∉ S ∧ 1 ≤ f ∧
              x = Additive.ofMul (sRelOstrowskiIdeal F K S q f)} →
          Additive (sFractionalIdealsAbove F K S)) := by
  have h0_mem : (0 : Additive (sFractionalIdealsAbove F K S)) ∈
      {x : Additive (sFractionalIdealsAbove F K S) |
        ∃ (q : HeightOneSpectrum (𝓞 F)) (f : ℕ), Sum.inl q ∉ S ∧ 1 ≤ f ∧
          x = Additive.ofMul (sRelOstrowskiIdeal F K S q f)} := by
    refine ⟨p, p.asIdeal.inertiaDegIn (𝓞 K) + 1, hp, Nat.le_add_left 1 _, ?_⟩
    rw [sRelOstrowskiIdeal_def, relOstrowskiIdeal_inertiaDegIn_add_one, map_one]
    rfl
  refine ⟨h0_mem, fun hli ↦ hli.ne_zero ⟨0, h0_mem⟩ rfl⟩

/-- Concrete instantiation of `theorem_2_5_literal_not_linearIndependent` on
$K = \mathbb{Q}(\zeta_4)$ over $\mathbb{Q}$ with $S = S_\infty \cup \{(2)\}$ and
$\mathfrak{p} = (3)$. -/
theorem theorem_2_5_literal_not_linearIndependent_cyclotomic4
    {p₂ : HeightOneSpectrum (𝓞 ℚ)} (hp₂ : Ideal.absNorm p₂.asIdeal = 2) :
    ¬ LinearIndependent ℤ
      (Subtype.val :
        {x : Additive (sFractionalIdealsAbove ℚ (CyclotomicField 4 ℚ)
            ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp))) |
          ∃ (q : HeightOneSpectrum (𝓞 ℚ)) (f : ℕ),
            Sum.inl q ∉ ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp) :
              Finset (Place ℚ)) ∧ 1 ≤ f ∧
            x = Additive.ofMul (sRelOstrowskiIdeal ℚ (CyclotomicField 4 ℚ)
              ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp)) q f)} →
        Additive (sFractionalIdealsAbove ℚ (CyclotomicField 4 ℚ)
          ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp)))) := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := isCyclotomicExtension_cyclotomic4
  let _ : IsGalois ℚ (CyclotomicField 4 ℚ) := IsCyclotomicExtension.isGalois {4} ℚ _
  obtain ⟨p₃, hp₃⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_three
  have hp₃_notMem : Sum.inl p₃ ∉
      ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp) : Finset (Place ℚ)) := by
    intro h
    rcases Finset.mem_cons.mp h with hsing | harch
    · have heq : p₃ = p₂ := Sum.inl.inj hsing
      have hnorm := congrArg (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal) heq
      omega
    · exact mem_archimedeanPlaces_inl ℚ p₃ harch
  exact (theorem_2_5_literal_not_linearIndependent ℚ (CyclotomicField 4 ℚ)
    ((archimedeanPlaces ℚ).cons (Sum.inl p₂) (by simp)) hp₃_notMem).2

private theorem exists_int_sq_add_five_mul_sq_eq_four_mul_norm
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-5 : ℤ))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (z : 𝓞 K) :
    ∃ u v : ℤ, u ^ 2 + 5 * v ^ 2 = 4 * Algebra.norm ℤ z := by
  have hfin : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hfin⟩
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen
  have hpbgen : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen
  have hpbdim : pb.dim = 2 := by rw [← pb.finrank, hfin]
  have hnormθ : Algebra.norm ℚ (θ : K) = 5 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hpbgen, hpbdim, NumberField.minpoly_rat_quadratic hmin] at h
    norm_num at h
    exact h
  obtain ⟨q₂, q₁, hz⟩ := NumberField.exists_eq_add_mul_gen hmin hgen (z : K)
  have htr_rat : Algebra.trace ℚ K (z : K) = 2 * q₁ := by
    rw [hz, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul,
      NumberField.trace_gen_eq_zero hmin]
    ring
  have hnm_rat : Algebra.norm ℚ (z : K) = q₁ ^ 2 + 5 * q₂ ^ 2 := by
    rw [hz, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K q₂ q₁ (θ : K),
      NumberField.trace_gen_eq_zero hmin, hnormθ]
    ring
  let r : ℚ := 2 * q₂
  have hr_sq : 5 * r ^ 2 = ((4 * Algebra.norm ℤ z - (Algebra.trace ℤ (𝓞 K) z) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, Algebra.coe_trace_int, hnm_rat, htr_rat]
    dsimp [r]
    ring
  have hden_dvd : (r.den : ℤ) ^ 2 ∣ 5 * r.num ^ 2 := by
    refine ⟨4 * Algebra.norm ℤ z - (Algebra.trace ℤ (𝓞 K) z) ^ 2, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hr_eq : (r.num : ℚ) = r * (r.den : ℚ) := (Rat.mul_den_eq_num r).symm
    calc
      5 * (r.num : ℚ) ^ 2 = (5 * r ^ 2) * (r.den : ℚ) ^ 2 := by rw [hr_eq]; ring
      _ = ((4 * Algebra.norm ℤ z - (Algebra.trace ℤ (𝓞 K) z) ^ 2 : ℤ) : ℚ) *
          (r.den : ℚ) ^ 2 := by rw [hr_sq]
      _ = (r.den : ℚ) ^ 2 *
          (4 * (Algebra.norm ℤ z : ℚ) - (Algebra.trace ℤ (𝓞 K) z : ℚ) ^ 2) := by
        push_cast; ring
  have hden_nat : r.den ^ 2 ∣ 5 * r.num.natAbs ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hden_dvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hden_dvd5 : r.den ^ 2 ∣ 5 :=
    (r.reduced.pow 2 2).symm.dvd_of_dvd_mul_right hden_nat
  have hden1 : r.den = 1 := by
    have hle : r.den ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hden_dvd5
    have hlt3 : r.den < 3 := by nlinarith
    interval_cases h : r.den
    · exact absurd h r.den_nz
    · rfl
    · norm_num at hden_dvd5
  have hr_int : r = (r.num : ℚ) := by
    rw [← Rat.mul_den_eq_num r, hden1]
    simp
  refine ⟨Algebra.trace ℤ (𝓞 K) z, r.num, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← hr_int]
  push_cast at hr_sq
  rw [hr_sq]
  ring

private theorem not_isPrincipal_of_absNorm_eq_two_or_three
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-5 : ℤ))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (I : Ideal (𝓞 K))
    (hnorm : Ideal.absNorm I = 2 ∨ Ideal.absNorm I = 3) :
    ¬ I.IsPrincipal := by
  intro hprinc
  let _ : Submodule.IsPrincipal I := hprinc
  let z : 𝓞 K := Submodule.IsPrincipal.generator I
  have hzspan : Ideal.span {z} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hnz : (Algebra.norm ℤ z).natAbs = Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hzspan]
  obtain ⟨u, v, huv⟩ := exists_int_sq_add_five_mul_sq_eq_four_mul_norm hmin hgen z
  have hpos : 0 ≤ Algebra.norm ℤ z := by
    have : (0 : ℤ) ≤ u ^ 2 + 5 * v ^ 2 := by positivity
    omega
  have hnorm_eq : Algebra.norm ℤ z = (Ideal.absNorm I : ℤ) := by omega
  have hnorm_le : Algebra.norm ℤ z ≤ 3 := by omega
  have hv_sq : v ^ 2 ≤ 2 := by nlinarith [sq_nonneg u]
  have hv_cases : v = -1 ∨ v = 0 ∨ v = 1 := by
    have : v < 2 := by nlinarith
    have : -2 < v := by nlinarith
    omega
  have hu_le : u ≤ 4 := by nlinarith [sq_nonneg v]
  have hu_ge : -4 ≤ u := by nlinarith [sq_nonneg v]
  rcases hv_cases with rfl | rfl | rfl <;> rcases hnorm with h2 | h3
  · have hu2 : u ^ 2 = 3 := by omega
    interval_cases u <;> norm_num at hu2
  · have hu2 : u ^ 2 = 7 := by omega
    interval_cases u <;> norm_num at hu2
  · have hu2 : u ^ 2 = 8 := by omega
    interval_cases u <;> norm_num at hu2
  · have hu2 : u ^ 2 = 12 := by omega
    interval_cases u <;> norm_num at hu2
  · have hu2 : u ^ 2 = 3 := by omega
    interval_cases u <;> norm_num at hu2
  · have hu2 : u ^ 2 = 7 := by omega
    interval_cases u <;> norm_num at hu2

private theorem norm_gen_add_intCast
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-5 : ℤ))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℤ) :
    Algebra.norm ℤ (θ + algebraMap ℤ (𝓞 K) c) = c ^ 2 + 5 := by
  have hfin : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hfin⟩
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen
  have hpbgen : pb.gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen
  have hpbdim : pb.dim = 2 := by rw [← pb.finrank, hfin]
  have hnormθ : Algebra.norm ℚ (θ : K) = 5 := by
    have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hpbgen, hpbdim, NumberField.minpoly_rat_quadratic hmin] at h
    norm_num at h
    exact h
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have hcast : ((θ + algebraMap ℤ (𝓞 K) c : 𝓞 K) : K) =
      algebraMap ℚ K (c : ℚ) + algebraMap ℚ K 1 * (θ : K) := by
    simp only [map_add, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
      IsScalarTower.algebraMap_apply ℤ ℚ K, map_one, one_mul]
    exact add_comm _ _
  rw [hcast, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul ℚ K 1 (c : ℚ) (θ : K),
    NumberField.trace_gen_eq_zero hmin, hnormθ]
  push_cast
  ring

private theorem sqrtNegFive_classGroup_counterexample_aux
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-5 : ℤ))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hcl2 : NumberField.classNumber K = 2)
    {p₃ : HeightOneSpectrum (𝓞 ℚ)} (hp₃ : Ideal.absNorm p₃.asIdeal = 3) :
    let S : Finset (Place ℚ) :=
      (archimedeanPlaces ℚ).cons (Sum.inl p₃) (mem_archimedeanPlaces_inl ℚ p₃)
    Nontrivial (literalSRelPolyaGroup ℚ K S) ∧
      Subsingleton (sClassGroupAbove ℚ K S) ∧
      Subsingleton ↥(fixedSubgroup (K ≃ₐ[ℚ] K) (M := sClassGroupAbove ℚ K S)) := by
  classical
  intro S
  have hfin : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have hdisc : NumberField.discr K = -20 := by
    simpa using NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen
      ((Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree) (by norm_num)
  have hram2 : 2 ∈ ramifiedPrimes K := by
    rw [mem_ramifiedPrimes_iff_dvd_discr (K := K) Nat.prime_two, hdisc]
    norm_num
  obtain ⟨p₂, hp₂⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  obtain ⟨P₂, hP₂⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) p₂
  have : P₂.asIdeal.LiesOver p₂.asIdeal := { over := (congrArg HeightOneSpectrum.asIdeal hP₂).symm }
  have hLies2 : P₂.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa [hp₂] using Rat.HeightOneSpectrum.liesOver_span_absNorm p₂ P₂.asIdeal
  have hnormP₂ : Ideal.absNorm P₂.asIdeal = 2 :=
    NumberField.absNorm_eq_of_mem_ramifiedPrimes hfin hram2 P₂.asIdeal
  have hsq2 : Ideal.span {(2 : 𝓞 K)} = P₂.asIdeal ^ 2 := by
    simpa [Ideal.map_span, Set.image_singleton] using
      NumberField.map_span_eq_sq_of_mem_ramifiedPrimes hfin hram2 P₂.asIdeal
  have host2 : relOstrowskiIdeal ℚ K p₂ 1 = P₂.unitOfPrime K := by
    rw [relOstrowskiIdeal_def, finprod_eq_single _ P₂]
    · split_ifs with h
      · rfl
      · exfalso
        apply h
        rw [pow_one,
          ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (Ideal.relNorm (𝓞 ℚ) P₂.asIdeal),
          Ideal.absNorm_relNorm (𝓞 ℚ) (𝓞 K) P₂.asIdeal, hnormP₂, ← hp₂,
          Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
    · intro Q hQ
      split_ifs with h
      · exfalso
        apply hQ
        have hQunder : Q.under (𝓞 ℚ) = p₂ := by
          apply heightOneSpectrum_rat_eq_of_absNorm_eq
          have hdvd : Ideal.absNorm (Q.under (𝓞 ℚ)).asIdeal ∣ Ideal.absNorm Q.asIdeal := by
            rw [← Ideal.absNorm_relNorm (𝓞 ℚ) (𝓞 K) Q.asIdeal]
            exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.relNorm_le_comap (𝓞 ℚ) Q.asIdeal)
          have hnormQ : Ideal.absNorm Q.asIdeal = 2 := by
            rw [← Ideal.absNorm_relNorm (𝓞 ℚ) (𝓞 K) Q.asIdeal, h, pow_one, hp₂]
          rw [hnormQ] at hdvd
          have hqprime : (Ideal.absNorm (Q.under (𝓞 ℚ)).asIdeal).Prime := by
            rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
            exact Rat.HeightOneSpectrum.prime_natGenerator (Q.under (𝓞 ℚ))
          exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hqprime.ne_one |>.trans
            hp₂.symm
        have : Q.asIdeal.LiesOver p₂.asIdeal :=
          { over := (congrArg HeightOneSpectrum.asIdeal hQunder).symm }
        have h2memQ : (2 : 𝓞 K) ∈ Q.asIdeal := by
          have h2p₂ : (2 : 𝓞 ℚ) ∈ p₂.asIdeal :=
            (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd p₂ (n := 2)).mpr
              (by rw [hp₂])
          simpa only [map_ofNat] using (Ideal.mem_of_liesOver Q.asIdeal p₂.asIdeal (2 : 𝓞 ℚ)).mp
            h2p₂
        have hleQ : P₂.asIdeal ^ 2 ≤ Q.asIdeal := by
          rw [← hsq2, Ideal.span_singleton_le_iff_mem]
          exact h2memQ
        have hP2leQ : P₂.asIdeal ≤ Q.asIdeal := fun x hx ↦
          Q.isPrime.mem_of_pow_mem 2 (hleQ (Ideal.pow_mem_pow hx 2))
        exact HeightOneSpectrum.ext (P₂.isMaximal.eq_of_le Q.isPrime.ne_top hP2leQ).symm
      · rfl
  have hp₂_notMem : Sum.inl p₂ ∉ S := by
    intro h
    rcases Finset.mem_cons.mp h with heq | harch
    · have hnorm := congrArg (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)
        (Sum.inl.inj heq)
      omega
    · exact mem_archimedeanPlaces_inl ℚ p₂ harch
  have hmem_lit : ClassGroup.mk K (P₂.unitOfPrime K) ∈ literalSRelPolyaGroup ℚ K S := by
    rw [← host2, literalSRelPolyaGroup_def]
    exact Subgroup.subset_closure ⟨p₂, 1, hp₂_notMem, le_rfl, rfl⟩
  have hP₂_ne1 : ClassGroup.mk K (P₂.unitOfPrime K) ≠ 1 := by
    intro h1
    have hprinc : P₂.asIdeal.IsPrincipal := by
      have hmk : ClassGroup.mk K (P₂.unitOfPrime K) =
          ClassGroup.mk0 ⟨P₂.asIdeal, mem_nonZeroDivisors_of_ne_zero P₂.ne_bot⟩ := by
        rw [← ClassGroup.mk_mk0 K ⟨P₂.asIdeal, mem_nonZeroDivisors_of_ne_zero P₂.ne_bot⟩]
        congr 1
        exact Units.ext ((coe_unitOfPrime P₂ K).trans
          (FractionalIdeal.coe_mk0 K ⟨P₂.asIdeal, mem_nonZeroDivisors_of_ne_zero P₂.ne_bot⟩).symm)
      rw [hmk, ClassGroup.mk0_eq_one_iff] at h1
      exact h1
    exact not_isPrincipal_of_absNorm_eq_two_or_three hmin hgen P₂.asIdeal (Or.inl hnormP₂) hprinc
  have hnt_lit : Nontrivial (literalSRelPolyaGroup ℚ K S) :=
    nontrivial_iff.mpr ⟨⟨ClassGroup.mk K (P₂.unitOfPrime K), hmem_lit⟩, 1,
      fun h ↦ hP₂_ne1 (congrArg Subtype.val h)⟩
  obtain ⟨P₃, hP₃⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) p₃
  have hmap_norm : Ideal.absNorm (p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K))) = 9 := by
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self p₃.asIdeal, hp₃,
      Ideal.map_span, Set.image_singleton, map_natCast, Ideal.absNorm_span_singleton,
      Algebra.norm_natCast, NumberField.RingOfIntegers.rank K, hfin]
    norm_num
  have hnorm_dvd : Ideal.absNorm P₃.asIdeal ∣ 9 := by
    have hdvd : Ideal.absNorm P₃.asIdeal ∣
        Ideal.absNorm (p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K))) := by
      apply Ideal.absNorm_dvd_absNorm_of_le
      rw [Ideal.map_le_iff_le_comap]
      exact (congrArg HeightOneSpectrum.asIdeal hP₃).ge
    rwa [hmap_norm] at hdvd
  have hnorm_pos : 0 < Ideal.absNorm P₃.asIdeal := by
    have : NeZero P₃.asIdeal := ⟨P₃.ne_bot⟩
    rw [Ideal.absNorm_apply]
    exact @Nat.card_pos (𝓞 K ⧸ P₃.asIdeal) ⟨0⟩ inferInstance
  have hnorm_ne1 : Ideal.absNorm P₃.asIdeal ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr P₃.isPrime.ne_top
  have hnorm_ne9 : Ideal.absNorm P₃.asIdeal ≠ 9 := by
    intro h9
    have hle : p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K)) ≤ P₃.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact (congrArg HeightOneSpectrum.asIdeal hP₃).ge
    have heq_id : p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K)) = P₃.asIdeal := by
      have hcard_eq : Nat.card (𝓞 K ⧸ p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K))) =
          Nat.card (𝓞 K ⧸ P₃.asIdeal) := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
          ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hmap_norm, h9]
      have hfin_q1 : Finite (𝓞 K ⧸ p₃.asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K))) := by
        refine Nat.finite_of_card_ne_zero ?_
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hmap_norm]
        omega
      have hbij : Function.Bijective (Submodule.factor hle) :=
        (Nat.bijective_iff_surjective_and_card (Submodule.factor hle)).mpr
          ⟨Submodule.factor_surjective hle, hcard_eq⟩
      ext x
      refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
      have h0 : Submodule.factor hle (Submodule.Quotient.mk x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hx
      exact (Submodule.Quotient.mk_eq_zero _).mp (hbij.1 (h0.trans (map_zero _).symm))
    have hspan3 : Ideal.span {(3 : 𝓞 K)} = P₃.asIdeal := by
      rw [← heq_id, ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self p₃.asIdeal, hp₃,
        Ideal.map_span, Set.image_singleton, map_natCast]
      norm_num
    have hprod_mem : (θ + algebraMap ℤ (𝓞 K) 1) * (θ + algebraMap ℤ (𝓞 K) (-1)) ∈
        Ideal.span {(3 : 𝓞 K)} := by
      have hθ2 : (θ : K) ^ 2 = -5 := by simpa using NumberField.coe_gen_sq hmin
      have hmul : (θ + algebraMap ℤ (𝓞 K) 1) * (θ + algebraMap ℤ (𝓞 K) (-1)) =
          (3 : 𝓞 K) * (-2) := by
        apply NumberField.RingOfIntegers.coe_injective
        simp only [map_mul, map_add, map_neg, map_ofNat,
          ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
          IsScalarTower.algebraMap_apply ℤ ℚ K]
        push_cast
        linear_combination hθ2
      rw [hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [hspan3] at hprod_mem
    rcases P₃.isPrime.mem_or_mem hprod_mem with hplus | hminus
    · rw [← hspan3, Ideal.mem_span_singleton] at hplus
      rcases hplus with ⟨w, hw⟩
      have hw' : θ + algebraMap ℤ (𝓞 K) 1 = algebraMap ℤ (𝓞 K) 3 * w := by
        simpa using hw
      have hnw := congrArg (Algebra.norm ℤ) hw'
      rw [map_mul, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hfin,
        norm_gen_add_intCast hmin hgen 1] at hnw
      omega
    · rw [← hspan3, Ideal.mem_span_singleton] at hminus
      rcases hminus with ⟨w, hw⟩
      have hw' : θ + algebraMap ℤ (𝓞 K) (-1) = algebraMap ℤ (𝓞 K) 3 * w := by
        simpa using hw
      have hnw := congrArg (Algebra.norm ℤ) hw'
      rw [map_mul, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hfin,
        norm_gen_add_intCast hmin hgen (-1)] at hnw
      omega
  have hnorm3 : Ideal.absNorm P₃.asIdeal = 3 := by
    have : Ideal.absNorm P₃.asIdeal ∣ 3 ^ 2 := by simpa using hnorm_dvd
    have hdiv := (Nat.dvd_prime_pow Nat.prime_three).mp this
    rcases hdiv with ⟨k, hk2, hk⟩
    interval_cases k <;> simp_all
  let c₃ : ClassGroup (𝓞 K) := ClassGroup.mk K (P₃.unitOfPrime K)
  have hc₃_eq : c₃ = ClassGroup.mk0 ⟨P₃.asIdeal, mem_nonZeroDivisors_of_ne_zero P₃.ne_bot⟩ := by
    rw [← ClassGroup.mk_mk0 K ⟨P₃.asIdeal, mem_nonZeroDivisors_of_ne_zero P₃.ne_bot⟩]
    dsimp [c₃]
    congr 1
    exact Units.ext ((coe_unitOfPrime P₃ K).trans
      (FractionalIdeal.coe_mk0 K ⟨P₃.asIdeal, mem_nonZeroDivisors_of_ne_zero P₃.ne_bot⟩).symm)
  have hc₃_ne1 : c₃ ≠ 1 := fun h1 ↦
    not_isPrincipal_of_absNorm_eq_two_or_three hmin hgen P₃.asIdeal (Or.inr hnorm3)
      ((ClassGroup.mk0_eq_one_iff _).mp (hc₃_eq.symm.trans h1))
  have hc₃_ker : c₃ ∈ (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove ℚ K S)).ker := by
    rw [IsDedekindDomain.ker_integer_extendedHom]
    refine ClassGroup.mk_mem_closure_of_count_eq_zero fun P hP ↦ ?_
    have hne : P ≠ P₃ := by
      rintro rfl
      apply hP
      rw [mem_primesAbove_iff, hP₃, SetLike.mem_coe, mem_finitePlaces_iff]
      exact Finset.mem_cons_self _ _
    rw [coe_unitOfPrime, FractionalIdeal.count_maximal_coprime K P hne.symm]
  have hker_top : (ClassGroup.extendedHom (𝓞 K) ↥(sIntegersAbove ℚ K S)).ker = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hall2 : ∀ x : ClassGroup (𝓞 K), x = 1 ∨ x = c₃ := by
      intro x
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · right
        have hcard_le : ({1, c₃, x} : Finset (ClassGroup (𝓞 K))).card ≤ 2 := by
          calc
            ({1, c₃, x} : Finset (ClassGroup (𝓞 K))).card ≤ Fintype.card (ClassGroup (𝓞 K)) :=
              Finset.card_le_univ _
            _ = 2 := hcl2
        by_contra hxc₃
        have h1c₃ : (1 : ClassGroup (𝓞 K)) ≠ c₃ := hc₃_ne1.symm
        have h1x : (1 : ClassGroup (𝓞 K)) ≠ x := fun h ↦ hx1 h.symm
        have hcard3 : ({1, c₃, x} : Finset (ClassGroup (𝓞 K))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hxc₃)]
          simp [h1c₃, h1x]
        omega
    rcases hall2 c with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hc₃_ker
  have hsurj := IsDedekindDomain.integer_extendedHom_surjective K
    (HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 K)
      (finitePlaces ℚ S : Set (HeightOneSpectrum (𝓞 ℚ))))
  have hsubS : Subsingleton (sClassGroupAbove ℚ K S) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a₀, rfl⟩ := hsurj a
    obtain ⟨b₀, rfl⟩ := hsurj b
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hker_top]
    trivial
  exact ⟨hnt_lit, hsubS, ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩⟩

/-- **Counterexample for literal Definition 2.3 vs Corollary 2.6 (`main.tex:319-324, 376-381`)**:
for $K = \mathbb{Q}(\sqrt{-5})$ over $F = \mathbb{Q}$ and $S = S_\infty \cup \{(3)\}$, the literal
$\mathrm{Cl}(K)$-ambient subgroup `literalSRelPolyaGroup ℚ K S` of Definition 2.3 is nontrivial
(containing the class of the ramified prime above $2$, of order $2$), whereas
$\mathrm{Cl}(K)_S$ and $(\mathrm{Cl}(K)_S)^G_{\mathrm{trans}}$ are trivial. -/
theorem def_2_3_literal_ne_transgressive_on_sqrt_neg_five
    {p₃ : HeightOneSpectrum (𝓞 ℚ)} (hp₃ : Ideal.absNorm p₃.asIdeal = 3) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      (∃ θ : 𝓞 K, minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-5 : ℤ) ∧
        Algebra.adjoin ℚ {(θ : K)} = ⊤) ∧
      let S : Finset (Place ℚ) :=
        (archimedeanPlaces ℚ).cons (Sum.inl p₃) (mem_archimedeanPlaces_inl ℚ p₃)
      Nontrivial (literalSRelPolyaGroup ℚ K S) ∧
        Subsingleton (sClassGroupAbove ℚ K S) ∧
        Subsingleton ↥(fixedSubgroup (K ≃ₐ[ℚ] K) (M := sClassGroupAbove ℚ K S)) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (-5 : ℚ))
  obtain ⟨θ, hmin, hgen⟩ := TauCeti.NumberField.exists_minpoly_eq_X_sq_add_five_and_adjoin_eq_top
  refine ⟨K, inferInstance, inferInstance, ⟨θ, hmin, hgen⟩, ?_⟩
  exact sqrtNegFive_classGroup_counterexample_aux hmin hgen
    TauCeti.NumberField.classNumber_adjoinRoot_sqrt_neg_five_eq_two hp₃

end LiteralStatementCounterexamples

end Papers.arxiv_2312_09362
