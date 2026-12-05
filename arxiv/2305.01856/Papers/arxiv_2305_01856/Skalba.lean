module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01856.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Prime.PowerResidueDensity.CyclotomicKummer
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Skalba's Three-Way Criterion for Prime Power-Residue Sets

This module proves the three-way characterization of finite sets of nonzero integers containing a
`q`-th power residue modulo almost every prime (in both indexed and finite-set formulations) via
Kummer duality over `ℚ(ζ_q)` and `Nat.kummer_chebotarev_avoidance`, and bridges cofinite prime
coverage (`ContainsPowModAlmostAllPrimes`) with relative prime density `1`
(`Nat.ContainsPowerResidueAlmostEveryPrime`).

## Main declarations

* `Papers.arxiv_2305_01856.skalba_seq_tfae`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_image_iff_forall_unramified`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_image_iff_skalbaSeqCondition`,
  `Papers.arxiv_2305_01856.forall_unramified_image_iff_skalbaSeqCondition`: three-way equivalence
  between containing a `q`-th power modulo almost every prime, containing a `q`-th power modulo
  every prime `p ≠ q` not dividing `∏ j, b j`, and `skalbaSeqCondition q b`.
* `Papers.arxiv_2305_01856.skalba_tfae`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_iff_forall_unramified`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_iff_skalbaCondition`,
  `Papers.arxiv_2305_01856.forall_unramified_iff_skalbaCondition`: finite-set counterparts for
  `B : Finset ℤ`.
* `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_image_iff_almostEveryPrime`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_iff_almostEveryPrime`,
  `Papers.arxiv_2305_01856.containsPowerResidueAlmostEveryPrime_iff_skalbaCondition`:
  equivalence between cofinite-prime coverage and relative prime density `1`
  (`Nat.ContainsPowerResidueAlmostEveryPrime`).
* `Papers.arxiv_2305_01856.exists_unit_pow_eq_of_not_dvd`,
  `Papers.arxiv_2305_01856.absNorm_asIdeal_injective`,
  `Papers.arxiv_2305_01856.finite_setOf_absNorm_dvd`: shared modular root extraction and
  `HeightOneSpectrum (𝓞 ℚ)` norm finiteness lemmas.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 1.1 (`\label{Skalbalemma}`, lines 169–184):
    `skalba_seq_tfae`, `skalba_tfae`, `containsPowModAlmostAllPrimes_iff_forall_unramified`,
    `containsPowModAlmostAllPrimes_iff_skalbaCondition`, `forall_unramified_iff_skalbaCondition`,
    `containsPowModAlmostAllPrimes_iff_almostEveryPrime`.

## Formalization Notes

* In Section 1.1 (`\label{Skalbalemma}`, item 2, line 175), the source text ends with the
  typographical phrase "modulo almost every prime" where "modulo $p$" (for each prime $p \neq q$
  with $p \nmid \prod_{j=1}^l b_j$) is intended, matching the abstract, the discussion immediately
  following `\label{Skalbalemma}`, and item 2 of `\label{Mainresult2}`.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

open Polynomial
open scoped IntermediateField NumberField
open IsDedekindDomain (HeightOneSpectrum)

/-! ### Helper lemmas for units and power residues modulo primes -/

/-- In `(ZMod p)ˣ` for a prime `p`, if a prime `q` does not divide `p - 1`, then every unit is a
`q`-th power. -/
theorem exists_unit_pow_eq_of_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hndvd : ¬ q ∣ p - 1) (u : (ZMod p)ˣ) : ∃ v : (ZMod p)ˣ, v ^ q = u := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : q.Coprime (p - 1) := hq.coprime_iff_not_dvd.mpr hndvd
  have hbez : (q : ℤ) * q.gcdA (p - 1) + ((p - 1 : ℕ) : ℤ) * q.gcdB (p - 1) = 1 := by
    have h := Nat.gcd_eq_gcd_ab q (p - 1)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hu_pow : u ^ (p - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  refine ⟨u ^ q.gcdA (p - 1), ?_⟩
  calc
    (u ^ q.gcdA (p - 1)) ^ q = u ^ ((q : ℤ) * q.gcdA (p - 1)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = u ^ ((q : ℤ) * q.gcdA (p - 1)) *
          ((u ^ (p - 1)) ^ q.gcdB (p - 1)) := by
      rw [hu_pow, one_zpow, mul_one]
    _ = u ^ ((q : ℤ) * q.gcdA (p - 1) + ((p - 1 : ℕ) : ℤ) * q.gcdB (p - 1)) := by
      rw [← zpow_natCast u (p - 1), ← zpow_mul, ← zpow_add]
    _ = u := by rw [hbez, zpow_one]

/-- Finite product of integer powers of a single group element. -/
private theorem zpow_finset_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (g : G) (f : ι → ℤ) : g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zpow_add, Finset.prod_insert ha, ih]

/-- Injectivity of `𝔭 ↦ Ideal.absNorm 𝔭.asIdeal` on `HeightOneSpectrum (𝓞 ℚ)`. -/
theorem absNorm_asIdeal_injective :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
  intro 𝔭₁ 𝔭₂ h
  dsimp only at h
  apply HeightOneSpectrum.ext
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₁.asIdeal,
    ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔭₂.asIdeal, h]

/-- Only finitely many height-one primes of `𝓞 ℚ` have absolute norm dividing a nonzero `N`. -/
theorem finite_setOf_absNorm_dvd {N : ℕ} (hN : N ≠ 0) :
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∣ N}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal)
    (N.divisors.finite_toSet.subset ?_) absNorm_asIdeal_injective.injOn
  rintro _ ⟨𝔭, h𝔭, rfl⟩
  exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨h𝔭, hN⟩)

/-- Implication `(2) → (1)` for indexed families of nonzero integers. -/
private theorem containsPowModAlmostAllPrimes_image_of_forall_unramified {q : ℕ}
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0)
    (hunram : ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ j : ι, b j →
      ContainsPowModPrime q (Finset.univ.image b) p) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) := by
  refine containsPowModAlmostAllPrimes_of_forall_unramified ?_ fun p hp hpq hp_img ↦ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hb j
  · refine hunram p hp hpq fun hp_prod ↦ hp_img ?_
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.exists_mem_finset_dvd hp_prod with ⟨j, _, hpbj⟩
    exact dvd_trans hpbj (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))

/-- Implication `(3) → (2)` for indexed families of integers. -/
private theorem containsPowModPrime_image_of_skalbaSeqCondition {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hsk : skalbaSeqCondition q b)
    {p : ℕ} (hp : p.Prime) (hp_ndvd : ¬ (p : ℤ) ∣ ∏ j : ι, b j) :
    ContainsPowModPrime q (Finset.univ.image b) p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rcases isEmpty_or_nonempty ι with hempty | hne
  · rw [skalbaSeqCondition_iff] at hsk
    rcases hsk 0 with ⟨f, hf_sum, _⟩
    exact False.elim (hf_sum (by simp))
  · obtain ⟨j₀⟩ := hne
    by_contra hnot
    have hbj_ndvd : ∀ j : ι, ¬ (p : ℤ) ∣ b j := fun j hdiv ↦
      hp_ndvd (dvd_trans hdiv (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))
    have hbj_ne : ∀ j : ι, b j ≠ 0 := fun j h0 ↦ hbj_ndvd j (by simp [h0])
    have hbj_mod : ∀ j : ι, ((b j : ℤ) : ZMod p) ≠ 0 := fun j ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (b j) p).not.mpr (hbj_ndvd j)
    let u : ι → (ZMod p)ˣ := fun j ↦ Units.mk0 (b j : ZMod p) (hbj_mod j)
    have hu_not_pow : ∀ (j : ι) (v : (ZMod p)ˣ), v ^ q ≠ u j := by
      intro j v hv
      apply hnot
      rw [containsPowModPrime_iff]
      refine ⟨b j, Finset.mem_image_of_mem b (Finset.mem_univ j), ?_⟩
      rw [isPowResidueMod_iff]
      exact ⟨(v : ZMod p), by simpa [u] using congrArg Units.val hv⟩
    by_cases hq_dvd : q ∣ p - 1
    · rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      choose e he using fun j ↦ Subgroup.mem_zpowers_iff.mp (hg (u j))
      have he_ne : ∀ j : ι, (e j : ZMod q) ≠ 0 := by
        intro j he0
        rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (e j) q).mp he0 with ⟨m, hm⟩
        refine hu_not_pow j (g ^ m) ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm, ← hm, he j]
      let w : ι → ℕ := fun j ↦ ((e j : ZMod q)⁻¹).val
      let c : ι → ℤ := fun j ↦ (w j : ℤ)
      rcases skalbaSeqCondition_iff.mp hsk c with ⟨f, hf_sum, d, hd⟩
      have hk_nonneg : ∀ j : ι, 0 ≤ f j + (q : ℤ) * (f j).natAbs := by
        intro j
        have h1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.pos
        have h2 : ((f j).natAbs : ℤ) ≤ (q : ℤ) * (f j).natAbs :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h1
        have h3 : -((f j).natAbs : ℤ) ≤ f j := by
          rw [Int.natCast_natAbs]
          exact neg_abs_le (f j)
        omega
      let k : ι → ℕ := fun j ↦ (f j + (q : ℤ) * (f j).natAbs).toNat
      have hk_cast : ∀ j : ι, (k j : ℤ) = f j + (q : ℤ) * (f j).natAbs :=
        fun j ↦ Int.toNat_of_nonneg (hk_nonneg j)
      let D : ℤ := d * ∏ j : ι, b j ^ (w j * (f j).natAbs)
      have hprod_int : (∏ j : ι, b j ^ (w j * k j)) = D ^ q := by
        apply Int.cast_injective (α := ℚ)
        have hterm : ∀ j : ι, ((b j ^ (w j * k j) : ℤ) : ℚ) =
            (b j : ℚ) ^ (c j * f j) * ((b j ^ (w j * (f j).natAbs) : ℤ) : ℚ) ^ q := by
          intro j
          have hbj_q : (b j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hbj_ne j)
          have hexp : ((w j * k j : ℕ) : ℤ) =
              c j * f j + ((w j * (f j).natAbs : ℕ) : ℤ) * (q : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_mul, hk_cast j]
            dsimp [c]
            ring
          calc
            ((b j ^ (w j * k j) : ℤ) : ℚ) = (b j : ℚ) ^ ((w j * k j : ℕ) : ℤ) := by
              rw [Int.cast_pow, zpow_natCast]
            _ = (b j : ℚ) ^ (c j * f j) *
                  (b j : ℚ) ^ (((w j * (f j).natAbs : ℕ) : ℤ) * (q : ℤ)) := by
              rw [hexp, zpow_add₀ hbj_q]
            _ = (b j : ℚ) ^ (c j * f j) *
                  ((b j ^ (w j * (f j).natAbs) : ℤ) : ℚ) ^ q := by
              congr 1
              rw [zpow_mul, zpow_natCast, zpow_natCast, Int.cast_pow]
        calc
          ((∏ j : ι, b j ^ (w j * k j) : ℤ) : ℚ) =
              ∏ j : ι, ((b j ^ (w j * k j) : ℤ) : ℚ) := by push_cast; rfl
          _ = ∏ j : ι, ((b j : ℚ) ^ (c j * f j) *
                ((b j ^ (w j * (f j).natAbs) : ℤ) : ℚ) ^ q) :=
            Finset.prod_congr rfl fun j _ ↦ hterm j
          _ = (∏ j : ι, (b j : ℚ) ^ (c j * f j)) *
                (∏ j : ι, ((b j ^ (w j * (f j).natAbs) : ℤ) : ℚ)) ^ q := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow]
          _ = ((D ^ q : ℤ) : ℚ) := by
            rw [hd]
            dsimp [D]
            push_cast
            rw [mul_pow]
      have hprod_mod : (∏ j : ι, (u j ^ (w j * k j) : (ZMod p)ˣ) : ZMod p) = (D : ZMod p) ^ q := by
        have hcast := congrArg (Int.castRingHom (ZMod p)) hprod_int
        simpa [u] using hcast
      have hD_ne : (D : ZMod p) ≠ 0 := by
        intro hD0
        have h0 : (∏ j : ι, u j ^ (w j * k j) : (ZMod p)ˣ).val = 0 := by
          simpa [hD0, hq.ne_zero] using hprod_mod
        exact Units.ne_zero _ h0
      let uD : (ZMod p)ˣ := Units.mk0 (D : ZMod p) hD_ne
      have hprod_units : (∏ j : ι, u j ^ (w j * k j)) = uD ^ q := by
        ext
        simpa [uD] using hprod_mod
      rcases Subgroup.mem_zpowers_iff.mp (hg uD) with ⟨t, ht⟩
      have hg_eq : g ^ (∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) = g ^ (t * (q : ℤ)) := by
        calc
          g ^ (∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) =
              ∏ j : ι, (g ^ e j) ^ (w j * k j) := by
            rw [zpow_finset_sum]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [zpow_mul, zpow_natCast]
          _ = ∏ j : ι, u j ^ (w j * k j) := by simp_rw [he]
          _ = uD ^ q := hprod_units
          _ = (g ^ t) ^ q := by rw [ht]
          _ = g ^ (t * (q : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      have hg_sub : g ^ ((∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) - t * (q : ℤ)) = 1 := by
        rw [zpow_sub, hg_eq, mul_inv_cancel]
      have hdvd_ord : ((p - 1 : ℕ) : ℤ) ∣
          (∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) - t * (q : ℤ) := by
        rw [← hord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr hg_sub
      have hdvd_q : (q : ℤ) ∣ (∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) - t * (q : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hq_dvd) hdvd_ord
      have hzmod0 : (((∑ j : ι, e j * ((w j * k j : ℕ) : ℤ)) - t * (q : ℤ) : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_q
      have hsum0 : (∑ j : ι, f j : ZMod q) = 0 := by
        have hterm : ∀ j : ι,
            (e j : ZMod q) * ((w j : ZMod q) * (k j : ZMod q)) = (f j : ZMod q) := by
          intro j
          have hw_cast : (w j : ZMod q) = (e j : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
          have hk_zmod : (k j : ZMod q) = (f j : ZMod q) := by
            have := congrArg (Int.castRingHom (ZMod q)) (hk_cast j)
            simpa using this
          rw [← mul_assoc, hw_cast, mul_inv_cancel₀ (he_ne j), one_mul, hk_zmod]
        have hzmod0' : ∑ j : ι, (e j : ZMod q) * ((w j : ZMod q) * (k j : ZMod q)) = 0 := by
          simpa using hzmod0
        simpa [hterm] using hzmod0'
      exact hf_sum hsum0
    · rcases exists_unit_pow_eq_of_not_dvd hp hq hq_dvd (u j₀) with ⟨v, hv⟩
      exact hu_not_pow j₀ v hv

/-- Norm descent from a degree-`(q - 1)` extension `K / ℚ`: if a rational `x` is a `q`-th power in
`K`, then `x` is a `q`-th power in `ℚ`. -/
private theorem exists_rat_pow_of_algebraMap_eq_pow {q : ℕ} (hq : 0 < q)
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hfin : Module.finrank ℚ K = q - 1) {x : ℚ} {y : K}
    (hy : y ^ q = algebraMap ℚ K x) : ∃ r : ℚ, x = r ^ q := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp [hq.ne']⟩
  · have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      apply (algebraMap ℚ K).injective
      simpa [hy0, hq.ne'] using hy.symm
    have hnorm_ne : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy_ne
    have hnorm_pow : (Algebra.norm ℚ y) ^ q = x ^ (q - 1) := by
      rw [← map_pow, hy, Algebra.norm_algebraMap, hfin]
    refine ⟨x / Algebra.norm ℚ y, ?_⟩
    rw [div_pow, hnorm_pow]
    have hpow_ne : x ^ (q - 1) ≠ 0 := pow_ne_zero _ hx
    have hq_eq : x ^ q = x * x ^ (q - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
    rw [hq_eq, mul_div_cancel_right₀ x hpow_ne]

/-- Existence of a primitive `q`-th root of unity in `AlgebraicClosure ℚ`. -/
private theorem exists_isPrimitiveRoot_algClosure_rat {q : ℕ} (hq : q.Prime) :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ q := by
  have : NeZero (q : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  have hirr : Irreducible (cyclotomic q ℚ) := cyclotomic.irreducible_rat hq.pos
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (cyclotomic q ℚ) (degree_pos_of_irreducible hirr).ne'
  refine ⟨ζ, ?_⟩
  rw [← isRoot_cyclotomic_iff, IsRoot.def,
    ← map_cyclotomic q (algebraMap ℚ (AlgebraicClosure ℚ)), ← eval₂_eq_eval_map]
  exact hζ

/-- Kummer-duality construction over `K = ℚ(ζ_q)` inside `AlgebraicClosure ℚ`: if every `q`-th-power
multiplicative relation among `a j` over `ℚ` has exponent sum zero modulo `q`, then the Kummer
extension `L = K(α_0, …, α_{l-1})` admits an automorphism over `K` scaling every chosen `q`-th
root `α j` by `ζ`. -/
private theorem exists_kummer_aut_mul_algClosure {q : ℕ} (hq : q.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → AlgebraicClosure ℚ}
    (hα : ∀ j, α j ^ q = algebraMap ℤ (AlgebraicClosure ℚ) (a j))
    (hc_a : ∀ f : Fin l → ℕ,
      (∃ r : ℚ, ∏ j : Fin l, (a j : ℚ) ^ f j = r ^ q) → (∑ j : Fin l, (f j : ZMod q)) = 0) :
    let K := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
    let L := IntermediateField.adjoin K (Set.range α)
    ∃ σ : L ≃ₐ[K] L, ∀ j : Fin l,
      (σ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : AlgebraicClosure ℚ) =
        ζ * α j := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  intro K L
  have : IsGalois K L := NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ ha hα
  have : FiniteDimensional K L :=
    NumberField.finiteDimensional_adjoin_radicals_over_cyclotomic hζ ha hα
  have hint_ζ : IsIntegral ℚ ζ :=
    ⟨X ^ q - 1, monic_X_pow_sub_C 1 hq.ne_zero, by simp [hζ.pow_eq_one]⟩
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_ζ
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfin_K : Module.finrank ℚ K = q - 1 := by
    have hmin_ζ : minpoly ℚ ζ = cyclotomic q ℚ :=
      (hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hq.pos)).symm
    rw [IntermediateField.adjoin.finrank hint_ζ, hmin_ζ, natDegree_cyclotomic,
      Nat.totient_prime hq]
  let χ := NumberField.kummerExponentHom hζ ha hα
  have hχ_one : χ 1 = 0 := NumberField.kummerExponentHom_one hζ ha hα
  have hχ_mul : ∀ τ₁ τ₂ : L ≃ₐ[K] L, χ (τ₁ * τ₂) = χ τ₁ + χ τ₂ :=
    NumberField.kummerExponentHom_mul hζ ha hα
  let W : Submodule (ZMod q) (Fin l → ZMod q) :=
    { carrier := Set.range χ
      zero_mem' := ⟨1, hχ_one⟩
      add_mem' := by
        rintro _ _ ⟨τ₁, rfl⟩ ⟨τ₂, rfl⟩
        exact ⟨τ₁ * τ₂, hχ_mul τ₁ τ₂⟩
      smul_mem' := by
        rintro r _ ⟨τ, rfl⟩
        refine ⟨τ ^ r.val, ?_⟩
        have hpow : ∀ n : ℕ, χ (τ ^ n) = n • χ τ := fun n ↦ by
          induction n with
          | zero => simp [hχ_one]
          | succ n ih => rw [pow_succ', hχ_mul, ih, succ_nsmul']
        rw [hpow]
        ext j
        simp }
  have hone_mem : (fun _ : Fin l ↦ (1 : ZMod q)) ∈ W := by
    by_contra hone_notMem
    rcases W.exists_dual_map_eq_bot_of_notMem hone_notMem inferInstance with ⟨φ, hφ_one, hφ_bot⟩
    let f : Fin l → ZMod q := fun j ↦ φ (Pi.single j 1)
    have hφ_apply : ∀ v : Fin l → ZMod q, φ v = ∑ j : Fin l, v j * f j := fun v ↦ by
      have hv : v = ∑ j : Fin l, v j • Pi.single j (1 : ZMod q) := by
        ext i
        simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, f]
    have hf_sum_ne : ∑ j : Fin l, f j ≠ 0 := by simpa [hφ_apply] using hφ_one
    let ζ_K : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    let ζ_L : L := algebraMap K L ζ_K
    have hζ_L : IsPrimitiveRoot ζ_L q :=
      (IsPrimitiveRoot.map_iff_of_injective (f := L.val) Subtype.val_injective).mp hζ
    let α_L : Fin l → L := fun j ↦ ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    let z : L := ∏ j : Fin l, α_L j ^ (f j).val
    have hz_fixed : ∀ τ : L ≃ₐ[K] L, τ z = z := by
      intro τ
      have hφ_χ : ∑ j : Fin l, χ τ j * f j = 0 := by
        rw [← hφ_apply]
        exact (Submodule.mem_bot (ZMod q)).mp (hφ_bot ▸ Submodule.mem_map_of_mem ⟨τ, rfl⟩)
      dsimp [z]
      rw [map_prod]
      have hterm : ∀ j : Fin l, τ (α_L j ^ (f j).val) =
          ζ_L ^ ((χ τ j).val * (f j).val) * α_L j ^ (f j).val := fun j ↦ by
        have hτα : τ (α_L j) = ζ_L ^ (χ τ j).val * α_L j :=
          Subtype.ext (by
            simpa [ζ_L, ζ_K, α_L, χ] using NumberField.kummerExponentHom_spec hζ ha hα τ j)
        rw [map_pow, hτα, mul_pow, ← pow_mul]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hdvd_sum : q ∣ ∑ j : Fin l, (χ τ j).val * (f j).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ZMod.natCast_zmod_val] using hφ_χ
      rw [(hζ_L.pow_eq_one_iff_dvd _).mpr hdvd_sum, one_mul]
    rcases (IsGalois.mem_range_algebraMap_iff_fixed z).mpr hz_fixed with ⟨y, hy⟩
    have hy_pow : y ^ q = algebraMap ℚ K (∏ j : Fin l, (a j : ℚ) ^ (f j).val) := by
      apply (algebraMap K L).injective
      rw [map_pow, hy, ← IsScalarTower.algebraMap_apply ℚ K L]
      apply Subtype.ext
      dsimp only [z]
      push_cast
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hα_L_val : (α_L j : AlgebraicClosure ℚ) = α j := rfl
      rw [hα_L_val, ← pow_mul, mul_comm _ q, pow_mul, hα j]
      simp
    rcases exists_rat_pow_of_algebraMap_eq_pow hq.pos hfin_K hy_pow with ⟨r, hr⟩
    have hsum0 := hc_a (fun j ↦ (f j).val) ⟨r, hr⟩
    simp only [ZMod.natCast_zmod_val] at hsum0
    exact hf_sum_ne hsum0
  rcases hone_mem with ⟨σ, hσ⟩
  refine ⟨σ, fun j ↦ ?_⟩
  have hspec := NumberField.kummerExponentHom_spec hζ ha hα σ j
  have hσ_j : χ σ j = 1 := congrFun hσ j
  simpa [χ, hσ_j, ZMod.val_one q] using hspec

/-- Implication `(1') → (3)` for indexed families of nonzero integers: relative prime density `1`
implies `skalbaSeqCondition`, via Kummer duality over `ℚ(ζ_q)` and
`Nat.kummer_chebotarev_avoidance`. -/
private theorem skalbaSeqCondition_of_containsPowerResidueAlmostEveryPrime_image {q : ℕ}
    (hq : q.Prime) {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0)
    (halmost : Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b)) :
    skalbaSeqCondition q b := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  rw [skalbaSeqCondition_iff_exists_rat_pow hq.pos hb]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨c, hc⟩
  let rem : ι → ℕ := fun j ↦ (c j % (q : ℤ)).toNat
  have hrem_cast : ∀ j : ι, (rem j : ℤ) = c j % (q : ℤ) := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hq.ne_zero))
  let A : ι → ℤ := fun j ↦ b j ^ rem j
  have hA_ne : ∀ j : ι, A j ≠ 0 := fun j ↦ pow_ne_zero _ (hb j)
  have hc_A : ∀ f : ι → ℕ,
      (∃ r : ℚ, ∏ j : ι, (A j : ℚ) ^ f j = r ^ q) → (∑ j : ι, (f j : ZMod q)) = 0 := by
    intro f ⟨r, hr⟩
    by_contra hsum_ne
    have hs : (∏ j : ι, (b j : ℚ) ^ (c j * (f j : ℤ))) =
        (r * ∏ j : ι, (b j : ℚ) ^ ((c j / (q : ℤ)) * (f j : ℤ))) ^ q := by
      rw [mul_pow, ← hr, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hbj_q : (b j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hb j)
      have hcj : c j = (rem j : ℤ) + (q : ℤ) * (c j / (q : ℤ)) := by
        rw [hrem_cast j]
        linarith [Int.emod_add_mul_ediv (c j) (q : ℤ)]
      have hexp : c j * (f j : ℤ) =
          ((rem j * f j : ℕ) : ℤ) + ((c j / (q : ℤ)) * (f j : ℤ)) * (q : ℤ) := by
        conv_lhs => rw [hcj]
        push_cast; ring
      rw [hexp, zpow_add₀ hbj_q, zpow_natCast, pow_mul, zpow_mul, zpow_natCast]
      push_cast [A]; rfl
    exact hc (fun j ↦ (f j : ℤ)) (by simpa using hsum_ne)
      (r * ∏ j : ι, (b j : ℚ) ^ ((c j / (q : ℤ)) * (f j : ℤ))) hs
  let l := Fintype.card ι
  let e : ι ≃ Fin l := Fintype.equivFin ι
  let a : Fin l → ℤ := fun j ↦ A (e.symm j)
  have ha_ne : ∀ j : Fin l, a j ≠ 0 := fun j ↦ hA_ne (e.symm j)
  have hc_a : ∀ f : Fin l → ℕ,
      (∃ r : ℚ, ∏ j : Fin l, (a j : ℚ) ^ f j = r ^ q) → (∑ j : Fin l, (f j : ZMod q)) = 0 := by
    intro f ⟨r, hr⟩
    have hr' : ∏ j : ι, (A j : ℚ) ^ f (e j) = r ^ q := by
      rw [← hr]
      exact Fintype.prod_equiv e (fun j ↦ (A j : ℚ) ^ f (e j)) (fun k ↦ (a k : ℚ) ^ f k)
        fun j ↦ by simp [a]
    have hsum' := hc_A (fun j ↦ f (e j)) ⟨r, hr'⟩
    rwa [← Fintype.sum_equiv e (fun j ↦ ((f (e j) : ℕ) : ZMod q)) (fun k ↦ (f k : ZMod q))
      fun _ ↦ rfl]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure_rat hq
  have hα_ex : ∀ j : Fin l, ∃ α : AlgebraicClosure ℚ,
      α ^ q = algebraMap ℤ (AlgebraicClosure ℚ) (a j) := fun j ↦
    IsAlgClosed.exists_pow_nat_eq _ hq.pos
  choose α hα using hα_ex
  obtain ⟨σ, hσ⟩ := exists_kummer_aut_mul_algClosure hq hζ ha_ne hα hc_a
  have hσ_moves : ∀ j : Fin l,
      (σ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : AlgebraicClosure ℚ) ≠ α j := by
    intro j heq
    have hα0 : α j ≠ 0 := by
      intro h0
      have hj := hα j
      rw [h0, zero_pow hq.ne_zero] at hj
      exact Int.cast_ne_zero.mpr (ha_ne j) hj.symm
    exact hζ.ne_one hq.one_lt
      (mul_right_cancel₀ hα0 ((hσ j).symm.trans (heq.trans (one_mul _).symm)))
  obtain ⟨S, δ, _, hδ_pos, hS_rel, hS_prop, _, _⟩ :=
    Nat.kummer_chebotarev_avoidance hζ ha_ne hα σ hσ_moves
  rw [Nat.containsPowerResidueAlmostEveryPrime_def] at halmost
  have hcompl := halmost.compl_primes
  rw [sub_self] at hcompl
  have hsub : {p : ℕ | p ∈ S ∧ p.Prime} ⊆
      {p : ℕ | p ∈ ({p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (Set.range b)) ∧ p.Prime} := by
    intro p ⟨hpS, hpp⟩
    refine ⟨⟨hpp, ?_⟩, hpp⟩
    rw [Nat.mem_powerResiduePrimeSet_iff]
    rintro ⟨_, _, ⟨j, rfl⟩, x, hdvd⟩
    have hdvd_a : (p : ℤ) ∣ (x ^ rem j) ^ q - a (e j) := by
      have heq : (x ^ rem j) ^ q - a (e j) = (x ^ q) ^ rem j - b j ^ rem j := by
        rw [← pow_mul, mul_comm (rem j) q, pow_mul]
        simp [a, A]
      rw [heq]
      exact dvd_trans hdvd (sub_dvd_pow_sub_pow (x ^ q) (b j) (rem j))
    exact ((hS_prop p hpS).2.2 (e j)).2 (x ^ rem j) hdvd_a
  have hle := hS_rel.mono hsub hcompl
  linarith

/-- Implication `(1) → (3)` for indexed families of nonzero integers. -/
private theorem skalbaSeqCondition_of_containsPowModAlmostAllPrimes_image {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0)
    (halmost : ContainsPowModAlmostAllPrimes q (Finset.univ.image b)) :
    skalbaSeqCondition q b := by
  have hdens : Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b) := by
    have hcoe : ((Finset.univ.image b : Finset ℤ) : Set ℤ) = Set.range b := by
      simp
    simpa [hcoe] using halmost.containsPowerResidueAlmostEveryPrime
  exact skalbaSeqCondition_of_containsPowerResidueAlmostEveryPrime_image hq hb hdens

/-! ### Skalba's three-way characterization -/

/-- Three-way characterization of power-residue sets for an indexed family `b : ι → ℤ` of nonzero
integers and a prime exponent `q`: containing a `q`-th power modulo almost every prime, containing
a `q`-th power modulo every prime `p ≠ q` not dividing `∏ j, b j`, and satisfying
`skalbaSeqCondition q b` are equivalent. -/
theorem skalba_seq_tfae {q : ℕ} (hq : q.Prime) {ι : Type*} [Fintype ι] {b : ι → ℤ}
    (hb : ∀ j, b j ≠ 0) :
    [ContainsPowModAlmostAllPrimes q (Finset.univ.image b),
      ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ j : ι, b j →
        ContainsPowModPrime q (Finset.univ.image b) p,
      skalbaSeqCondition q b].TFAE := by
  tfae_have 1 → 3 := skalbaSeqCondition_of_containsPowModAlmostAllPrimes_image hq hb
  tfae_have 3 → 2 := fun hsk p hp ↦
    Function.const _ (containsPowModPrime_image_of_skalbaSeqCondition hq hsk hp)
  tfae_have 2 → 1 := containsPowModAlmostAllPrimes_image_of_forall_unramified hb
  tfae_finish

/-- For a prime `q` and a finite family `b : ι → ℤ` of nonzero integers, `Finset.univ.image b`
contains a `q`-th power modulo almost every prime if and only if it contains a `q`-th power modulo
every prime `p ≠ q` not dividing `∏ j, b j`. -/
theorem containsPowModAlmostAllPrimes_image_iff_forall_unramified {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) ↔
      ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ j : ι, b j →
        ContainsPowModPrime q (Finset.univ.image b) p :=
  (skalba_seq_tfae hq hb).out 1 2

/-- For a prime `q` and a finite family `b : ι → ℤ` of nonzero integers, `Finset.univ.image b`
contains a `q`-th power modulo almost every prime if and only if `skalbaSeqCondition q b`
holds. -/
theorem containsPowModAlmostAllPrimes_image_iff_skalbaSeqCondition {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) ↔ skalbaSeqCondition q b :=
  (skalba_seq_tfae hq hb).out 1 3

/-- For a prime `q` and a finite family `b : ι → ℤ` of nonzero integers, `Finset.univ.image b`
contains a `q`-th power modulo every prime `p ≠ q` not dividing `∏ j, b j` if and only if
`skalbaSeqCondition q b` holds. -/
theorem forall_unramified_image_iff_skalbaSeqCondition {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0) :
    (∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ j : ι, b j →
      ContainsPowModPrime q (Finset.univ.image b) p) ↔ skalbaSeqCondition q b :=
  (skalba_seq_tfae hq hb).out 2 3

/-- For a prime `q` and a finite family `b : ι → ℤ` of nonzero integers, cofinite prime coverage
(`ContainsPowModAlmostAllPrimes`) is equivalent to relative prime density `1`
(`Nat.ContainsPowerResidueAlmostEveryPrime`). -/
theorem containsPowModAlmostAllPrimes_image_iff_almostEveryPrime {q : ℕ} (hq : q.Prime)
    {ι : Type*} [Fintype ι] {b : ι → ℤ} (hb : ∀ j, b j ≠ 0) :
    ContainsPowModAlmostAllPrimes q (Finset.univ.image b) ↔
      Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range b) := by
  have hcoe : ((Finset.univ.image b : Finset ℤ) : Set ℤ) = Set.range b := by simp
  refine ⟨fun h ↦ hcoe ▸ h.containsPowerResidueAlmostEveryPrime, fun h ↦ ?_⟩
  exact (containsPowModAlmostAllPrimes_image_iff_skalbaSeqCondition hq hb).mpr
    (skalbaSeqCondition_of_containsPowerResidueAlmostEveryPrime_image hq hb h)

/-- Three-way characterization of power-residue sets for a finite set `B : Finset ℤ` of nonzero
integers and a prime exponent `q`: containing a `q`-th power modulo almost every prime, containing
a `q`-th power modulo every prime `p ≠ q` not dividing `∏ b ∈ B, b`, and satisfying
`skalbaCondition q B` are equivalent. -/
theorem skalba_tfae {q : ℕ} (hq : q.Prime) {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    [ContainsPowModAlmostAllPrimes q B,
      ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p,
      skalbaCondition q B].TFAE := by
  have himg : (Finset.univ : Finset B).image (Subtype.val : B → ℤ) = B := by
    ext x
    simp
  have hprod : (∏ j : B, (j : ℤ)) = ∏ b ∈ B, b := Finset.prod_coe_sort B id
  have hcond : skalbaSeqCondition q (Subtype.val : B → ℤ) ↔ skalbaCondition q B := by
    rw [skalbaSeqCondition_iff, skalbaCondition_iff]
  have htfae := skalba_seq_tfae hq (b := (Subtype.val : B → ℤ)) fun j ↦ hB j.1 j.2
  rw [himg, hprod] at htfae
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := (htfae.out 2 3).trans hcond
  tfae_finish

/-- For a prime `q` and a finite set `B : Finset ℤ` of nonzero integers, `B` contains a `q`-th
power modulo almost every prime if and only if `B` contains a `q`-th power modulo every prime
`p ≠ q` not dividing `∏ b ∈ B, b`. -/
theorem containsPowModAlmostAllPrimes_iff_forall_unramified {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    ContainsPowModAlmostAllPrimes q B ↔
      ∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p :=
  (skalba_tfae hq hB).out 1 2

/-- For a prime `q` and a finite set `B : Finset ℤ` of nonzero integers, `B` contains a `q`-th
power modulo almost every prime if and only if `skalbaCondition q B` holds. -/
theorem containsPowModAlmostAllPrimes_iff_skalbaCondition {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    ContainsPowModAlmostAllPrimes q B ↔ skalbaCondition q B :=
  (skalba_tfae hq hB).out 1 3

/-- For a prime `q` and a finite set `B : Finset ℤ` of nonzero integers, `B` contains a `q`-th
power modulo every prime `p ≠ q` not dividing `∏ b ∈ B, b` if and only if
`skalbaCondition q B` holds. -/
theorem forall_unramified_iff_skalbaCondition {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    (∀ p : ℕ, p.Prime → p ≠ q → ¬ (p : ℤ) ∣ ∏ b ∈ B, b → ContainsPowModPrime q B p) ↔
      skalbaCondition q B :=
  (skalba_tfae hq hB).out 2 3

/-- For a prime `q` and a finite set `B : Finset ℤ` of nonzero integers, cofinite prime coverage
(`ContainsPowModAlmostAllPrimes`) is equivalent to relative prime density `1`
(`Nat.ContainsPowerResidueAlmostEveryPrime`). -/
theorem containsPowModAlmostAllPrimes_iff_almostEveryPrime {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    ContainsPowModAlmostAllPrimes q B ↔
      Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ) := by
  have himg : (Finset.univ : Finset B).image (Subtype.val : B → ℤ) = B := by
    ext x
    simp
  have hrange : Set.range (Subtype.val : B → ℤ) = (B : Set ℤ) := Subtype.range_coe
  have hiff := containsPowModAlmostAllPrimes_image_iff_almostEveryPrime hq
    (b := (Subtype.val : B → ℤ)) fun j ↦ hB j.1 j.2
  rwa [himg, hrange] at hiff

/-- For a prime `q` and a finite set `B : Finset ℤ` of nonzero integers, relative prime density
`1` (`Nat.ContainsPowerResidueAlmostEveryPrime`) is equivalent to `skalbaCondition q B`. -/
theorem containsPowerResidueAlmostEveryPrime_iff_skalbaCondition {q : ℕ} (hq : q.Prime)
    {B : Finset ℤ} (hB : ∀ b ∈ B, b ≠ 0) :
    Nat.ContainsPowerResidueAlmostEveryPrime q (B : Set ℤ) ↔ skalbaCondition q B :=
  (containsPowModAlmostAllPrimes_iff_almostEveryPrime hq hB).symm.trans
    (containsPowModAlmostAllPrimes_iff_skalbaCondition hq hB)

end Papers.arxiv_2305_01856
