module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex J. Best, Christopher Birkbeck,
   Riccardo Brasca, Eric Rodriguez Boidi, "Fermat's Last Theorem for regular primes",
   arXiv:2305.08955 (v1), https://arxiv.org/abs/2305.08955v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Papers.arxiv_2305_08955.Units
import PaperLib.NumberTheory.ModularityLifting.KummerExtension
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Kummer's Lemma for Regular Primes (Section 5)

This module formalizes Section 5 (*Future work*, Theorem 4 `\label{thm:Kummers_lemma}`) of Best,
Birkbeck, Brasca, and Rodriguez Boidi, *Fermat's Last Theorem for regular primes (short paper)*
(`arXiv:2305.08955v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08955.pow_prime_sub_one_mem_span_zeta_sub_one_pow`: lifting
  $w^p \equiv 1 \pmod{\zeta - 1}$ to $w^p \equiv 1 \pmod{(\zeta - 1)^p}$.
- `Papers.arxiv_2305_08955.zeta_sub_one_dvd_mapAlgEquiv_sub_self`: every
  $\sigma \in \mathrm{Gal}(K / \mathbb{Q})$ acts trivially modulo $\zeta - 1$ on $\mathcal{O}_K$.
- `Papers.arxiv_2305_08955.unit_pow_sub_one_mem_span_zeta_sub_one_pow`: norm congruence
  $u^{p-1} \equiv 1 \pmod{(\zeta - 1)^p}$ when $u \equiv a \pmod{p}$ for $a \in \mathbb{Z}$.
- `Papers.arxiv_2305_08955.exists_unit_pow_eq_of_sub_one_mem_span_zeta_sub_one_pow`: if $p \ge 5$
  is regular and $u_1 \equiv 1 \pmod{(\zeta - 1)^p}$, then $u_1$ is a $p$-th power in
  $(\mathcal{O}_{\mathbb{Q}(\zeta_p)})^\times$ (using
  `Iwasawa.kummer_adjoinRoot_isAdmissibleModulus_one` and `Iwasawa.unramArtinMap_surjective`).
- `Papers.arxiv_2305_08955.kummers_lemma`: Kummer's lemma for odd regular primes $p \neq 2$.
- `Papers.arxiv_2305_08955.not_kummers_lemma_two` and `not_kummers_lemma_unrestricted`: explicit
  counterexample at the regular prime $p = 2$, witnessing that Theorem 4 requires $p \neq 2$.

## Source correspondence

Citing `main.tex` (`arXiv:2305.08955v1`):

- Section 5, Theorem 4 (`\label{thm:Kummers_lemma}`, lines 239–241):
  `kummers_lemma` (repaired with `hp2 : p ≠ 2`), `not_kummers_lemma_two`, and
  `not_kummers_lemma_unrestricted`.

## Formalization Notes

Theorem 4 (`\label{thm:Kummers_lemma}`, `main.tex:239-241`) reads *"Let $p$ be a regular prime and
let $u \in \mathbb{Z}[\zeta_p]^\times$. If $u \equiv a \bmod p$ for some $a \in \mathbb{Z}$, then
there exists $v \in \mathbb{Z}[\zeta_p]^\times$ such that $u = v^p$"*, without excluding $p = 2$,
although Section 3 proves `p = 2` is regular. At $p = 2$,
$u = -1 \in (\mathcal{O}_{\mathbb{Q}(\zeta_2)})^\times$ satisfies $2 \mid (u - (-1))$ yet is not a
square in $(\mathcal{O}_{\mathbb{Q}(\zeta_2)})^\times$, so the unrestricted statement is false
(`not_kummers_lemma_unrestricted`, witnessed by `not_kummers_lemma_two`). The sharp statement
`kummers_lemma` adds `hp2 : p ≠ 2`.
-/

public section

namespace Papers.arxiv_2305_08955

open Algebra IsCyclotomicExtension NumberField Polynomial
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

/-! ### 1. Lifting Congruences Modulo $\pi$ to Modulo $\pi^p$ and Norm Congruence -/

/-- If $p \ge 3$ is an odd prime, $K / \mathbb{Q}$ is a $\{p\}$-cyclotomic extension with primitive
$p$-th root of unity $\zeta \in K$, and $w \in \mathcal{O}_K$ satisfies
$w^p \equiv 1 \pmod{\zeta - 1}$, then $w^p \equiv 1 \pmod{(\zeta - 1)^p}$. -/
theorem pow_prime_sub_one_mem_span_zeta_sub_one_pow {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {w : 𝓞 K}
    (hw : w ^ p - 1 ∈ Ideal.span {hζ.toInteger - 1}) :
    w ^ p - 1 ∈ Ideal.span {(hζ.toInteger - 1) ^ p} := by
  let π : 𝓞 K := hζ.toInteger - 1
  have hp_mem : (p : 𝓞 K) ∈ Ideal.span {π ^ (p - 1)} := by
    rw [Ideal.mem_span_singleton]
    exact (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).dvd
  have hπ_dvd_p : π ∣ (p : 𝓞 K) := by
    rw [Ideal.mem_span_singleton] at hp_mem
    exact dvd_trans (dvd_pow_self π (by omega)) hp_mem
  have hπ_dvd_wsub : π ∣ w - 1 := by
    have hpow : π ∣ (w - 1) ^ p := by
      have hexp : (w - 1) ^ p - (w ^ p - 1) =
          ∑ j ∈ Finset.Ico 1 p,
            (-1 : 𝓞 K) ^ (p - j) * ((p.choose j : ℕ) : 𝓞 K) * w ^ j := by
        have hneg1 : (-1 : 𝓞 K) ^ p = -1 := (hp.out.odd_of_ne_two (by omega)).neg_one_pow
        have hsub_eq : (w - 1) ^ p = (w + (-1 : 𝓞 K)) ^ p := by ring
        rw [hsub_eq]
        have hbin2 := add_pow w (-1 : 𝓞 K) p
        rw [Finset.sum_range_succ] at hbin2
        have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
        rw [← Finset.add_sum_erase _ _ h0mem] at hbin2
        have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [herase] at hbin2
        simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, tsub_self,
          Nat.choose_zero_right, one_mul, tsub_zero, hneg1] at hbin2
        have hterm : ∑ j ∈ Finset.Ico 1 p,
            w ^ j * (-1 : 𝓞 K) ^ (p - j) * (p.choose j : 𝓞 K) =
            ∑ j ∈ Finset.Ico 1 p,
              (-1 : 𝓞 K) ^ (p - j) * (p.choose j : 𝓞 K) * w ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hterm] at hbin2
        linear_combination hbin2
      have hdvd_sum : π ∣ (w - 1) ^ p - (w ^ p - 1) := by
        rw [hexp]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjp : j < p := (Finset.mem_Ico.mp hj).2
        have hp_cho : (p : 𝓞 K) ∣ (p.choose j : 𝓞 K) :=
          Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hjp)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hπ_dvd_p hp_cho) _) _
      have hw_dvd : π ∣ w ^ p - 1 := Ideal.mem_span_singleton.mp hw
      have hsum := dvd_add hdvd_sum hw_dvd
      simpa using hsum
    exact hζ.zeta_sub_one_prime'.dvd_of_dvd_pow hpow
  obtain ⟨z, hz⟩ := hπ_dvd_wsub
  have hw_eq : w = π * z + 1 := by linear_combination hz
  rw [Ideal.mem_span_singleton, hw_eq, add_pow, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, tsub_zero]
  rw [add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hj_lt : j < p := Finset.mem_range.mp hj
  rcases eq_or_ne (j + 1) p with hjp | hjp
  · rw [hjp, mul_pow, Nat.choose_self, Nat.cast_one, mul_one]
    exact dvd_mul_right _ _
  · have hp_cho : (p : 𝓞 K) ∣ (p.choose (j + 1) : 𝓞 K) :=
      Nat.cast_dvd_cast (hp.out.dvd_choose_self (Nat.succ_ne_zero j) (by omega))
    have hπ_cho : π ^ (p - 1) ∣ (p.choose (j + 1) : 𝓞 K) :=
      dvd_trans (Ideal.mem_span_singleton.mp hp_mem) hp_cho
    have hπ_pow : π ∣ (π * z) ^ (j + 1) := by
      rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _
    have hmul : π ^ p ∣ (π * z) ^ (j + 1) * (p.choose (j + 1) : 𝓞 K) := by
      have h1 := mul_dvd_mul hπ_pow hπ_cho
      rwa [← pow_succ', Nat.sub_add_cancel hp.out.pos] at h1
    simpa using hmul

/-- Every Galois automorphism $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ acts trivially modulo
$\pi = \zeta - 1$ on $\mathcal{O}_K = \mathbb{Z}[\zeta_p]$. -/
theorem zeta_sub_one_dvd_mapAlgEquiv_sub_self (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (σ : Gal(K/ℚ)) (y : 𝓞 K) :
    hζ.toInteger - 1 ∣ RingOfIntegers.mapAlgEquiv σ y - y := by
  set η : 𝓞 K := hζ.toInteger
  set π : 𝓞 K := η - 1
  set σO := RingOfIntegers.mapAlgEquiv σ
  have hmem : y ∈ Algebra.adjoin ℤ ({η} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]
    trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ rfl
    have hpow : (σ ζ) ^ p = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow
    have hση : σO η = η ^ k := by
      apply RingOfIntegers.coe_injective
      change σ ζ = (η : K) ^ k
      exact hk.symm
    rw [hση]
    have h1 : π ∣ η ^ k - 1 := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow η 1 k
    have h2 : η ^ k - η = (η ^ k - 1) - π := by dsimp [π]; ring
    rw [h2]
    exact dvd_sub h1 dvd_rfl
  · intro r
    simp
  · intro x₁ x₂ _ _ hx₁ hx₂
    have heq : σO (x₁ + x₂) - (x₁ + x₂) = (σO x₁ - x₁) + (σO x₂ - x₂) := by
      rw [map_add]; ring
    rw [heq]
    exact dvd_add hx₁ hx₂
  · intro x₁ x₂ _ _ hx₁ hx₂
    have heq : σO (x₁ * x₂) - x₁ * x₂ = (σO x₁ - x₁) * σO x₂ + x₁ * (σO x₂ - x₂) := by
      rw [map_mul]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hx₁ _) (dvd_mul_of_dvd_right hx₂ _)

private lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 = 0) (n : ℕ) :
    (1 + w) ^ n = 1 + (n : R) * w := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
      calc (1 + (m : R) * w) * (1 + w)
          = 1 + ((m : R) + 1) * w + (m : R) * w ^ 2 := by ring
        _ = 1 + ((m : R) + 1) * w := by rw [hw, mul_zero, add_zero]

/-- **Norm congruence lemma for Kummer's lemma**: if $p \neq 2$ is an odd prime, $K / \mathbb{Q}$ is
a $\{p\}$-cyclotomic extension with primitive $p$-th root of unity $\zeta \in K$, and
$u \in (\mathcal{O}_K)^\times$ is congruent modulo $p$ to a rational integer $a \in \mathbb{Z}$,
then $u^{p-1} \equiv 1 \pmod{(\zeta - 1)^p}$. -/
theorem unit_pow_sub_one_mem_span_zeta_sub_one_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {u : (𝓞 K)ˣ}
    (hcong : ∃ a : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - (a : 𝓞 K)) :
    (((u ^ (p - 1) : (𝓞 K)ˣ) : 𝓞 K)) - 1 ∈ Ideal.span {(hζ.toInteger - 1) ^ p} := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  set π : 𝓞 K := hζ.toInteger - 1
  set u₁ : (𝓞 K)ˣ := u ^ (p - 1)
  obtain ⟨a, ha_dvd⟩ := hcong
  -- Step 1: `p ∤ a`, so `p ∣ a^(p - 1) - 1` by Fermat's Little Theorem, hence `p ∣ u₁ - 1`.
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hdvd
    have hp_dvd_a : (p : 𝓞 K) ∣ (a : 𝓞 K) := by
      obtain ⟨k, rfl⟩ := hdvd
      exact ⟨(k : 𝓞 K), by push_cast; rfl⟩
    have hp_dvd_u : (p : 𝓞 K) ∣ (u : 𝓞 K) := by
      have heq : (u : 𝓞 K) = ((u : 𝓞 K) - (a : 𝓞 K)) + (a : 𝓞 K) := by ring
      rw [heq]
      exact dvd_add ha_dvd hp_dvd_a
    have hp_unit : IsUnit (p : 𝓞 K) := isUnit_of_dvd_unit hp_dvd_u u.isUnit
    exact hζ.zeta_sub_one_prime'.not_isUnit
      (isUnit_of_dvd_unit hζ.toInteger_sub_one_dvd_prime' hp_unit)
  have hp_dvd_ap : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha_ne0 : (a : ZMod p) ≠ 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mpr hpa
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one ha_ne0, sub_self]
  have hp_dvd_u1 : (p : 𝓞 K) ∣ (u₁ : 𝓞 K) - 1 := by
    have h1 : (p : 𝓞 K) ∣ (u : 𝓞 K) ^ (p - 1) - (a : 𝓞 K) ^ (p - 1) :=
      dvd_trans ha_dvd (sub_dvd_pow_sub_pow (u : 𝓞 K) (a : 𝓞 K) (p - 1))
    have h2 : (p : 𝓞 K) ∣ (a : 𝓞 K) ^ (p - 1) - 1 := by
      obtain ⟨k, hk⟩ := hp_dvd_ap
      refine ⟨(k : 𝓞 K), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → 𝓞 K) hk
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_mul, Int.cast_natCast]
        using hcast
    have hsum := dvd_add h1 h2
    have heq :
        ((u : 𝓞 K) ^ (p - 1) - (a : 𝓞 K) ^ (p - 1)) + ((a : 𝓞 K) ^ (p - 1) - 1) =
          (u₁ : 𝓞 K) - 1 := by
      change ((u : 𝓞 K) ^ (p - 1) - (a : 𝓞 K) ^ (p - 1)) + ((a : 𝓞 K) ^ (p - 1) - 1) =
        (((u ^ (p - 1) : (𝓞 K)ˣ) : 𝓞 K)) - 1
      rw [Units.val_pow_eq_pow_val]
      ring
    rwa [heq] at hsum
  obtain ⟨z, hz⟩ := hp_dvd_u1
  have hu1_eq : (u₁ : 𝓞 K) = 1 + (p : 𝓞 K) * z := by linear_combination hz
  -- Step 2: `π^(p - 1) ∣ p` and `π^p ∣ p^2`.
  have hπ_dvd_p : π ^ (p - 1) ∣ (p : 𝓞 K) :=
    (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).dvd
  have hπp_dvd_psq : π ^ p ∣ (p : 𝓞 K) ^ 2 := by
    have h1 : (π ^ (p - 1)) ^ 2 ∣ (p : 𝓞 K) ^ 2 := pow_dvd_pow_of_dvd hπ_dvd_p 2
    rw [← pow_mul] at h1
    exact dvd_trans (pow_dvd_pow π (by omega : p ≤ (p - 1) * 2)) h1
  -- Step 3: For every `σ ∈ Gal(K/ℚ)`, `π^p ∣ σ(u₁) - u₁`.
  have hσ_u1 (σ : Gal(K/ℚ)) :
      π ^ p ∣ RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K) - (u₁ : 𝓞 K) := by
    have hdiff :
        RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K) - (u₁ : 𝓞 K) =
          (p : 𝓞 K) * (RingOfIntegers.mapAlgEquiv σ z - z) := by
      rw [hu1_eq, map_add, map_one, map_mul, map_natCast]
      ring
    rw [hdiff]
    have hmul := mul_dvd_mul hπ_dvd_p (zeta_sub_one_dvd_mapAlgEquiv_sub_self p K hζ σ z)
    rwa [← pow_succ, Nat.sub_add_cancel hp.out.pos] at hmul
  -- Step 4: The product of Galois conjugates of `u₁ = u^(p - 1)` in `𝓞 K` equals `1`.
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let N : ℤˣ := Units.map (Algebra.intNorm ℤ (𝓞 K)) u
  have hN_sq : (N : ℤ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or N with h1 | h1 <;> simp [h1]
  have hN_pow : (N : ℤ) ^ (p - 1) = 1 := by
    obtain ⟨m, hm⟩ : Even (p - 1) := hp.out.even_sub_one hp2
    rw [hm, ← two_mul, pow_mul, hN_sq, one_pow]
  have hnorm_u1 : Algebra.intNorm ℤ (𝓞 K) (u₁ : 𝓞 K) = 1 := by
    change Algebra.intNorm ℤ (𝓞 K) (((u ^ (p - 1) : (𝓞 K)ˣ) : 𝓞 K)) = 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hN_pow
  have hprod_u1 : ∏ σ : Gal(K/ℚ), RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K) = 1 := by
    apply RingOfIntegers.coe_injective
    rw [map_prod, map_one]
    change (∏ σ : Gal(K/ℚ), σ ((u₁ : 𝓞 K) : K)) = 1
    rw [← Algebra.norm_eq_prod_automorphisms ℚ ((u₁ : 𝓞 K) : K),
      ← Algebra.algebraMap_intNorm (A := ℤ) (K := ℚ) (L := K) (B := 𝓞 K) (u₁ : 𝓞 K),
      hnorm_u1, map_one, map_one]
  -- Step 5: Compute in the quotient `𝓞 K ⧸ Ideal.span {π^p}`.
  set I : Ideal (𝓞 K) := Ideal.span {π ^ p}
  let mk : 𝓞 K →+* 𝓞 K ⧸ I := Ideal.Quotient.mk I
  have hmk_σ (σ : Gal(K/ℚ)) : mk (RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K)) = mk (u₁ : 𝓞 K) := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hσ_u1 σ
  have hcard_gal : Fintype.card Gal(K/ℚ) = p - 1 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
  have hmk_pow : (mk (u₁ : 𝓞 K)) ^ (p - 1) = 1 := by
    have h1 : mk (∏ σ : Gal(K/ℚ), RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K)) = 1 := by
      rw [hprod_u1, map_one]
    rw [map_prod] at h1
    have h2 : (∏ σ : Gal(K/ℚ), mk (RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K))) =
        (mk (u₁ : 𝓞 K)) ^ (p - 1) := by
      calc (∏ σ : Gal(K/ℚ), mk (RingOfIntegers.mapAlgEquiv σ (u₁ : 𝓞 K)))
          = ∏ _σ : Gal(K/ℚ), mk (u₁ : 𝓞 K) := Finset.prod_congr rfl fun σ _ ↦ hmk_σ σ
        _ = (mk (u₁ : 𝓞 K)) ^ Fintype.card Gal(K/ℚ) := by
            rw [Finset.prod_const, Finset.card_univ]
        _ = (mk (u₁ : 𝓞 K)) ^ (p - 1) := by rw [hcard_gal]
    exact h2.symm.trans h1
  have hmk_pz_sq : (mk ((p : 𝓞 K) * z)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, mul_pow]
    exact dvd_mul_of_dvd_left hπp_dvd_psq (z ^ 2)
  have hmk_expand :
      (mk (u₁ : 𝓞 K)) ^ (p - 1) = 1 + ((p - 1 : ℕ) : 𝓞 K ⧸ I) * mk ((p : 𝓞 K) * z) := by
    rw [hu1_eq, map_add, map_one]
    exact one_add_pow_of_sq_eq_zero hmk_pz_sq (p - 1)
  have hmk_pm1_mul : mk (((p - 1 : ℕ) : 𝓞 K) * ((p : 𝓞 K) * z)) = 0 := by
    rw [map_mul, map_natCast]
    linear_combination hmk_expand.symm.trans hmk_pow
  have hπp_dvd_pm1 : π ^ p ∣ ((p - 1 : ℕ) : 𝓞 K) * ((p : 𝓞 K) * z) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk_pm1_mul)
  -- Step 6: Since `Coprime (p - 1) p` and `π^p ∣ p^2 * z`, deduce `π^p ∣ p * z = u₁ - 1`.
  have hcop : Nat.Coprime (p - 1) p :=
    ((Nat.coprime_self_sub_right hp.out.pos).mpr (Nat.coprime_one_right p)).symm
  have hbez := Nat.gcd_eq_gcd_ab (p - 1) p
  rw [hcop.gcd_eq_one] at hbez
  have hbez_OK :
      (1 : 𝓞 K) =
        ((p - 1 : ℕ) : 𝓞 K) * (Nat.gcdA (p - 1) p : 𝓞 K) +
          (p : 𝓞 K) * (Nat.gcdB (p - 1) p : 𝓞 K) := by
    have hcast := congrArg (Int.cast : ℤ → 𝓞 K) hbez
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_one]
      using hcast
  rw [Ideal.mem_span_singleton, hz]
  have hcomb :
      (p : 𝓞 K) * z =
        (Nat.gcdA (p - 1) p : 𝓞 K) * (((p - 1 : ℕ) : 𝓞 K) * ((p : 𝓞 K) * z)) +
          (Nat.gcdB (p - 1) p : 𝓞 K) * z * (p : 𝓞 K) ^ 2 := by
    calc (p : 𝓞 K) * z = 1 * ((p : 𝓞 K) * z) := (one_mul _).symm
      _ = (((p - 1 : ℕ) : 𝓞 K) * (Nat.gcdA (p - 1) p : 𝓞 K) +
            (p : 𝓞 K) * (Nat.gcdB (p - 1) p : 𝓞 K)) * ((p : 𝓞 K) * z) := by
          rw [← hbez_OK]
      _ = (Nat.gcdA (p - 1) p : 𝓞 K) * (((p - 1 : ℕ) : 𝓞 K) * ((p : 𝓞 K) * z)) +
            (Nat.gcdB (p - 1) p : 𝓞 K) * z * (p : 𝓞 K) ^ 2 := by ring
  rw [hcomb]
  exact dvd_add (dvd_mul_of_dvd_right hπp_dvd_pm1 _) (dvd_mul_of_dvd_right hπp_dvd_psq _)

/-! ### 2. Unramified Kummer Extensions and Artin Reciprocity -/

private lemma adjoin_adjoinRoot_root_eq_top {K : Type*} [Field K] (f : K[X])
    [Fact (Irreducible f)] :
    IntermediateField.adjoin K {AdjoinRoot.root f} = ⊤ := by
  rw [_root_.eq_top_iff]
  intro y _
  have hmk (P : K[X]) : AdjoinRoot.mk f P ∈ IntermediateField.adjoin K {AdjoinRoot.root f} := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_
        (pow_mem (IntermediateField.mem_adjoin_simple_self K (AdjoinRoot.root f)) n)
      change algebraMap K (AdjoinRoot f) a ∈ IntermediateField.adjoin K {AdjoinRoot.root f}
      exact IntermediateField.algebraMap_mem _ a
  induction y using AdjoinRoot.induction_on with | ih P => exact hmk P

/-- If $p \ge 5$ is a regular prime, $\zeta \in \mathbb{Q}(\zeta_p)$ is a primitive $p$-th root
of unity, and $u_1 \in (\mathcal{O}_{\mathbb{Q}(\zeta_p)})^\times$ satisfies
$u_1 \equiv 1 \pmod{(\zeta - 1)^p}$, then $u_1$ is a $p$-th power in
$(\mathcal{O}_{\mathbb{Q}(\zeta_p)})^\times$. -/
theorem exists_unit_pow_eq_of_sub_one_mem_span_zeta_sub_one_pow {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hreg : IsRegularPrime p)
    {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p)
    (u₁ : (𝓞 (CyclotomicField p ℚ))ˣ)
    (hcongr : (u₁ : 𝓞 (CyclotomicField p ℚ)) - 1 ∈ Ideal.span {(hζ.toInteger - 1) ^ p}) :
    ∃ w : (𝓞 (CyclotomicField p ℚ))ˣ, w ^ p = u₁ := by
  let K := CyclotomicField p ℚ
  have : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ₀ := IsCyclotomicExtension.zeta_spec p ℚ K
  have hcongr₀ : (u₁ : 𝓞 K) - 1 ∈ Ideal.span {(hζ₀.toInteger - 1) ^ p} := by
    have hpow_eq1 : hζ₀.toInteger ^ p = 1 := hζ₀.toInteger_isPrimitiveRoot.pow_eq_one
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one hpow_eq1
    have hk_ne0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk_eq
      exact hζ₀.toInteger_isPrimitiveRoot.ne_one (by omega) hk_eq.symm
    have hcop : k.Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne0) hk_lt)).symm
    have hassoc : Associated (hζ.toInteger - 1) (hζ₀.toInteger - 1) := by
      rw [← hk_eq]
      exact hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime hcop
    obtain ⟨e, he⟩ := hassoc
    have hassoc_p : Associated ((hζ.toInteger - 1) ^ p) ((hζ₀.toInteger - 1) ^ p) :=
      ⟨e ^ p, by rw [Units.val_pow_eq_pow_val, ← mul_pow, he]⟩
    have hspan : Ideal.span {(hζ.toInteger - 1) ^ p} = Ideal.span {(hζ₀.toInteger - 1) ^ p} :=
      Ideal.span_singleton_eq_span_singleton.mpr hassoc_p
    exact hspan ▸ hcongr
  -- Step 1: Show `((u₁ : 𝓞 K) : K)` is a `p`-th power in `K` via unramified Artin reciprocity.
  have hex_K : ∃ y : K, y ^ p = ((u₁ : 𝓞 K) : K) := by
    by_contra! hnotpow
    let f : K[X] := X ^ p - C ((u₁ : 𝓞 K) : K)
    have hirr : Irreducible f :=
      Iwasawa.irreducible_X_pow_sub_C_cyclotomic ((u₁ : 𝓞 K) : K) hnotpow
    have : Fact (Irreducible f) := ⟨hirr⟩
    let L := AdjoinRoot f
    let _ : Module.Finite K L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
    have : NumberField L := NumberField.of_module_finite K L
    let s : L := AdjoinRoot.root f
    have hs_pow : s ^ p = algebraMap K L ((u₁ : 𝓞 K) : K) := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of f) s f = 0 := AdjoinRoot.eval₂_root f
      have heval : Polynomial.eval₂ (AdjoinRoot.of f) s f =
          s ^ p - AdjoinRoot.of f ((u₁ : 𝓞 K) : K) := by
        simp [f]
      exact sub_eq_zero.mp (heval.symm.trans h0)
    have hgen : IntermediateField.adjoin K {s} = ⊤ := adjoin_adjoinRoot_root_eq_top f
    have : IsGalois K L := isGalois_of_pow_eq_of_adjoin_eq_top hζ₀ hs_pow hgen
    have : IsCyclic Gal(L/K) := isCyclic_of_pow_eq_of_adjoin_eq_top hζ₀ hs_pow hgen
    let _ : IsAbelianGalois K L := { is_comm := inferInstance }
    have hadm : IsAdmissibleModulus K L (Modulus.one K) :=
      Iwasawa.kummer_adjoinRoot_isAdmissibleModulus_one hp5 u₁ hcongr₀
    let artin : ClassGroup (𝓞 K) →* Gal(L/K) := Iwasawa.unramArtinMap hadm
    have hartin_surj : Function.Surjective artin := Iwasawa.unramArtinMap_surjective hadm
    obtain ⟨g₀, hg₀_gen, -⟩ := exists_forall_mem_zpowers_apply_eq hζ₀ hs_pow hgen
    have hfin : Module.finrank K L = p := by
      have h1 : Module.finrank K L = f.natDegree := by
        simpa [L] using (AdjoinRoot.powerBasis hirr.ne_zero).finrank
      rw [h1, Polynomial.natDegree_X_pow_sub_C]
    have hg₀_ord : orderOf g₀ = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₀_gen, IsGalois.card_aut_eq_finrank, hfin]
    obtain ⟨c, hc⟩ := hartin_surj g₀
    have hp_dvd_ord : p ∣ orderOf c := by
      have hdiv : orderOf (artin c) ∣ orderOf c := orderOf_map_dvd artin c
      rwa [hc, hg₀_ord] at hdiv
    have hp_dvd_card : p ∣ Fintype.card (ClassGroup (𝓞 K)) :=
      dvd_trans hp_dvd_ord orderOf_dvd_card
    exact hp.out.coprime_iff_not_dvd.mp
      ((isRegularPrime_iff_coprime_card_classGroup p).mp hreg) hp_dvd_card
  -- Step 2: Since `y^p = u₁ ∈ (𝓞 K)ˣ`, `y ∈ 𝓞 K` and `y` is a unit of `𝓞 K`.
  obtain ⟨y, hy⟩ := hex_K
  have hy_int : IsIntegral ℤ y :=
    IsIntegral.of_pow hp.out.pos (hy.symm ▸ (u₁ : 𝓞 K).2)
  let yO : 𝓞 K := ⟨y, hy_int⟩
  have hyO_pow : yO ^ p = (u₁ : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    exact hy
  have hyO_unit : IsUnit yO :=
    isUnit_of_dvd_unit (hyO_pow ▸ dvd_pow_self yO hp.out.ne_zero) u₁.isUnit
  refine ⟨hyO_unit.unit, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hyO_pow]

/-! ### 3. Kummer's Lemma and Sharpness at $p = 2$ -/

/-- **Kummer's lemma for odd regular primes**: let $p \neq 2$ be a regular odd prime, let
$K / \mathbb{Q}$ be a $\{p\}$-cyclotomic extension with primitive $p$-th root of unity
$\zeta \in K$, and let $u \in (\mathcal{O}_K)^\times$ be a unit congruent to a rational integer
modulo $p$. Then $u = v^p$ for some unit $v \in (\mathcal{O}_K)^\times$. -/
theorem kummers_lemma {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hreg : IsRegularPrime p)
    {u : (𝓞 K)ˣ} (hcong : ∃ a : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - (a : 𝓞 K)) :
    ∃ v : (𝓞 K)ˣ, u = v ^ p := by
  rcases eq_or_ne p 3 with rfl | hp3
  · -- Case `p = 3`: apply `IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent`.
    have hcong' : ∃ n : ℤ, (hζ.toInteger - 1) ^ 2 ∣ (u : 𝓞 K) - (n : 𝓞 K) := by
      obtain ⟨a, ha⟩ := hcong
      refine ⟨a, dvd_trans ?_ ha⟩
      simpa using (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 3 hζ).dvd
    rcases IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent hζ u hcong'
      with rfl | rfl
    · exact ⟨1, by simp⟩
    · refine ⟨-1, ?_⟩
      ext
      simp
      ring
  · -- Case `p ≥ 5`: transfer to `CyclotomicField p ℚ`, apply
    -- `unit_pow_sub_one_mem_span_zeta_sub_one_pow` and
    -- `exists_unit_pow_eq_of_sub_one_mem_span_zeta_sub_one_pow`.
    have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      by_contra hlt5
      have h4 : p = 4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hp.out)
    let K₀ := CyclotomicField p ℚ
    have : IsCyclotomicExtension {p} ℚ K₀ := CyclotomicField.isCyclotomicExtension p ℚ
    let φ : K ≃ₐ[ℚ] K₀ := cyclotomicExtension_algEquiv {p} ℚ K K₀
    let φO : 𝓞 K ≃+* 𝓞 K₀ := (RingOfIntegers.mapAlgEquiv φ).toRingEquiv
    let u₀ : (𝓞 K₀)ˣ := Units.map φO.toRingHom.toMonoidHom u
    have hcong₀ : ∃ a : ℤ, (p : 𝓞 K₀) ∣ (u₀ : 𝓞 K₀) - (a : 𝓞 K₀) := by
      obtain ⟨a, k, hk⟩ := hcong
      refine ⟨a, φO k, ?_⟩
      have hmap := congrArg φO hk
      change φO (u : 𝓞 K) - (a : 𝓞 K₀) = (p : 𝓞 K₀) * φO k
      simpa only [map_sub, map_intCast, map_mul, map_natCast] using hmap
    let hζ₀ := IsCyclotomicExtension.zeta_spec p ℚ K₀
    have hcongr_u1 :
        (((u₀ ^ (p - 1) : (𝓞 K₀)ˣ) : 𝓞 K₀)) - 1 ∈
          Ideal.span {(hζ₀.toInteger - 1) ^ p} :=
      unit_pow_sub_one_mem_span_zeta_sub_one_pow hp2 hζ₀ hcong₀
    obtain ⟨w₀, hw₀⟩ :=
      exists_unit_pow_eq_of_sub_one_mem_span_zeta_sub_one_pow hp5 hreg hζ₀
        (u₀ ^ (p - 1)) hcongr_u1
    let w : (𝓞 K)ˣ := Units.map φO.symm.toRingHom.toMonoidHom w₀
    have hwp : w ^ p = u ^ (p - 1) := by
      apply Units.ext
      apply φO.injective
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow]
      have hw_val : φO (w : 𝓞 K) = (w₀ : 𝓞 K₀) := φO.apply_symm_apply (w₀ : 𝓞 K₀)
      rw [hw_val]
      exact congrArg Units.val hw₀
    refine ⟨u * w⁻¹, ?_⟩
    calc u = u ^ (p - 1) * u * (u ^ (p - 1))⁻¹ := by group
      _ = u ^ (p - 1 + 1) * (w ^ p)⁻¹ := by rw [pow_succ, hwp]
      _ = u ^ p * (w⁻¹) ^ p := by rw [Nat.sub_add_cancel hp.out.pos, inv_pow]
      _ = (u * w⁻¹) ^ p := (mul_pow u w⁻¹ p).symm

/-- Sharpness of the hypothesis $p \neq 2$ in `kummers_lemma`: $p = 2$ is regular, yet the unit
$u = -1 \in (\mathcal{O}_{\mathbb{Q}(\zeta_2)})^\times$ is congruent to $-1 \in \mathbb{Z}$ modulo
$2$ while failing to be a square in $(\mathcal{O}_{\mathbb{Q}(\zeta_2)})^\times$. -/
theorem not_kummers_lemma_two :
    IsRegularPrime 2 ∧
    let K := CyclotomicField 2 ℚ
    ∃ u : (𝓞 K)ˣ,
      (∃ a : ℤ, (2 : 𝓞 K) ∣ (u : 𝓞 K) - (a : 𝓞 K)) ∧
      ¬ ∃ v : (𝓞 K)ˣ, u = v ^ 2 := by
  refine ⟨isRegularPrime_two, ?_⟩
  intro K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {2} ℚ K := CyclotomicField.isCyclotomicExtension 2 ℚ
  refine ⟨-1, ⟨-1, 0, by simp⟩, ?_⟩
  rintro ⟨v, hv⟩
  have hfin : Module.finrank ℚ K = 1 := by
    rw [IsCyclotomicExtension.Rat.finrank 2 K, Nat.totient_two]
  have hrange : LinearMap.range (Algebra.linearMap ℚ K) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (algebraMap ℚ K).injective,
      Module.finrank_self, hfin]
  have hsurj : Function.Surjective (algebraMap ℚ K) :=
    LinearMap.range_eq_top.mp hrange
  obtain ⟨q, hq⟩ := hsurj ((v : 𝓞 K) : K)
  have hq_sq : q ^ 2 = -1 := by
    apply (algebraMap ℚ K).injective
    rw [map_pow, hq, map_neg, map_one]
    have hv_val : (-1 : 𝓞 K) = (v : 𝓞 K) ^ 2 := by
      simpa only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
        using congrArg Units.val hv
    exact (congrArg (algebraMap (𝓞 K) K) hv_val).symm
  have hnonneg : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
  linarith

/-- Disproof of the unrestricted formulation of Kummer's lemma obtained by omitting the hypothesis
$p \neq 2$: there exist a regular prime $p$ (namely $p = 2$), a $\{p\}$-cyclotomic extension
$K / \mathbb{Q}$, a primitive $p$-th root of unity $\zeta \in K$, and a unit
$u \in (\mathcal{O}_K)^\times$ congruent to a rational integer modulo $p$ that is not a $p$-th
power in $(\mathcal{O}_K)^\times$. -/
theorem not_kummers_lemma_unrestricted :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
      [IsCyclotomicExtension {p} ℚ K] (ζ : K), IsPrimitiveRoot ζ p →
      IsRegularPrime p →
      ∀ u : (𝓞 K)ˣ, (∃ a : ℤ, (p : 𝓞 K) ∣ (u : 𝓞 K) - (a : 𝓞 K)) →
      ∃ v : (𝓞 K)ˣ, u = v ^ p := by
  intro h
  obtain ⟨hreg2, u, hcong, hnot⟩ := not_kummers_lemma_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
    CyclotomicField.isCyclotomicExtension 2 ℚ
  exact hnot (h 2 (CyclotomicField 2 ℚ)
    (IsCyclotomicExtension.zeta 2 ℚ (CyclotomicField 2 ℚ))
    (IsCyclotomicExtension.zeta_spec 2 ℚ (CyclotomicField 2 ℚ))
    hreg2 u hcong)

end Papers.arxiv_2305_08955
