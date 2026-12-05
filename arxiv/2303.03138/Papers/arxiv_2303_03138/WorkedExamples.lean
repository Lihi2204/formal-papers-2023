module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2303_03138.Corollaries
public import Papers.arxiv_2303_03138.MainTheorems
public import Papers.arxiv_2303_03138.Quadrinomial
import PaperLib.NumberTheory.NewtonPolygon.DumasIrreducibility
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Monogenic

/-!
# Worked Examples and Irreducibility Criteria (Section 4)

This file formalizes Section 4 (Examples 4.1 and 4.2) of Jakhar, Kaur, and Kumar
(`arXiv:2303.03138`), together with Eisenstein and Dumas irreducibility criteria for
quadrinomials on canonical `quadrinomialRootField` and `quadrinomialPrimitiveElement` carriers.

## Main results

* `Papers.«arxiv-2303.03138».irreducible_quadrinomial_of_eisenstein`: Eisenstein irreducibility
  criterion for `quadrinomial a b c n` (`n ≥ 3`).
* `Papers.«arxiv-2303.03138».irreducible_example2_of_nat_coprime`: Dumas irreducibility criterion
  via Newton polygons for `x^n + c(x^2 + 2x + 1)` (`n ≥ 3`) when `gcd(v_p(c), n) = 1`.
* `Papers.«arxiv-2303.03138».example1_discr`, `example1_not_dvd_index_of_dvd`,
  `example1_adjoin_eq_top_iff`, `example1_c2`, `example1_c5`, `example1_c7`: Section 4 Example 4.1
  for `x^7 + c(x^2 + 2x + 1)`.
* `Papers.«arxiv-2303.03138».example2_discr`, `example2_adjoin_eq_top_iff`,
  `example2_n5_adjoin_eq_top_iff`, `example2_n5_concrete`: Section 4 Example 4.2 (repaired) for
  `x^n + c(x^2 + 2x + 1)` with `c ≡ 1 (mod 4)`.

## Formalization notes

* Example 4.2 repairs the discriminant sign for even `n` and adds `p ≠ 2` to the `p ∤ c`
  criterion; literal printed versions are refuted in `ErrataCounterexamples.lean`.
-/

public section

open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2303_03138

/-! ### Irreducibility and prime-power index helpers -/

private theorem coeff_quadrinomial (a b c : ℤ) {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (quadrinomial a b c n).coeff j =
      if j = n then 1
      else if j = 2 then a
      else if j = 1 then b
      else if j = 0 then c
      else 0 := by
  simp only [quadrinomial_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases j with _ | _ | _ | j
  · simp [show (0 : ℕ) ≠ n by omega]
  · simp [show (1 : ℕ) ≠ n by omega]
  · simp [show (2 : ℕ) ≠ n by omega]
  · simp [show j + 3 ≠ 2 by omega]

/-- Eisenstein irreducibility criterion over `ℚ` for `quadrinomial a b c n` (`n ≥ 3`): if a prime
`p` divides `a`, `b`, and `c`, and `p^2 ∤ c`, then `quadrinomial a b c n` is irreducible over
`ℚ`. -/
theorem irreducible_quadrinomial_of_eisenstein {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    {p : ℕ} (hp : p.Prime) (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hpc : (p : ℤ) ∣ c)
    (hpc2 : ¬ (p : ℤ) ^ 2 ∣ c) :
    Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)) := by
  have hmon : (quadrinomial a b c n).Monic := monic_quadrinomial a b c hn
  have hmap_eq : (quadrinomial a b c n).map (algebraMap ℤ ℚ) =
      (quadrinomial a b c n).map (Int.castRingHom ℚ) := rfl
  rw [hmap_eq, ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have heis : (quadrinomial a b c n).IsEisensteinAt P := by
    refine hmon.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top ?_ ?_
    · intro k hk
      rw [natDegree_quadrinomial a b c hn] at hk
      rw [Ideal.mem_span_singleton, coeff_quadrinomial a b c hn k,
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      split_ifs
      · exact hpa
      · exact hpb
      · exact hpc
      · exact dvd_zero _
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_quadrinomial a b c hn 0]
      simp [show (0 : ℕ) ≠ n by omega, hpc2]
  refine heis.irreducible hP_prime hmon.isPrimitive ?_
  rw [natDegree_quadrinomial a b c hn]
  omega

/-- **Section 4, Example 4.2, Footnote 1 (Dumas irreducibility criterion)**: if `p` is a prime
dividing `c` such that `gcd(v_p(c), n) = 1` (`n ≥ 3`), then `x^n + c(x^2 + 2x + 1)` is
irreducible over `ℚ`. -/
theorem irreducible_example2_of_nat_coprime {c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    {p : ℕ} (hp : p.Prime) (hpc : (p : ℤ) ∣ c)
    (hcop : Nat.Coprime (padicValNat p c.natAbs) n) :
    Irreducible ((quadrinomial c (2 * c) c n).map (algebraMap ℤ ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    have hk0 : padicValNat p (0 : ℤ).natAbs = 0 := by simp [Nat.padicValNat_def]
    rw [hk0, Nat.coprime_zero_left] at hcop
    omega
  have hf_deg : (quadrinomial c (2 * c) c n).natDegree = n :=
    natDegree_quadrinomial c (2 * c) c hn
  have hf_c0 : (quadrinomial c (2 * c) c n).coeff 0 = c := by
    rw [coeff_quadrinomial c (2 * c) c hn 0]
    simp [show (0 : ℕ) ≠ n by omega]
  refine Polynomial.irreducible_map_rat_of_dumas (monic_quadrinomial c (2 * c) c hn)
    ?_ hp ?_ ?_ ?_
  · rw [hf_deg]; omega
  · rw [hf_c0]; exact hc_ne0
  · rw [hf_c0, hf_deg]; exact hcop
  · intro j hj0 hj_lt hcj
    rw [hf_deg] at hj_lt
    rw [hf_c0, hf_deg]
    rw [coeff_quadrinomial c (2 * c) c hn j] at hcj ⊢
    split_ifs at hcj ⊢ with hjn hj2 hj1 hj0'
    · omega
    · subst hj2
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ (Nat.sub_le n 2)
    · subst hj1
      have hmul : (2 * c).natAbs = 2 * c.natAbs := by
        simpa using Int.natAbs_mul 2 c
      rw [hmul, Nat.padicValNat_def, Nat.padicValNat_def,
        Nat.multiplicity_mul (by decide) (Int.natAbs_ne_zero.mpr hc_ne0), Nat.mul_comm n]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))
        (Nat.mul_le_mul_right n (Nat.le_add_left _ _))
    · omega
    · exact absurd rfl hcj

private def noDivisorInRange (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => len == 0 || (lo < 2 || N % lo != 0)
  | depth + 1, lo, len =>
    let half := len / 2
    noDivisorInRange N depth lo half && noDivisorInRange N depth (lo + half) (len - half)

private theorem noDivisorInRange_spec {N : ℕ} :
    ∀ (depth lo len : ℕ), len ≤ 2 ^ depth → noDivisorInRange N depth lo len = true →
      ∀ d : ℕ, 2 ≤ d → lo ≤ d → d < lo + len → ¬ d ∣ N
  | 0, lo, len, hlen, h, d, hd2, hlo, hlt => by
    have hlen1 : len ≤ 1 := by simpa using hlen
    have hdeq : d = lo := by omega
    subst hdeq
    simp only [noDivisorInRange, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    rcases h with rfl | hlt2 | hmod <;> [omega; omega; exact fun hdvd =>
      hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)]
  | depth + 1, lo, len, hlen, h, d, hd2, hlo, hlt => by
    simp only [noDivisorInRange, Bool.and_eq_true] at h
    let half := len / 2
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
    rcases lt_or_ge d (lo + half) with hlt_half | hge_half
    · exact noDivisorInRange_spec depth lo half (by omega) h.1 d hd2 hlo hlt_half
    · exact noDivisorInRange_spec depth (lo + half) (len - half) (by omega) h.2 d hd2 (by omega)
        (by omega)

private theorem prime_of_noDivisorBelow {N m depth : ℕ} (hN2 : 2 ≤ N) (hm : N < (m + 1) ^ 2)
    (hdepth : m - 1 ≤ 2 ^ depth) (h : noDivisorInRange N depth 2 (m - 1) = true) : N.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hN2, fun k hk2 hk_lt hdvd => ?_⟩
  by_cases hkm : k ≤ m
  · exact noDivisorInRange_spec depth 2 (m - 1) hdepth h k hk2 hk2 (by omega) hdvd
  · have hq_eq : k * (N / k) = N := Nat.mul_div_cancel' hdvd
    have hq_ge : 2 ≤ N / k := by
      by_contra hlt; have hle1 : N / k ≤ 1 := by omega
      nlinarith
    have hq_le : N / k ≤ m := by nlinarith
    exact noDivisorInRange_spec depth 2 (m - 1) hdepth h (N / k) hq_ge hq_ge (by omega)
      (Nat.div_dvd_of_dvd hdvd)

private def noSqDivisorInRange (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => len == 0 || (lo < 2 || N % (lo * lo) != 0)
  | depth + 1, lo, len =>
    let half := len / 2
    noSqDivisorInRange N depth lo half && noSqDivisorInRange N depth (lo + half) (len - half)

private theorem noSqDivisorInRange_spec {N : ℕ} :
    ∀ (depth lo len : ℕ), len ≤ 2 ^ depth → noSqDivisorInRange N depth lo len = true →
      ∀ d : ℕ, 2 ≤ d → lo ≤ d → d < lo + len → ¬ d ^ 2 ∣ N
  | 0, lo, len, hlen, h, d, hd2, hlo, hlt => by
    have hlen1 : len ≤ 1 := by simpa using hlen
    have hdeq : d = lo := by omega
    subst hdeq
    simp only [noSqDivisorInRange, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    rcases h with rfl | hlt2 | hmod <;> [omega; omega; exact fun hdvd =>
      hmod (Nat.dvd_iff_mod_eq_zero.mp (sq d ▸ hdvd))]
  | depth + 1, lo, len, hlen, h, d, hd2, hlo, hlt => by
    simp only [noSqDivisorInRange, Bool.and_eq_true] at h
    let half := len / 2
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by ring
    rcases lt_or_ge d (lo + half) with hlt_half | hge_half
    · exact noSqDivisorInRange_spec depth lo half (by omega) h.1 d hd2 hlo hlt_half
    · exact noSqDivisorInRange_spec depth (lo + half) (len - half) (by omega) h.2 d hd2 (by omega)
        (by omega)

private theorem eq_of_prime_dvd_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q ^ k) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

private theorem eq_prime_of_dvd_of_only_prime_dvd {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hpdvd : p ∣ m) (hnot_sq : ¬ p ^ 2 ∣ m)
    (honly : ∀ q : ℕ, q.Prime → q ∣ m → q = p) : m = p := by
  apply Nat.factorization_inj hm0 hp.ne_zero
  ext q
  by_cases hq : q.Prime
  · by_cases hqp : q = p
    · subst hqp
      rw [hp.factorization_self]
      have hge1 : 1 ≤ m.factorization q :=
        (hp.pow_dvd_iff_le_factorization hm0).mp (by simpa using hpdvd)
      have hlt2 : ¬ 2 ≤ m.factorization q := fun h2 =>
        hnot_sq ((hp.pow_dvd_iff_le_factorization hm0).mpr h2)
      omega
    · have hndvd_m : ¬ q ∣ m := fun hdvd => hqp (honly q hq hdvd)
      have hndvd_p : ¬ q ∣ p := fun hdvd => hqp ((hp.dvd_iff_eq hq.ne_one).mp hdvd).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd_m,
        Nat.factorization_eq_zero_of_not_dvd hndvd_p]
  · have hnot1 : q ∉ m.primeFactors := fun h => hq (Nat.prime_of_mem_primeFactors h)
    have hnot2 : q ∉ p.primeFactors := fun h => hq (Nat.prime_of_mem_primeFactors h)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot1 hnot2
    rw [hnot1, hnot2]

private theorem int_squarefree_iff_prime_sq (c : ℤ) :
    Squarefree c ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ c := by
  constructor
  · intro hsqf p hp hsq
    rw [sq] at hsq
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsqf p hsq)
  · intro hall d hd
    by_cases hdu : IsUnit d
    · exact hdu
    · exfalso
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp only [zero_mul, zero_dvd_iff] at hd
        subst hd
        exact hall 2 Nat.prime_two (dvd_zero _)
      have hnat_nu : ¬ IsUnit d.natAbs := by
        rw [Nat.isUnit_iff]
        intro h1
        rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> exact hdu (by decide)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt Nat.isUnit_iff.mpr hnat_nu)
      have hp_int : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
      exact hall p hp (dvd_trans (pow_dvd_pow_of_dvd hp_int 2) (by simpa [sq] using hd))

private theorem int_squarefree_of_noSqDivisorBelow {c : ℤ} {N m depth : ℕ} (hN : c.natAbs = N)
    (hN0 : N ≠ 0) (hm : N < (m + 1) ^ 2) (hdepth : m - 1 ≤ 2 ^ depth)
    (h : noSqDivisorInRange N depth 2 (m - 1) = true) : Squarefree c := by
  rw [int_squarefree_iff_prime_sq]
  intro p hp hsq
  have hnat : p ^ 2 ∣ N := by
    rw [← hN]
    simpa [sq] using Int.ofNat_dvd_left.mp hsq
  have hle_sq : p ^ 2 ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hnat
  have hp_le : p ≤ m := by nlinarith
  exact noSqDivisorInRange_spec depth 2 (m - 1) hdepth h p hp.two_le hp.two_le (by omega) hnat

/-! ### Section 4, Example 4.1: `f(x) = x^7 + c(x^2 + 2x + 1)` -/

/-- **Section 4, Example 4.1 (discriminant)**: for `f(x) = x^7 + c(x^2 + 2x + 1)`,
`D_f = c^6 (2^2 * 5^5 * c - 7^7)`. -/
theorem example1_discr (c : ℤ) :
    (quadrinomial c (2 * c) c 7).discr = c ^ 6 * (2 ^ 2 * 5 ^ 5 * c - 7 ^ 7) := by
  have hb : (2 * c) ^ 2 = 4 * c * c := by ring
  rw [discr_quadrinomial c (2 * c) c (by omega) hb]
  have hdiv : (2 * c) / 2 = c := Int.mul_ediv_cancel_left c (by decide)
  rw [hdiv]
  ring

/-- **Section 4, Example 4.1 (prime divisors of `c` do not divide the index)**: for squarefree `c`
and irreducible `f(x) = x^7 + c(x^2 + 2x + 1)`, every prime `p` dividing `c` satisfies
`p ∤ [𝓞 K : ℤ[θ]]`. -/
theorem example1_not_dvd_index_of_dvd {c : ℤ} (hc_sqf : Squarefree c)
    [Fact (Irreducible ((quadrinomial c (2 * c) c 7).map (algebraMap ℤ ℚ)))]
    {p : ℕ} (hp : p.Prime) (hpc : (p : ℤ) ∣ c) :
    let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 7)
    ¬ p ∣ (quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c)
      (by omega : 3 ≤ 7)).index := by
  let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) (by omega : 3 ≤ 7)
  have hb : (2 * c) ^ 2 = 4 * c * c := by ring
  have hf : minpoly ℤ θ.1 = quadrinomial c (2 * c) c 7 :=
    minpoly_quadrinomialPrimitiveElement (by omega)
  have : Fact p.Prime := ⟨hp⟩
  rw [not_dvd_index_case1 θ (by omega) hb hf hpc hpc]
  intro hsq
  rw [sq] at hsq
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc_sqf p hsq)

/-- **Section 4, Example 4.1 (monogenicity criterion)**: when `c` is squarefree and
`f(x) = x^7 + c(x^2 + 2x + 1)` is irreducible over `ℚ`, `𝓞 K = ℤ[θ]` if and only if for every
prime `p` dividing `2^2 * 5^5 * c - 7^7` and not dividing `c`, `p^2 ∤ 2^2 * 5^5 * c - 7^7`. -/
theorem example1_adjoin_eq_top_iff {c : ℤ} (hc_sqf : Squarefree c)
    [Fact (Irreducible ((quadrinomial c (2 * c) c 7).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 7)
    (quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) (by omega : 3 ≤ 7)).adjoin = ⊤ ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 ^ 2 * 5 ^ 5 * c - 7 ^ 7 → ¬ (p : ℤ) ∣ c →
        ¬ (p : ℤ) ^ 2 ∣ 2 ^ 2 * 5 ^ 5 * c - 7 ^ 7 := by
  let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) (by omega : 3 ≤ 7)
  have hb : (2 * c) ^ 2 = 4 * c * c := by ring
  have hf : minpoly ℤ θ.1 = quadrinomial c (2 * c) c 7 :=
    minpoly_quadrinomialPrimitiveElement (by omega)
  rw [adjoin_eq_top_iff_conditions θ (by omega) hb hf]
  constructor
  · intro hall p hp hpM hpc
    have hpD : (p : ℤ) ∣ (quadrinomial c (2 * c) c 7).discr := by
      rw [example1_discr]
      exact dvd_mul_of_dvd_right hpM _
    have hcond := hall p hp hpD
    have hp_ne2 : p ≠ 2 := by rintro rfl; omega
    rw [SatisfiesIndexCondition_def] at hcond
    simp only [hpc, hp_ne2, false_and, ↓reduceIte] at hcond
    exact fun hsq => hcond (by rw [example1_discr]; exact dvd_mul_of_dvd_right hsq (c ^ 6))
  · intro hall p hp hpD
    rw [example1_discr] at hpD
    rw [SatisfiesIndexCondition_def]
    by_cases hpc : (p : ℤ) ∣ c
    · simp only [hpc, and_self, ↓reduceIte]
      intro hsq
      rw [sq] at hsq
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc_sqf p hsq)
    · have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hcop_c : IsCoprime (p : ℤ) c := hp_prime.coprime_iff_not_dvd.mpr hpc
      have hpM : (p : ℤ) ∣ 2 ^ 2 * 5 ^ 5 * c - 7 ^ 7 :=
        (hcop_c.pow_right).dvd_of_dvd_mul_left hpD
      have hp_ne2 : p ≠ 2 := by rintro rfl; omega
      simp only [hpc, hp_ne2, false_and, ↓reduceIte]
      intro hsq
      apply hall p hp hpM hpc
      rw [example1_discr] at hsq
      exact hcop_c.pow.dvd_of_dvd_mul_left hsq

private theorem example1_prime_index_calc {c b : ℤ} {D_abs q₀ dK_abs : ℕ}
    [Fact (Irreducible ((quadrinomial c b c 7).map (algebraMap ℤ ℚ)))]
    (hb : b ^ 2 = 4 * c * c) (hq₀ : q₀.Prime)
    (hD_abs : (quadrinomial c b c 7).discr.natAbs = D_abs)
    (hq₀_D : (q₀ : ℤ) ∣ (quadrinomial c b c 7).discr)
    (hq₀_cond : ¬ SatisfiesIndexCondition c b c 7 q₀)
    (hq₀_pow4 : ¬ q₀ ^ 4 ∣ D_abs)
    (h_prime_cases : ∀ p : ℕ, p.Prime → p ∣ D_abs → p = q₀ ∨
      ((p : ℤ) ∣ (quadrinomial c b c 7).discr ∧ SatisfiesIndexCondition c b c 7 p))
    (hdK_eq : q₀ ^ 2 * dK_abs = D_abs) :
    let _ := numberFieldOfQuadrinomial (a := c) (b := b) (c := c) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := c) (b := b) (c := c) (by omega : 3 ≤ 7)
    (quadrinomial c b c 7).discr.natAbs = D_abs ∧
      θ.index = q₀ ∧
      (NumberField.discr (quadrinomialRootField c b c 7)).natAbs = dK_abs := by
  let _ := numberFieldOfQuadrinomial (a := c) (b := b) (c := c) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := c) (b := b) (c := c) (by omega : 3 ≤ 7)
  have hf : minpoly ℤ θ.1 = quadrinomial c b c 7 := minpoly_quadrinomialPrimitiveElement (by omega)
  have hrel : D_abs = θ.index ^ 2 *
      (NumberField.discr (quadrinomialRootField c b c 7)).natAbs := by
    have h1 := congrArg Int.natAbs (IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr θ)
    rw [hf, hD_abs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  have hq₀_dvd : q₀ ∣ θ.index := by
    by_contra hnq
    have : Fact q₀.Prime := ⟨hq₀⟩
    exact hq₀_cond ((not_dvd_index_iff_conditions θ (by omega) hb hf hq₀_D).mp hnq)
  have h_only : ∀ p : ℕ, p.Prime → p ∣ θ.index → p = q₀ := by
    intro p hp hp_ind
    have : Fact p.Prime := ⟨hp⟩
    have hpD_nat : p ∣ D_abs :=
      hrel ▸ dvd_mul_of_dvd_left (dvd_trans hp_ind (dvd_pow_self _ (by decide))) _
    rcases h_prime_cases p hp hpD_nat with rfl | ⟨hpD, hp_cond⟩
    · rfl
    · exact absurd hp_ind ((not_dvd_index_iff_conditions θ (by omega) hb hf hpD).mpr hp_cond)
  have hnot_sq : ¬ q₀ ^ 2 ∣ θ.index := by
    intro hsq
    apply hq₀_pow4
    rw [hrel]
    obtain ⟨k, hk⟩ := hsq
    exact dvd_mul_of_dvd_left ⟨k ^ 2, by rw [hk]; ring⟩ _
  have hind : θ.index = q₀ :=
    eq_prime_of_dvd_of_only_prime_dvd θ.index_pos.ne' hq₀ hq₀_dvd hnot_sq h_only
  refine ⟨hD_abs, hind, ?_⟩
  rw [hind, ← hdK_eq] at hrel
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hq₀.pos 2) hrel.symm

/-- **Section 4, Example 4.1(1)**: for `f(x) = x^7 + 2(x^2 + 2x + 1)`,
`|D_f| = 2^6 * 3^2 * 83 * 1069`, `[𝓞 K : ℤ[θ]] = 3`, and `|d_K| = 2^6 * 83 * 1069`. -/
theorem example1_c2 :
    have : Fact (Irreducible ((quadrinomial 2 4 2 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 2) (b := 4) (c := 2) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 2) (b := 4) (c := 2) (by omega : 3 ≤ 7)
    (quadrinomial 2 4 2 7).discr.natAbs = 2 ^ 6 * 3 ^ 2 * 83 * 1069 ∧
      θ.index = 3 ∧
      (NumberField.discr (quadrinomialRootField 2 4 2 7)).natAbs = 2 ^ 6 * 83 * 1069 := by
  have hirr : Irreducible ((quadrinomial 2 4 2 7).map (algebraMap ℤ ℚ)) :=
    irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
      (by decide) (by decide) (by decide) (by decide)
  have : Fact (Irreducible ((quadrinomial 2 4 2 7).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  have hD_val : (quadrinomial 2 4 2 7).discr = -51106752 := by
    have h1 := example1_discr 2; norm_num at h1; exact h1
  refine example1_prime_index_calc (by norm_num) (by decide) (by rw [hD_val]; norm_num)
    (by rw [hD_val]; norm_num) (by rw [SatisfiesIndexCondition_def, hD_val]; norm_num)
    (by norm_num) (fun p hp hpD_nat => ?_) (by norm_num)
  have hp1069 : Nat.Prime 1069 :=
    prime_of_noDivisorBelow (m := 33) (depth := 6) (by decide) (by decide) (by decide) (by decide)
  rcases hp.dvd_mul.mp hpD_nat with h123 | h1069
  · rcases hp.dvd_mul.mp h123 with h12 | h83
    · rcases hp.dvd_mul.mp h12 with h2 | h3
      · obtain rfl := eq_of_prime_dvd_prime_pow hp (by decide) h2
        refine Or.inr ⟨by rw [hD_val]; norm_num, ?_⟩
        rw [SatisfiesIndexCondition_def, hD_val]; norm_num
      · exact Or.inl (eq_of_prime_dvd_prime_pow hp (by decide) h3)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h83
      refine Or.inr ⟨by rw [hD_val]; norm_num, ?_⟩
      rw [SatisfiesIndexCondition_def, hD_val]; norm_num
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hp1069).mp h1069
    refine Or.inr ⟨by rw [hD_val]; norm_num, ?_⟩
    rw [SatisfiesIndexCondition_def, hD_val]; norm_num

/-- **Section 4, Example 4.1(2)**: for `f(x) = x^7 + 5(x^2 + 2x + 1)`,
`|D_f| = 5^6 * 3 * 253681`, `[𝓞 K : ℤ[θ]] = 1`, and `𝓞 K = ℤ[θ]`. -/
theorem example1_c5 :
    have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
    (quadrinomial 5 10 5 7).discr.natAbs = 5 ^ 6 * 3 * 253681 ∧
      θ.index = 1 ∧ θ.adjoin = ⊤ := by
  have hirr : Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ)) :=
    irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide)
  have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
  have hb : (10 : ℤ) ^ 2 = 4 * 5 * 5 := by norm_num
  have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 7 :=
    minpoly_quadrinomialPrimitiveElement (by omega)
  have hD_val : (quadrinomial 5 10 5 7).discr = -11891296875 := by
    have h1 := example1_discr 5; norm_num at h1; exact h1
  have hD_abs : (quadrinomial 5 10 5 7).discr.natAbs = 5 ^ 6 * 3 * 253681 := by
    rw [hD_val]; norm_num
  have hind1 : θ.index = 1 := by
    rw [index_eq_one_iff_conditions θ (by omega) hb hf]
    intro p hp hpD
    have hpD_nat : p ∣ 5 ^ 6 * 3 * 253681 := hD_abs ▸ Int.ofNat_dvd_left.mp hpD
    have hp253681 : Nat.Prime 253681 :=
      prime_of_noDivisorBelow (m := 504) (depth := 9) (by decide) (by decide) (by decide)
        (by decide)
    have hp_cases : p = 5 ∨ p = 3 ∨ p = 253681 := by
      rcases hp.dvd_mul.mp hpD_nat with h53 | h253
      · rcases hp.dvd_mul.mp h53 with h5 | h3
        · exact Or.inl (eq_of_prime_dvd_prime_pow hp (by decide) h5)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp253681).mp h253))
    rcases hp_cases with rfl | rfl | rfl <;>
      · rw [SatisfiesIndexCondition_def, hD_val]; norm_num
  exact ⟨hD_abs, hind1, θ.index_eq_one_iff.mp hind1⟩

/-- **Section 4, Example 4.1(3)**: for `f(x) = x^7 + 7(x^2 + 2x + 1)`,
`|D_f| = 7^7 * 11^3 * 79`, `[𝓞 K : ℤ[θ]] = 11`, and `|d_K| = 7^7 * 11 * 79`. -/
theorem example1_c7 :
    have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 7) (b := 14) (c := 7) (by omega : 3 ≤ 7)
    (quadrinomial 7 14 7 7).discr.natAbs = 7 ^ 7 * 11 ^ 3 * 79 ∧
      θ.index = 11 ∧
      (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs = 7 ^ 7 * 11 * 79 := by
  have hirr : Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ)) :=
    irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide)
  have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  have hD_val : (quadrinomial 7 14 7 7).discr = -86594722907 := by
    have h1 := example1_discr 7; norm_num at h1; exact h1
  refine example1_prime_index_calc (by norm_num) (by decide) (by rw [hD_val]; norm_num)
    (by rw [hD_val]; norm_num) (by rw [SatisfiesIndexCondition_def, hD_val]; norm_num)
    (by norm_num) (fun p hp hpD_nat => ?_) (by norm_num)
  rcases hp.dvd_mul.mp hpD_nat with h711 | h79
  · rcases hp.dvd_mul.mp h711 with h7 | h11
    · obtain rfl := eq_of_prime_dvd_prime_pow hp (by decide) h7
      refine Or.inr ⟨by rw [hD_val]; norm_num, ?_⟩
      rw [SatisfiesIndexCondition_def, hD_val]; norm_num
    · exact Or.inl (eq_of_prime_dvd_prime_pow hp (by decide) h11)
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h79
    refine Or.inr ⟨by rw [hD_val]; norm_num, ?_⟩
    rw [SatisfiesIndexCondition_def, hD_val]; norm_num

/-! ### Section 4, Example 4.2: `f(x) = x^n + c(x^2 + 2x + 1)` with `c ≡ 1 (mod 4)` -/

/-- **Section 4, Example 4.2 (repaired discriminant)**: for `f(x) = x^n + c(x^2 + 2x + 1)`
(`n ≥ 3`), `D_f = (-1)^{n(n-1)/2} c^{n-1} [n^n + (-1)^n * 4 (n - 2)^{n - 2} c]`. -/
theorem example2_discr (c : ℤ) {n : ℕ} (hn : 3 ≤ n) :
    (quadrinomial c (2 * c) c n).discr =
      (-1) ^ (n * (n - 1) / 2) *
        (c ^ (n - 1) * ((n : ℤ) ^ n + (-1) ^ n * 4 * ((n : ℤ) - 2) ^ (n - 2) * c)) := by
  have hb : (2 * c) ^ 2 = 4 * c * c := by ring
  rw [discr_quadrinomial c (2 * c) c hn hb]
  have hdiv : (2 * c) / 2 = c := Int.mul_ediv_cancel_left c (by decide)
  have hcn : c ^ n = c * c ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  rw [hdiv, hcn]
  ring

/-- **Section 4, Example 4.2 (general `n ≥ 3` monogenicity criterion, repaired)**: for an
irreducible quadrinomial `f(x) = x^n + c(x^2 + 2x + 1)` (`n ≥ 3`) with `c ≡ 1 (mod 4)`,
`𝓞 K = ℤ[θ]` if and only if `c` is squarefree and for every odd prime `p ∤ c` dividing `D_f`,
`p^2 ∤ D_f`. -/
theorem example2_adjoin_eq_top_iff {c : ℤ} {n : ℕ} (hn : 3 ≤ n) (hc_mod : c % 4 = 1)
    [Fact (Irreducible ((quadrinomial c (2 * c) c n).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := n)
    (quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) hn).adjoin = ⊤ ↔
      Squarefree c ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ c →
          (p : ℤ) ∣ (quadrinomial c (2 * c) c n).discr →
          ¬ (p : ℤ) ^ 2 ∣ (quadrinomial c (2 * c) c n).discr := by
  let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := n)
  let θ := quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) hn
  have hb : (2 * c) ^ 2 = 4 * c * c := by ring
  have hf : minpoly ℤ θ.1 = quadrinomial c (2 * c) c n :=
    minpoly_quadrinomialPrimitiveElement hn
  rw [adjoin_eq_top_iff_conditions θ hn hb hf]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · rw [int_squarefree_iff_prime_sq]
      intro p hp hsq
      have hp_int : (p : ℤ) ∣ c :=
        dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hsq
      have hpD : (p : ℤ) ∣ (quadrinomial c (2 * c) c n).discr := by
        rw [example2_discr c hn]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow hp_int (by omega)) _) _
      have hcond := hall p hp hpD
      rw [SatisfiesIndexCondition_def] at hcond
      simp only [hp_int, and_self, ↓reduceIte] at hcond
      exact hcond hsq
    · intro p hp hp2 hpc hpD
      have hcond := hall p hp hpD
      rw [SatisfiesIndexCondition_def] at hcond
      simp only [hpc, hp2, false_and, ↓reduceIte] at hcond
      exact hcond
  · rintro ⟨hsqf, hall⟩ p hp hpD
    rw [SatisfiesIndexCondition_def]
    by_cases hpc : (p : ℤ) ∣ c
    · simp only [hpc, and_self, ↓reduceIte]
      intro hsq
      rw [sq] at hsq
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsqf p hsq)
    · by_cases hp2 : p = 2
      · subst hp2
        have h2c : ¬ (2 : ℤ) ∣ c * c := fun h => by
          rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h with h1 | h1 <;>
            exact hpc h1
        simp only [hpc, h2c, false_and, not_false_eq_true, and_self, ↓reduceIte]
        exact Or.inl hc_mod
      · simp only [hpc, hp2, false_and, ↓reduceIte]
        exact hall p hp hp2 hpc hpD

/-- **Section 4, Example 4.2 (`n = 5`)**: when `c ≡ 1 (mod 4)` is squarefree and
`f(x) = x^5 + c(x^2 + 2x + 1)` is irreducible over `ℚ`, `𝓞 K = ℤ[θ]` if and only if
`3125 - 108 * c` is squarefree. -/
theorem example2_n5_adjoin_eq_top_iff {c : ℤ} (hc_sqf : Squarefree c) (hc_mod : c % 4 = 1)
    [Fact (Irreducible ((quadrinomial c (2 * c) c 5).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 5)
    (quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c) (by omega : 3 ≤ 5)).adjoin = ⊤ ↔
      Squarefree (3125 - 108 * c) := by
  let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 5)
  have hD5 : (quadrinomial c (2 * c) c 5).discr = c ^ 4 * (3125 - 108 * c) := by
    have h1 := example2_discr c (by omega : 3 ≤ 5)
    norm_num at h1
    linarith
  refine (example2_adjoin_eq_top_iff (by omega : 3 ≤ 5) hc_mod).trans ?_
  constructor
  · rintro ⟨_, hall⟩
    rw [int_squarefree_iff_prime_sq]
    intro p hp hsq
    have hp_int : (p : ℤ) ∣ 3125 - 108 * c :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hsq
    have hpD : (p : ℤ) ∣ (quadrinomial c (2 * c) c 5).discr :=
      hD5 ▸ dvd_mul_of_dvd_right hp_int _
    have hp_ne2 : p ≠ 2 := by rintro rfl; omega
    by_cases hpc : (p : ℤ) ∣ c
    · have hp5 : p = 5 := by
        have hp3125 : p ∣ 5 ^ 5 := Int.ofNat_dvd.mp (by
          have h1 : (p : ℤ) ∣ (3125 - 108 * c) + 108 * c :=
            dvd_add hp_int (dvd_mul_of_dvd_right hpc 108)
          simpa using h1)
        exact eq_of_prime_dvd_prime_pow hp Nat.prime_five hp3125
      subst hp5
      have h25c : (5 : ℤ) * 5 ∣ c := by omega
      exact (Nat.prime_iff_prime_int.mp Nat.prime_five).not_isUnit (hc_sqf 5 h25c)
    · exact hall p hp hp_ne2 hpc hpD (by rw [hD5]; exact dvd_mul_of_dvd_right hsq (c ^ 4))
  · intro hsqf
    refine ⟨hc_sqf, fun p hp _ hpc _ hsq => ?_⟩
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop_c : IsCoprime (p : ℤ) c := hp_prime.coprime_iff_not_dvd.mpr hpc
    rw [hD5] at hsq
    exact (int_squarefree_iff_prime_sq _).mp hsqf p hp (hcop_c.pow.dvd_of_dvd_mul_left hsq)

private theorem example2_n5_adjoin_of_check {c : ℤ} {p mc dc mm dm : ℕ}
    (hp : p.Prime) (hpc : (p : ℤ) ∣ c) (hpc2 : ¬ (p : ℤ) ^ 2 ∣ c) (hc_mod : c % 4 = 1)
    (hNc0 : c.natAbs ≠ 0) (hmc : c.natAbs < (mc + 1) ^ 2) (hdc : mc - 1 ≤ 2 ^ dc)
    (hcheck_c : noSqDivisorInRange c.natAbs dc 2 (mc - 1) = true)
    (hNm0 : (3125 - 108 * c).natAbs ≠ 0) (hmm : (3125 - 108 * c).natAbs < (mm + 1) ^ 2)
    (hdm : mm - 1 ≤ 2 ^ dm)
    (hcheck_m : noSqDivisorInRange (3125 - 108 * c).natAbs dm 2 (mm - 1) = true) :
    have : Fact (Irreducible ((quadrinomial c (2 * c) c 5).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) hp hpc
        (dvd_mul_of_dvd_right hpc 2) hpc hpc2⟩
    let _ := numberFieldOfQuadrinomial (a := c) (b := 2 * c) (c := c) (n := 5)
    (quadrinomialPrimitiveElement (a := c) (b := 2 * c) (c := c)
      (by omega : 3 ≤ 5)).adjoin = ⊤ := by
  have : Fact (Irreducible ((quadrinomial c (2 * c) c 5).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_of_eisenstein (by omega) hp hpc
      (dvd_mul_of_dvd_right hpc 2) hpc hpc2⟩
  exact (example2_n5_adjoin_eq_top_iff
    (int_squarefree_of_noSqDivisorBelow rfl hNc0 hmc hdc hcheck_c) hc_mod).mpr
    (int_squarefree_of_noSqDivisorBelow rfl hNm0 hmm hdm hcheck_m)

/-- **Section 4, Example 4.2 (concrete monogenic quintics)**: for each `c ∈ {-3, 5, 13, 17, 21}`,
`f(x) = x^5 + c(x^2 + 2x + 1)` is irreducible over `ℚ` and `𝓞 K = ℤ[θ]`. -/
theorem example2_n5_concrete :
    (have : Fact (Irreducible ((quadrinomial (-3) (-6) (-3) 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 3)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := -3) (b := -6) (c := -3) (n := 5)
     (quadrinomialPrimitiveElement (a := -3) (b := -6) (c := -3) (by omega : 3 ≤ 5)).adjoin = ⊤) ∧
    (have : Fact (Irreducible ((quadrinomial 5 10 5 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 5)
     (quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 5)).adjoin = ⊤) ∧
    (have : Fact (Irreducible ((quadrinomial 13 26 13 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 13)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 13) (b := 26) (c := 13) (n := 5)
     (quadrinomialPrimitiveElement (a := 13) (b := 26) (c := 13) (by omega : 3 ≤ 5)).adjoin = ⊤) ∧
    (have : Fact (Irreducible ((quadrinomial 17 34 17 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 17)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 17) (b := 34) (c := 17) (n := 5)
     (quadrinomialPrimitiveElement (a := 17) (b := 34) (c := 17) (by omega : 3 ≤ 5)).adjoin = ⊤) ∧
    (have : Fact (Irreducible ((quadrinomial 21 42 21 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 3)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 21) (b := 42) (c := 21) (n := 5)
     (quadrinomialPrimitiveElement (a := 21) (b := 42) (c := 21)
       (by omega : 3 ≤ 5)).adjoin = ⊤) :=
  ⟨example2_n5_adjoin_of_check (c := -3) (p := 3) (mc := 2) (dc := 1) (mm := 59) (dm := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
   example2_n5_adjoin_of_check (c := 5) (p := 5) (mc := 2) (dc := 1) (mm := 51) (dm := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
   example2_n5_adjoin_of_check (c := 13) (p := 13) (mc := 4) (dc := 2) (mm := 42) (dm := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
   example2_n5_adjoin_of_check (c := 17) (p := 17) (mc := 4) (dc := 2) (mm := 36) (dm := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
   example2_n5_adjoin_of_check (c := 21) (p := 3) (mc := 5) (dc := 2) (mm := 30) (dm := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2303_03138
