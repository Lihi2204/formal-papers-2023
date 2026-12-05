module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2307_09081.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-!
# Prime-Exponent Invariants, Private-Prime Divisor Systems, and Order-12 Examples

This module formalizes the prime-factorization invariants `r(n)` and `s(n)`, the private-prime
divisibility relations for minimal connected divisor sets of `icgGraph n D`, and the order-`12`
integral circulant graph diameter computations from Figure 1 of Milan Bašić, Aleksandar Ilić, and
Aleksandar Stamenković, *Maximal diameter of integral circulant graphs* (`arXiv:2307.09081v1`,
`arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.maxDiamBound`, `Papers.arxiv_2307_09081.simplePrimeCount`:
  prime-factorization invariants `r(n)` and `s(n)` together with `r(n) + s(n) = 2 k` and coprime
  additivity.
* `Papers.arxiv_2307_09081.privatePrimes`,
  `Papers.arxiv_2307_09081.exists_minimal_connected_private_primes`: reduction from an
  arbitrary connected divisor set `D` to a minimal connected subset `D' ⊆ D` satisfying the
  private-prime divisibility relations without decreasing diameter.
* `Papers.arxiv_2307_09081.diam_icgGraph_twelve_two_three`,
  `Papers.arxiv_2307_09081.diam_icgGraph_twelve_three_four`,
  `Papers.arxiv_2307_09081.diam_icgGraph_twelve_three_four_six`: order-`12` examples from
  Figure 1.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 1 (lines 325–328) and
  Section 3, Equations `\label{property divisors}`–`\label{property divisors1}` and Figure 1
  (`\label{Pic:ICGs}`, lines 421–509, 1180–1183): `maxDiamBound`, `simplePrimeCount`,
  `privatePrimes`, `exists_minimal_connected_private_primes`, `diam_icgGraph_twelve_two_three`,
  `diam_icgGraph_twelve_three_four`, `diam_icgGraph_twelve_three_four_six`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Prime-Factorization Invariants `r(n)` and `s(n)` -/

private lemma padicValNat_eq_factorization {n p : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p :=
  Nat.padicValNat_def.trans (Nat.factorization_def n hp).symm

/-- The upper-bound invariant `r(n) = k + |{p ∈ n.primeFactors | padicValNat p n > 1}|`, equal to
the number of prime factors counted with weight `1` for simple prime factors and `2` for squared
or higher prime powers. -/
def maxDiamBound (n : ℕ) : ℕ :=
  n.primeFactors.card + (n.primeFactors.filter (fun p ↦ 1 < padicValNat p n)).card

theorem maxDiamBound_def (n : ℕ) :
    maxDiamBound n =
      n.primeFactors.card + (n.primeFactors.filter (fun p ↦ 1 < padicValNat p n)).card := by rfl

/-- The count `s(n) = |{p ∈ n.primeFactors | padicValNat p n = 1}|` of prime factors dividing `n`
to the exact first power (`p ‖ n`). -/
def simplePrimeCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p ↦ padicValNat p n = 1)).card

theorem simplePrimeCount_def (n : ℕ) :
    simplePrimeCount n = (n.primeFactors.filter (fun p ↦ padicValNat p n = 1)).card := by rfl

@[simp] theorem maxDiamBound_zero : maxDiamBound 0 = 0 := by simp [maxDiamBound_def]

@[simp] theorem maxDiamBound_one : maxDiamBound 1 = 0 := by simp [maxDiamBound_def]

@[simp] theorem simplePrimeCount_zero : simplePrimeCount 0 = 0 := by simp [simplePrimeCount_def]

@[simp] theorem simplePrimeCount_one : simplePrimeCount 1 = 0 := by simp [simplePrimeCount_def]

private lemma padicValNat_pos_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ padicValNat p n := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  rw [padicValNat_eq_factorization hprime]
  exact hprime.factorization_pos_of_dvd hn0 hdvd

/-- Partition of `n.primeFactors` into simple prime factors (`padicValNat p n = 1`) and higher
prime-power factors (`1 < padicValNat p n`). -/
theorem simplePrimeCount_add_filter_gt_one_eq_card (n : ℕ) :
    simplePrimeCount n + (n.primeFactors.filter (fun p ↦ 1 < padicValNat p n)).card =
      n.primeFactors.card := by
  rw [simplePrimeCount_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors) (fun p ↦ padicValNat p n = 1)
  rw [← hpart]
  congr 2
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hp
  have h1 := padicValNat_pos_of_mem_primeFactors hp
  omega

/-- Fundamental linear relation `r(n) + s(n) = 2 k`, where `k = n.primeFactors.card`. -/
theorem maxDiamBound_add_simplePrimeCount (n : ℕ) :
    maxDiamBound n + simplePrimeCount n = 2 * n.primeFactors.card := by
  have h := simplePrimeCount_add_filter_gt_one_eq_card n
  rw [maxDiamBound_def]
  omega

/-- Equivalent expression `r(n) = 2 k - s(n)`. -/
theorem maxDiamBound_eq_two_mul_sub_simplePrimeCount (n : ℕ) :
    maxDiamBound n = 2 * n.primeFactors.card - simplePrimeCount n := by
  have h := maxDiamBound_add_simplePrimeCount n
  omega

/-- `r(n) ≤ 2 k` for every `n : ℕ`. -/
theorem maxDiamBound_le_two_mul_card (n : ℕ) :
    maxDiamBound n ≤ 2 * n.primeFactors.card := by
  rw [maxDiamBound_eq_two_mul_sub_simplePrimeCount]
  exact Nat.sub_le _ _

/-- `s(n) ≤ k` for every `n : ℕ`. -/
theorem simplePrimeCount_le_card (n : ℕ) :
    simplePrimeCount n ≤ n.primeFactors.card := by
  rw [simplePrimeCount_def]
  exact Finset.card_filter_le _ _

/-- Prime-by-prime sum formula
`r(n) = ∑ p ∈ n.primeFactors, (if padicValNat p n = 1 then 1 else 2)`. -/
theorem maxDiamBound_eq_sum_primeFactors (n : ℕ) :
    maxDiamBound n = ∑ p ∈ n.primeFactors, if padicValNat p n = 1 then 1 else 2 := by
  have hsum : (∑ p ∈ n.primeFactors, if padicValNat p n = 1 then 1 else 2) =
      ∑ p ∈ n.primeFactors, (1 + if 1 < padicValNat p n then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h1 := padicValNat_pos_of_mem_primeFactors hp
    split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter, maxDiamBound_def]

/-- For a prime `p`, `r(p) = 1`. -/
theorem maxDiamBound_prime {p : ℕ} (hp : p.Prime) : maxDiamBound p = 1 := by
  rw [maxDiamBound_eq_sum_primeFactors, hp.primeFactors, Finset.sum_singleton,
    padicValNat_eq_factorization hp, hp.factorization_self]
  simp

/-- For a prime power `p ^ α` with `1 < α`, `r(p ^ α) = 2`. -/
theorem maxDiamBound_prime_pow_of_one_lt {p α : ℕ} (hp : p.Prime) (hα : 1 < α) :
    maxDiamBound (p ^ α) = 2 := by
  rw [maxDiamBound_eq_sum_primeFactors, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.sum_singleton, padicValNat_eq_factorization hp, hp.factorization_pow,
    Finsupp.single_eq_same]
  split_ifs <;> omega

/-- Coprime additivity of `r`: for `Nat.Coprime m n` (`m ≠ 0`, `n ≠ 0`),
`r(m * n) = r(m) + r(n)`. -/
theorem maxDiamBound_coprime_mul {m n : ℕ} (hcop : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    maxDiamBound (m * n) = maxDiamBound m + maxDiamBound n := by
  rw [maxDiamBound_eq_sum_primeFactors, maxDiamBound_eq_sum_primeFactors,
    maxDiamBound_eq_sum_primeFactors, hcop.primeFactors_mul]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hnot : ¬ p ∣ n := fun hpn ↦
      Finset.disjoint_left.mp hdisj hp (Nat.mem_primeFactors.mpr ⟨hprime, hpn, hn⟩)
    rw [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime,
      Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot,
      add_zero]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hnot : ¬ p ∣ m := fun hpm ↦
      Finset.disjoint_right.mp hdisj hp (Nat.mem_primeFactors.mpr ⟨hprime, hpm, hm⟩)
    rw [padicValNat_eq_factorization hprime, padicValNat_eq_factorization hprime,
      Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot,
      zero_add]

/-- Coprime additivity of `s`: for `Nat.Coprime m n` (`m ≠ 0`, `n ≠ 0`),
`s(m * n) = s(m) + s(n)`. -/
theorem simplePrimeCount_coprime_mul {m n : ℕ} (hcop : Nat.Coprime m n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    simplePrimeCount (m * n) = simplePrimeCount m + simplePrimeCount n := by
  have h1 := maxDiamBound_add_simplePrimeCount (m * n)
  have h2 := maxDiamBound_add_simplePrimeCount m
  have h3 := maxDiamBound_add_simplePrimeCount n
  have hcard : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
    rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
  have hr := maxDiamBound_coprime_mul hcop hm hn
  omega

/-! ### 2. Private-Prime Divisor Systems and Minimal-Connected Reduction -/

/-- The finite set of private prime factors of `n` associated to `d ∈ D`: primes
`p ∈ n.primeFactors` such that `p ∤ d` while `p ∣ d'` for every `d' ∈ D` with `d' ≠ d`. -/
def privatePrimes (n : ℕ) (D : Finset ℕ) (d : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ ∀ d' ∈ D, d' ≠ d → p ∣ d')

theorem privatePrimes_def (n : ℕ) (D : Finset ℕ) (d : ℕ) :
    privatePrimes n D d =
      n.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ ∀ d' ∈ D, d' ≠ d → p ∣ d') := by rfl

@[simp, grind =]
theorem mem_privatePrimes_iff {n : ℕ} {D : Finset ℕ} {d p : ℕ} :
    p ∈ privatePrimes n D d ↔
      p ∈ n.primeFactors ∧ ¬ p ∣ d ∧ ∀ d' ∈ D, d' ≠ d → p ∣ d' := by
  simp [privatePrimes_def]

/-- Distinct divisors in `D` have disjoint private-prime sets. -/
theorem disjoint_privatePrimes_of_ne (n : ℕ) {D : Finset ℕ} {d₁ d₂ : ℕ}
    (hd₂ : d₂ ∈ D) (hne : d₁ ≠ d₂) :
    Disjoint (privatePrimes n D d₁) (privatePrimes n D d₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_privatePrimes_iff] at hp₁ hp₂
  exact hp₂.2.1 (hp₁.2.2 d₂ hd₂ (Ne.symm hne))

/-- Private-prime separation forces injectivity of the divisor tuple `d : Fin t → ℕ`. -/
theorem injective_of_private_primes {t : ℕ} {d p : Fin t → ℕ}
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    Function.Injective d := by
  intro i j hij
  by_contra hne
  exact h_nondiv j (hij ▸ h_div i j (Ne.symm hne))

/-- Reduction of any connected divisor set `D ⊆ n.properDivisors` (`2 ≤ n`) to a minimal connected
subset `D' ⊆ D` admitting injective enumerations `d, p : Fin t → ℕ` (`1 ≤ t ≤ n.primeFactors.card`)
that satisfy the private-prime relations `¬ p i ∣ d i` and `j ≠ i → p j ∣ d i`, with
`(icgGraph n D).diam ≤ (icgGraph n D').diam`. -/
theorem exists_minimal_connected_private_primes {n : ℕ} (hn : 2 ≤ n) [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    ∃ (D' : Finset ℕ) (t : ℕ) (d p : Fin t → ℕ),
      D' ⊆ D ∧ D'.card = t ∧ 1 ≤ t ∧ t ≤ n.primeFactors.card ∧
      Finset.univ.image d = D' ∧ Function.Injective d ∧
      (icgGraph n (D' : Set ℕ)).Connected ∧
      (icgGraph n (D : Set ℕ)).diam ≤ (icgGraph n (D' : Set ℕ)).diam ∧
      (∀ i, d i ∈ n.properDivisors) ∧ (∀ i, p i ∈ n.primeFactors) ∧ Function.Injective p ∧
      (∀ i, ¬ p i ∣ d i) ∧ (∀ i j, j ≠ i → p j ∣ d i) := by
  classical
  have hgcdD : D.gcd id = 1 := (icgGraph_connected_iff_gcd_eq_one hn hD).mp hconn
  let valid : Finset (Finset ℕ) := D.powerset.filter (fun S ↦ S.gcd id = 1)
  have hvalid_ne : valid.Nonempty :=
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hgcdD⟩⟩
  obtain ⟨D', hD'_mem, hD'_min⟩ := valid.exists_minimalFor Finset.card hvalid_ne
  obtain ⟨hD'_sub_pow, hD'_gcd⟩ := Finset.mem_filter.mp hD'_mem
  have hD'_sub : D' ⊆ D := Finset.mem_powerset.mp hD'_sub_pow
  have hD'_prop : D' ⊆ n.properDivisors := hD'_sub.trans hD
  have hD'_conn : (icgGraph n (D' : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one hn hD'_prop).mpr hD'_gcd
  have hD'_ne : D'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp at hD'_gcd
  have hpriv : ∀ x ∈ D', (privatePrimes n D' x).Nonempty := by
    intro x hx
    let E := D'.erase x
    have hE_gcd_ne : E.gcd id ≠ 1 := by
      intro h1
      have hE_mem : E ∈ valid := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x D').trans hD'_sub), h1⟩
      have hcard_lt : E.card < D'.card := Finset.card_erase_lt_of_mem hx
      exact not_le_of_gt hcard_lt (hD'_min hE_mem hcard_lt.le)
    rcases E.eq_empty_or_nonempty with hE_empty | ⟨y₀, hy₀⟩
    · have hD'_eq : D' = {x} := by
        ext z
        simp only [Finset.mem_singleton]
        constructor
        · intro hz
          by_contra hzx
          have hzE : z ∈ E := Finset.mem_erase.mpr ⟨hzx, hz⟩
          simp [hE_empty] at hzE
        · rintro rfl; exact hx
      have hx1 : x = 1 := by simpa [hD'_eq] using hD'_gcd
      obtain ⟨p, hp_prime, hp_dvd_n⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      refine ⟨p, mem_privatePrimes_iff.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, by omega⟩, ?_, ?_⟩⟩
      · rw [hx1]; exact hp_prime.not_dvd_one
      · intro d' hd' hne
        rw [hD'_eq, Finset.mem_singleton] at hd'
        exact False.elim (hne hd')
    · have hE_dvd_n : E.gcd id ∣ n := (Finset.gcd_dvd hy₀).trans
        (Nat.mem_properDivisors.mp (hD'_prop (Finset.mem_of_mem_erase hy₀))).1
      obtain ⟨p, hp_prime, hp_dvd_g⟩ := Nat.exists_prime_and_dvd hE_gcd_ne
      have hp_dvd_n : p ∣ n := hp_dvd_g.trans hE_dvd_n
      have hp_not_x : ¬ p ∣ x := by
        intro hpx
        have hall : ∀ z ∈ D', p ∣ z := by
          intro z hz
          by_cases hzx : z = x
          · exact hzx ▸ hpx
          · exact hp_dvd_g.trans (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hzx, hz⟩))
        exact hp_prime.not_dvd_one (hD'_gcd ▸ Finset.dvd_gcd hall)
      refine ⟨p, mem_privatePrimes_iff.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, by omega⟩, hp_not_x, ?_⟩⟩
      intro d' hd' hne
      exact hp_dvd_g.trans (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hne, hd'⟩))
  let t := D'.card
  let e : Fin t ≃ D' := D'.equivFin.symm
  let d : Fin t → ℕ := fun i ↦ (e i).1
  let p : Fin t → ℕ := fun i ↦ (hpriv (d i) (e i).2).choose
  have hp_spec : ∀ i, p i ∈ privatePrimes n D' (d i) := fun i ↦ (hpriv (d i) (e i).2).choose_spec
  have hd_inj : Function.Injective d := Subtype.val_injective.comp e.injective
  have himg : Finset.univ.image d = D' := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, d]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hdisj := disjoint_privatePrimes_of_ne n (e j).2 (hd_inj.ne hne)
    exact Finset.disjoint_left.mp hdisj (hp_spec i) (hij ▸ hp_spec j)
  have ht_le : t ≤ n.primeFactors.card := by
    have hcard_img : (Finset.univ.image p).card = t := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
    rw [← hcard_img]
    exact Finset.card_le_card fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (mem_privatePrimes_iff.mp (hp_spec i)).1
  refine ⟨D', t, d, p, hD'_sub, rfl, Finset.card_pos.mpr hD'_ne, ht_le, himg, hd_inj,
    hD'_conn, diam_icgGraph_le_of_subset hD'_sub hD'_conn,
    fun i ↦ hD'_prop (e i).2,
    fun i ↦ (mem_privatePrimes_iff.mp (hp_spec i)).1, hp_inj,
    fun i ↦ (mem_privatePrimes_iff.mp (hp_spec i)).2.1,
    fun i j hji ↦ (mem_privatePrimes_iff.mp (hp_spec j)).2.2 (d i)
      (e i).2 (hd_inj.ne (Ne.symm hji))⟩

/-! ### 3. Concrete Order-12 Examples from Figure 1 -/

private lemma dist_zero_le_one_of_step {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    (l : ZMod n) (a : ℤ) (ha : Int.gcd a n ∈ D) (hsum : (a : ZMod n) = l) :
    (icgGraph n D).dist 0 l ≤ 1 := by
  refine (reachable_and_dist_zero_le_of_int_steps hnD ![a] ?_ ?_).2
  · simpa [Fin.sum_univ_one] using hsum
  · intro i; fin_cases i; exact ha

private lemma dist_zero_le_two_of_steps {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    (l : ZMod n) (a b : ℤ) (ha : Int.gcd a n ∈ D) (hb : Int.gcd b n ∈ D)
    (hsum : (a : ZMod n) + (b : ZMod n) = l) :
    (icgGraph n D).dist 0 l ≤ 2 := by
  refine (reachable_and_dist_zero_le_of_int_steps hnD ![a, b] ?_ ?_).2
  · simpa [Fin.sum_univ_two] using hsum
  · intro i; fin_cases i <;> assumption

private lemma dist_zero_le_three_of_steps {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    (l : ZMod n) (a b c : ℤ) (ha : Int.gcd a n ∈ D) (hb : Int.gcd b n ∈ D)
    (hc : Int.gcd c n ∈ D) (hsum : (a : ZMod n) + (b : ZMod n) + (c : ZMod n) = l) :
    (icgGraph n D).dist 0 l ≤ 3 := by
  refine (reachable_and_dist_zero_le_of_int_steps hnD ![a, b, c] ?_ ?_).2
  · rw [Fin.sum_univ_three]
    simpa [add_assoc] using hsum
  · intro i; fin_cases i <;> assumption

/-- For `n = 12` and `D = {2, 3}`, `(icgGraph 12 {2, 3}).diam = 2`. -/
theorem diam_icgGraph_twelve_two_three :
    (icgGraph 12 ({2, 3} : Set ℕ)).diam = 2 := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ (12 : ℕ).properDivisors := by decide
  have hconn : (icgGraph 12 ({2, 3} : Set ℕ)).Connected := by
    simpa using (icgGraph_connected_iff_gcd_eq_one (by decide) hsub).mpr (by decide)
  rw [diam_icgGraph_eq_iff hconn 2]
  have hnD : (12 : ℕ) ∉ ({2, 3} : Set ℕ) := by simp
  refine ⟨fun l ↦ ?_, 1, ?_⟩
  · fin_cases l
    · change (icgGraph 12 ({2, 3} : Set ℕ)).dist 0 0 ≤ 2; simp
    · exact dist_zero_le_two_of_steps hnD 1 3 (-2) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 2 2 (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 3 3 (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_two_of_steps hnD 4 2 2 (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 5 2 3 (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 6 3 3 (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 7 (-2) (-3) (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 8 (-2) (-2) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 9 (-3) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 10 (-2) (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_two_of_steps hnD 11 (-3) 2 (by decide) (by decide) (by decide)
  · refine le_dist_zero_of_forall_lt_int_steps hconn fun m hm x hgcd hsum ↦ ?_
    rcases m with _ | m
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact (by decide : (0 : ZMod 12) ≠ 1) hsum
    · rcases m with _ | m
      · rw [Fin.sum_univ_one] at hsum
        have hg := hgcd 0
        rw [← nat_gcd_zmod_intCast (n := 12) (x 0), hsum] at hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        exact (by decide : ¬ (Nat.gcd (1 : ZMod 12).val 12 = 2 ∨
          Nat.gcd (1 : ZMod 12).val 12 = 3)) hg
      · omega

/-- For `n = 12` and `D = {3, 4}` (Figure 1, left),
`(icgGraph 12 {3, 4}).diam = 3`. -/
theorem diam_icgGraph_twelve_three_four :
    (icgGraph 12 ({3, 4} : Set ℕ)).diam = 3 := by
  have hsub : ({3, 4} : Finset ℕ) ⊆ (12 : ℕ).properDivisors := by decide
  have hconn : (icgGraph 12 ({3, 4} : Set ℕ)).Connected := by
    simpa using (icgGraph_connected_iff_gcd_eq_one (by decide) hsub).mpr (by decide)
  rw [diam_icgGraph_eq_iff hconn 3]
  have hnD : (12 : ℕ) ∉ ({3, 4} : Set ℕ) := by simp
  refine ⟨fun l ↦ ?_, 2, ?_⟩
  · fin_cases l
    · change (icgGraph 12 ({3, 4} : Set ℕ)).dist 0 0 ≤ 3; simp
    · exact (dist_zero_le_two_of_steps hnD 1 (-3) 4
        (by decide) (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_three_of_steps hnD 2 3 3 (-4)
        (by decide) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 3 3 (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 4 4 (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_two_of_steps hnD 5 (-3) (-4)
        (by decide) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_two_of_steps hnD 6 3 3
        (by decide) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_two_of_steps hnD 7 3 4
        (by decide) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 8 (-4) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 9 (-3) (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_three_of_steps hnD 10 (-3) (-3) 4
        (by decide) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_two_of_steps hnD 11 3 (-4)
        (by decide) (by decide) (by decide)).trans (by decide)
  · refine le_dist_zero_of_forall_lt_int_steps hconn fun m hm x hgcd hsum ↦ ?_
    have hmem_zmod : ∀ i : Fin m, (x i : ZMod 12) ∈ ({3, 4, 8, 9} : Finset (ZMod 12)) := by
      have hall : ∀ z : ZMod 12,
          (Nat.gcd z.val 12 = 3 ∨ Nat.gcd z.val 12 = 4) →
            z ∈ ({3, 4, 8, 9} : Finset (ZMod 12)) := by decide
      intro i
      have hg := hgcd i
      rw [← nat_gcd_zmod_intCast (n := 12) (x i)] at hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      exact hall (x i : ZMod 12) hg
    rcases m with _ | m
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact (by decide : (0 : ZMod 12) ≠ 2) hsum
    · rcases m with _ | m
      · rw [Fin.sum_univ_one] at hsum
        have h0 := hmem_zmod 0
        rw [hsum] at h0
        exact (by decide : (2 : ZMod 12) ∉ ({3, 4, 8, 9} : Finset (ZMod 12))) h0
      · rcases m with _ | m
        · rw [Fin.sum_univ_two] at hsum
          have hpair : ∀ a ∈ ({3, 4, 8, 9} : Finset (ZMod 12)),
              ∀ b ∈ ({3, 4, 8, 9} : Finset (ZMod 12)), a + b ≠ (2 : ZMod 12) := by decide
          exact hpair _ (hmem_zmod 0) _ (hmem_zmod 1) hsum
        · omega

/-- For `n = 12` and `D = {3, 4, 6}` (Figure 1, right),
`(icgGraph 12 {3, 4, 6}).diam = 2`. -/
theorem diam_icgGraph_twelve_three_four_six :
    (icgGraph 12 ({3, 4, 6} : Set ℕ)).diam = 2 := by
  have hsub : ({3, 4, 6} : Finset ℕ) ⊆ (12 : ℕ).properDivisors := by decide
  have hconn : (icgGraph 12 ({3, 4, 6} : Set ℕ)).Connected := by
    simpa using (icgGraph_connected_iff_gcd_eq_one (by decide) hsub).mpr (by decide)
  rw [diam_icgGraph_eq_iff hconn 2]
  have hnD : (12 : ℕ) ∉ ({3, 4, 6} : Set ℕ) := by simp
  refine ⟨fun l ↦ ?_, 1, ?_⟩
  · fin_cases l
    · change (icgGraph 12 ({3, 4, 6} : Set ℕ)).dist 0 0 ≤ 2; simp
    · exact dist_zero_le_two_of_steps hnD 1 (-3) 4 (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 2 6 (-4) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 3 3 (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 4 4 (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_two_of_steps hnD 5 (-3) (-4) (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 6 6 (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_two_of_steps hnD 7 3 4 (by decide) (by decide) (by decide)
    · exact (dist_zero_le_one_of_step hnD 8 (-4) (by decide) (by decide)).trans (by decide)
    · exact (dist_zero_le_one_of_step hnD 9 (-3) (by decide) (by decide)).trans (by decide)
    · exact dist_zero_le_two_of_steps hnD 10 6 4 (by decide) (by decide) (by decide)
    · exact dist_zero_le_two_of_steps hnD 11 3 (-4) (by decide) (by decide) (by decide)
  · refine le_dist_zero_of_forall_lt_int_steps hconn fun m hm x hgcd hsum ↦ ?_
    rcases m with _ | m
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact (by decide : (0 : ZMod 12) ≠ 1) hsum
    · rcases m with _ | m
      · rw [Fin.sum_univ_one] at hsum
        have hg := hgcd 0
        rw [← nat_gcd_zmod_intCast (n := 12) (x 0), hsum] at hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        exact (by decide : ¬ (Nat.gcd (1 : ZMod 12).val 12 = 3 ∨
          Nat.gcd (1 : ZMod 12).val 12 = 4 ∨ Nat.gcd (1 : ZMod 12).val 12 = 6)) hg
      · omega

end Papers.arxiv_2307_09081
