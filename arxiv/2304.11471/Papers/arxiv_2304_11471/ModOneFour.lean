module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_11471.LagrangeMatrix
public import Papers.arxiv_2304_11471.ModOneFourValuations
public import Papers.arxiv_2304_11471.OddPrimesU
public import Papers.arxiv_2304_11471.OddPrimesV

import PaperLib.NumberTheory.Padics.MoritaGamma
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Wilson

/-!
# Twisted Periodicity of $\mathbf{R}^{-1}$ and Periodicity of $d(n)$ for $p \equiv 1 \pmod{4}$

Second half of Section 11 and Section 12 of Krattenthaler and
Müller (`arXiv:2304.11471`) under standard Lean axioms: twisted prime-power periodicity of
$p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k)$ and pure prime-power periodicity plus half-totient
twisted congruence for Romik's sequence $d(n)$ modulo $p^e$ for primes $p \equiv 1 \pmod{4}$.

## Main declarations

* `romikRInvSignedTerm`, `romikRInvSignedTerm_def`,
  `romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm`: signed partition summand $T(n, k, m, c)$ and
  finite partition-sum decomposition of $R_y^{-1}(2n, 2k)$.
* `two_pow_prime_pow_mul_sub_one_div_two_modEq`, `factorial_prime_sub_one_pow_prime_pow_modEq`:
  prime-power Euler and Wilson congruences modulo $p^e$.
* `mul_romikRInvSignedTerm_dvd_of_lt`, `mul_romikRInvSignedTerm_modEq_zero_of_lt`,
  `mul_romikRInvSignedTerm_add_modEq`: vanishing for $c_p < a p^{e-1}$ and twisted block-addition
  congruence for $p^{\lfloor 2k / p \rfloor} T(n, k, m, c)$ modulo $p^e$.
* `mul_romikRInvOf_add_mul_totient_modEq`, `mul_romikRInvOf_sub_max_totient_modEq`,
  `mul_romikRInvOf_add_totient_modEq`, `mul_romikRInvOf_periodic_of_mod_four_eq_one`,
  `mul_romikRInv_add_totient_modEq`, `mul_romikRInv_periodic_of_mod_four_eq_one`: twisted and pure
  periodicity of $p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k)$ and $\mathbf{R}^{-1}$ modulo $p^e$.
* `romikD_periodic_prime_pow_of_mod_four_eq_one`, `romikD_add_half_totient_modEq_romikU`,
  `romikD_add_half_totient_modEq`: pure periodicity of $(d(n))_{n \ge e + 1}$ with period
  $\frac{1}{4} p^{e-1}(p - 1)^2$ and half-totient twisted congruence modulo $p^e$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Sections 11--12):
  * `\eqref{eq:TSumme}`, `\eqref{eq:Tshort}`, `\eqref{eq:R-T1}`: `romikRInvSignedTerm`,
    `romikRInvSignedTerm_def`, `romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm`.
  * `\eqref{eq:2-Pot}`, `\eqref{eq:pWilson}`: `two_pow_prime_pow_mul_sub_one_div_two_modEq`,
    `factorial_prime_sub_one_pow_prime_pow_modEq`.
  * `\eqref{eq:Tcong1}`, `\eqref{eq:Tcong2}`: `mul_romikRInvSignedTerm_dvd_of_lt`,
    `mul_romikRInvSignedTerm_modEq_zero_of_lt`, `mul_romikRInvSignedTerm_add_modEq`.
  * Theorem `\ref{thm:12}` (`\eqref{eq:R-modpe}`, `\eqref{eq:R-1per}`):
    `mul_romikRInvOf_add_mul_totient_modEq`, `mul_romikRInvOf_sub_max_totient_modEq`,
    `mul_romikRInvOf_add_totient_modEq`, `mul_romikRInvOf_periodic_of_mod_four_eq_one`,
    `mul_romikRInv_add_totient_modEq`, `mul_romikRInv_periodic_of_mod_four_eq_one`.
  * Theorem `\ref{thm:13}`, `\eqref{eq:d-u-p}`: `romikD_periodic_prime_pow_of_mod_four_eq_one`,
    `romikD_add_half_totient_modEq_romikU`, `romikD_add_half_totient_modEq`.

## Formalization Notes

None.
-/

public section
open scoped Finset Nat
namespace Papers.arxiv_2304_11471

section SignedTermAndArithmetic

/-- The signed partition summand $T(n, k, m, c)$ of $R_y^{-1}(2n, 2k)$:
$(-1)^m 2^{n - k} \frac{(2n + m - 1)!}{(2k - 1)! \prod_{i=1}^{2n - 2k + 1} i!^{c_i} c_i!}
\prod_{i=1}^{2n - 2k + 1} y\big(\tfrac{i - 1}{2}\big)^{c_i}$. -/
def romikRInvSignedTerm (y : ℕ → ℤ) (n k m : ℕ) (c : ℕ → ℕ) : ℤ :=
  (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm y n k m c

/-- Definitional expansion of `romikRInvSignedTerm`. -/
theorem romikRInvSignedTerm_def (y : ℕ → ℤ) (n k m : ℕ) (c : ℕ → ℕ) :
    romikRInvSignedTerm y n k m c =
      (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm y n k m c := by rfl

/-- Partition-sum decomposition of $R_y^{-1}(2n, 2k)$ into `romikRInvSignedTerm` summands for
$1 \le k \le n$. -/
theorem romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm (y : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    romikRInvOf y (2 * n) (2 * k) = ∑ m ∈ Finset.range (n - k + 1),
      ∑ c ∈ (oddPartitionTuples (2 * n - 2 * k + m) m).filter (fun c ↦ c 1 = 0),
        romikRInvSignedTerm y n k m c :=
  romikRInvOf_two_mul_eq_sum_romikRInvUnsignedTerm y hk hkn

private lemma five_le_of_mod_four {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) : 5 ≤ p := by
  have := hp.two_le; omega

private lemma two_mul_half_totient_mul {p : ℕ} (hp1 : p % 4 = 1) (a e : ℕ) :
    2 * (a * p ^ (e - 1) * (p - 1) / 2) = a * p ^ (e - 1) * (p - 1) := by
  rw [show p - 1 = 2 * ((p - 1) / 2) by omega,
    show a * p ^ (e - 1) * (2 * ((p - 1) / 2)) = 2 * (a * p ^ (e - 1) * ((p - 1) / 2)) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma mul_half_totient_eq {p : ℕ} (hp1 : p % 4 = 1) (a e : ℕ) :
    a * (p ^ (e - 1) * (p - 1) / 2) = a * p ^ (e - 1) * (p - 1) / 2 := by
  have h1 := two_mul_half_totient_mul hp1 1 e; rw [one_mul] at h1
  exact Nat.mul_left_cancel (by decide : 0 < 2)
    (by rw [two_mul_half_totient_mul hp1 a e, ← mul_assoc 2, mul_comm 2 a, mul_assoc a, h1,
      mul_assoc])

private lemma mul_totient_add_pow {p : ℕ} (hp : p.Prime) (a e : ℕ) (he : 1 ≤ e) :
    a * p ^ (e - 1) * (p - 1) + a * p ^ (e - 1) = a * p ^ e := by
  calc a * p ^ (e - 1) * (p - 1) + a * p ^ (e - 1) = a * p ^ (e - 1) * (p - 1 + 1) := by ring
    _ = a * p ^ e := by rw [Nat.sub_add_cancel hp.one_le, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel he]

private lemma half_prime_sub_one_mul_half_totient {p : ℕ} (hp1 : p % 4 = 1) (e : ℕ) :
    ((p - 1) / 2) * (p ^ (e - 1) * (p - 1) / 2) = p ^ (e - 1) * (p - 1) ^ 2 / 4 := by
  set q := (p - 1) / 4
  rw [show (p - 1) / 2 = 2 * q by omega, show p - 1 = 4 * q by omega,
    show p ^ (e - 1) * (4 * q) = 2 * (p ^ (e - 1) * (2 * q)) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    show p ^ (e - 1) * (4 * q) ^ 2 = 4 * (2 * q * (p ^ (e - 1) * (2 * q))) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

private lemma add_one_le_half_totient {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∀ e : ℕ, 1 ≤ e → e + 1 ≤ p ^ (e - 1) * (p - 1) / 2
  | 0, h => absurd h (by decide)
  | 1, _ => by
    have := five_le_of_mod_four hp hp1; simp only [Nat.sub_self, pow_zero, one_mul]; omega
  | e + 2, _ => by
    have ih : e + 2 ≤ p ^ e * (p - 1) / 2 := by
      simpa only [Nat.add_sub_cancel] using add_one_le_half_totient hp hp1 (e + 1) (by omega)
    have hmul := Nat.mul_le_mul (five_le_of_mod_four hp hp1) ih
    have h1 := two_mul_half_totient_mul hp1 1 (e + 1)
    have h2 := two_mul_half_totient_mul hp1 1 (e + 2)
    simp only [one_mul, Nat.add_sub_cancel, show e + 2 - 1 = e + 1 by omega] at h1 h2 ⊢
    have heq : p * (p ^ e * (p - 1) / 2) = p ^ (e + 1) * (p - 1) / 2 :=
      Nat.mul_left_cancel (by decide : 0 < 2)
        (by rw [h2, ← mul_assoc 2, mul_comm 2 p, mul_assoc p, h1, pow_succ']; ring)
    omega

end SignedTermAndArithmetic

section ElementaryCongruences

private lemma modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi ↦ Int.modEq_iff_dvd.mp (h i hi)

private lemma pow_prime_step_modEq {p k : ℕ} {x y : ℤ} (hk : 1 ≤ k)
    (h : x ≡ y [ZMOD ((p ^ k : ℕ) : ℤ)]) : x ^ p ≡ y ^ p [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  rw [eq_add_of_sub_eq ht, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  refine Int.modEq_iff_dvd.mpr ?_
  rw [show y ^ p - (∑ i ∈ Finset.range p, (((p ^ k : ℕ) : ℤ) * t) ^ (i + 1) * y ^ (p - (i + 1)) *
      (p.choose (i + 1) : ℤ) + y ^ p) =
    -∑ i ∈ Finset.range p, (((p ^ k : ℕ) : ℤ) * t) ^ (i + 1) * y ^ (p - (i + 1)) *
      (p.choose (i + 1) : ℤ) by ring]
  refine dvd_neg.mpr (Finset.dvd_sum fun i _ ↦ ?_)
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    rw [pow_succ, Nat.cast_mul]; exact ⟨t * y ^ (p - 1), by ring⟩
  · have hexp : k + 1 ≤ k * (i + 1) :=
      (Nat.add_le_add_left hk k).trans ((mul_two k).symm ▸ Nat.mul_le_mul_left k (by omega))
    rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hexp)) _) _) _

private lemma pow_prime_pow_modEq_of_modEq {p : ℕ} {c d : ℤ} (h : c ≡ d [ZMOD (p : ℤ)]) :
    ∀ e : ℕ, 1 ≤ e → c ^ (p ^ (e - 1)) ≡ d ^ (p ^ (e - 1)) [ZMOD ((p ^ e : ℕ) : ℤ)]
  | 0, he => absurd he (by decide)
  | 1, _ => by simpa using h
  | m + 2, _ => by
    have hstep := pow_prime_step_modEq (k := m + 1) (by omega)
      (pow_prime_pow_modEq_of_modEq h (m + 1) (by omega))
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hstep ⊢
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at hstep

private lemma neg_one_pow_prime_pow_sub_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (e : ℕ) :
    (-1 : ℤ) ^ (p ^ (e - 1)) = -1 :=
  ((hp.eq_two_or_odd'.resolve_left (by omega)).pow).neg_one_pow

/-- Prime-power Euler congruence $2^{p^{e-1}(p - 1) / 2} \equiv (-1)^{(p - 1) / 4} \pmod{p^e}$
for a prime $p \equiv 1 \pmod{4}$ and $e \ge 1$. -/
theorem two_pow_prime_pow_mul_sub_one_div_two_modEq {p e : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (he : 1 ≤ e) :
    (2 : ℤ) ^ (p ^ (e - 1) * (p - 1) / 2) ≡
      (-1 : ℤ) ^ ((p - 1) / 4) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 := five_le_of_mod_four hp hp1
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  have hmod_p : (2 : ℤ) ^ ((p - 1) / 2) ≡ (-1 : ℤ) ^ ((p - 1) / 4) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [show (p - 1) / 2 = p / 2 by omega]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h8_1 | h8_5
    · have hsq := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8_1)
      have heven : Even ((p - 1) / 4) := ⟨(p - 1) / 8, by omega⟩
      rw [(ZMod.euler_criterion p h2_ne).mp hsq, heven.neg_one_pow]
    · have hnsq : ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
      have hsq1 : ((2 : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
        rw [← pow_mul, show p / 2 * 2 = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one h2_ne
      have hodd : Odd ((p - 1) / 4) := ⟨(p - 5) / 8, by omega⟩
      rw [(sq_eq_one_iff.mp hsq1).resolve_left (mt (ZMod.euler_criterion p h2_ne).mpr hnsq),
        hodd.neg_one_pow]
  have hlift := pow_prime_pow_modEq_of_modEq hmod_p e he
  have hexp : ((p - 1) / 2) * p ^ (e - 1) = p ^ (e - 1) * (p - 1) / 2 := by
    have h2 := two_mul_half_totient_mul hp1 1 e; rw [one_mul] at h2
    exact Nat.mul_left_cancel (by decide : 0 < 2)
      (by rw [h2, ← mul_assoc, show 2 * ((p - 1) / 2) = p - 1 by omega, mul_comm])
  have hrhs : ((-1 : ℤ) ^ ((p - 1) / 4)) ^ (p ^ (e - 1)) = (-1 : ℤ) ^ ((p - 1) / 4) := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_pow_prime_pow_sub_one hp hp1 e]
  rwa [← pow_mul, hexp, hrhs] at hlift

/-- Prime-power Wilson congruence $((p - 1)!)^{p^{e-1}} \equiv -1 \pmod{p^e}$ for an odd prime $p$
and $e \ge 1$. -/
theorem factorial_prime_sub_one_pow_prime_pow_modEq {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) : (((p - 1)! : ℤ) ^ (p ^ (e - 1))) ≡ -1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hwilson : ((p - 1)! : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by rw [← ZMod.intCast_eq_intCast_iff]; simp
  have hlift := pow_prime_pow_modEq_of_modEq hwilson e he
  rwa [((hp.eq_two_or_odd'.resolve_left hp2).pow).neg_one_pow] at hlift

private lemma coprimeFactorial_add_mul_pow_modEq {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (U : ℕ) : ∀ a : ℕ, (Nat.coprimeFactorial p (U + a * p ^ e) : ℤ) ≡
      (-1 : ℤ) ^ a * (Nat.coprimeFactorial p U : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)]
  | 0 => by simp
  | a + 1 => by
    have : Fact p.Prime := ⟨hp⟩
    have ih := (coprimeFactorial_add_mul_pow_modEq hp hp2 he U a).neg
    have hmor := PadicInt.moritaSeq_add_pow_modEq (p := p) (m := e) he (Or.inl hp2)
      (U + a * p ^ e + 1)
    rw [show U + a * p ^ e + 1 + p ^ e = U + (a + 1) * p ^ e + 1 by ring,
      PadicInt.moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial,
      PadicInt.moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial, ← Nat.cast_pow,
      show U + (a + 1) * p ^ e + 1 = (U + a * p ^ e + 1) + p ^ e by ring, pow_add,
      ((hp.eq_two_or_odd'.resolve_left hp2).pow).neg_one_pow, mul_neg_one] at hmor
    have hm := hmor.mul_left ((-1 : ℤ) ^ (U + a * p ^ e + 1))
    have hsq : (-1 : ℤ) ^ (U + a * p ^ e + 1) * (-1 : ℤ) ^ (U + a * p ^ e + 1) = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
    have hl : (-1 : ℤ) ^ (U + a * p ^ e + 1) *
        (-(-1 : ℤ) ^ (U + a * p ^ e + 1) * (Nat.coprimeFactorial p (U + (a + 1) * p ^ e) : ℤ)) =
        -(Nat.coprimeFactorial p (U + (a + 1) * p ^ e) : ℤ) := by
      linear_combination -(Nat.coprimeFactorial p (U + (a + 1) * p ^ e) : ℤ) * hsq
    have hr : (-1 : ℤ) ^ (U + a * p ^ e + 1) *
        ((-1 : ℤ) ^ (U + a * p ^ e + 1) * (Nat.coprimeFactorial p (U + a * p ^ e) : ℤ)) =
        (Nat.coprimeFactorial p (U + a * p ^ e) : ℤ) := by
      linear_combination (Nat.coprimeFactorial p (U + a * p ^ e) : ℤ) * hsq
    rw [hl, hr] at hm
    rw [show -((-1 : ℤ) ^ a * (Nat.coprimeFactorial p U : ℤ)) =
      (-1 : ℤ) ^ (a + 1) * (Nat.coprimeFactorial p U : ℤ) by rw [pow_succ]; ring] at ih
    exact Int.ModEq.trans (by simpa only [neg_neg] using hm.neg) ih

end ElementaryCongruences

section TermCongruences

private lemma coord_le_sum_of_mem_oddPartitionTuples {N K : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ oddPartitionTuples N K) (p : ℕ) : c p ≤ K := by
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  by_cases hp : p ∈ Finset.Icc 1 N
  · rw [← hc.1.2.1]; exact Finset.single_le_sum (f := fun i ↦ c i) (fun _ _ ↦ Nat.zero_le _) hp
  · simp [Finsupp.notMem_support_iff.mp fun h ↦ hp (hc.1.1 h)]

private lemma oddPartition_support_subset_Icc_local {n k m : ℕ} {c : ℕ →₀ ℕ} (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    c.support ⊆ Finset.Icc 1 (2 * n - 2 * k + 1) := by
  have hc' : c ∈ oddPartitionTuples (2 * (n - k) + m) m :=
    (show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc
  intro i hi
  obtain ⟨_, _⟩ := (oddPartitionTuples_zero_one_bound hc' hc1).1 i (Finsupp.mem_support_iff.mp hi)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma oddPartitionTuples_sums_of_le {N K M : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ oddPartitionTuples N K) (hNM : N ≤ M) :
    c.support ⊆ Finset.Icc 1 M ∧ (∀ i ∈ c.support, Odd i) ∧
      ∑ i ∈ Finset.Icc 1 M, c i = K ∧ ∑ i ∈ Finset.Icc 1 M, i * c i = N := by
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨hsupp, hsumK, hsumN⟩, heven⟩
  have hsub := Finset.Icc_subset_Icc_right (a := 1) hNM
  refine ⟨hsupp.trans hsub, fun i hi ↦ Nat.not_even_iff_odd.mp fun hev ↦
    Finsupp.mem_support_iff.mp hi (heven i (hsupp hi) hev), ?_, ?_⟩
  · rw [← Finset.sum_subset hsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp fun hs ↦
      hi (hsupp hs)), hsumK]
  · rw [← Finset.sum_subset hsub (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp fun hs ↦
      hi (hsupp hs)]), hsumN]

private lemma mem_oddPartitionTuples_of_Icc {N K M : ℕ} {c : ℕ →₀ ℕ} (hNM : N ≤ M)
    (hsupp : c.support ⊆ Finset.Icc 1 M) (hodd : ∀ i ∈ c.support, Odd i)
    (hK : ∑ i ∈ Finset.Icc 1 M, c i = K) (hN : ∑ i ∈ Finset.Icc 1 M, i * c i = N) :
    c ∈ oddPartitionTuples N K := by
  have hsuppN : c.support ⊆ Finset.Icc 1 N := fun j hj ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsupp hj)).1,
      (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))).trans
        ((Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _)
          (hsupp hj)).trans_eq hN)⟩
  have hsub := Finset.Icc_subset_Icc_right (a := 1) hNM
  refine mem_oddPartitionTuples.mpr ⟨mem_partitionTuples.mpr ⟨hsuppN, ?_, ?_⟩, fun i _ hev ↦
    Finsupp.notMem_support_iff.mp fun hs ↦ Nat.not_even_iff_odd.mpr (hodd i hs) hev⟩
  · rw [Finset.sum_subset hsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp fun hs ↦
      hi (hsuppN hs)), hK]
  · rw [Finset.sum_subset hsub (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp fun hs ↦
      hi (hsuppN hs)]), hN]

private lemma prod_Icc_add_single_erase {α : Type*} [CommMonoid α] (f : ℕ → ℕ → α)
    (hf0 : ∀ i, f i 0 = 1) {A B p s : ℕ} {c : ℕ →₀ ℕ}
    (hAB : A ≤ B) (hc : c.support ⊆ Finset.Icc 1 A) (hp : p ∈ Finset.Icc 1 B) :
    (∏ i ∈ Finset.Icc 1 B, f i ((c + Finsupp.single p s) i) =
        f p (c p + s) * ∏ i ∈ (Finset.Icc 1 B).erase p, f i (c i)) ∧
      (∏ i ∈ Finset.Icc 1 A, f i (c i) =
        f p (c p) * ∏ i ∈ (Finset.Icc 1 B).erase p, f i (c i)) := by
  have hext : ∏ i ∈ Finset.Icc 1 A, f i (c i) = ∏ i ∈ Finset.Icc 1 B, f i (c i) :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right hAB) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp fun hs ↦ hi (hc hs), hf0]
  have her : ∏ i ∈ (Finset.Icc 1 B).erase p, f i ((c + Finsupp.single p s) i) =
      ∏ i ∈ (Finset.Icc 1 B).erase p, f i (c i) := Finset.prod_congr rfl fun i hi ↦ by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  exact ⟨by rw [← Finset.mul_prod_erase _ _ hp, her, Finsupp.add_apply, Finsupp.single_eq_same],
    by rw [hext, ← Finset.mul_prod_erase _ _ hp]⟩

/-- For a prime $p \equiv 1 \pmod{4}$, $e \ge 1$, $a \ge 1$, $n \ge e + 1$,
$1 \le k \le n + \frac{1}{2} a p^{e-1}(p - 1)$, and
$c \in \mathcal{P}^o_{2N - 2k + m, m}$ with $c_1 = 0$ and $c_p < a p^{e-1}$,
$p^e \mid p^{\lfloor 2k / p \rfloor} T(n + \frac{1}{2} a p^{e-1}(p - 1), k, m, c)$. -/
theorem mul_romikRInvSignedTerm_dvd_of_lt {p : ℕ} {y : ℕ → ℤ} {n k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (ha : 1 ≤ a) (hn : e + 1 ≤ n) (hk : 1 ≤ k)
    (hkN : k ≤ n + a * p ^ (e - 1) * (p - 1) / 2)
    (hc : c ∈ oddPartitionTuples (2 * (n + a * p ^ (e - 1) * (p - 1) / 2) - 2 * k + m) m)
    (hc1 : c 1 = 0) (hcp : c p < a * p ^ (e - 1)) :
    ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (2 * k / p) : ℕ) : ℤ) *
      romikRInvSignedTerm y (n + a * p ^ (e - 1) * (p - 1) / 2) k m c := by
  set N := n + a * p ^ (e - 1) * (p - 1) / 2; set l := 2 * k / p
  suffices hunsigned : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ l : ℕ) : ℤ) * romikRInvUnsignedTerm y N k m c by
    rw [romikRInvSignedTerm_def, show ((p ^ l : ℕ) : ℤ) *
        ((-1 : ℤ) ^ m * (2 ^ (N - k) : ℤ) * romikRInvUnsignedTerm y N k m c) =
      ((-1 : ℤ) ^ m * (2 ^ (N - k) : ℤ)) *
        (((p ^ l : ℕ) : ℤ) * romikRInvUnsignedTerm y N k m c) by ring]
    exact dvd_mul_of_dvd_right hunsigned _
  rcases le_or_gt e l with hle | hlt
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hle)) _
  · set M := 2 * N - 2 * k + m - p * c p
    rcases le_or_gt ((2 * e - 2 * l + 1) * p) M with hM_ge | hM_lt
    · have hdef := lem18_digit_defect_gt hp hp1 M
      have hdvd_el : ((p ^ (e - l) : ℕ) : ℤ) ∣ romikRInvUnsignedTerm y N k m c := by
        refine lem16_pow_dvd_of_lt_add_one hp hp1 hy hk hkN hc hc1 ?_
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
        have hM_q : (((2 * e - 2 * l + 1) * p : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 2 * l ≤ 2 * e),
          Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hM_q
        have hdiv_q : (e : ℚ) - (l : ℚ) - 1 ≤ (M : ℚ) / (2 * (p : ℚ)) - 3 / 2 := by
          rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
        rw [Nat.cast_sub hlt.le]
        have := Nat.cast_nonneg (α := ℚ) (Nat.padicCarries p (2 * N + m - 1 - p * c p) (p * c p))
        have := Nat.cast_nonneg (α := ℚ) (Nat.padicCarries p M (2 * k - 1))
        dsimp only [M] at hdiv_q hdef ⊢; linarith
      rw [show e = l + (e - l) by omega, pow_add, Nat.cast_mul]; exact mul_dvd_mul_left _ hdvd_el
    · have hp5 := five_le_of_mod_four hp hp1
      have h2N : 2 * N = 2 * n + a * p ^ (e - 1) * (p - 1) := by
        dsimp only [N]; rw [mul_add, two_mul_half_totient_mul hp1 a e]
      have hpcp_le := mul_coord_le_of_mem_oddPartitionTuples hc p
      have hcp_le_m := coord_le_sum_of_mem_oddPartitionTuples hc p
      have h2k_le : 2 * k ≤ l * p + (p - 1) := by
        have := Nat.mod_lt (2 * k) hp.pos
        have hdiv := Nat.div_add_mod (2 * k) p; rw [mul_comm p] at hdiv; dsimp only [l]; omega
      have hpe : a * p ^ e = a * p ^ (e - 1) * p := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, ← mul_assoc]
      have haux11 : a * p ^ e ≤ 2 * N + m - 1 := by
        have hz : (M : ℤ) < (((2 * e - 2 * l + 1) * p : ℕ) : ℤ) := Int.ofNat_lt.mpr hM_lt
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 2 * l ≤ 2 * e),
          Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hz
        have hM_def_z : (M : ℤ) = 2 * (n : ℤ) + (a : ℤ) * (p : ℤ) ^ (e - 1) * ((p : ℤ) - 1) -
            2 * (k : ℤ) + (m : ℤ) - (p : ℤ) * (c p : ℤ) := by
          dsimp only [M]; zify [hpcp_le, (by omega : 2 * k ≤ 2 * N), hp.one_le]
          rw [show (2 : ℤ) * (N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, h2N]
          push_cast [hp.one_le]; ring
        have hpm_nn : 0 ≤ (p : ℤ) * ((m : ℤ) - (c p : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg p) (by omega)
        have h2k_z : 2 * (k : ℤ) ≤ (l : ℤ) * (p : ℤ) + ((p : ℤ) - 1) := by
          have := Int.ofNat_le.mpr h2k_le; omega
        have hn_z : (e : ℤ) + 1 ≤ (n : ℤ) := by omega
        have hl_nn : 0 ≤ (l : ℤ) := Nat.cast_nonneg l
        have hnl_nn : 0 ≤ (2 * (n : ℤ) - 2 * (e : ℤ) - 2 + (l : ℤ)) * (p : ℤ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg p)
        set X : ℤ := 2 * (n : ℤ) + (m : ℤ) - 1 - (a : ℤ) * (p : ℤ) ^ (e - 1)
        have hident : ((p : ℤ) - 1) * (X + 1) + (M : ℤ) =
            2 * (n : ℤ) * (p : ℤ) + (p : ℤ) * ((m : ℤ) - (c p : ℤ)) - 2 * (k : ℤ) := by
          rw [hM_def_z]; dsimp only [X]; ring
        have hX1_pos : 0 < X + 1 := pos_of_mul_pos_right (by linarith : 0 < (p - 1 : ℤ) * _)
          (by omega)
        refine Int.ofNat_le.mp ?_
        rw [hpe, Nat.cast_sub (by omega : 1 ≤ 2 * N + m),
          show ((2 * N + m : ℕ) : ℤ) = ((2 * N : ℕ) : ℤ) + (m : ℤ) by push_cast; rfl, h2N]
        push_cast [hp.one_le]; dsimp only [X] at hX1_pos; linarith
      have hdiv_ge : a * p ^ (e - 1) ≤ (2 * N + m - 1) / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (hpe ▸ haux11)
      have hval_ge : e - 1 ≤ padicValNat p (a * p ^ (e - 1)) := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
        exact (hp.pow_dvd_iff_le_factorization
          (mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero))).mp (dvd_mul_left _ a)
      have hmb_ge : e ≤ modOneFourMaxBound p N m c := by
        rw [modOneFourMaxBound_def, ite_eq_left (hcp.trans_le hdiv_ge)]
        have hsup := Finset.le_sup (f := padicValNat p) (Finset.mem_Ioc.mpr ⟨hcp, hdiv_ge⟩); omega
      exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hmb_ge)).trans
        (lem13_pow_dvd hp hp1 hy hk hkN hc hc1)

/-- Modular vanishing of $p^{\lfloor 2k / p \rfloor} T(n + \frac{1}{2} a p^{e-1}(p - 1), k, m, c)$
modulo $p^e$ when $n \ge e + 1$ and $c_p < a p^{e-1}$. -/
theorem mul_romikRInvSignedTerm_modEq_zero_of_lt {p : ℕ} {y : ℕ → ℤ} {n k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (ha : 1 ≤ a) (hn : e + 1 ≤ n) (hk : 1 ≤ k)
    (hkN : k ≤ n + a * p ^ (e - 1) * (p - 1) / 2)
    (hc : c ∈ oddPartitionTuples (2 * (n + a * p ^ (e - 1) * (p - 1) / 2) - 2 * k + m) m)
    (hc1 : c 1 = 0) (hcp : c p < a * p ^ (e - 1)) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) *
        romikRInvSignedTerm y (n + a * p ^ (e - 1) * (p - 1) / 2) k m c ≡
      0 [ZMOD ((p ^ e : ℕ) : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr
    (mul_romikRInvSignedTerm_dvd_of_lt hp hp1 hy he ha hn hk hkN hc hc1 hcp)

private lemma factorial_mul_prod_Ioc {a b : ℕ} (hab : a ≤ b) :
    a ! * ∏ i ∈ Finset.Ioc a b, i = b ! := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.prod_Ioc_succ_top (Nat.le_of_lt_succ hlt), ← mul_assoc,
        ih (Nat.le_of_lt_succ hlt), Nat.factorial_succ, mul_comm]

private lemma prod_Ioc_add_right (a b d : ℕ) :
    ∏ j ∈ Finset.Ioc (a + d) (b + d), j = ∏ i ∈ Finset.Ioc a b, (i + d) :=
  (Finset.prod_bij (fun i _ ↦ i + d) (fun _ hi ↦ by rw [Finset.mem_Ioc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      rw [Finset.mem_Ioc] at hj
      exact ⟨j - d, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma add_single_mem_oddPartitionTuples {p n k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (ha : 1 ≤ a) (hkn : k ≤ n)
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    c + Finsupp.single p (a * p ^ (e - 1)) ∈
      oddPartitionTuples
        (2 * (n + a * p ^ (e - 1) * (p - 1) / 2) - 2 * k + (m + a * p ^ (e - 1)))
        (m + a * p ^ (e - 1)) ∧
      (c + Finsupp.single p (a * p ^ (e - 1))) 1 = 0 := by
  have hp5 := five_le_of_mod_four hp hp1
  set N := n + a * p ^ (e - 1) * (p - 1) / 2; set M' := m + a * p ^ (e - 1)
  have hpe := mul_totient_add_pow hp a e he
  have h2N : 2 * N = 2 * n + a * p ^ (e - 1) * (p - 1) := by
    dsimp only [N]; rw [mul_add, two_mul_half_totient_mul hp1 a e]
  have h2N_eq : 2 * N - 2 * k + M' = (2 * n - 2 * k + m) + a * p ^ e := by dsimp only [M']; omega
  have hp_le_ape : p ≤ a * p ^ e := by
    simpa using Nat.mul_le_mul ha (Nat.pow_le_pow_right hp.one_le he)
  have hp_mem : p ∈ Finset.Icc 1 (2 * N - 2 * k + M') := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨hsupp, hodd, hsumK, hsumN⟩ :=
    oddPartitionTuples_sums_of_le (M := 2 * N - 2 * k + M') hc (by omega)
  refine ⟨mem_oddPartitionTuples_of_Icc le_rfl (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
    · exact hsupp h1
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸ hp_mem
  · rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
    · exact hodd i h1
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸
        hp.eq_two_or_odd'.resolve_left (by omega)
  · simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, hsumK]
    rw [Finset.sum_eq_single p (fun _ _ hip ↦ Finsupp.single_eq_of_ne hip) (absurd hp_mem),
      Finsupp.single_eq_same]
  · simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib, hsumN]
    rw [Finset.sum_eq_single p (fun _ _ hip ↦ by rw [Finsupp.single_eq_of_ne hip, mul_zero])
      (absurd hp_mem), Finsupp.single_eq_same, h2N_eq]
    congr 1; rw [mul_comm p, mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  · rw [Finsupp.add_apply, hc1, Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ p), add_zero]

private lemma factorial_quot_shift_rel {p n k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (ha : 1 ≤ a) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hn : n < p ^ (e - 1) * (p - 1))
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    let s := a * p ^ (e - 1)
    let N := n + a * p ^ (e - 1) * (p - 1) / 2
    let ct : ℕ →₀ ℕ := c + Finsupp.single p s
    let U := 2 * n + m - 1; let B := U / p
    let Q := U ! / ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!))
    let Q' := (2 * N + (m + s) - 1)! /
      ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * N - 2 * k + 1), (i ! ^ ct i * (ct i)!))
    p ∈ Finset.Icc 1 (2 * N - 2 * k + 1) ∧
    (∀ i ∈ Finset.Ioc (c p) B,
      padicValNat p i ≤ e - 1 ∧ (i / p ^ padicValNat p i).Coprime p) ∧
    ((p - 1)!) ^ s * (∏ i ∈ Finset.Ioc (c p) B, (i / p ^ padicValNat p i)) *
        Nat.coprimeFactorial p U * Q' =
      (∏ i ∈ Finset.Ioc (c p) B,
          (i / p ^ padicValNat p i + a * p ^ (e - 1 - padicValNat p i))) *
        Nat.coprimeFactorial p (U + a * p ^ e) * Q := by
  intro s N ct U B Q Q'
  have hp5 := five_le_of_mod_four hp hp1
  obtain ⟨hct, hct1⟩ := add_single_mem_oddPartitionTuples hp hp1 he ha hkn hc hc1
  have h2N : 2 * N = 2 * n + a * p ^ (e - 1) * (p - 1) := by
    dsimp only [N]; rw [mul_add, two_mul_half_totient_mul hp1 a e]
  have hp_mem_S' : p ∈ Finset.Icc 1 (2 * N - 2 * k + 1) := by
    have : p - 1 ≤ a * p ^ (e - 1) * (p - 1) :=
      le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_pos ha (pow_pos hp.pos _))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set D := (2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!)
  set D' := (2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * N - 2 * k + 1), (i ! ^ ct i * (ct i)!)
  obtain ⟨hD1, hD2⟩ := prod_Icc_add_single_erase (fun i x ↦ i ! ^ x * x !) (fun _ ↦ by simp)
    (by omega) (oddPartition_support_subset_Icc_local hkn hc hc1) hp_mem_S'
  have hD_rel : D' * (c p)! = D * (p ! ^ s * (c p + s)!) := by
    dsimp only [D, D', ct]; rw [hD1, hD2, pow_add]; ring
  have hpe_eq : a * p ^ e = s * p := by
    dsimp only [s]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hU'_eq : 2 * N + (m + s) - 1 = U + a * p ^ e := by
    have := mul_totient_add_pow hp a e he; dsimp only [U, s]; omega
  have hcp_le_B : c p ≤ B := (Nat.le_div_iff_mul_le hp.pos).mpr
    (by have := mul_coord_le_of_mem_oddPartitionTuples hc p; dsimp only [U]; rw [mul_comm]; omega)
  have hD_pos : 0 < D := mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (Nat.factorial_pos i) _) (Nat.factorial_pos _))
  have hfac_U := Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp U
  have hfac_U' := Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp (U + a * p ^ e)
  rw [show (U + a * p ^ e) / p = B + s by rw [hpe_eq, Nat.add_mul_div_right _ _ hp.pos]] at hfac_U'
  have hDQ : D * Q = U ! := Nat.mul_div_cancel' (romikRInvUnsignedTerm_den_dvd hk hkn hc hc1)
  have hD'Q' : D' * Q' = (U + a * p ^ e)! :=
    hU'_eq ▸ Nat.mul_div_cancel' (romikRInvUnsignedTerm_den_dvd hk (by omega) hct hct1)
  have hstep1 : ((p - 1)!) ^ s * (c p + s)! * B ! * Nat.coprimeFactorial p U * Q' =
      (B + s)! * (c p)! * Nat.coprimeFactorial p (U + a * p ^ e) * Q := by
    have hp_fac : p ! ^ s = p ^ s * ((p - 1)!) ^ s := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ,
        Nat.sub_add_cancel hp.one_le, mul_pow]
    refine Nat.mul_left_cancel (mul_pos hD_pos (pow_pos hp.pos (B + s))) ?_
    calc (D * p ^ (B + s)) * (((p - 1)!) ^ s * (c p + s)! * B ! * Nat.coprimeFactorial p U * Q')
        = (D * (p ^ s * ((p - 1)!) ^ s * (c p + s)!)) * Q' *
            (p ^ B * B ! * Nat.coprimeFactorial p U) := by rw [pow_add]; ring
      _ = (D' * (c p)!) * Q' * U ! := by rw [← hp_fac, ← hD_rel, ← hfac_U]
      _ = (D' * Q') * (c p)! * (D * Q) := by rw [← hDQ]; ring
      _ = (D * p ^ (B + s)) *
            ((B + s)! * (c p)! * Nat.coprimeFactorial p (U + a * p ^ e) * Q) := by
          rw [hD'Q', hfac_U']; ring
  have hstep2 : ((p - 1)!) ^ s * (∏ i ∈ Finset.Ioc (c p) B, i) *
      Nat.coprimeFactorial p U * Q' =
      (∏ i ∈ Finset.Ioc (c p) B, (i + s)) * Nat.coprimeFactorial p (U + a * p ^ e) * Q := by
    have hBs_fac := factorial_mul_prod_Ioc (Nat.add_le_add_right hcp_le_B s)
    rw [prod_Ioc_add_right] at hBs_fac; rw [← factorial_mul_prod_Ioc hcp_le_B, ← hBs_fac] at hstep1
    exact Nat.mul_left_cancel (mul_pos (Nat.factorial_pos (c p + s)) (Nat.factorial_pos (c p)))
      (by linear_combination hstep1)
  have hm_le : m ≤ n - k := (oddPartitionTuples_zero_one_bound
    ((show 2 * n - 2 * k = 2 * (n - k) by omega) ▸ hc) hc1).2
  have hB_lt : B < p ^ e := by
    refine Nat.div_lt_of_lt_mul
      ((by dsimp only [U]; omega : U < 3 * (p ^ (e - 1) * (p - 1))).trans ?_)
    have h2 : p * p ^ e = p ^ (e - 1) * (p * p) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      ring
    have h3p : 3 * (p - 1) < p * p := (Nat.mul_le_mul_left 3 (Nat.sub_le p 1)).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (by decide : 3 < 5) hp.pos).trans_le
        (Nat.mul_le_mul_right p hp5))
    rw [h2, show 3 * (p ^ (e - 1) * (p - 1)) = p ^ (e - 1) * (3 * (p - 1)) by ring]
    exact Nat.mul_lt_mul_of_pos_left h3p (pow_pos hp.pos _)
  have hi_props : ∀ i ∈ Finset.Ioc (c p) B, padicValNat p i ≤ e - 1 ∧
      i = p ^ padicValNat p i * (i / p ^ padicValNat p i) ∧
      i + s = p ^ padicValNat p i *
        (i / p ^ padicValNat p i + a * p ^ (e - 1 - padicValNat p i)) ∧
      (i / p ^ padicValNat p i).Coprime p := by
    intro i hi; rw [Finset.mem_Ioc] at hi
    have hi_pos : 0 < i := by omega
    have hi_lt : i < p ^ e := hi.2.trans_lt hB_lt
    have hdvd_i : p ^ padicValNat p i ∣ i := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p i
    have hv_le : padicValNat p i ≤ e - 1 := by
      by_contra! hge
      have := Nat.le_of_dvd hi_pos ((pow_dvd_pow p (by omega : e ≤ padicValNat p i)).trans hdvd_i)
      omega
    have hi_eq : i = p ^ padicValNat p i * (i / p ^ padicValNat p i) :=
      (Nat.mul_div_cancel' hdvd_i).symm
    have his_eq : i + s = p ^ padicValNat p i *
        (i / p ^ padicValNat p i + a * p ^ (e - 1 - padicValNat p i)) := by
      dsimp only [s]; rw [mul_add, ← hi_eq, show p ^ (e - 1) =
        p ^ padicValNat p i * p ^ (e - 1 - padicValNat p i) by
          rw [← pow_add, Nat.add_sub_cancel' hv_le]]; ring
    have hndvd_u : ¬ (p ∣ i / p ^ padicValNat p i) := by
      rintro ⟨t, ht⟩
      have hi_t : i = p ^ (padicValNat p i + 1) * t := by
        rw [pow_succ, mul_assoc, ← ht, ← hi_eq]
      have hv1 : padicValNat p i + 1 ≤ padicValNat p i := by
        conv_rhs => rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
        exact (hp.pow_dvd_iff_le_factorization hi_pos.ne').mp ⟨t, hi_t⟩
      omega
    exact ⟨hv_le, hi_eq, his_eq, (hp.coprime_iff_not_dvd.mpr hndvd_u).symm⟩
  refine ⟨hp_mem_S', fun i hi ↦ ⟨(hi_props i hi).1, (hi_props i hi).2.2.2⟩, ?_⟩
  have hprod_i : ∏ i ∈ Finset.Ioc (c p) B, i = (∏ i ∈ Finset.Ioc (c p) B, p ^ padicValNat p i) *
      ∏ i ∈ Finset.Ioc (c p) B, (i / p ^ padicValNat p i) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi ↦ (hi_props i hi).2.1
  have hprod_is : ∏ i ∈ Finset.Ioc (c p) B, (i + s) =
      (∏ i ∈ Finset.Ioc (c p) B, p ^ padicValNat p i) *
        ∏ i ∈ Finset.Ioc (c p) B,
          (i / p ^ padicValNat p i + a * p ^ (e - 1 - padicValNat p i)) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi ↦ (hi_props i hi).2.2.1
  rw [hprod_i, hprod_is] at hstep2
  exact Nat.mul_left_cancel (Finset.prod_pos fun _ _ ↦ pow_pos hp.pos _)
    (by linear_combination hstep2)

/-- Twisted shift congruence for the signed partition summand: for a prime $p \equiv 1 \pmod{4}$,
$e \ge 1$, $a \ge 1$, $1 \le k \le n < p^{e-1}(p - 1)$, and $c \in \mathcal{P}^o_{2n - 2k + m, m}$
with $c_1 = 0$, adding $a p^{e-1}$ blocks of size $p$ multiplies
$p^{\lfloor 2k / p \rfloor} T(n, k, m, c)$ modulo $p^e$ by
$y((p - 1) / 2)^{a p^{e-1}} (-1)^{a (p - 5) / 4}$. -/
theorem mul_romikRInvSignedTerm_add_modEq {p : ℕ} {y : ℕ → ℤ} {n k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (ha : 1 ≤ a) (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n < p ^ (e - 1) * (p - 1))
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (hc1 : c 1 = 0) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) *
        romikRInvSignedTerm y (n + a * p ^ (e - 1) * (p - 1) / 2) k (m + a * p ^ (e - 1))
          (c + Finsupp.single p (a * p ^ (e - 1)) : ℕ →₀ ℕ) ≡
      y ((p - 1) / 2) ^ (a * p ^ (e - 1)) * (-1 : ℤ) ^ (a * ((p - 5) / 4)) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y n k m c)
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have hp5 := five_le_of_mod_four hp hp1
  obtain ⟨hp_mem_S', hi_props, hstep3⟩ := factorial_quot_shift_rel hp hp1 he ha hk hkn hn hc hc1
  set s := a * p ^ (e - 1); set H := p ^ (e - 1) * (p - 1) / 2
  set N := n + a * p ^ (e - 1) * (p - 1) / 2; set ct : ℕ →₀ ℕ := c + Finsupp.single p s
  set U := 2 * n + m - 1; set B := U / p
  have hN_eq : N = n + a * H := by dsimp only [N, H]; rw [mul_half_totient_eq hp1 a e]
  set Y := ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), y ((i - 1) / 2) ^ c i
  set Y' := ∏ i ∈ Finset.Icc 1 (2 * N - 2 * k + 1), y ((i - 1) / 2) ^ ct i
  obtain ⟨hY1, hY2⟩ := prod_Icc_add_single_erase (fun i x ↦ y ((i - 1) / 2) ^ x)
    (fun _ ↦ pow_zero _) (by omega) (oddPartition_support_subset_Icc_local hkn hc hc1) hp_mem_S'
  have hY'_eq : Y' = y ((p - 1) / 2) ^ s * Y := by
    dsimp only [Y, Y', ct]; rw [hY1, hY2, pow_add]; ring
  set Q := U ! / ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * n - 2 * k + 1), (i ! ^ c i * (c i)!))
  set Q' := (2 * N + (m + s) - 1)! /
    ((2 * k - 1)! * ∏ i ∈ Finset.Icc 1 (2 * N - 2 * k + 1), (i ! ^ ct i * (ct i)!))
  set U_prod : ℤ := ∏ i ∈ Finset.Ioc (c p) B, ((i / p ^ padicValNat p i : ℕ) : ℤ)
  set V_prod : ℤ := ∏ i ∈ Finset.Ioc (c p) B,
    (((i / p ^ padicValNat p i + a * p ^ (e - 1 - padicValNat p i)) : ℕ) : ℤ)
  set CF_U : ℤ := (Nat.coprimeFactorial p U : ℤ)
  set CF_U' : ℤ := (Nat.coprimeFactorial p (U + a * p ^ e) : ℤ)
  set L : ℤ := ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y N k (m + s) ct
  set R₀ : ℤ := ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y n k m c
  have hL_eq : L = ((p ^ (2 * k / p) : ℕ) : ℤ) * (-1 : ℤ) ^ m * (-1 : ℤ) ^ s * (2 ^ (n - k) : ℤ) *
      ((2 ^ H : ℤ) ^ a) * (Q' : ℤ) * (y ((p - 1) / 2) ^ s * Y) := by
    dsimp only [L]; rw [romikRInvSignedTerm_def, romikRInvUnsignedTerm_def]
    change ((p ^ (2 * k / p) : ℕ) : ℤ) * ((-1 : ℤ) ^ (m + s) * (2 ^ (N - k) : ℤ) * ((Q' : ℤ) * Y'))
      = _
    rw [hY'_eq, pow_add (-1 : ℤ), show N - k = (n - k) + a * H by rw [hN_eq]; omega,
      pow_add (2 : ℤ), mul_comm a H, pow_mul (2 : ℤ)]; ring
  have hR₀_eq : R₀ = ((p ^ (2 * k / p) : ℕ) : ℤ) * (-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * (Q : ℤ) *
      Y := by
    dsimp only [R₀]; rw [romikRInvSignedTerm_def, romikRInvUnsignedTerm_def]
    change ((p ^ (2 * k / p) : ℕ) : ℤ) * ((-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * ((Q : ℤ) * Y)) = _
    ring
  have hstep3_z : (((p - 1)! : ℤ) ^ s) * U_prod * CF_U * (Q' : ℤ) = V_prod * CF_U' * (Q : ℤ) := by
    dsimp only [U_prod, V_prod, CF_U, CF_U']
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using
      congrArg (Nat.cast (R := ℤ)) hstep3
  have hmaster : (((p - 1)! : ℤ) ^ s) * U_prod * CF_U * L =
      y ((p - 1) / 2) ^ s * (-1 : ℤ) ^ s * ((2 ^ H : ℤ) ^ a) * CF_U' * (V_prod * R₀) := by
    rw [hL_eq, hR₀_eq]
    linear_combination ((p ^ (2 * k / p) : ℕ) : ℤ) * (-1 : ℤ) ^ m * (-1 : ℤ) ^ s *
      (2 ^ (n - k) : ℤ) * ((2 ^ H : ℤ) ^ a) * (y ((p - 1) / 2) ^ s * Y) * hstep3_z
  set bmax := modOneFourMaxBound p n m c
  have hbmax_le : bmax ≤ e := by
    dsimp only [bmax]; rw [modOneFourMaxBound_def]; split_ifs with hlt_cp
    · have hsup := Finset.sup_le (s := Finset.Ioc (c p) B) fun i hi ↦ (hi_props i hi).1
      dsimp only [B, U] at hsup; omega
    · exact Nat.zero_le e
  have hVR_mod : V_prod * R₀ ≡ U_prod * R₀ [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    have hdvd_R₀ : ((p ^ bmax : ℕ) : ℤ) ∣ R₀ := by
      dsimp only [R₀]; rw [romikRInvSignedTerm_def, show ((p ^ (2 * k / p) : ℕ) : ℤ) *
          ((-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ) * romikRInvUnsignedTerm y n k m c) =
        ((-1 : ℤ) ^ m * (2 ^ (n - k) : ℤ)) *
          (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvUnsignedTerm y n k m c) by ring]
      exact dvd_mul_of_dvd_right (lem13_pow_dvd hp hp1 hy hk hkn hc hc1) _
    have hVU_mod : V_prod ≡ U_prod [ZMOD ((p ^ (e - bmax) : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; dsimp only [V_prod, U_prod]
      simp only [Int.cast_prod, Int.cast_natCast]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hlt_cp : c p < B := by have := Finset.mem_Ioc.mp hi; omega
      have hbmax_ge : 1 + padicValNat p i ≤ bmax := by
        dsimp only [bmax]; rw [modOneFourMaxBound_def, ite_eq_left hlt_cp]
        exact Nat.add_le_add_left (Finset.le_sup (f := padicValNat p) hi) 1
      have hdvd_pow : p ^ (e - bmax) ∣ a * p ^ (e - 1 - padicValNat p i) :=
        dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) a
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_pow, add_zero]
    obtain ⟨t₁, ht₁⟩ := hVU_mod.symm.dvd; obtain ⟨t₂, ht₂⟩ := hdvd_R₀
    refine Int.modEq_iff_dvd.mpr ?_
    rw [show ((p ^ e : ℕ) : ℤ) = ((p ^ (e - bmax) : ℕ) : ℤ) * ((p ^ bmax : ℕ) : ℤ) by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hbmax_le],
      show U_prod * R₀ - V_prod * R₀ = -(V_prod - U_prod) * R₀ by ring, ht₁, ht₂]
    exact ⟨-(t₁ * t₂), by ring⟩
  have hwilson_a : (((p - 1)! : ℤ) ^ s) ≡ (-1 : ℤ) ^ a [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    dsimp only [s]; rw [mul_comm, pow_mul]
    exact (factorial_prime_sub_one_pow_prime_pow_modEq hp (by omega) he).pow a
  have hneg1_s : (-1 : ℤ) ^ s = (-1 : ℤ) ^ a := by
    dsimp only [s]; rw [mul_comm, pow_mul, neg_one_pow_prime_pow_sub_one hp hp1 e]
  have h2H_a : ((2 ^ H : ℤ) ^ a) ≡ (-1 : ℤ) ^ (a * ((p - 1) / 4)) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    rw [mul_comm a, pow_mul (-1 : ℤ)]
    exact (two_pow_prime_pow_mul_sub_one_div_two_modEq hp hp1 he).pow a
  have hCF_mod : CF_U' ≡ (-1 : ℤ) ^ a * CF_U [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    coprimeFactorial_add_mul_pow_modEq hp (by omega) he U a
  have hlhs_mod := ((hwilson_a.mul_right U_prod).mul_right CF_U).mul_right L
  have hrhs_mod : y ((p - 1) / 2) ^ s * (-1 : ℤ) ^ s * ((2 ^ H : ℤ) ^ a) * CF_U' * (V_prod * R₀) ≡
      ((-1 : ℤ) ^ a * U_prod * CF_U) *
        (y ((p - 1) / 2) ^ s * (-1 : ℤ) ^ (a * ((p - 5) / 4)) * R₀) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    rw [hneg1_s]
    have hm1 := (((Int.ModEq.refl (y ((p - 1) / 2) ^ s * (-1 : ℤ) ^ a)).mul h2H_a).mul hCF_mod).mul
      hVR_mod
    have hsign : (-1 : ℤ) ^ (a * ((p - 1) / 4)) * (-1 : ℤ) ^ a =
        (-1 : ℤ) ^ (a * ((p - 5) / 4)) := by
      rw [show (p - 1) / 4 = (p - 5) / 4 + 1 by omega, mul_add, mul_one, pow_add, mul_assoc,
        ← pow_add, ← two_mul, (even_two_mul a).neg_one_pow, mul_one]
    rwa [show y ((p - 1) / 2) ^ s * (-1 : ℤ) ^ a * (-1 : ℤ) ^ (a * ((p - 1) / 4)) *
        ((-1 : ℤ) ^ a * CF_U) * (U_prod * R₀) = ((-1 : ℤ) ^ a * U_prod * CF_U) *
          (y ((p - 1) / 2) ^ s * ((-1 : ℤ) ^ (a * ((p - 1) / 4)) * (-1 : ℤ) ^ a) * R₀) by ring,
      hsign] at hm1
  have hcomb := hlhs_mod.symm.trans (hmaster ▸ hrhs_mod)
  have hcop_neg1 : IsCoprime ((-1 : ℤ) ^ a) ((p ^ e : ℕ) : ℤ) :=
    ⟨(-1 : ℤ) ^ a, 0, by rw [← pow_add, ← two_mul, (even_two_mul a).neg_one_pow]; ring⟩
  have hcop_U : IsCoprime U_prod ((p ^ e : ℕ) : ℤ) := by
    have hnat := (Nat.coprime_prod_left_iff.mpr fun i hi ↦ (hi_props i hi).2).pow_right e
    simpa only [U_prod, Nat.cast_prod] using hnat.isCoprime
  have hcop_CF : IsCoprime CF_U ((p ^ e : ℕ) : ℤ) := by
    simpa only [CF_U] using ((Nat.coprime_coprimeFactorial hp U).pow_right e).isCoprime
  exact Int.modEq_iff_dvd.mpr
    (((hcop_neg1.mul_left hcop_U).mul_left hcop_CF).symm.dvd_of_dvd_mul_left
      (by simpa only [mul_sub] using Int.modEq_iff_dvd.mp hcomb))

end TermCongruences

section MatrixTwistedPeriodicity

private lemma mul_pred_coord_le_two_sub {n k m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ oddPartitionTuples (2 * n - 2 * k + m) m) (p : ℕ) :
    (p - 1) * c p ≤ 2 * n - 2 * k := by
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨hsupp, hsumK, hsumN⟩, _⟩
  set S := Finset.Icc 1 (2 * n - 2 * k + m)
  have hsum_diff : ∑ i ∈ S, (i - 1) * c i = 2 * n - 2 * k := by
    have hadd : ∑ i ∈ S, (i - 1) * c i + ∑ i ∈ S, c i = ∑ i ∈ S, i * c i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by zify [(Finset.mem_Icc.mp hi).1]; ring
    rw [hsumK, hsumN] at hadd; omega
  by_cases hpS : p ∈ S
  · rw [← hsum_diff]
    exact Finset.single_le_sum (f := fun i ↦ (i - 1) * c i) (fun _ _ ↦ Nat.zero_le _) hpS
  · simp [Finsupp.notMem_support_iff.mp fun hs ↦ hpS (hsupp hs)]

private lemma sub_single_mem_oddPartitionTuples {p n₀ k m e a : ℕ} {c : ℕ →₀ ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (ha : 1 ≤ a)
    (hc : c ∈ oddPartitionTuples (2 * (n₀ + a * p ^ (e - 1) * (p - 1) / 2) - 2 * k + m) m)
    (hc1 : c 1 = 0) (hcp : a * p ^ (e - 1) ≤ c p) (hkn₀ : k ≤ n₀) :
    m - a * p ^ (e - 1) ≤ n₀ - k ∧
      c.update p (c p - a * p ^ (e - 1)) ∈
        oddPartitionTuples (2 * n₀ - 2 * k + (m - a * p ^ (e - 1))) (m - a * p ^ (e - 1)) ∧
      (c.update p (c p - a * p ^ (e - 1))) 1 = 0 ∧
      c.update p (c p - a * p ^ (e - 1)) + Finsupp.single p (a * p ^ (e - 1)) = c := by
  have hp5 := five_le_of_mod_four hp hp1
  set s := a * p ^ (e - 1); set N := n₀ + a * p ^ (e - 1) * (p - 1) / 2
  set m₀ := m - s; set c₀ := c.update p (c p - s)
  have hs_pos : 1 ≤ s := Nat.mul_pos ha (pow_pos hp.pos _)
  have hm_ge : s ≤ m := hcp.trans (coord_le_sum_of_mem_oddPartitionTuples hc p)
  have hc₀_add : c₀ + Finsupp.single p s = c := by
    have hsub : c p - s + s = c p := Nat.sub_add_cancel hcp
    ext i; by_cases hip : i = p
    · subst hip; simp [c₀, hsub]
    · simp [c₀, hip]
  obtain ⟨hsupp, hodd, hsumK, hsumN⟩ := oddPartitionTuples_sums_of_le hc le_rfl
  have hp_mem_big : p ∈ Finset.Icc 1 (2 * N - 2 * k + m) :=
    hsupp (Finsupp.mem_support_iff.mpr (by omega))
  have h2N : 2 * N = 2 * n₀ + a * p ^ (e - 1) * (p - 1) := by
    dsimp only [N]; rw [mul_add, two_mul_half_totient_mul hp1 a e]
  have hpe : a * p ^ (e - 1) * (p - 1) + s = p * s := by
    dsimp only [s]; rw [mul_totient_add_pow hp a e he]
    conv_rhs => rw [mul_comm, mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hsupp_sub : c₀.support ⊆ c.support := fun j hj ↦ by
    have hle : c₀ j ≤ c j := by
      dsimp only [c₀]; by_cases hjp : j = p <;> [subst hjp; skip] <;> simp [*]
    exact Finsupp.mem_support_iff.mpr
      (Nat.ne_of_gt ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)).trans_le hle))
  have hc₀_mem : c₀ ∈ oddPartitionTuples (2 * n₀ - 2 * k + m₀) m₀ := by
    refine mem_oddPartitionTuples_of_Icc (by dsimp only [m₀]; omega) (hsupp_sub.trans hsupp)
      (fun i hi ↦ hodd i (hsupp_sub hi)) ?_ ?_
    · have hsp : ∑ i ∈ Finset.Icc 1 (2 * N - 2 * k + m), c₀ i + s =
          ∑ i ∈ Finset.Icc 1 (2 * N - 2 * k + m), c i := by
        conv_rhs => rw [← hc₀_add]
        simp_rw [Finsupp.add_apply, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_eq_single p (fun _ _ hip ↦ Finsupp.single_eq_of_ne hip) (absurd hp_mem_big),
          Finsupp.single_eq_same]
      rw [hsumK] at hsp; dsimp only [m₀]; omega
    · have hsp : ∑ i ∈ Finset.Icc 1 (2 * N - 2 * k + m), i * c₀ i + p * s =
          ∑ i ∈ Finset.Icc 1 (2 * N - 2 * k + m), i * c i := by
        conv_rhs => rw [← hc₀_add]
        simp_rw [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_eq_single p (fun _ _ hip ↦ by rw [Finsupp.single_eq_of_ne hip, mul_zero])
          (absurd hp_mem_big), Finsupp.single_eq_same]
      rw [hsumN] at hsp; dsimp only [m₀] at hsp ⊢; omega
  have hc₀1 : c₀ 1 = 0 := by simp [c₀, show (1 : ℕ) ≠ p by omega, hc1]
  have hc₀' : c₀ ∈ oddPartitionTuples (2 * (n₀ - k) + m₀) m₀ :=
    (show 2 * n₀ - 2 * k = 2 * (n₀ - k) by omega) ▸ hc₀_mem
  exact ⟨(oddPartitionTuples_zero_one_bound hc₀' hc₀1).2, hc₀_mem, hc₀1, hc₀_add⟩

/-- Multi-step twisted shift congruence for $R_y^{-1}$ modulo $p^e$: for $p \equiv 1 \pmod{4}$,
$e \ge 1$, $k \ge 1$, $e + 1 \le n < p^{e-1}(p - 1)$, and any $a \ge 0$, shifting $2n$ by
$a p^{e-1}(p - 1)$ multiplies $p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k)$ modulo $p^e$ by
$y((p - 1) / 2)^{a p^{e-1}} (-1)^{a (p - 5) / 4}$. -/
theorem mul_romikRInvOf_add_mul_totient_modEq {p : ℕ} {y : ℕ → ℤ} {n k e a : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (hk : 1 ≤ k) (hn_lo : e + 1 ≤ n) (hn_hi : n < p ^ (e - 1) * (p - 1)) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n + a * p ^ (e - 1) * (p - 1)) (2 * k) ≡
      y ((p - 1) / 2) ^ (a * p ^ (e - 1)) * (-1 : ℤ) ^ (a * ((p - 5) / 4)) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n) (2 * k))
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  · have hp5 := five_le_of_mod_four hp hp1
    set N := n + a * p ^ (e - 1) * (p - 1) / 2
    have h2N : 2 * n + a * p ^ (e - 1) * (p - 1) = 2 * N := by
      dsimp only [N]; rw [mul_add, two_mul_half_totient_mul hp1 a e]
    rw [h2N]
    rcases lt_or_ge N k with hNk | hkN
    · rw [romikRInvOf_eq_zero_of_lt y (by omega : 2 * N < 2 * k),
        romikRInvOf_eq_zero_of_lt y (by omega : 2 * n < 2 * k)]; simp
    · rcases lt_or_ge n k with hnk | hkn
      · rw [romikRInvOf_eq_zero_of_lt y (by omega : 2 * n < 2 * k), mul_zero, mul_zero,
          romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm y hk hkN, Finset.mul_sum]
        refine Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun m _ ↦ ?_)
        rw [Finset.mul_sum]; refine Finset.dvd_sum fun c hc ↦ ?_
        rw [Finset.mem_filter] at hc
        have hcp_mul := mul_pred_coord_le_two_sub hc.1 p
        have hcp_lt : c p < a * p ^ (e - 1) := by
          by_contra! hge
          have hle : a * p ^ (e - 1) * (p - 1) ≤ (p - 1) * c p :=
            mul_comm (p - 1) (c p) ▸ Nat.mul_le_mul_right (p - 1) hge
          omega
        exact mul_romikRInvSignedTerm_dvd_of_lt hp hp1 hy he ha_pos hn_lo hk hkN hc.1 hc.2 hcp_lt
      · rw [romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm y hk hkN,
          romikRInvOf_two_mul_eq_sum_romikRInvSignedTerm y hk hkn, Finset.mul_sum, Finset.mul_sum]
        let F_N (m : ℕ) := (oddPartitionTuples (2 * N - 2 * k + m) m).filter (fun c ↦ c 1 = 0)
        let F_n (m₀ : ℕ) := (oddPartitionTuples (2 * n - 2 * k + m₀) m₀).filter (fun c₀ ↦ c₀ 1 = 0)
        have hsum_mod : ∑ m ∈ Finset.range (N - k + 1),
              ((p ^ (2 * k / p) : ℕ) : ℤ) * ∑ c ∈ F_N m, romikRInvSignedTerm y N k m c ≡
            ∑ m ∈ Finset.range (N - k + 1),
              ∑ c ∈ (F_N m).filter (fun c ↦ ¬ c p < a * p ^ (e - 1)),
                ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y N k m c
            [ZMOD ((p ^ e : ℕ) : ℤ)] := modEq_sum _ fun m _ ↦ by
          rw [Finset.mul_sum,
            ← Finset.sum_filter_add_sum_filter_not (F_N m) (fun c ↦ c p < a * p ^ (e - 1))]
          have hvanish : ((p ^ e : ℕ) : ℤ) ∣ ∑ c ∈ (F_N m).filter (fun c ↦ c p < a * p ^ (e - 1)),
              ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y N k m c :=
            Finset.dvd_sum fun c hc ↦ by
              simp only [F_N, Finset.mem_filter] at hc
              exact mul_romikRInvSignedTerm_dvd_of_lt hp hp1 hy he ha_pos hn_lo hk hkN
                hc.1.1 hc.1.2 hc.2
          simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hvanish).add_right _
        refine hsum_mod.trans ?_
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
        set S₁ := (Finset.range (N - k + 1)).sigma
          (fun m ↦ (F_N m).filter (fun c ↦ ¬ c p < a * p ^ (e - 1)))
        set S₀ := (Finset.range (n - k + 1)).sigma F_n
        let fwd : (m₀ : ℕ) × (ℕ →₀ ℕ) → (m : ℕ) × (ℕ →₀ ℕ) :=
          fun x ↦ ⟨x.1 + a * p ^ (e - 1), x.2 + Finsupp.single p (a * p ^ (e - 1))⟩
        have hbij_eq : ∑ x ∈ S₁, ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvSignedTerm y N k x.1 x.2 =
            ∑ y₀ ∈ S₀, ((p ^ (2 * k / p) : ℕ) : ℤ) *
              romikRInvSignedTerm y N k (fwd y₀).1 (fwd y₀).2 := by
          refine (Finset.sum_bij (fun y₀ _ ↦ fwd y₀) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
          · rintro ⟨m₀, c₀⟩ hy₀
            simp only [S₀, F_n, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy₀
            obtain ⟨hct, hct1⟩ :=
              add_single_mem_oddPartitionTuples hp hp1 he ha_pos hkn hy₀.2.1 hy₀.2.2
            have hs_le_H : a * p ^ (e - 1) ≤ a * p ^ (e - 1) * (p - 1) / 2 := by
              rw [← mul_half_totient_eq hp1 a e]; refine Nat.mul_le_mul_left a ?_
              have h2 := two_mul_half_totient_mul hp1 1 e; rw [one_mul] at h2
              have : 2 * p ^ (e - 1) ≤ 2 * (p ^ (e - 1) * (p - 1) / 2) := by
                rw [h2, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
              omega
            simp only [S₁, F_N, fwd, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
            exact ⟨by dsimp only [N]; omega, ⟨hct, hct1⟩, by simp⟩
          · rintro ⟨m₁, c₁⟩ _ ⟨m₂, c₂⟩ _ heq
            simp only [fwd, Sigma.mk.injEq, heq_iff_eq] at heq
            exact congrArg₂ Sigma.mk (Nat.add_right_cancel heq.1) (add_right_cancel heq.2)
          · rintro ⟨m, c⟩ hx
            simp only [S₁, F_N, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
            have hcp_ge : a * p ^ (e - 1) ≤ c p := not_lt.mp hx.2.2
            have hm_ge := hcp_ge.trans (coord_le_sum_of_mem_oddPartitionTuples hx.2.1.1 p)
            obtain ⟨hm₀_le, hc₀_mem, hc₀1, hc₀_add⟩ :=
              sub_single_mem_oddPartitionTuples hp hp1 he ha_pos hx.2.1.1 hx.2.1.2 hcp_ge hkn
            refine ⟨⟨m - a * p ^ (e - 1), c.update p (c p - a * p ^ (e - 1))⟩, ?_, ?_⟩
            · simp only [S₀, F_n, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
              exact ⟨by omega, hc₀_mem, hc₀1⟩
            · simp only [fwd, Sigma.mk.injEq, heq_iff_eq]; exact ⟨by omega, hc₀_add⟩
        rw [hbij_eq]; refine modEq_sum _ fun y₀ hy₀ ↦ ?_; rcases y₀ with ⟨m₀, c₀⟩
        simp only [S₀, F_n, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy₀
        exact mul_romikRInvSignedTerm_add_modEq hp hp1 hy he ha_pos hk hkn hn_hi hy₀.2.1 hy₀.2.2

/-- Maximal-reduction congruence for $R_y^{-1}$ modulo $p^e$: for $p \equiv 1 \pmod{4}$, $e \ge 1$,
$k \ge 1$, $n \ge e + 1$, and $a$ maximal such that $n - \frac{1}{2} a p^{e-1}(p - 1) \ge e + 1$,
$p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k) \equiv y((p - 1) / 2)^{a p^{e-1}} (-1)^{a (p - 5) / 4}
p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n - a p^{e-1}(p - 1), 2k) \pmod{p^e}$. -/
theorem mul_romikRInvOf_sub_max_totient_modEq {p : ℕ} {y : ℕ → ℤ} {n k e a : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (hk : 1 ≤ k) (ha_le : e + 1 + a * (p ^ (e - 1) * (p - 1) / 2) ≤ n)
    (ha_max : n < e + 1 + (a + 1) * (p ^ (e - 1) * (p - 1) / 2)) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n) (2 * k) ≡
      y ((p - 1) / 2) ^ (a * p ^ (e - 1)) * (-1 : ℤ) ^ (a * ((p - 5) / 4)) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n - a * p ^ (e - 1) * (p - 1)) (2 * k))
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  set H := p ^ (e - 1) * (p - 1) / 2; set n₀ := n - a * H
  have he1_le_H := add_one_le_half_totient hp hp1 e he
  have h2H : 2 * H = p ^ (e - 1) * (p - 1) := by simpa [H] using two_mul_half_totient_mul hp1 1 e
  have hn₀_hi : n₀ < p ^ (e - 1) * (p - 1) := by have := add_one_mul a H; omega
  have h2aH : 2 * (a * H) = a * p ^ (e - 1) * (p - 1) := by
    dsimp only [H]; rw [mul_half_totient_eq hp1 a e, two_mul_half_totient_mul hp1 a e]
  rw [show 2 * n - a * p ^ (e - 1) * (p - 1) = 2 * n₀ by omega,
    show 2 * n = 2 * n₀ + a * p ^ (e - 1) * (p - 1) by omega]
  exact mul_romikRInvOf_add_mul_totient_modEq hp hp1 hy he hk (by omega) hn₀_hi

/-- Twisted prime-power periodicity of $p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k)$ modulo $p^e$
for a prime $p \equiv 1 \pmod{4}$ and $n \ge e + 1$, whenever $p^r \mid y(j)$ for all
$j \ge \lceil r p / 2 \rceil$. -/
theorem mul_romikRInvOf_add_totient_modEq {p : ℕ} {y : ℕ → ℤ} {n k e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (hk : 1 ≤ k) (hn : e + 1 ≤ n) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n + p ^ (e - 1) * (p - 1)) (2 * k) ≡
      y ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n) (2 * k))
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  set H := p ^ (e - 1) * (p - 1) / 2
  have he1_le_H := add_one_le_half_totient hp hp1 e he
  set a := (n - (e + 1)) / H; set n₀ := (e + 1) + (n - (e + 1)) % H
  have hn_eq : n = n₀ + a * H := by
    have hdiv := Nat.mod_add_div (n - (e + 1)) H
    dsimp only [n₀, a]; rw [mul_comm H] at hdiv; omega
  have h2H : 2 * H = p ^ (e - 1) * (p - 1) := by simpa [H] using two_mul_half_totient_mul hp1 1 e
  have hn₀_lo : e + 1 ≤ n₀ := Nat.le_add_right _ _
  have hn₀_hi : n₀ < p ^ (e - 1) * (p - 1) := by
    have := Nat.mod_lt (n - (e + 1)) (by omega : 0 < H); dsimp only [n₀]; omega
  have h2n : 2 * n = 2 * n₀ + a * p ^ (e - 1) * (p - 1) := by
    rw [hn_eq, mul_add, show 2 * (a * H) = a * (2 * H) by ring, h2H, mul_assoc]
  have hm0 := mul_romikRInvOf_add_mul_totient_modEq hp hp1 hy he hk hn₀_lo hn₀_hi (a := a)
  have hm1 := mul_romikRInvOf_add_mul_totient_modEq hp hp1 hy he hk hn₀_lo hn₀_hi (a := a + 1)
  rw [show 2 * n + p ^ (e - 1) * (p - 1) = 2 * n₀ + (a + 1) * p ^ (e - 1) * (p - 1) by
    rw [h2n]; ring]
  refine hm1.trans ?_
  rw [show y ((p - 1) / 2) ^ ((a + 1) * p ^ (e - 1)) * (-1 : ℤ) ^ ((a + 1) * ((p - 5) / 4)) *
      (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n₀) (2 * k)) =
    (y ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4)) *
      (y ((p - 1) / 2) ^ (a * p ^ (e - 1)) * (-1 : ℤ) ^ (a * ((p - 5) / 4)) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n₀) (2 * k))) by
      rw [add_one_mul a, add_one_mul a, pow_add, pow_add]; ring, h2n]
  exact hm0.symm.mul_left _

private lemma mul_romikRInvOf_add_iter_half_totient_modEq {p : ℕ} {y : ℕ → ℤ} {n k e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (he : 1 ≤ e) (hk : 1 ≤ k) (hn : e + 1 ≤ n) :
    ∀ t : ℕ, ((p ^ (2 * k / p) : ℕ) : ℤ) *
        romikRInvOf y (2 * (n + t * (p ^ (e - 1) * (p - 1) / 2))) (2 * k) ≡
      (y ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4)) ^ t *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n) (2 * k))
      [ZMOD ((p ^ e : ℕ) : ℤ)]
  | 0 => by simp
  | t + 1 => by
    set H := p ^ (e - 1) * (p - 1) / 2
    have h2H : 2 * H = p ^ (e - 1) * (p - 1) := by simpa [H] using two_mul_half_totient_mul hp1 1 e
    have ih := mul_romikRInvOf_add_iter_half_totient_modEq hp hp1 hy he hk hn t
    dsimp only [H] at ih ⊢
    have hstep := mul_romikRInvOf_add_totient_modEq hp hp1 hy he hk (by omega : e + 1 ≤ n + t * H)
    rw [show 2 * (n + (t + 1) * H) = 2 * (n + t * H) + p ^ (e - 1) * (p - 1) by
      rw [add_one_mul, ← add_assoc, mul_add, h2H]]
    exact hstep.trans (by rw [pow_succ', mul_assoc (_ * _)]; exact ih.mul_left _)

/-- If $p \equiv 1 \pmod{4}$ is prime, $p^r \mid y(j)$ for $j \ge \lceil r p / 2 \rceil$, and
$y((p - 1) / 2)$ is a quadratic residue modulo $p$ coprime to $p$, then
$p^{\lfloor 2k / p \rfloor} R_y^{-1}(2n, 2k)$ is purely periodic in $n \ge e + 1$ modulo $p^e$
with period $\frac{1}{4} p^{e-1} (p - 1)^2$. -/
theorem mul_romikRInvOf_periodic_of_mod_four_eq_one {p : ℕ} {y : ℕ → ℤ} {n k e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1)
    (hy : ∀ r j : ℕ, (r * p + 1) / 2 ≤ j → ((p ^ r : ℕ) : ℤ) ∣ y j)
    (hsq : IsSquare (y ((p - 1) / 2) : ZMod p)) (hcop : IsCoprime (y ((p - 1) / 2)) (p : ℤ))
    (he : 1 ≤ e) (hk : 1 ≤ k) (hn : e + 1 ≤ n) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) *
        romikRInvOf y (2 * (n + p ^ (e - 1) * (p - 1) ^ 2 / 4)) (2 * k) ≡
      ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInvOf y (2 * n) (2 * k) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hiter := mul_romikRInvOf_add_iter_half_totient_modEq hp hp1 hy he hk hn ((p - 1) / 2)
  rw [half_prime_sub_one_mul_half_totient hp1 e] at hiter
  have hy_ne : (y ((p - 1) / 2) : ZMod p) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rcases hcop with ⟨a, b, hab⟩; rw [hq] at hab
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨a * q + b, by linear_combination -hab⟩)
  have hy_mod_p : y ((p - 1) / 2) ^ ((p - 1) / 2) ≡ 1 [ZMOD (p : ℤ)] := by
    have heul := (ZMod.euler_criterion p hy_ne).mp hsq
    rw [show p / 2 = (p - 1) / 2 by omega] at heul
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact heul
  have hy_mod_pe : (y ((p - 1) / 2) ^ (p ^ (e - 1))) ^ ((p - 1) / 2) ≡
      1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    rw [← pow_mul, mul_comm, pow_mul]; simpa using pow_prime_pow_modEq_of_modEq hy_mod_p e he
  have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  have hfac1 : (y ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4)) ^ ((p - 1) / 2) ≡
      1 [ZMOD ((p ^ e : ℕ) : ℤ)] := by
    rw [mul_pow, ← pow_mul (-1 : ℤ), (heven.mul_left _).neg_one_pow, mul_one]; exact hy_mod_pe
  exact hiter.trans (by simpa only [one_mul] using hfac1.mul_right _)

/-- Twisted prime-power periodicity of $p^{\lfloor 2k / p \rfloor} R^{-1}(2n, 2k)$ modulo $p^e$
for a prime $p \equiv 1 \pmod{4}$ and $n \ge e + 1$. -/
theorem mul_romikRInv_add_totient_modEq {p n k e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (hk : 1 ≤ k) (hn : e + 1 ≤ n) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * n + p ^ (e - 1) * (p - 1)) (2 * k) ≡
      romikU ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4) *
        (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * n) (2 * k))
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  simp_rw [romikRInv_def]
  exact mul_romikRInvOf_add_totient_modEq hp hp1
    (fun r j hj ↦ romikU_dvd_prime_pow_of_mod_four_eq_one hp hp1 hj) he hk hn

/-- For a prime $p \equiv 1 \pmod{4}$, $e \ge 1$, and $k \ge 1$, the sequence
$p^{\lfloor 2k / p \rfloor} R^{-1}(2n, 2k)$ is purely periodic in $n \ge e + 1$ modulo $p^e$ with
period $\frac{1}{4} p^{e-1} (p - 1)^2$. -/
theorem mul_romikRInv_periodic_of_mod_four_eq_one {p n k e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (hk : 1 ≤ k) (hn : e + 1 ≤ n) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * (n + p ^ (e - 1) * (p - 1) ^ 2 / 4)) (2 * k) ≡
      ((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * n) (2 * k) [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  simp_rw [romikRInv_def]
  exact mul_romikRInvOf_periodic_of_mod_four_eq_one hp hp1
    (fun r j hj ↦ romikU_dvd_prime_pow_of_mod_four_eq_one hp hp1 hj)
    (isSquare_romikU_half_prime_sub_one_zmod hp hp1)
    (coprime_romikU_half_prime_sub_one hp hp1) he hk hn

end MatrixTwistedPeriodicity

section RomikDPeriodicity

private lemma romikD_modEq_sum_Ico_romikRInv_mul_romikV {p e N : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (hN : 1 ≤ N) :
    romikD N ≡ ∑ k ∈ Finset.Ico 1 ((e * p + 1) / 2), romikRInv (2 * N) (2 * k) * romikV k
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  rw [romikD_eq_sum_romikRInv_mul_romikV N]
  have hdrop0 : ∑ k ∈ Finset.range (N + 1), romikRInv (2 * N) (2 * k) * romikV k =
      ∑ k ∈ Finset.Ico 1 (N + 1), romikRInv (2 * N) (2 * k) * romikV k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1),
      mul_zero, show 2 * N = (2 * N - 1) + 1 by omega, romikRInv_succ_zero, zero_mul, zero_add]
  set T := max (N + 1) ((e * p + 1) / 2)
  have hext : ∑ k ∈ Finset.Ico 1 (N + 1), romikRInv (2 * N) (2 * k) * romikV k =
      ∑ k ∈ Finset.Ico 1 T, romikRInv (2 * N) (2 * k) * romikV k :=
    Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left _ _)) fun k hkT hkN ↦ by
      rw [Finset.mem_Ico] at hkT hkN
      rw [romikRInv_eq_zero_of_lt (by omega : 2 * N < 2 * k), zero_mul]
  rw [hdrop0, hext, ← Finset.sum_sdiff (Finset.Ico_subset_Ico_right (le_max_right _ _))]
  have hdvd_tail : ((p ^ e : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Ico 1 T \ Finset.Ico 1 ((e * p + 1) / 2),
        romikRInv (2 * N) (2 * k) * romikV k :=
    Finset.dvd_sum fun k hk ↦ by
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hk
      exact dvd_mul_of_dvd_right
        (romikV_dvd_prime_pow_of_mod_four_eq_one hp hp1 (by omega : (e * p + 1) / 2 ≤ k)) _
  simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr hdvd_tail).add_right _

private lemma pow_div_dvd_romikV {p k : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ((p ^ (2 * k / p) : ℕ) : ℤ) ∣ romikV k :=
  romikV_dvd_prime_pow_of_mod_four_eq_one hp hp1 (by have := Nat.div_mul_le_self (2 * k) p; omega)

/-- For every prime $p \equiv 1 \pmod{4}$ and $e \ge 1$, Romik's sequence $(d(n))_{n \ge e + 1}$
is purely periodic modulo $p^e$ with period length $\frac{1}{4} p^{e-1} (p - 1)^2$. -/
theorem romikD_periodic_prime_pow_of_mod_four_eq_one {p n e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (hn : e + 1 ≤ n) :
    romikD (n + p ^ (e - 1) * (p - 1) ^ 2 / 4) ≡ romikD n [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  set Δ := p ^ (e - 1) * (p - 1) ^ 2 / 4
  have h1 := romikD_modEq_sum_Ico_romikRInv_mul_romikV (e := e) hp hp1 (by omega : 1 ≤ n + Δ)
  have h2 := romikD_modEq_sum_Ico_romikRInv_mul_romikV (e := e) hp hp1 (by omega : 1 ≤ n)
  refine h1.trans ((modEq_sum _ fun k hk ↦ ?_).trans h2.symm)
  obtain ⟨vk, hvk⟩ := pow_div_dvd_romikV (k := k) hp hp1
  rw [hvk, ← mul_assoc, mul_comm (romikRInv _ _) ((p ^ (2 * k / p) : ℕ) : ℤ),
    ← mul_assoc, mul_comm (romikRInv _ _) ((p ^ (2 * k / p) : ℕ) : ℤ)]
  exact (mul_romikRInv_periodic_of_mod_four_eq_one hp hp1 he (Finset.mem_Ico.mp hk).1 hn).mul_right
    vk

/-- Half-totient twisted congruence for $d(n)$ in terms of $u((p - 1) / 2)$: for a prime
$p \equiv 1 \pmod{4}$, $e \ge 1$, and $n \ge e + 1$,
$d\big(n + \frac{1}{2} p^{e-1}(p - 1)\big) \equiv u\big(\frac{p - 1}{2}\big)^{p^{e-1}}
(-1)^{(p - 5) / 4} d(n) \pmod{p^e}$. -/
theorem romikD_add_half_totient_modEq_romikU {p n e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (hn : e + 1 ≤ n) :
    romikD (n + p ^ (e - 1) * (p - 1) / 2) ≡
      romikU ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4) * romikD n
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  set H := p ^ (e - 1) * (p - 1) / 2
  have h2H : 2 * H = p ^ (e - 1) * (p - 1) := by simpa [H] using two_mul_half_totient_mul hp1 1 e
  have h1 := romikD_modEq_sum_Ico_romikRInv_mul_romikV (e := e) hp hp1 (by omega : 1 ≤ n + H)
  have h2 := romikD_modEq_sum_Ico_romikRInv_mul_romikV (e := e) hp hp1 (by omega : 1 ≤ n)
  set fac := romikU ((p - 1) / 2) ^ (p ^ (e - 1)) * (-1 : ℤ) ^ ((p - 5) / 4)
  refine h1.trans (Int.ModEq.trans ?_ (h2.symm.mul_left fac))
  rw [Finset.mul_sum]; refine modEq_sum _ fun k hk ↦ ?_
  obtain ⟨vk, hvk⟩ := pow_div_dvd_romikV (k := k) hp hp1
  rw [mul_add 2 n H, h2H, hvk,
    show romikRInv (2 * n + p ^ (e - 1) * (p - 1)) (2 * k) * (((p ^ (2 * k / p) : ℕ) : ℤ) * vk) =
      (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * n + p ^ (e - 1) * (p - 1)) (2 * k)) * vk by
        ring,
    show fac * (romikRInv (2 * n) (2 * k) * (((p ^ (2 * k / p) : ℕ) : ℤ) * vk)) =
      (fac * (((p ^ (2 * k / p) : ℕ) : ℤ) * romikRInv (2 * n) (2 * k))) * vk by ring]
  exact (mul_romikRInv_add_totient_modEq hp hp1 he (Finset.mem_Ico.mp hk).1 hn).mul_right vk

/-- Half-totient prime-power twisted congruence for Romik's sequence $d(n)$: for every prime
$p \equiv 1 \pmod{4}$, $e \ge 1$, and $n \ge e + 1$,
$d\big(n + \frac{1}{2} p^{e-1}(p - 1)\big) \equiv (-1)^{(p - 5) / 4}
(3 \cdot 7 \cdot 11 \cdots (2p - 3))^{2 p^{e-1}} d(n) \pmod{p^e}$. -/
theorem romikD_add_half_totient_modEq {p n e : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) (he : 1 ≤ e) (hn : e + 1 ≤ n) :
    romikD (n + p ^ (e - 1) * (p - 1) / 2) ≡
      (-1 : ℤ) ^ ((p - 5) / 4) *
        (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (4 * (j : ℤ) - 1)) ^ (2 * p ^ (e - 1)) * romikD n
      [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have hp5 := five_le_of_mod_four hp hp1
  have hu_pi1 := pow_prime_pow_modEq_of_modEq (romikU_half_prime_sub_one_modEq hp (by omega)) e he
  have hpi1_eq : (pi1 ((p - 1) / 2) : ℤ) =
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (4 * (j : ℤ) - 1)) ^ 2 := by
    rw [pi1_def, Finset.prod_pow, Nat.cast_pow, Nat.cast_prod]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).1; omega)
  rw [hpi1_eq, ← pow_mul] at hu_pi1
  refine (romikD_add_half_totient_modEq_romikU hp hp1 he hn).trans ?_
  rw [mul_comm ((-1 : ℤ) ^ ((p - 5) / 4))]
  exact (hu_pi1.mul_right ((-1 : ℤ) ^ ((p - 5) / 4))).mul_right (romikD n)

end RomikDPeriodicity

end Papers.arxiv_2304_11471
end
