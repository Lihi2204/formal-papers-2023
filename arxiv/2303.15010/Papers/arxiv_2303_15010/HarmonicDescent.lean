module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Carofiglio, Luigi De Filpo,
   Alessandro Gambini, "$p$-adic valuation of harmonic sums and their connections with
   Wolstenholme primes", arXiv:2303.15010, https://arxiv.org/abs/2303.15010, DOI:
   https://doi.org/10.1007/s13226-023-00387-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2303_15010.PadicCongruences

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.NumberTheory.Harmonic.Int

/-!
# Harmonic Descent, the Eswarathasan–Levine Set, and Harmonic Primes

Harmonic-number $p$-adic descent theory, the Eswarathasan–Levine divisibility set $J_p$, concrete
determinations of $J_2$, $J_3$, and $J_5$, and the $5$-adic valuation table for
Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`), formalized in Lean with
standard axioms:

1. **Block and shift decompositions of harmonic numbers**:
   splitting $H(p n) = \frac{H(n)}{p} + \sum_{\ell=0}^{n-1} \sum_{k=1}^{p-1} \frac{1}{\ell p + k}$
   (`Papers.«arxiv-2303.15010».harmonic_mul_eq_div_add_sum`), shifting
   $H(p n + k) = H(p n) + \sum_{i=1}^k \frac{1}{p n + i}$
   (`Papers.«arxiv-2303.15010».harmonic_mul_add_eq`), and $p$-integrality of $H(k)$ for $k < p$
   (`Papers.«arxiv-2303.15010».zero_le_padicValRat_harmonic_of_lt`).
2. **Eswarathasan–Levine set $J_p$ and harmonic primes**:
   `Papers.«arxiv-2303.15010».harmonicDivisibleSet`
   ($J_p = \{n \ge 1 \mid p \mid \mathrm{num}(H(n))\}$), its $p$-adic valuation and
   `Papers.«arxiv-2303.15010».PadicBigO` characterizations, and
   `Papers.«arxiv-2303.15010».IsHarmonicPrime`.
3. **Prime-multiple and prime-power valuation descent**:
   the $O(p)$ relation for odd primes $p \ge 3$
   (`Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_sub_div_of_odd`), the $O(p^2)$ relation
   $H(p n) = \frac{H(n)}{p} + O(p^2)$ for primes $p \ge 5$
   (`Papers.«arxiv-2303.15010».padicBigO_two_harmonic_mul_sub_div`), exact single-step and
   prime-power valuation descent when $\nu_p(H(n)) \le 2$
   (`Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime`,
   `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul`), the lower bound
   $\nu_p(H(p n)) \ge 2$ when $\nu_p(H(n)) \ge 3$
   (`Papers.«arxiv-2303.15010».two_le_padicValRat_harmonic_mul_prime_of_three_le`),
   nonpositive-valuation shift descent
   (`Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_add_of_nonpos`), and
   $H(p^2 n) = \frac{H(n)}{p^2} + O(p)$
   (`Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_sq_mul_sub_div`).
4. **Shifted modulo-$p$ expansion and zero-valuation pattern**:
   $H(p n + k) = \frac{H(n)}{p} + H(k) + O(p)$
   (`Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub`,
   `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_odd`), the specialization
   $H(p n + k) = H(k) + O(p)$ when $\nu_p(H(p n)) \ge 1$
   (`Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_one_le`), and equality of the
   zero-valuation index sets in $\{1, \ldots, p - 1\}$
   (`Papers.«arxiv-2303.15010».filter_padicValRat_harmonic_mul_add_eq_zero`).
5. **Concrete divisibility sets and the $p = 5$ valuation table**:
   $J_2 = \emptyset$ (`Papers.«arxiv-2303.15010».harmonicDivisibleSet_two_eq_empty`),
   $\{p - 1, p(p - 1), p^2 - 1\} \subseteq J_p$ for $p \ge 5$
   (`Papers.«arxiv-2303.15010».triple_subset_harmonicDivisibleSet`), $J_3 = \{2, 7, 22\}$
   (`Papers.«arxiv-2303.15010».harmonicDivisibleSet_three_eq`), $J_5 = \{4, 20, 24\}$ and
   harmonicity of $5$ (`Papers.«arxiv-2303.15010».harmonicDivisibleSet_five_eq`,
   `Papers.«arxiv-2303.15010».isHarmonicPrime_five`), and the displayed rows of the $5$-adic
   valuation table (`Papers.«arxiv-2303.15010».table_five_padicValRat_harmonic`).

## Main declarations

* `Papers.«arxiv-2303.15010».harmonic_mul_add_eq`,
  `Papers.«arxiv-2303.15010».harmonic_mul_eq_div_add_sum`,
  `Papers.«arxiv-2303.15010».zero_le_padicValRat_harmonic_of_lt`
* `Papers.«arxiv-2303.15010».harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_def`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff_one_le_padicValRat`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff_padicBigO`,
  `Papers.«arxiv-2303.15010».IsHarmonicPrime`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_def`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_iff`
* `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_sub_div_of_odd`,
  `Papers.«arxiv-2303.15010».padicBigO_two_harmonic_mul_sub_div`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul`,
  `Papers.«arxiv-2303.15010».two_le_padicValRat_harmonic_mul_prime_of_three_le`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_add_of_nonpos`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_sq_mul_sub_div`
* `Papers.«arxiv-2303.15010».zero_le_padicValRat_harmonic_mul_of_mem_harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_odd`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_one_le`,
  `Papers.«arxiv-2303.15010».filter_padicValRat_harmonic_mul_add_eq_zero`
* `Papers.«arxiv-2303.15010».harmonicDivisibleSet_two_eq_empty`,
  `Papers.«arxiv-2303.15010».triple_subset_harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_three_eq`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_five_eq`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_five`,
  `Papers.«arxiv-2303.15010».table_five_padicValRat_harmonic`

## Source correspondence

* `main.tex`, Section 1 (lines 113–117):
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_def`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff_one_le_padicValRat`,
  `Papers.«arxiv-2303.15010».mem_harmonicDivisibleSet_iff_padicBigO`,
  `Papers.«arxiv-2303.15010».IsHarmonicPrime`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_def`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_iff`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_two_eq_empty`,
  `Papers.«arxiv-2303.15010».triple_subset_harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_three_eq`,
  `Papers.«arxiv-2303.15010».harmonicDivisibleSet_five_eq`,
  `Papers.«arxiv-2303.15010».isHarmonicPrime_five`.
* `main.tex`, Section 2, Lemma 2.1 (`\label{Boyd_3.1}`,
  lines 141–148) and Section 3, lines 333–336:
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul`,
  `Papers.«arxiv-2303.15010».two_le_padicValRat_harmonic_mul_prime_of_three_le`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_add_of_nonpos`.
* `main.tex`, Section 2, Table 1 (`\label{tabella}`, lines 150–182):
  `Papers.«arxiv-2303.15010».table_five_padicValRat_harmonic`.
* `main.tex`, Section 3, Lemma 3.3 (`\label{lemma:discesa}`,
  lines 289–307), Corollary 3.4 (lines 310–312), and line 313:
  `Papers.«arxiv-2303.15010».harmonic_mul_add_eq`,
  `Papers.«arxiv-2303.15010».zero_le_padicValRat_harmonic_of_lt`,
  `Papers.«arxiv-2303.15010».zero_le_padicValRat_harmonic_mul_of_mem_harmonicDivisibleSet`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_odd`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_add_sub_of_one_le`,
  `Papers.«arxiv-2303.15010».filter_padicValRat_harmonic_mul_add_eq_zero`.
* `main.tex`, Section 3.1, Proposition 3.5 (`\label{comp_somma}`,
  lines 326–331) and Section 3, line 465:
  `Papers.«arxiv-2303.15010».harmonic_mul_eq_div_add_sum`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_sub_div_of_odd`,
  `Papers.«arxiv-2303.15010».padicBigO_two_harmonic_mul_sub_div`.
* `main.tex`, Section 3.1, Lemma 3.6 (`\label{casobase_m=2}`,
  lines 338–358): `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_sq_mul_sub_div`.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Block and Shift Identities and $p$-Integrality Below $p$ -/

/-- Shifted harmonic decomposition: for all natural numbers $p, n, k$,
$H(p n + k) = H(p n) + \sum_{i=1}^k \frac{1}{p n + i}$. -/
theorem harmonic_mul_add_eq (p n k : ℕ) :
    harmonic (p * n + k) =
      harmonic (p * n) + ∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, harmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    simp only [add_assoc]

/-- Block decomposition of $H(p n)$ into multiples and non-multiples of $p \ge 1$:
$H(p n) = \frac{H(n)}{p} + \sum_{\ell=0}^{n-1} \sum_{k=1}^{p-1} \frac{1}{\ell p + k}$. -/
theorem harmonic_mul_eq_div_add_sum {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    harmonic (p * n) =
      harmonic n / (p : ℚ) +
        ∑ l ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 (p - 1), ((l * p + k : ℕ) : ℚ)⁻¹ := by
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : p * (n + 1) = (p * n + (p - 1)) + 1 := by
      rw [mul_add, mul_one, add_assoc, hp_sub]
    rw [hsplit, harmonic_succ, ← hsplit, harmonic_mul_add_eq p n (p - 1), ih,
      harmonic_succ n, add_div, Finset.sum_range_succ]
    have hmul : ((p * (n + 1) : ℕ) : ℚ)⁻¹ = ((n + 1 : ℕ) : ℚ)⁻¹ / (p : ℚ) := by
      rw [Nat.cast_mul, mul_inv, div_eq_mul_inv, mul_comm]
    have hcomm : p * n = n * p := mul_comm p n
    rw [hmul, hcomm]
    ring

private lemma zero_le_padicValRat_of_isModIntegral {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : Rat.IsModIntegral p q) : (0 : ℤ) ≤ padicValRat p q := by
  have hNotDvd : ¬ p ∣ q.den :=
    hp.coprime_iff_not_dvd.mp (Rat.isModIntegral_iff.mp hq).symm
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hNotDvd, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

/-- For every prime $p$ and every natural number $k < p$, the harmonic number $H(k)$ has
nonnegative $p$-adic valuation $\nu_p(H(k)) \ge 0$. -/
theorem zero_le_padicValRat_harmonic_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (0 : ℤ) ≤ padicValRat p (harmonic k) :=
  zero_le_padicValRat_of_isModIntegral hp (NumberTheory.isModIntegral_harmonic_of_lt hp hk)

/-! ### The Eswarathasan–Levine Set $J_p$ and Harmonic Primes -/

/-- The Eswarathasan–Levine set $J_p$ of positive integers $n \ge 1$ such that $p$ divides the
reduced numerator of the $n$-th harmonic number $H(n)$. -/
def harmonicDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

/-- Definitional unfolding of `Papers.«arxiv-2303.15010».harmonicDivisibleSet`. -/
theorem harmonicDivisibleSet_def (p : ℕ) :
    harmonicDivisibleSet p = {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num} := by
  rfl

/-- Membership characterization for `Papers.«arxiv-2303.15010».harmonicDivisibleSet`. -/
@[simp, grind =]
theorem mem_harmonicDivisibleSet_iff {p n : ℕ} :
    n ∈ harmonicDivisibleSet p ↔ 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num := by
  exact Iff.rfl

/-- For a prime $p$, a natural number $n$ lies in `harmonicDivisibleSet p` if and only if
$1 \le n$ and $1 \le \nu_p(H(n))$. -/
theorem mem_harmonicDivisibleSet_iff_one_le_padicValRat {p n : ℕ} (hp : p.Prime) :
    n ∈ harmonicDivisibleSet p ↔ 1 ≤ n ∧ 1 ≤ padicValRat p (harmonic n) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_harmonicDivisibleSet_iff]
  refine and_congr_right fun hn ↦ ?_
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  have hNum0 : (harmonic n).num ≠ 0 := Rat.num_ne_zero.mpr hHn0
  refine ⟨fun hdvd ↦ ?_, fun hv ↦ ?_⟩
  · have hdvdNat : p ∣ (harmonic n).num.natAbs := Int.natCast_dvd.mp hdvd
    have hNotDvdDen : ¬ p ∣ (harmonic n).den := fun hpDen ↦
      hp.not_dvd_one ((harmonic n).reduced.gcd_eq_one ▸ Nat.dvd_gcd hdvdNat hpDen)
    have hPowDvd : (p : ℤ) ^ 1 ∣ (harmonic n).num := by simpa only [pow_one] using hdvd
    have hNumVal : 1 ≤ padicValInt p (harmonic n).num :=
      ((padicValInt_dvd_iff 1 (harmonic n).num).mp hPowDvd).resolve_left hNum0
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hNotDvdDen, Nat.cast_zero, sub_zero]
    exact_mod_cast hNumVal
  · rw [padicValRat_def] at hv
    have hNumVal : 1 ≤ padicValInt p (harmonic n).num := by omega
    have hPowDvd : (p : ℤ) ^ 1 ∣ (harmonic n).num :=
      (padicValInt_dvd_iff 1 (harmonic n).num).mpr (Or.inr hNumVal)
    simpa only [pow_one] using hPowDvd

/-- For a prime $p$, a natural number $n$ lies in `harmonicDivisibleSet p` if and only if
$1 \le n$ and $H(n) = O(p)$. -/
theorem mem_harmonicDivisibleSet_iff_padicBigO {p n : ℕ} (hp : p.Prime) :
    n ∈ harmonicDivisibleSet p ↔ 1 ≤ n ∧ PadicBigO p 1 (harmonic n) := by
  rw [mem_harmonicDivisibleSet_iff_one_le_padicValRat hp]
  refine and_congr_right fun hn ↦ ?_
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  rw [padicBigO_iff, or_iff_right hHn0]

/-- A prime $p$ is a *harmonic prime* (`Papers.«arxiv-2303.15010».IsHarmonicPrime p`) if $p \ge 5$
and $J_p = \{p - 1, p(p - 1), p^2 - 1\}$. -/
def IsHarmonicPrime (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ harmonicDivisibleSet p = {p - 1, p * (p - 1), p ^ 2 - 1}

/-- Definitional unfolding of `Papers.«arxiv-2303.15010».IsHarmonicPrime`. -/
theorem isHarmonicPrime_def (p : ℕ) :
    IsHarmonicPrime p =
      (p.Prime ∧ 5 ≤ p ∧ harmonicDivisibleSet p = {p - 1, p * (p - 1), p ^ 2 - 1}) := by
  rfl

/-- Characterization of `Papers.«arxiv-2303.15010».IsHarmonicPrime`. -/
@[simp, grind =]
theorem isHarmonicPrime_iff {p : ℕ} :
    IsHarmonicPrime p ↔
      p.Prime ∧ 5 ≤ p ∧ harmonicDivisibleSet p = {p - 1, p * (p - 1), p ^ 2 - 1} := by
  exact Iff.rfl

/-- At $p = 2$, the Eswarathasan–Levine set is empty: $J_2 = \emptyset$. -/
theorem harmonicDivisibleSet_two_eq_empty : harmonicDivisibleSet 2 = ∅ := by
  ext n
  rw [Set.mem_empty_iff_false, iff_false]
  intro hn
  obtain ⟨_, hv⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat Nat.prime_two).mp hn
  rw [padicValRat_two_harmonic] at hv
  omega

/-! ### Prime-Multiple Congruences and Valuation Descent -/

private lemma padicBigO_zero_inv_natCast_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    PadicBigO p 0 ((m : ℚ)⁻¹) := by
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hCop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hm).symm
  have hInt : Rat.IsModIntegral p ((m : ℚ)⁻¹) := by
    simpa only [one_div] using (Rat.isModIntegral_one p).div_natCast hm0 hCop
  exact PadicBigO.of_le_padicValRat (zero_le_padicValRat_of_isModIntegral hp hInt)

private lemma not_dvd_mul_add_of_lt {p l k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p) :
    ¬ p ∣ (l * p + k) := by
  intro hdvd
  have hk_dvd : p ∣ k := (Nat.dvd_add_right (dvd_mul_left p l)).mp hdvd
  have hle : p ≤ k := Nat.le_of_dvd hk1 hk_dvd
  omega

private lemma padicBigO_of_two_mul {p : ℕ} {k : ℤ} {q : ℚ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h : PadicBigO p k (2 * q)) : PadicBigO p k q := by
  have hndvd2 : ¬ p ∣ 2 := fun hd ↦ by
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  have hInv2 : PadicBigO p 0 (((2 : ℕ) : ℚ)⁻¹) :=
    padicBigO_zero_inv_natCast_of_not_dvd hp hndvd2
  have hMul := h.mul_left_of_nonneg hp hInv2
  simpa only [Nat.cast_ofNat, inv_mul_cancel_left₀ (two_ne_zero' ℚ)] using hMul

private lemma two_mul_sum_Icc_block_eq (p l : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 (p - 1), ((l * p + k : ℕ) : ℚ)⁻¹) =
      ((2 * l + 1 : ℕ) : ℚ) * (p : ℚ) *
        ∑ i ∈ Finset.range (p - 1),
          (((l * p + (i + 1)) * (l * p + (p - (i + 1))) : ℕ) : ℚ)⁻¹ := by
  have hRange : (∑ k ∈ Finset.Icc 1 (p - 1), ((l * p + k : ℕ) : ℚ)⁻¹) =
      ∑ i ∈ Finset.range (p - 1), ((l * p + (i + 1) : ℕ) : ℚ)⁻¹ := by
    rw [Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun k : ℕ ↦ ((l * p + k : ℕ) : ℚ)⁻¹) 0 (p - 1) (c := 1),
      Finset.Ico_add_one_right_eq_Icc]
  have hRefl : (∑ i ∈ Finset.range (p - 1), ((l * p + (i + 1) : ℕ) : ℚ)⁻¹) =
      ∑ i ∈ Finset.range (p - 1), ((l * p + (p - (i + 1)) : ℕ) : ℚ)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun j ↦ ((l * p + (j + 1) : ℕ) : ℚ)⁻¹) (p - 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiLt : i < p - 1 := Finset.mem_range.mp hi
    rw [show p - 1 - 1 - i + 1 = p - (i + 1) by omega]
  rw [hRange, two_mul]
  conv_lhs => rhs; rw [hRefl]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiLt : i < p - 1 := Finset.mem_range.mp hi
  have h1 : ((l * p + (i + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((l * p + (p - (i + 1)) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAdd : ((l * p + (i + 1) : ℕ) : ℚ) + ((l * p + (p - (i + 1)) : ℕ) : ℚ) =
      ((2 * l + 1 : ℕ) : ℚ) * (p : ℚ) := by
    have hSub : (i + 1) + (p - (i + 1)) = p := by omega
    have hNat : (l * p + (i + 1)) + (l * p + (p - (i + 1))) = (2 * l + 1) * p := by
      calc (l * p + (i + 1)) + (l * p + (p - (i + 1)))
          = 2 * l * p + ((i + 1) + (p - (i + 1))) := by ring
        _ = 2 * l * p + p := by rw [hSub]
        _ = (2 * l + 1) * p := by ring
    exact_mod_cast hNat
  rw [Nat.cast_mul]
  field_simp [h1, h2]
  rw [add_comm, hAdd]

/-- For every odd prime $p \ge 3$ and every $n \in \mathbb{N}$,
$H(p n) - \frac{H(n)}{p} = O(p)$. -/
theorem padicBigO_harmonic_mul_sub_div_of_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    PadicBigO p 1 (harmonic (p * n) - harmonic n / (p : ℚ)) := by
  rw [harmonic_mul_eq_div_add_sum (by omega : 1 ≤ p) n, add_sub_cancel_left]
  refine PadicBigO.sum hp (Finset.range n) fun l _ ↦ ?_
  refine padicBigO_of_two_mul hp hp3 ?_
  rw [two_mul_sum_Icc_block_eq p l]
  have hInner : PadicBigO p 0
      (∑ i ∈ Finset.range (p - 1),
        (((l * p + (i + 1)) * (l * p + (p - (i + 1))) : ℕ) : ℚ)⁻¹) := by
    refine PadicBigO.sum hp (Finset.range (p - 1)) fun i hi ↦ ?_
    have hiLt : i < p - 1 := Finset.mem_range.mp hi
    have hnd1 : ¬ p ∣ (l * p + (i + 1)) := not_dvd_mul_add_of_lt (by omega) (by omega)
    have hnd2 : ¬ p ∣ (l * p + (p - (i + 1))) := not_dvd_mul_add_of_lt (by omega) (by omega)
    have hndProd : ¬ p ∣ ((l * p + (i + 1)) * (l * p + (p - (i + 1)))) :=
      fun hd ↦ (hp.dvd_mul.mp hd).elim hnd1 hnd2
    exact padicBigO_zero_inv_natCast_of_not_dvd hp hndProd
  have hMulP : PadicBigO p 1
      ((p : ℚ) * ∑ i ∈ Finset.range (p - 1),
        (((l * p + (i + 1)) * (l * p + (p - (i + 1))) : ℕ) : ℚ)⁻¹) := by
    simpa only [zero_add, Nat.cast_one, pow_one] using hInner.mul_prime_pow hp (m := 1)
  simpa only [mul_assoc] using hMulP.natCast_mul hp (2 * l + 1)

/-- For every prime $p \ge 5$ and every $n \in \mathbb{N}$,
$H(p n) - \frac{H(n)}{p} = O(p^2)$. -/
theorem padicBigO_two_harmonic_mul_sub_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    PadicBigO p 2 (harmonic (p * n) - harmonic n / (p : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [harmonic_mul_eq_div_add_sum (by omega : 1 ≤ p) n, add_sub_cancel_left]
  refine PadicBigO.sum hp (Finset.range n) fun l _ ↦ ?_
  refine padicBigO_of_two_mul hp (by omega) ?_
  rw [two_mul_sum_Icc_block_eq p l]
  set T : ℚ := ∑ i ∈ Finset.range (p - 1),
    (((l * p + (i + 1)) * (l * p + (p - (i + 1))) : ℕ) : ℚ)⁻¹
  have hDiffQuad : PadicBigO p 1 (T - (-NumberTheory.quadraticHarmonic (p - 1))) := by
    dsimp only [T]
    rw [NumberTheory.quadraticHarmonic_def, ← Finset.sum_neg_distrib]
    refine PadicBigO.sum_sub hp (Finset.range (p - 1)) fun i hi ↦ ?_
    have hiLt : i < p - 1 := Finset.mem_range.mp hi
    set k : ℕ := i + 1
    have hk1 : 1 ≤ k := by omega
    have hkLt : k < p := by omega
    have hnd1 : ¬ p ∣ (l * p + k) := not_dvd_mul_add_of_lt hk1 hkLt
    have hnd2 : ¬ p ∣ (l * p + (p - k)) := not_dvd_mul_add_of_lt (by omega) (by omega)
    have hndk : ¬ p ∣ k := fun hd ↦ by
      have hle := Nat.le_of_dvd hk1 hd
      omega
    have hndDen : ¬ p ∣ ((l * p + k) * (l * p + (p - k)) * k ^ 2) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h12 | hk2
      · exact (hp.dvd_mul.mp h12).elim hnd1 hnd2
      · exact hndk (hp.dvd_of_dvd_pow hk2)
    have hDen0 : PadicBigO p 0
        ((((l * p + k) * (l * p + (p - k)) * k ^ 2 : ℕ) : ℚ)⁻¹) :=
      padicBigO_zero_inv_natCast_of_not_dvd hp hndDen
    have hFrac0 : PadicBigO p 0
        (((l * (l + 1) * p + k : ℕ) : ℚ) *
          (((l * p + k) * (l * p + (p - k)) * k ^ 2 : ℕ) : ℚ)⁻¹) :=
      hDen0.natCast_mul hp (l * (l + 1) * p + k)
    have hScaled : PadicBigO p 1
        ((p : ℚ) * (((l * (l + 1) * p + k : ℕ) : ℚ) *
          (((l * p + k) * (l * p + (p - k)) * k ^ 2 : ℕ) : ℚ)⁻¹)) := by
      simpa only [zero_add, Nat.cast_one, pow_one] using hFrac0.mul_prime_pow hp (m := 1)
    have hEq : (((l * p + k) * (l * p + (p - k)) : ℕ) : ℚ)⁻¹ - (-(((k : ℚ) ^ 2)⁻¹)) =
        (p : ℚ) * (((l * (l + 1) * p + k : ℕ) : ℚ) *
          (((l * p + k) * (l * p + (p - k)) * k ^ 2 : ℕ) : ℚ)⁻¹) := by
      have ha0 : ((l * p + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : ((l * p + (p - k) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.cast_mul, Nat.cast_pow]
      field_simp [ha0, hb0, hk0]
      push_cast [Nat.cast_sub hkLt.le]
      ring
    rwa [hEq]
  have hQuad0 : PadicBigO p 1 (-NumberTheory.quadraticHarmonic (p - 1)) := by
    have hMod := NumberTheory.quadraticHarmonic_pred_prime_modEq_zero hp5
    have hBig :=
      (padicBigO_natCast_iff_qModEq hp le_rfl).mpr (by simpa only [pow_one] using hMod)
    simpa only [Nat.cast_one, sub_zero] using hBig.neg
  have hT1 : PadicBigO p 1 T := by
    simpa only [sub_add_cancel] using hDiffQuad.add hp hQuad0
  have hMulP : PadicBigO p 2 ((p : ℚ) * T) := by
    simpa only [Nat.cast_one, pow_one, (by norm_num : (1 : ℤ) + 1 = 2)] using
      hT1.mul_prime_pow hp (m := 1)
  simpa only [mul_assoc] using hMulP.natCast_mul hp (2 * l + 1)

/-- Single-step $p$-adic valuation descent for harmonic numbers: if $p \ge 5$ is prime,
$1 \le n$, and $\nu_p(H(n)) \le 2$, then $\nu_p(H(p n)) = \nu_p(H(n)) - 1$. -/
theorem padicValRat_harmonic_mul_prime {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n)
    (hv : padicValRat p (harmonic n) ≤ 2) :
    padicValRat p (harmonic (p * n)) = padicValRat p (harmonic n) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hy0 : harmonic n / (p : ℚ) ≠ 0 := div_ne_zero hHn0 hp0
  have hvy : padicValRat p (harmonic n / (p : ℚ)) = padicValRat p (harmonic n) - 1 := by
    rw [padicValRat.div hHn0 hp0, padicValRat.self hp.one_lt]
  have hO := padicBigO_two_harmonic_mul_sub_div hp hp5 n
  exact (hO.padicValRat_eq_of_lt hp hy0 (by omega)).2.trans hvy

/-- Prime-power $p$-adic valuation descent for harmonic numbers: if $p \ge 5$ is prime,
$1 \le n$, and $\nu_p(H(n)) \le 2$, then $\nu_p(H(p^m n)) = \nu_p(H(n)) - m$ for every
$m \in \mathbb{N}$. -/
theorem padicValRat_harmonic_prime_pow_mul {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n)
    (hv : padicValRat p (harmonic n) ≤ 2) (m : ℕ) :
    padicValRat p (harmonic (p ^ m * n)) = padicValRat p (harmonic n) - (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpm_pos : 1 ≤ p ^ m * n := Nat.mul_pos (Nat.one_le_pow m p hp.pos) hn
    have hv_m : padicValRat p (harmonic (p ^ m * n)) ≤ 2 := by omega
    rw [pow_succ', mul_assoc, padicValRat_harmonic_mul_prime hp hp5 hpm_pos hv_m, ih]
    push_cast
    ring

/-- For a prime $p \ge 5$ and $1 \le n$, if $\nu_p(H(n)) \ge 3$, then $\nu_p(H(p n)) \ge 2$. -/
theorem two_le_padicValRat_harmonic_mul_prime_of_three_le {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hv : 3 ≤ padicValRat p (harmonic n)) :
    2 ≤ padicValRat p (harmonic (p * n)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hDiv : PadicBigO p 2 (harmonic n / (p : ℚ)) := by
    refine PadicBigO.of_le_padicValRat ?_
    rw [padicValRat.div hHn0 hp0, padicValRat.self hp.one_lt]
    omega
  have hDiff := padicBigO_two_harmonic_mul_sub_div hp hp5 n
  have hSum : PadicBigO p 2 (harmonic (p * n)) := by
    simpa only [sub_add_cancel] using hDiff.add hp hDiv
  have hpn_pos : 1 ≤ p * n := Nat.mul_pos (by omega) hn
  exact hSum.le_padicValRat (harmonic_pos (by omega)).ne'

/-- Nonpositive-valuation shift descent: for any prime $p$, $1 \le n$, and $k < p$, if
$\nu_p(H(n)) \le 0$, then $\nu_p(H(p n + k)) = \nu_p(H(n)) - 1$. -/
theorem padicValRat_harmonic_mul_add_of_nonpos {p n k : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hk : k < p) (hv : padicValRat p (harmonic n) ≤ 0) :
    padicValRat p (harmonic (p * n + k)) = padicValRat p (harmonic n) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hBlock : PadicBigO p 0
      (∑ l ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 (p - 1), ((l * p + j : ℕ) : ℚ)⁻¹) := by
    refine PadicBigO.sum hp (Finset.range n) fun l _ ↦ ?_
    refine PadicBigO.sum hp (Finset.Icc 1 (p - 1)) fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact padicBigO_zero_inv_natCast_of_not_dvd hp (not_dvd_mul_add_of_lt hj1 (by omega))
  have hTail : PadicBigO p 0 (∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) := by
    refine PadicBigO.sum hp (Finset.Icc 1 k) fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rw [mul_comm p n]
    exact padicBigO_zero_inv_natCast_of_not_dvd hp (not_dvd_mul_add_of_lt hi1 (by omega))
  have hDiff : PadicBigO p 0 (harmonic (p * n + k) - harmonic n / (p : ℚ)) := by
    rw [harmonic_mul_add_eq p n k, harmonic_mul_eq_div_add_sum hp.pos n,
      show harmonic n / (p : ℚ) +
          (∑ l ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 (p - 1), ((l * p + j : ℕ) : ℚ)⁻¹) +
          (∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) - harmonic n / (p : ℚ) =
        (∑ l ∈ Finset.range n, ∑ j ∈ Finset.Icc 1 (p - 1), ((l * p + j : ℕ) : ℚ)⁻¹) +
          ∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹ by ring]
    exact hBlock.add hp hTail
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hy0 : harmonic n / (p : ℚ) ≠ 0 := div_ne_zero hHn0 hp0
  have hvy : padicValRat p (harmonic n / (p : ℚ)) = padicValRat p (harmonic n) - 1 := by
    rw [padicValRat.div hHn0 hp0, padicValRat.self hp.one_lt]
  exact (hDiff.padicValRat_eq_of_lt hp hy0 (by omega)).2.trans hvy

/-- For every prime $p \ge 5$ and every $n \in \mathbb{N}$,
$H(p^2 n) - \frac{H(n)}{p^2} = O(p)$. -/
theorem padicBigO_harmonic_prime_sq_mul_sub_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    PadicBigO p 1 (harmonic (p ^ 2 * n) - harmonic n / (p : ℚ) ^ 2) := by
  have hStep1 : PadicBigO p 1 (harmonic (p ^ 2 * n) - harmonic (p * n) / (p : ℚ)) := by
    rw [sq, mul_assoc]
    exact padicBigO_harmonic_mul_sub_div_of_odd hp (by omega) (p * n)
  have hStep2 : PadicBigO p 1 (harmonic (p * n) / (p : ℚ) - harmonic n / (p : ℚ) ^ 2) := by
    have hDiv := (padicBigO_two_harmonic_mul_sub_div hp hp5 n).div_prime_pow hp (k := 1) (m := 1)
    simpa only [pow_one, sub_div, div_div, ← sq] using hDiv
  exact hStep1.trans_sub hp hStep2

/-! ### Shifted Modulo-$p$ Expansion and Zero-Valuation Pattern -/

private lemma three_le_of_mem_harmonicDivisibleSet {p n : ℕ} (hp : p.Prime)
    (hn : n ∈ harmonicDivisibleSet p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rw [harmonicDivisibleSet_two_eq_empty] at hn
    exact hn
  omega

/-- For any prime $p$ and any $n \in J_p$, the harmonic number $H(p n)$ is $p$-adically integral:
$\nu_p(H(p n)) \ge 0$. -/
theorem zero_le_padicValRat_harmonic_mul_of_mem_harmonicDivisibleSet {p n : ℕ} (hp : p.Prime)
    (hn : n ∈ harmonicDivisibleSet p) :
    (0 : ℤ) ≤ padicValRat p (harmonic (p * n)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := three_le_of_mem_harmonicDivisibleSet hp hn
  obtain ⟨hn1, hv1⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat hp).mp hn
  have hHn0 : harmonic n ≠ 0 := (harmonic_pos (by omega)).ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hDiv : PadicBigO p 0 (harmonic n / (p : ℚ)) := by
    refine PadicBigO.of_le_padicValRat ?_
    rw [padicValRat.div hHn0 hp0, padicValRat.self hp.one_lt]
    omega
  have hDiff : PadicBigO p 0 (harmonic (p * n) - harmonic n / (p : ℚ)) :=
    (padicBigO_harmonic_mul_sub_div_of_odd hp hp3 n).mono (by omega)
  have hSum : PadicBigO p 0 (harmonic (p * n)) := by
    simpa only [sub_add_cancel] using hDiff.add hp hDiv
  have hpn_pos : 1 ≤ p * n := Nat.mul_pos hp.pos hn1
  exact hSum.le_padicValRat (harmonic_pos (by omega)).ne'

private lemma padicBigO_sum_shift_sub_harmonic {p : ℕ} (hp : p.Prime) (n : ℕ) {k : ℕ}
    (hk : k < p) :
    PadicBigO p 1
      ((∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) - harmonic k) := by
  have hHk : harmonic k = ∑ i ∈ Finset.Icc 1 k, (i : ℚ)⁻¹ := by
    simpa using harmonic_mul_add_eq 1 0 k
  rw [hHk]
  refine PadicBigO.sum_sub hp (Finset.Icc 1 k) fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hiCop : IsCoprime (i : ℤ) (p : ℤ) := by
    refine (hpZ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hle := Nat.le_of_dvd hi1 (Int.ofNat_dvd.mp hdvd)
    omega
  have hPert :=
    (padicBigO_div_sub_div_add_mul_prime hp 1 (i : ℤ) (n : ℤ) hiCop).symm_sub
  have hEq : ((1 : ℤ) : ℚ) / (((i : ℤ) : ℚ) + ((n : ℤ) : ℚ) * (p : ℚ)) -
        ((1 : ℤ) : ℚ) / ((i : ℤ) : ℚ) =
      ((p * n + i : ℕ) : ℚ)⁻¹ - (i : ℚ)⁻¹ := by
    push_cast
    rw [one_div, one_div, mul_comm (p : ℚ) (n : ℚ), add_comm ((n : ℚ) * (p : ℚ)) (i : ℚ)]
  rwa [hEq] at hPert

/-- Shifted modulo-$p$ expansion for odd primes $p \ge 3$: for all $n \in \mathbb{N}$ and $k < p$,
$H(p n + k) - \left(\frac{H(n)}{p} + H(k)\right) = O(p)$. -/
theorem padicBigO_harmonic_mul_add_sub_of_odd {p n k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : k < p) :
    PadicBigO p 1 (harmonic (p * n + k) - (harmonic n / (p : ℚ) + harmonic k)) := by
  rw [harmonic_mul_add_eq p n k,
    show harmonic (p * n) + (∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) -
        (harmonic n / (p : ℚ) + harmonic k) =
      (harmonic (p * n) - harmonic n / (p : ℚ)) +
        ((∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) - harmonic k) by ring]
  exact (padicBigO_harmonic_mul_sub_div_of_odd hp hp3 n).add hp
    (padicBigO_sum_shift_sub_harmonic hp n hk)

/-- Shifted modulo-$p$ expansion on the Eswarathasan–Levine set: for any prime $p$, $n \in J_p$,
and $k < p$, $H(p n + k) - \left(\frac{H(n)}{p} + H(k)\right) = O(p)$. -/
theorem padicBigO_harmonic_mul_add_sub {p n k : ℕ} (hp : p.Prime)
    (hn : n ∈ harmonicDivisibleSet p) (hk : k < p) :
    PadicBigO p 1 (harmonic (p * n + k) - (harmonic n / (p : ℚ) + harmonic k)) :=
  padicBigO_harmonic_mul_add_sub_of_odd hp (three_le_of_mem_harmonicDivisibleSet hp hn) hk

/-- When $\nu_p(H(p n)) \ge 1$ for a prime $p$, every shift $k < p$ satisfies
$H(p n + k) - H(k) = O(p)$. -/
theorem padicBigO_harmonic_mul_add_sub_of_one_le {p n k : ℕ} (hp : p.Prime)
    (hpn : 1 ≤ padicValRat p (harmonic (p * n))) (hk : k < p) :
    PadicBigO p 1 (harmonic (p * n + k) - harmonic k) := by
  rw [harmonic_mul_add_eq p n k,
    show harmonic (p * n) + (∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) - harmonic k =
      harmonic (p * n) + ((∑ i ∈ Finset.Icc 1 k, ((p * n + i : ℕ) : ℚ)⁻¹) - harmonic k) by ring]
  exact (PadicBigO.of_le_padicValRat hpn).add hp (padicBigO_sum_shift_sub_harmonic hp n hk)

/-- Repetition of the zero-valuation pattern modulo $p$: if $p$ is prime and
$\nu_p(H(p n)) \ge 1$, then the subset of $k \in \{1, \ldots, p - 1\}$ with
$\nu_p(H(p n + k)) = 0$ coincides with the subset of $k \in \{1, \ldots, p - 1\}$ with
$\nu_p(H(k)) = 0$. -/
theorem filter_padicValRat_harmonic_mul_add_eq_zero {p n : ℕ} (hp : p.Prime)
    (hpn : 1 ≤ padicValRat p (harmonic (p * n))) :
    ({k ∈ Finset.Icc 1 (p - 1) | padicValRat p (harmonic (p * n + k)) = 0}) =
      ({k ∈ Finset.Icc 1 (p - 1) | padicValRat p (harmonic k) = 0}) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun ⟨hk1, hk2⟩ ↦ ?_
  have hkLt : k < p := by have := hp.pos; omega
  have hO := padicBigO_harmonic_mul_add_sub_of_one_le hp hpn hkLt
  have hL0 : harmonic (p * n + k) ≠ 0 := (harmonic_pos (by omega)).ne'
  have hR0 : harmonic k ≠ 0 := (harmonic_pos (by omega)).ne'
  refine ⟨fun hvL ↦ ?_, fun hvR ↦ ?_⟩
  · exact (hO.symm_sub.padicValRat_eq_of_lt hp hL0 (by omega)).2.trans hvL
  · exact (hO.padicValRat_eq_of_lt hp hR0 (by omega)).2.trans hvR

/-! ### Concrete Divisibility Sets $J_p$ and the $p = 5$ Valuation Table -/

/-- For every prime $p \ge 5$, the three elements $p - 1$, $p(p - 1)$, and $p^2 - 1$ all belong to
the Eswarathasan–Levine set $J_p$. -/
theorem triple_subset_harmonicDivisibleSet {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p * (p - 1), p ^ 2 - 1} : Set ℕ) ⊆ harmonicDivisibleSet p := by
  have : Fact p.Prime := ⟨hp⟩
  have hHp1_two : PadicBigO p 2 (harmonic (p - 1)) := by
    have hMod := NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero hp5
    have hBig := (padicBigO_natCast_iff_qModEq hp (by decide : 1 ≤ 2)).mpr hMod
    simpa only [Nat.cast_ofNat, sub_zero] using hBig
  intro m hm
  rw [mem_harmonicDivisibleSet_iff_padicBigO hp]
  rcases hm with rfl | rfl | rfl
  · exact ⟨by omega, hHp1_two.mono (by omega)⟩
  · refine ⟨Nat.mul_pos (by omega) (by omega), ?_⟩
    have hDiff : PadicBigO p 1 (harmonic (p * (p - 1)) - harmonic (p - 1) / (p : ℚ)) :=
      (padicBigO_two_harmonic_mul_sub_div hp hp5 (p - 1)).mono (by omega)
    have hDiv : PadicBigO p 1 (harmonic (p - 1) / (p : ℚ)) := by
      simpa only [pow_one] using hHp1_two.div_prime_pow hp (k := 1) (m := 1)
    simpa only [sub_add_cancel] using hDiff.add hp hDiv
  · have hp2_ge : 25 ≤ p ^ 2 := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
    refine ⟨by omega, ?_⟩
    have hSq := padicBigO_harmonic_prime_sq_mul_sub_div hp hp5 1
    have hStep : harmonic (p ^ 2 * 1) - harmonic 1 / (p : ℚ) ^ 2 = harmonic (p ^ 2 - 1) := by
      have hp2_sub : p ^ 2 - 1 + 1 = p ^ 2 := by omega
      rw [mul_one, ← hp2_sub, harmonic_succ (p ^ 2 - 1), hp2_sub,
        show harmonic 1 = 1 by simp [harmonic_succ]]
      push_cast
      rw [one_div, add_sub_cancel_right]
    rwa [hStep] at hSq

private lemma harmonicDivisibleSet_eq_of_closed {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hSub : (S : Set ℕ) ⊆ harmonicDivisibleSet p)
    (hBase : ∀ k, 1 ≤ k → k < p → k ∈ harmonicDivisibleSet p → k ∈ S)
    (hStep : ∀ n ∈ S, ∀ k < p, p * n + k ∈ harmonicDivisibleSet p → p * n + k ∈ S) :
    harmonicDivisibleSet p = (S : Set ℕ) := by
  refine Set.Subset.antisymm (fun N hN ↦ ?_) hSub
  change N ∈ S
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases lt_or_ge N p with hlt | hge
    · obtain ⟨hN1, _⟩ := mem_harmonicDivisibleSet_iff.mp hN
      exact hBase N hN1 hlt hN
    · set n : ℕ := N / p
      set k : ℕ := N % p
      have hn1 : 1 ≤ n := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [one_mul] using hge)
      have hnLt : n < N := Nat.div_lt_self (lt_of_lt_of_le hp.pos hge) hp.one_lt
      have hkLt : k < p := Nat.mod_lt N hp.pos
      have hDivEq : p * n + k = N := Nat.div_add_mod N p
      have hnMem : n ∈ harmonicDivisibleSet p := by
        by_contra hnNot
        have hvLe0 : padicValRat p (harmonic n) ≤ 0 := by
          rw [mem_harmonicDivisibleSet_iff_one_le_padicValRat hp] at hnNot
          omega
        have hvChild := padicValRat_harmonic_mul_add_of_nonpos hp hn1 hkLt hvLe0
        rw [hDivEq] at hvChild
        obtain ⟨_, hvN⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat hp).mp hN
        omega
      have hnS : n ∈ S := ih n hnLt hnMem
      have hChildS := hStep n hnS k hkLt (hDivEq.symm ▸ hN)
      rwa [hDivEq] at hChildS

private lemma padicValRat_div_eq_zero_of_not_dvd {p a b : ℕ} (hp : p.Prime)
    (hab : a ≠ 0 ∧ b ≠ 0 ∧ ¬ p ∣ a ∧ ¬ p ∣ b := by omega) :
    padicValRat p ((a : ℚ) / (b : ℚ)) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha0, hb0, ha, hb⟩ := hab
  rw [padicValRat.div (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0),
    padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd ha, multiplicity_eq_zero_of_not_dvd hb, sub_self]

private lemma padicValRat_eq_zero_of_padicBigO_div {p a b : ℕ} (hp : p.Prime) {x : ℚ}
    (hO : PadicBigO p 1 (x - (a : ℚ) / (b : ℚ)))
    (hab : a ≠ 0 ∧ b ≠ 0 ∧ ¬ p ∣ a ∧ ¬ p ∣ b := by omega) :
    padicValRat p x = 0 := by
  have hr0 : (a : ℚ) / (b : ℚ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hab.1) (Nat.cast_ne_zero.mpr hab.2.1)
  have hvr := padicValRat_div_eq_zero_of_not_dvd hp hab
  exact (hO.padicValRat_eq_of_lt hp hr0 (by omega)).2.trans hvr

private lemma harmonic_small_vals :
    harmonic 1 = 1 ∧ harmonic 2 = 3 / 2 ∧ harmonic 3 = 11 / 6 ∧
      harmonic 4 = 25 / 12 ∧ harmonic 6 = 49 / 20 ∧ harmonic 7 = 363 / 140 ∧
      harmonic 8 = 761 / 280 := by
  simp only [harmonic_succ, harmonic_zero]
  norm_num

private lemma padicBigO_three_two_harmonic_twenty_two_sub_three :
    PadicBigO 3 2 (harmonic 22 - 3) := by
  have hPair : ∀ l ∈ Finset.range 7,
      PadicBigO 3 2
        ((∑ k ∈ Finset.Icc 1 (3 - 1), ((l * 3 + k : ℕ) : ℚ)⁻¹) -
          (3 * ((2 * l + 1 : ℕ) : ℚ)) / 2) := by
    intro l _
    have hIcc : (∑ k ∈ Finset.Icc 1 (3 - 1), ((l * 3 + k : ℕ) : ℚ)⁻¹) =
        ((3 * l + 1 : ℕ) : ℚ)⁻¹ + ((3 * l + 2 : ℕ) : ℚ)⁻¹ := by
      have hSet : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hSet, Finset.sum_pair (by decide), mul_comm l 3]
    rw [hIcc]
    have hnd1 : ¬ 3 ∣ (3 * l + 1) := by omega
    have hnd2 : ¬ 3 ∣ (3 * l + 2) := by omega
    have hndDen : ¬ 3 ∣ (2 * (3 * l + 1) * (3 * l + 2)) := by
      intro hd
      rcases Nat.prime_three.dvd_mul.mp hd with h21 | h32
      · rcases Nat.prime_three.dvd_mul.mp h21 with h2 | h31
        · omega
        · exact hnd1 h31
      · exact hnd2 h32
    have hDen0 := padicBigO_zero_inv_natCast_of_not_dvd Nat.prime_three hndDen
    have hFrac0 :=
      hDen0.intCast_mul Nat.prime_three (-3 * (l : ℤ) * ((l : ℤ) + 1) * (2 * (l : ℤ) + 1))
    have hScaled : PadicBigO 3 2
        ((3 : ℚ) ^ (2 : ℕ) * (((-3 * (l : ℤ) * ((l : ℤ) + 1) * (2 * (l : ℤ) + 1) : ℤ) : ℚ) *
          ((2 * (3 * l + 1) * (3 * l + 2) : ℕ) : ℚ)⁻¹)) := by
      simpa only [zero_add, Nat.cast_ofNat] using hFrac0.mul_prime_pow Nat.prime_three (m := 2)
    have hEq : ((3 * l + 1 : ℕ) : ℚ)⁻¹ + ((3 * l + 2 : ℕ) : ℚ)⁻¹ -
          (3 * ((2 * l + 1 : ℕ) : ℚ)) / 2 =
        (3 : ℚ) ^ (2 : ℕ) * (((-3 * (l : ℤ) * ((l : ℤ) + 1) * (2 * (l : ℤ) + 1) : ℤ) : ℚ) *
          ((2 * (3 * l + 1) * (3 * l + 2) : ℕ) : ℚ)⁻¹) := by
      have ha0 : ((3 * l + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hb0 : ((3 * l + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ha0, hb0]
      ring
    rwa [hEq]
  have hSumPair := PadicBigO.sum_sub Nat.prime_three (Finset.range 7) hPair
  have hEvalLin : (∑ l ∈ Finset.range 7, (3 * ((2 * l + 1 : ℕ) : ℚ)) / 2) = 147 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hEvalLin] at hSumPair
  have hH22 : harmonic 22 =
      harmonic 7 / 3 +
        (∑ l ∈ Finset.range 7, ∑ k ∈ Finset.Icc 1 (3 - 1), ((l * 3 + k : ℕ) : ℚ)⁻¹) +
        ((22 : ℕ) : ℚ)⁻¹ := by
    rw [harmonic_succ 21, show (21 : ℕ) = 3 * 7 by rfl,
      harmonic_mul_eq_div_add_sum (by decide : 1 ≤ 3) 7]
    norm_num
  have hRem : PadicBigO 3 2 (harmonic 7 / 3 + 147 / 2 + ((22 : ℕ) : ℚ)⁻¹ - 3) := by
    rw [harmonic_small_vals.2.2.2.2.2.1]
    have hDen : PadicBigO 3 0 (((1540 : ℕ) : ℚ)⁻¹) :=
      padicBigO_zero_inv_natCast_of_not_dvd Nat.prime_three (by omega)
    have hFrac := hDen.natCast_mul Nat.prime_three 12219
    have hMul := hFrac.mul_prime_pow Nat.prime_three (m := 2)
    have hEq : (363 / 140 : ℚ) / 3 + 147 / 2 + ((22 : ℕ) : ℚ)⁻¹ - 3 =
        ((3 : ℕ) : ℚ) ^ (2 : ℕ) * (((12219 : ℕ) : ℚ) * (((1540 : ℕ) : ℚ)⁻¹)) := by
      norm_num
    rw [hEq]
    simpa only [zero_add, Nat.cast_ofNat] using hMul
  have hSplit : harmonic 22 - 3 =
      ((∑ l ∈ Finset.range 7, ∑ k ∈ Finset.Icc 1 (3 - 1), ((l * 3 + k : ℕ) : ℚ)⁻¹) - 147 / 2) +
        (harmonic 7 / 3 + 147 / 2 + ((22 : ℕ) : ℚ)⁻¹ - 3) := by
    rw [hH22]
    ring
  rw [hSplit]
  exact hSumPair.add Nat.prime_three hRem

/-- At $p = 3$, the Eswarathasan–Levine set is $J_3 = \{2, 7, 22\}$. -/
theorem harmonicDivisibleSet_three_eq : harmonicDivisibleSet 3 = {2, 7, 22} := by
  obtain ⟨hH1, hH2, _, _, hH6, hH7, hH8⟩ := harmonic_small_vals
  have h7Div : PadicBigO 3 1 (harmonic 7 / 3 - 2) := by
    rw [hH7]
    have hDen := padicBigO_zero_inv_natCast_of_not_dvd Nat.prime_three (m := 140) (by omega)
    have hFrac := hDen.intCast_mul Nat.prime_three (-53)
    have hMul := hFrac.mul_prime_pow Nat.prime_three (m := 1)
    have hEq : (363 / 140 : ℚ) / 3 - 2 =
        ((3 : ℕ) : ℚ) ^ (1 : ℕ) * (((-53 : ℤ) : ℚ) * (((140 : ℕ) : ℚ)⁻¹)) := by
      norm_num
    rw [hEq]
    simpa only [zero_add, Nat.cast_one] using hMul
  have h21_shift : ∀ k < 3, PadicBigO 3 1 (harmonic (3 * 7 + k) - (2 + harmonic k)) := by
    intro k hk
    have hStep := padicBigO_harmonic_mul_add_sub_of_odd (n := 7) Nat.prime_three le_rfl hk
    have hAdd : PadicBigO 3 1
        ((harmonic 7 / ((3 : ℕ) : ℚ) + harmonic k) - (2 + harmonic k)) := by
      simpa only [Nat.cast_ofNat, add_sub_add_right_eq_sub] using h7Div
    exact hStep.trans_sub Nat.prime_three hAdd
  have h22_mem : 22 ∈ harmonicDivisibleSet 3 := by
    rw [mem_harmonicDivisibleSet_iff_padicBigO Nat.prime_three]
    refine ⟨by omega, ?_⟩
    have h22 := h21_shift 1 (by omega)
    rw [show 3 * 7 + 1 = 22 by rfl, hH1] at h22
    have h3 : PadicBigO 3 1 ((2 : ℚ) + 1) := by
      have hMul := (padicBigO_zero_natCast 3 1).mul_prime_pow Nat.prime_three (m := 1)
      simpa only [zero_add, Nat.cast_one, Nat.cast_ofNat, pow_one, mul_one,
        (by norm_num : (3 : ℚ) = 2 + 1)] using hMul
    simpa only [sub_add_cancel] using h22.add Nat.prime_three h3
  have h22Div : PadicBigO 3 1 (harmonic 22 / 3 - 1) := by
    have hDiv :=
      padicBigO_three_two_harmonic_twenty_two_sub_three.div_prime_pow Nat.prime_three
        (k := 1) (m := 1)
    simpa only [Nat.cast_ofNat, pow_one, sub_div, (by norm_num : (3 : ℚ) / 3 = 1)] using hDiv
  have h66_shift : ∀ k < 3, PadicBigO 3 1 (harmonic (3 * 22 + k) - (1 + harmonic k)) := by
    intro k hk
    have hStep := padicBigO_harmonic_mul_add_sub_of_odd (n := 22) Nat.prime_three le_rfl hk
    have hAdd : PadicBigO 3 1
        ((harmonic 22 / ((3 : ℕ) : ℚ) + harmonic k) - (1 + harmonic k)) := by
      simpa only [Nat.cast_ofNat, add_sub_add_right_eq_sub] using h22Div
    exact hStep.trans_sub Nat.prime_three hAdd
  have hEqFin : ({2, 7, 22} : Set ℕ) = (({2, 7, 22} : Finset ℕ) : Set ℕ) := by simp
  rw [hEqFin]
  refine harmonicDivisibleSet_eq_of_closed Nat.prime_three {2, 7, 22} ?_ ?_ ?_
  · intro m hm
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl
    · rw [mem_harmonicDivisibleSet_iff, hH2]; norm_num
    · rw [mem_harmonicDivisibleSet_iff, hH7]; norm_num
    · exact h22_mem
  · intro k hk1 hkLt hkMem
    interval_cases k
    · rw [mem_harmonicDivisibleSet_iff, hH1] at hkMem; norm_num at hkMem
    · simp
  · intro n hn k hkLt hkMem
    obtain ⟨_, hvMem⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat Nat.prime_three).mp hkMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · interval_cases k
      · rw [show 3 * 2 + 0 = 6 by rfl, hH6,
          show (49 / 20 : ℚ) = ((49 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) by norm_num,
          padicValRat_div_eq_zero_of_not_dvd Nat.prime_three] at hvMem
        omega
      · simp
      · rw [show 3 * 2 + 2 = 8 by rfl, hH8,
          show (761 / 280 : ℚ) = ((761 : ℕ) : ℚ) / ((280 : ℕ) : ℚ) by norm_num,
          padicValRat_div_eq_zero_of_not_dvd Nat.prime_three] at hvMem
        omega
    · interval_cases k
      · have h0 := h21_shift 0 (by omega)
        rw [harmonic_zero, add_zero (2 : ℚ),
          show (2 : ℚ) = ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) by norm_num] at h0
        have hv0 := padicValRat_eq_zero_of_padicBigO_div Nat.prime_three h0
        omega
      · simp
      · have h2 := h21_shift 2 (by omega)
        rw [hH2, show (2 : ℚ) + 3 / 2 = ((7 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num] at h2
        have hv0 := padicValRat_eq_zero_of_padicBigO_div Nat.prime_three h2
        omega
    · interval_cases k
      · have h0 := h66_shift 0 (by omega)
        rw [harmonic_zero, add_zero (1 : ℚ),
          show (1 : ℚ) = ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) by norm_num] at h0
        have hv0 := padicValRat_eq_zero_of_padicBigO_div Nat.prime_three h0
        omega
      · have h1 := h66_shift 1 (by omega)
        rw [hH1, show (1 : ℚ) + 1 = ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) by norm_num] at h1
        have hv0 := padicValRat_eq_zero_of_padicBigO_div Nat.prime_three h1
        omega
      · have h2 := h66_shift 2 (by omega)
        rw [hH2, show (1 : ℚ) + 3 / 2 = ((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num] at h2
        have hv0 := padicValRat_eq_zero_of_padicBigO_div Nat.prime_three h2
        omega

private lemma padicValRat_five_base_and_twenty_twenty_four :
    (∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic k) = 0) ∧
      padicValRat 5 (harmonic 4) = 2 ∧
      padicValRat 5 (harmonic 20) = 1 ∧
      (∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic (5 * 4 + k)) = 0) ∧
      padicValRat 5 (harmonic 24) = 1 ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 20 + k)) = 0) ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 24 + k)) = 0) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨hH1, hH2, hH3, hH4, _, _, _⟩ := harmonic_small_vals
  have hBase0 : ∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic k) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [hH1, padicValRat.one]
    · rw [hH2, show (3 / 2 : ℚ) = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by norm_num]
      exact padicValRat_div_eq_zero_of_not_dvd Nat.prime_five
    · rw [hH3, show (11 / 6 : ℚ) = ((11 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num]
      exact padicValRat_div_eq_zero_of_not_dvd Nat.prime_five
  have hVal4 : padicValRat 5 (harmonic 4) = 2 := by
    rw [hH4,
      show (25 / 12 : ℚ) = ((5 : ℕ) : ℚ) ^ (2 : ℕ) * (((1 : ℕ) : ℚ) / ((12 : ℕ) : ℚ)) by norm_num,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
      padicValRat.self (by decide : 1 < 5), padicValRat_div_eq_zero_of_not_dvd Nat.prime_five]
    norm_num
  have hVal20 : padicValRat 5 (harmonic 20) = 1 := by
    have hv := padicValRat_harmonic_mul_prime Nat.prime_five le_rfl (by omega : 1 ≤ 4)
      (by omega : padicValRat 5 (harmonic 4) ≤ 2)
    rw [show 5 * 4 = 20 by rfl, hVal4] at hv
    omega
  have hRow4 : ∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic (5 * 4 + k)) = 0 := by
    have hFilt := filter_padicValRat_harmonic_mul_add_eq_zero Nat.prime_five (n := 4)
      (by simpa only [show 5 * 4 = 20 by rfl, hVal20] using le_rfl)
    intro k hk
    have hkIcc : k ∈ Finset.Icc 1 (5 - 1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      omega
    have hMemR : k ∈ {j ∈ Finset.Icc 1 (5 - 1) | padicValRat 5 (harmonic j) = 0} :=
      Finset.mem_filter.mpr ⟨hkIcc, hBase0 k hk⟩
    rw [← hFilt] at hMemR
    exact (Finset.mem_filter.mp hMemR).2
  have hO24 : PadicBigO 5 2 (harmonic 24 - harmonic 4 / (5 : ℚ)) := by
    have hO25 := padicBigO_two_harmonic_mul_sub_div Nat.prime_five le_rfl 5
    have hEq :
        harmonic (5 * 5) - harmonic 5 / ((5 : ℕ) : ℚ) = harmonic 24 - harmonic 4 / (5 : ℚ) := by
      rw [show 5 * 5 = 24 + 1 by rfl, harmonic_succ 24, harmonic_succ 4]
      push_cast
      ring
    rwa [hEq] at hO25
  have hVal24 : padicValRat 5 (harmonic 24) = 1 := by
    have hy0 : harmonic 4 / (5 : ℚ) ≠ 0 := by rw [hH4]; norm_num
    have hvy : padicValRat 5 (harmonic 4 / (5 : ℚ)) = 1 := by
      rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
        padicValRat.div (by rw [hH4]; norm_num) (by norm_num), hVal4,
        padicValRat.self (by decide : 1 < 5)]
      norm_num
    exact (hO24.padicValRat_eq_of_lt Nat.prime_five hy0 (by omega)).2.trans hvy
  have hChildZero : ∀ {n : ℕ}, PadicBigO 5 2 (harmonic n - harmonic 4 / (5 : ℚ)) →
      ∀ k < 5, padicValRat 5 (harmonic (5 * n + k)) = 0 := by
    intro n hOn k hk
    have hDiv : PadicBigO 5 1 (harmonic n / 5 - 1 / 12) := by
      have hStep := hOn.div_prime_pow Nat.prime_five (k := 1) (m := 1)
      rw [hH4] at hStep
      simpa only [Nat.cast_ofNat, pow_one, sub_div,
        (by norm_num : (25 / 12 : ℚ) / 5 / 5 = 1 / 12)] using hStep
    have hShift := padicBigO_harmonic_mul_add_sub_of_odd (n := n) Nat.prime_five (by omega) hk
    have hAdd : PadicBigO 5 1
        ((harmonic n / ((5 : ℕ) : ℚ) + harmonic k) - (1 / 12 + harmonic k)) := by
      simpa only [Nat.cast_ofNat, add_sub_add_right_eq_sub] using hDiv
    have hComb := hShift.trans_sub Nat.prime_five hAdd
    interval_cases k
    · rw [harmonic_zero, add_zero (1 / 12 : ℚ),
        show (1 / 12 : ℚ) = ((1 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by norm_num] at hComb
      exact padicValRat_eq_zero_of_padicBigO_div Nat.prime_five hComb
    · rw [hH1, show (1 / 12 : ℚ) + 1 = ((13 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by norm_num] at hComb
      exact padicValRat_eq_zero_of_padicBigO_div Nat.prime_five hComb
    · rw [hH2, show (1 / 12 : ℚ) + 3 / 2 = ((19 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by norm_num] at hComb
      exact padicValRat_eq_zero_of_padicBigO_div Nat.prime_five hComb
    · rw [hH3, show (1 / 12 : ℚ) + 11 / 6 = ((23 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) by norm_num] at hComb
      exact padicValRat_eq_zero_of_padicBigO_div Nat.prime_five hComb
    · rw [hH4, show (1 / 12 : ℚ) + 25 / 12 = ((13 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) by norm_num] at hComb
      exact padicValRat_eq_zero_of_padicBigO_div Nat.prime_five hComb
  have hO20 : PadicBigO 5 2 (harmonic 20 - harmonic 4 / (5 : ℚ)) := by
    simpa only [Nat.cast_ofNat] using padicBigO_two_harmonic_mul_sub_div Nat.prime_five le_rfl 4
  exact ⟨hBase0, hVal4, hVal20, hRow4, hVal24, hChildZero hO20, hChildZero hO24⟩

/-- At $p = 5$, the Eswarathasan–Levine set is $J_5 = \{4, 20, 24\}$. -/
theorem harmonicDivisibleSet_five_eq : harmonicDivisibleSet 5 = {4, 20, 24} := by
  obtain ⟨hBase0, _, _, hRow4, _, hRow20, hRow24⟩ := padicValRat_five_base_and_twenty_twenty_four
  have hEqFin : ({4, 20, 24} : Set ℕ) = (({4, 20, 24} : Finset ℕ) : Set ℕ) := by simp
  rw [hEqFin]
  refine harmonicDivisibleSet_eq_of_closed Nat.prime_five {4, 20, 24} ?_ ?_ ?_
  · rw [← hEqFin]
    exact triple_subset_harmonicDivisibleSet Nat.prime_five le_rfl
  · intro k hk1 hkLt hkMem
    obtain ⟨_, hvMem⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat Nat.prime_five).mp hkMem
    interval_cases k
    · have hv0 := hBase0 1 (by simp); omega
    · have hv0 := hBase0 2 (by simp); omega
    · have hv0 := hBase0 3 (by simp); omega
    · simp
  · intro n hn k hkLt hkMem
    obtain ⟨_, hvMem⟩ := (mem_harmonicDivisibleSet_iff_one_le_padicValRat Nat.prime_five).mp hkMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · interval_cases k
      · simp
      · have hv0 := hRow4 1 (by simp); omega
      · have hv0 := hRow4 2 (by simp); omega
      · have hv0 := hRow4 3 (by simp); omega
      · simp
    · have hv0 := hRow20 k hkLt
      omega
    · have hv0 := hRow24 k hkLt
      omega

/-- The prime $p = 5$ is a harmonic prime ($J_5 = \{4, 20, 24\}$). -/
theorem isHarmonicPrime_five : IsHarmonicPrime 5 := by
  rw [isHarmonicPrime_iff]
  exact ⟨Nat.prime_five, le_rfl, harmonicDivisibleSet_five_eq⟩

/-- Exact $5$-adic valuations of $H(5 m + k)$ across the rows $m = 0$, $1 \le m \le 3$, $m = 4$,
$5 \le m \le 19$, $m = 20$, $21 \le m \le 23$, $m = 24$, $m = 25$, $m = 124$, and
$125 \le m \le 126$ for $0 \le k < 5$. -/
theorem table_five_padicValRat_harmonic :
    harmonic 0 = 0 ∧
      (∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic k) = 0) ∧
      padicValRat 5 (harmonic 4) = 2 ∧
      (∀ m ∈ Finset.Icc 1 3, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -1) ∧
      padicValRat 5 (harmonic (5 * 4 + 0)) = 1 ∧
      (∀ k ∈ ({1, 2, 3} : Finset ℕ), padicValRat 5 (harmonic (5 * 4 + k)) = 0) ∧
      padicValRat 5 (harmonic (5 * 4 + 4)) = 1 ∧
      (∀ m ∈ Finset.Icc 5 19, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -2) ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 20 + k)) = 0) ∧
      (∀ m ∈ Finset.Icc 21 23, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -1) ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 24 + k)) = 0) ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 25 + k)) = -3) ∧
      (∀ k < 5, padicValRat 5 (harmonic (5 * 124 + k)) = -1) ∧
      (∀ m ∈ Finset.Icc 125 126, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -4) := by
  obtain ⟨hBase0, hVal4, hVal20, hRow4, hVal24, hRow20, hRow24⟩ :=
    padicValRat_five_base_and_twenty_twenty_four
  have hStep : ∀ {m k : ℕ} {v w : ℤ}, 1 ≤ m → k < 5 → padicValRat 5 (harmonic m) = v →
      v ≤ 0 → v - 1 = w → padicValRat 5 (harmonic (5 * m + k)) = w := by
    intro m k v w hm hk hvm hv0 hvw
    rw [padicValRat_harmonic_mul_add_of_nonpos Nat.prime_five hm hk (hvm ▸ hv0), hvm, hvw]
  have hRow1_3 : ∀ m ∈ Finset.Icc 1 3, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -1 := by
    intro m hm k hk
    obtain ⟨hm1, hm3⟩ := Finset.mem_Icc.mp hm
    exact hStep hm1 hk (hBase0 m (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
      le_rfl rfl
  have hRow5_19 : ∀ m ∈ Finset.Icc 5 19, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -2 := by
    intro m hm k hk
    obtain ⟨hm5, hm19⟩ := Finset.mem_Icc.mp hm
    have hvm : padicValRat 5 (harmonic m) = -1 := by
      simpa only [Nat.div_add_mod] using
        hRow1_3 (m / 5) (by rw [Finset.mem_Icc]; omega) (m % 5) (Nat.mod_lt m (by decide))
    exact hStep (by omega) hk hvm (by omega) rfl
  have hRow21_23 :
      ∀ m ∈ Finset.Icc 21 23, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -1 := by
    intro m hm k hk
    obtain ⟨hm21, hm23⟩ := Finset.mem_Icc.mp hm
    have hvm : padicValRat 5 (harmonic m) = 0 := by
      simpa only [show 5 * 4 + (m - 20) = m by omega] using
        hRow4 (m - 20) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    exact hStep (by omega) hk hvm le_rfl rfl
  have hRow25 : ∀ k < 5, padicValRat 5 (harmonic (5 * 25 + k)) = -3 := fun k hk ↦
    hStep (by omega) hk (by simpa using hRow5_19 5 (by simp) 0 (by omega)) (by omega) rfl
  have hRow124 : ∀ k < 5, padicValRat 5 (harmonic (5 * 124 + k)) = -1 := fun k hk ↦
    hStep (by omega) hk (by simpa using hRow24 4 (by omega)) le_rfl rfl
  have hRow125_126 :
      ∀ m ∈ Finset.Icc 125 126, ∀ k < 5, padicValRat 5 (harmonic (5 * m + k)) = -4 := by
    intro m hm k hk
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hvm : padicValRat 5 (harmonic m) = -3 := by
      simpa only [show 5 * 25 + (m - 125) = m by omega] using hRow25 (m - 125) (by omega)
    exact hStep (by omega) hk hvm (by omega) rfl
  exact ⟨harmonic_zero, hBase0, hVal4, hRow1_3, hVal20, hRow4, hVal24, hRow5_19, hRow20,
    hRow21_23, hRow24, hRow25, hRow124, hRow125_126⟩

end Papers.arxiv_2303_15010
