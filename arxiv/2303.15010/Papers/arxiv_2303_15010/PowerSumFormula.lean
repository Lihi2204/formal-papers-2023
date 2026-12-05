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

/-!
# Wolstenholme Primes and the Prime-Power Harmonic Sum Formula

Wolstenholme-prime characterizations, Glaisher's modulo-$p^3$ harmonic congruence, the general
prime-power harmonic expansion $H(p^m n)$ modulo $p$, and the double-sum $p$-adic valuation bounds
under standard Lean axioms for Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`):

1. **Wolstenholme primes and Glaisher's congruence**:
   defines `Papers.«arxiv-2303.15010».IsWolstenholmePrime` for primes $p \ge 5$ dividing the
   numerator of $B_{p-3}$, proves the equivalence with $1 \le \nu_p(B_{p-3})$ and
   $B_{p-3} = O(p)$, establishes Glaisher's congruence $H(p-1) = -\frac{p^2 B_{p-3}}{3} + O(p^3)$,
   derives the characterization $p^3 \mid \mathrm{num}(H(p-1))$ for all primes $p$, and verifies
   that $5$, $7$, and $11$ are not Wolstenholme primes.
2. **Prime-power harmonic expansion modulo $p$**:
   defines the Bernoulli-binomial summand `Papers.«arxiv-2303.15010».harmonicPrimePowTerm` and
   double sum `Papers.«arxiv-2303.15010».harmonicPrimePowSum`, proves the Euler-totient and
   Faulhaber single-step reduction for $H(pn) / p^m$, and establishes the general formula for
   $H(p^m n)$ modulo $O(p)$ by induction on $m$.
3. **Cubic specialization and double-sum valuation bounds**:
   specializes the prime-power expansion at $m = 3$ to
   $H(p^3 n) = \frac{H(n)}{p^3} - \frac{B_{p-3}}{3} n^2 + O(p)$, proves the exact minimum
   valuation $2j + 3 - m$ of the double sum at $p^j n$ ($p \nmid n$, $m \ge 3$) for
   non-Wolstenholme primes, and proves the uniform lower bound $O(p^{2j + 4 - m})$ for
   Wolstenholme primes.

## Main declarations

* `Papers.«arxiv-2303.15010».IsWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_def`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_one_le_padicValRat`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_padicBigO`,
  `Papers.«arxiv-2303.15010».padicValRat_bernoulli_sub_three_eq_zero_of_not_isWolstenholmePrime`
* `Papers.«arxiv-2303.15010».padicBigO_three_harmonic_pred_prime`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_three_le_padicValRat_harmonic`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_prime_cube_dvd_harmonic_num`
* `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_five`,
  `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_seven`,
  `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_eleven`
* `Papers.«arxiv-2303.15010».harmonicPrimePowTerm`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowTerm_def`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowSum`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowSum_def`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowSum_of_le_two`
* `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_div_prime_pow`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_pow_mul_sub_sum`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_pow_mul_sub`
* `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_cube_mul`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonicPrimePowSum_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonicPrimePowSum_isWolstenholmePrime`

## Source correspondence

* `main.tex`, Section 2, Definition 2.3 (lines 192–194):
  `Papers.«arxiv-2303.15010».IsWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_def`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_one_le_padicValRat`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_padicBigO`,
  `Papers.«arxiv-2303.15010».padicValRat_bernoulli_sub_three_eq_zero_of_not_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_five`,
  `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_seven`,
  `Papers.«arxiv-2303.15010».not_isWolstenholmePrime_eleven`.
* `main.tex`, Section 2, Proposition 2.4 (lines 196–200):
  `Papers.«arxiv-2303.15010».padicBigO_three_harmonic_pred_prime`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_three_le_padicValRat_harmonic`,
  `Papers.«arxiv-2303.15010».isWolstenholmePrime_iff_prime_cube_dvd_harmonic_num`.
* `main.tex`, Section 3.1, Theorem 3.11
  (`\label{Formula1}`, `\eqref{m_power:first}`, lines 407–573):
  `Papers.«arxiv-2303.15010».harmonicPrimePowTerm`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowSum`,
  `Papers.«arxiv-2303.15010».harmonicPrimePowSum_of_le_two`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_mul_div_prime_pow`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_pow_mul_sub_sum`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_pow_mul_sub`.
* `main.tex`, Section 4.1–4.2 (lines 595–614, 630–700, 729–763):
  `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_cube_mul`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonicPrimePowSum_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicBigO_harmonicPrimePowSum_isWolstenholmePrime`.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Auxiliary Valuation, Harmonic-Splitting, and Reflected Faulhaber Lemmas -/

private lemma prime_pow_dvd_num_iff_le_padicValRat {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {q : ℚ} (hq : q ≠ 0) :
    (p : ℤ) ^ m ∣ q.num ↔ (m : ℤ) ≤ padicValRat p q := by
  have : Fact p.Prime := ⟨hp⟩
  have hNum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  rw [padicValRat_def]
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ ?_⟩
  · have hmVal : m ≤ padicValInt p q.num :=
      ((padicValInt_dvd_iff m q.num).mp hdvd).resolve_left hNum0
    have hDen0 : multiplicity p q.den = 0 :=
      (Rat.num_or_den_zero_padicVal q hp).resolve_left (by omega)
    omega
  · have hmVal : m ≤ padicValInt p q.num := by omega
    exact (padicValInt_dvd_iff m q.num).mpr (Or.inr hmVal)

private lemma harmonic_ne_zero {n : ℕ} (hn : n ≠ 0) : harmonic n ≠ 0 := by
  rcases n with _ | m
  · exact (hn rfl).elim
  · clear hn
    rw [harmonic_succ]
    have hnn : (0 : ℚ) ≤ harmonic m := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [harmonic_succ]
        exact add_nonneg ih (by positivity)
    have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith

private lemma bernoulli_prime_sub_three_props {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (p - 3) ∧ ¬ (p - 1) ∣ (p - 3) ∧ bernoulli (p - 3) ≠ 0 ∧
      (0 : ℤ) ≤ padicValRat p (bernoulli (p - 3)) := by
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hEven : Even (p - 3) := by
    obtain ⟨k, hk⟩ := hpOdd
    exact ⟨k - 1, by omega⟩
  have hndvd : ¬ (p - 1) ∣ (p - 3) :=
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨hEven, hndvd, bernoulli_even_ne_zero hEven,
    zero_le_padicValRat_bernoulli_of_not_dvd hp hEven hndvd⟩

private lemma add_three_le_prime_pow_succ {p : ℕ} (hp5 : 5 ≤ p) (d : ℕ) :
    d + 3 ≤ p ^ (d + 1) := by
  induction d with
  | zero =>
    rw [zero_add, zero_add, pow_one]
    omega
  | succ d ih =>
    rw [pow_succ']
    calc d + 1 + 3
        ≤ 5 * (d + 3) := by omega
      _ ≤ p * p ^ (d + 1) := Nat.mul_le_mul hp5 ih

private lemma multiplicity_add_two_le {p k : ℕ} (hp5 : 5 ≤ p) (hk : 2 ≤ k) :
    multiplicity p k + 2 ≤ k := by
  rcases hmult : multiplicity p k with _ | d
  · omega
  · have hdvd : p ^ (d + 1) ∣ k := hmult ▸ pow_multiplicity_dvd p k
    have hpow_le : p ^ (d + 1) ≤ k := Nat.le_of_dvd (by omega) hdvd
    exact le_trans (add_three_le_prime_pow_succ hp5 d) hpow_le

private lemma padicValRat_natCast_eq_zero_of_not_dvd {p c : ℕ} (hc0 : c ≠ 0) (hndvd : ¬ p ∣ c) :
    (c : ℚ) ≠ 0 ∧ padicValRat p (c : ℚ) = 0 := by
  refine ⟨Nat.cast_ne_zero.mpr hc0, ?_⟩
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

private lemma padicValRat_two_eq_zero {p : ℕ} (hp5 : 5 ≤ p) :
    padicValRat p (2 : ℚ) = 0 := by
  have hndvd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa only [Nat.cast_ofNat] using (padicValRat_natCast_eq_zero_of_not_dvd (by decide) hndvd).2

private lemma padicValRat_three_eq_zero {p : ℕ} (hp5 : 5 ≤ p) :
    padicValRat p (3 : ℚ) = 0 := by
  have hndvd : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa only [Nat.cast_ofNat] using (padicValRat_natCast_eq_zero_of_not_dvd (by decide) hndvd).2

private lemma padicBigO_zero_inv_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PadicBigO p 0 ((1 : ℚ) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  refine PadicBigO.of_le_padicValRat ?_
  rw [padicValRat.div one_ne_zero two_ne_zero, padicValRat.one, padicValRat_two_eq_zero hp5,
    sub_zero]

private lemma padicBigO_zero_inv_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PadicBigO p 0 ((1 : ℚ) / 3) := by
  have : Fact p.Prime := ⟨hp⟩
  refine PadicBigO.of_le_padicValRat ?_
  rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one, padicValRat_three_eq_zero hp5,
    sub_zero]

private lemma harmonic_add (a b : ℕ) :
    harmonic (a + b) = harmonic a + ∑ i ∈ Finset.range b, ((a + i + 1 : ℕ) : ℚ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, harmonic_succ, ih, Finset.sum_range_succ, add_assoc, Nat.add_assoc]

private lemma harmonic_mul_eq {p : ℕ} (hp1 : 1 ≤ p) (n : ℕ) :
    harmonic (p * n) =
      harmonic n / (p : ℚ) +
        ∑ l ∈ Finset.range n, ∑ r ∈ Finset.Ico 1 p, ((l * p + r : ℕ) : ℚ)⁻¹ := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, harmonic_add (p * n) p, ih, harmonic_succ, Finset.sum_range_succ]
    have hRangeEq : Finset.range p = Finset.range ((p - 1) + 1) :=
      congrArg Finset.range (by omega)
    have hSplitRange :
        (∑ i ∈ Finset.range p, ((p * n + i + 1 : ℕ) : ℚ)⁻¹) =
          (∑ r ∈ Finset.Ico 1 p, ((n * p + r : ℕ) : ℚ)⁻¹) +
            ((p * (n + 1) : ℕ) : ℚ)⁻¹ := by
      rw [hRangeEq, Finset.sum_range_succ]
      congr 1
      · rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        rw [Nat.mul_comm p n]
        omega
      · congr 2
        calc p * n + (p - 1) + 1 = p * n + p := by omega
          _ = p * (n + 1) := (Nat.mul_succ p n).symm
    rw [hSplitRange]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLast : ((p * (n + 1) : ℕ) : ℚ)⁻¹ = ((n + 1 : ℕ) : ℚ)⁻¹ / (p : ℚ) := by
      rw [Nat.cast_mul]
      field_simp [hp0, hn1]
    rw [hLast]
    ring

private lemma sum_range_mul_add (g : ℕ → ℚ) (p n : ℕ) :
    (∑ l ∈ Finset.range n, ∑ r ∈ Finset.range p, g (l * p + r)) =
      ∑ u ∈ Finset.range (n * p), g u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Nat.succ_mul, Finset.sum_range_add]

private lemma sum_range_pow_eq_sum_Icc_bernoulli {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    (∑ u ∈ Finset.range M, (u : ℚ) ^ (N - 1)) =
      ∑ j ∈ Finset.Icc 1 N,
        bernoulli (N - j) / (j : ℚ) * (((N - 1).choose (j - 1) : ℕ) : ℚ) * (M : ℚ) ^ j := by
  have hN1 : N - 1 + 1 = N := by omega
  have hN1Q : ((N - 1 : ℕ) : ℚ) + 1 = (N : ℚ) := by exact_mod_cast hN1
  rw [sum_range_pow M (N - 1), hN1, hN1Q]
  refine Finset.sum_bij (fun i _ ↦ N - i)
    (fun i hi ↦ by
      have hiLt : i < N := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
      have h₁ : i₁ < N := Finset.mem_range.mp hi₁
      have h₂ : i₂ < N := Finset.mem_range.mp hi₂
      omega)
    (fun j hj ↦ by
      obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
      exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun i hi ↦ ?_)
  have hiLt : i < N := Finset.mem_range.mp hi
  set j : ℕ := N - i
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hjN : j ≤ N := by dsimp only [j]; omega
  have hNi : N - j = i := by dsimp only [j]; omega
  rw [hNi]
  have hSymm : N.choose i = N.choose j := by
    rw [← hNi]
    exact Nat.choose_symm hjN
  have hChooseMul : N * (N - 1).choose (j - 1) = N.choose j * j := by
    have hStep := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
    rwa [hN1, show j - 1 + 1 = j by omega] at hStep
  have hChooseQ : (N : ℚ) * (((N - 1).choose (j - 1) : ℕ) : ℚ) =
      (N.choose j : ℚ) * (j : ℚ) := by exact_mod_cast hChooseMul
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hSymm]
  field_simp [hN0, hj0]
  linear_combination bernoulli i * (M : ℚ) ^ j * hChooseQ.symm

private lemma one_add_le_prime_pow {p : ℕ} (hp5 : 5 ≤ p) (m : ℕ) :
    m + 1 ≤ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    calc m + 1 + 1 ≤ 5 * (m + 1) := by omega
      _ ≤ p * p ^ m := Nat.mul_le_mul hp5 ih

private lemma padicBigO_even_bernoulli_div_two_mul {p m k : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) {A : ℕ} (hEven : Even A) (hk2 : 2 ≤ k) (hkm : m ≤ k) :
    PadicBigO p 1 (bernoulli A / (2 * (k : ℚ) * (p : ℚ) ^ m) * (p : ℚ) ^ (2 * k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hBNe : bernoulli A ≠ 0 := bernoulli_even_ne_zero hEven
  have hBVal : (-1 : ℤ) ≤ padicValRat p (bernoulli A) := by
    obtain ⟨t, rfl⟩ := hEven
    rw [← two_mul]
    exact neg_one_le_padicValRat_bernoulli_two_mul hp t
  have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpmNe : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp2kNe : (p : ℚ) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hDenNe : (2 : ℚ) * (k : ℚ) * (p : ℚ) ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hkNe) hpmNe
  refine PadicBigO.of_le_padicValRat ?_
  rw [padicValRat.mul (div_ne_zero hBNe hDenNe) hp2kNe,
    padicValRat.div hBNe hDenNe,
    padicValRat.mul (mul_ne_zero two_ne_zero hkNe) hpmNe,
    padicValRat.mul two_ne_zero hkNe, padicValRat_two_eq_zero hp5, zero_add,
    padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one, mul_one,
    padicValRat.of_nat]
  have hm_le : multiplicity p k + 2 ≤ k := multiplicity_add_two_le hp5 hk2
  omega

private lemma padicBigO_harmonic_div_sub_pow_sum {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (n : ℕ) :
    PadicBigO p 1
      ((harmonic (p * n) / (p : ℚ) ^ m - harmonic n / (p : ℚ) ^ (m + 1)) -
        ∑ u ∈ Finset.range (n * p),
          ((u : ℚ) ^ (p ^ m * (p - 1) - 1)) / (p : ℚ) ^ m) := by
  set N : ℕ := p ^ m * (p - 1)
  have hpm_ge : m + 1 ≤ p ^ m := one_add_le_prime_pow hp5 m
  have hN_ge : 4 * (m + 1) ≤ N := by
    dsimp only [N]
    calc 4 * (m + 1) = (m + 1) * 4 := by ring
      _ ≤ p ^ m * (p - 1) := Nat.mul_le_mul hpm_ge (by omega)
  have hpmNe : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hSplitHarm :
      harmonic (p * n) / (p : ℚ) ^ m - harmonic n / (p : ℚ) ^ (m + 1) =
        ∑ l ∈ Finset.range n, ∑ r ∈ Finset.Ico 1 p,
          (1 : ℚ) / ((p : ℚ) ^ m * ((l * p + r : ℕ) : ℚ)) := by
    rw [harmonic_mul_eq (by omega : 1 ≤ p) n, add_div, div_div, ← pow_succ', add_sub_cancel_left,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_div, div_eq_mul_inv, ← mul_inv, mul_comm]
  set fPow : ℕ → ℚ := fun u ↦ ((u : ℚ) ^ (N - 1)) / (p : ℚ) ^ m
  rw [hSplitHarm, ← sum_range_mul_add fPow p n]
  refine PadicBigO.sum_sub hp (Finset.range n) fun l _ ↦ ?_
  have hRangeSplit :
      (∑ r ∈ Finset.range p, fPow (l * p + r)) =
        fPow (l * p) + ∑ r ∈ Finset.Ico 1 p, fPow (l * p + r) := by
    have h0 := Finset.sum_range_eq_add_Ico (fun r ↦ fPow (l * p + r)) (by omega : 0 < p)
    simpa only [add_zero] using h0
  rw [hRangeSplit,
    show (∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / ((p : ℚ) ^ m * ((l * p + r : ℕ) : ℚ))) -
        (fPow (l * p) + ∑ r ∈ Finset.Ico 1 p, fPow (l * p + r)) =
      ((∑ r ∈ Finset.Ico 1 p, (1 : ℚ) / ((p : ℚ) ^ m * ((l * p + r : ℕ) : ℚ))) -
        ∑ r ∈ Finset.Ico 1 p, fPow (l * p + r)) - fPow (l * p) by ring]
  refine PadicBigO.sub hp ?_ ?_
  · refine PadicBigO.sum_sub hp (Finset.Ico 1 p) fun r hr ↦ ?_
    obtain ⟨hr1, hrp⟩ := Finset.mem_Ico.mp hr
    set b : ℕ := l * p + r
    have hndvd : ¬ p ∣ b := by
      intro hdvd
      have hrDvd : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p l)).mp hdvd
      have := Nat.le_of_dvd (by omega) hrDvd
      omega
    have hbCopNat : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbCopInt : IsCoprime (b : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hbCopNat
    have hTot : (p ^ (m + 1)).totient = N := Nat.totient_prime_pow_succ hp m
    have hModNat : b ^ N ≡ 1 [MOD p ^ (m + 1)] :=
      hTot ▸ Nat.ModEq.pow_totient (hbCopNat.pow_right (m + 1))
    have hPowSplit : b * b ^ (N - 1) = b ^ N := by
      rw [← pow_succ', show N - 1 + 1 = N by omega]
    have hModInt : (b : ℤ) * ((b : ℤ) ^ (N - 1)) ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)] := by
      have hZ : ((b * b ^ (N - 1) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] :=
        Int.natCast_modEq_iff.mpr (hPowSplit ▸ hModNat)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using hZ
    have hInv := padicBigO_div_prime_pow_mul_sub_mul_inv hp 1 (b : ℤ)
      ((b : ℤ) ^ (N - 1)) m hbCopInt hModInt
    simpa only [fPow, b, Int.cast_one, Int.cast_natCast, Int.cast_pow, one_mul] using hInv
  · dsimp only [fPow]
    have hPowP : (p : ℚ) ^ (N - 1) = (p : ℚ) ^ (N - 2 - m) * (p : ℚ) * (p : ℚ) ^ m := by
      rw [show N - 1 = (N - 2 - m) + 1 + m by omega, pow_add, pow_succ]
    set cNat : ℕ := l ^ (N - 1) * p ^ (N - 2 - m)
    have hEqZeroTerm : (((l * p : ℕ) : ℚ) ^ (N - 1)) / (p : ℚ) ^ m =
        (p : ℚ) ^ (1 : ℕ) * (cNat : ℚ) := by
      dsimp only [cNat]
      rw [Nat.cast_mul, mul_pow, hPowP]
      push_cast
      field_simp [hpmNe]
    rw [hEqZeroTerm]
    have hScaled := (padicBigO_zero_natCast p cNat).mul_prime_pow hp (m := 1)
    rwa [show (0 : ℤ) + ((1 : ℕ) : ℤ) = 1 by decide] at hScaled

private lemma padicBigO_faulhaber_harmonic_step {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (n : ℕ) :
    PadicBigO p 1
      (harmonic (p * n) / (p : ℚ) ^ m -
        (harmonic n / (p : ℚ) ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 m,
            bernoulli (p ^ m * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
              (((p ^ m * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
              ((n * p : ℕ) : ℚ) ^ (2 * k))) := by
  set N : ℕ := p ^ m * (p - 1)
  have hpm_ge : m + 1 ≤ p ^ m := one_add_le_prime_pow hp5 m
  have hN_ge : 4 * (m + 1) ≤ N := by
    dsimp only [N]
    calc 4 * (m + 1) = (m + 1) * 4 := by ring
      _ ≤ p ^ m * (p - 1) := Nat.mul_le_mul hpm_ge (by omega)
  have hNEven : Even N := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨p ^ m * t, ?_⟩
    dsimp only [N]
    rw [show p - 1 = 2 * t by omega]
    ring
  have hpmNe : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  set fPow : ℕ → ℚ := fun u ↦ ((u : ℚ) ^ (N - 1)) / (p : ℚ) ^ m
  have hEulerSum := padicBigO_harmonic_div_sub_pow_sum hp hp5 hm n
  set gTerm : ℕ → ℚ := fun j ↦
    bernoulli (N - j) / ((j : ℚ) * (p : ℚ) ^ m) *
      (((N - 1).choose (j - 1) : ℕ) : ℚ) * ((n * p : ℕ) : ℚ) ^ j
  have hFaul : (∑ u ∈ Finset.range (n * p), fPow u) = ∑ j ∈ Finset.Icc 1 N, gTerm j := by
    dsimp only [fPow]
    rw [← Finset.sum_div, sum_range_pow_eq_sum_Icc_bernoulli (by omega : 1 ≤ N) (n * p),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [gTerm]
    ring
  set E : Finset ℕ := (Finset.Icc 1 m).image (2 * ·)
  have hESub : E ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hImageEq : (∑ j ∈ E, gTerm j) =
      ∑ k ∈ Finset.Icc 1 m,
        bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
          (((N - 1).choose (2 * k - 1) : ℕ) : ℚ) * ((n * p : ℕ) : ℚ) ^ (2 * k) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [gTerm]
    push_cast
    rfl
  have hRemO : PadicBigO p 1 ((∑ j ∈ Finset.Icc 1 N, gTerm j) - ∑ j ∈ E, gTerm j) := by
    rw [← Finset.sum_sdiff_eq_sub hESub]
    refine PadicBigO.sum hp _ fun j hj ↦ ?_
    obtain ⟨hjS, hjNotE⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hjS
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | hOdd
    · rw [← two_mul] at hj1 hjN hjNotE ⊢
      have hk1 : 1 ≤ k := by omega
      have hkm : m + 1 ≤ k := by
        by_contra! hlt
        exact hjNotE (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, rfl⟩)
      have hk2 : 2 ≤ k := by omega
      have hSubEven : Even (N - 2 * k) := by
        obtain ⟨t, ht⟩ := hNEven
        exact ⟨t - k, by omega⟩
      have hCore := padicBigO_even_bernoulli_div_two_mul (m := m) hp hp5 hSubEven hk2 (by omega)
      have hFactor : gTerm (2 * k) =
          (bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) * (p : ℚ) ^ (2 * k)) *
            ((((N - 1).choose (2 * k - 1) * n ^ (2 * k) : ℕ) : ℚ)) := by
        dsimp only [gTerm]
        push_cast
        ring
      rw [hFactor]
      exact hCore.mul_natCast hp _
    · rcases lt_or_eq_of_le (show j ≤ N - 1 by
          by_contra! hgt
          have hjEqN : j = N := by omega
          exact (Nat.not_even_iff_odd.mpr hOdd) (hjEqN ▸ hNEven)) with hjLt | rfl
      · have hSubOdd : Odd (N - j) := by
          obtain ⟨t, ht⟩ := hNEven
          obtain ⟨s, hs⟩ := hOdd
          exact ⟨t - s - 1, by omega⟩
        have hB0 : bernoulli (N - j) = 0 := bernoulli_eq_zero_of_odd hSubOdd (by omega)
        dsimp only [gTerm]
        rw [hB0, zero_div, zero_mul, zero_mul]
        exact padicBigO_zero p 1
      · have hSub1 : N - (N - 1) = 1 := by omega
        have hN1Ne : ((N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hCh : (N - 1).choose (N - 1 - 1) = N - 1 := by
          rw [show N - 1 - 1 = (N - 2) by omega]
          simpa [show N - 2 + 1 = N - 1 by omega] using Nat.choose_succ_self_right (N - 2)
        have hPowP : (p : ℚ) ^ (N - 1) = (p : ℚ) ^ (N - 2 - m) * (p : ℚ) * (p : ℚ) ^ m := by
          rw [show N - 1 = (N - 2 - m) + 1 + m by omega, pow_add, pow_succ]
        set dNat : ℕ := n ^ (N - 1) * p ^ (N - 2 - m)
        have hEqTerm : gTerm (N - 1) =
            (p : ℚ) ^ (1 : ℕ) * (-((1 : ℚ) / 2) * (dNat : ℚ)) := by
          dsimp only [gTerm, dNat]
          rw [hSub1, bernoulli_one, hCh, Nat.cast_mul, mul_pow, hPowP]
          push_cast
          field_simp [hN1Ne, hpmNe]
        rw [hEqTerm]
        have hProdO : PadicBigO p 0 (-((1 : ℚ) / 2) * (dNat : ℚ)) :=
          (padicBigO_zero_inv_two hp hp5).neg.mul_natCast hp dNat
        have hScaled := hProdO.mul_prime_pow hp (m := 1)
        rwa [show (0 : ℤ) + ((1 : ℕ) : ℤ) = 1 by decide] at hScaled
  -- Step D: combine Steps A, B, and C.
  rw [hFaul] at hEulerSum
  rw [hImageEq] at hRemO
  have hDiffEq :
      harmonic (p * n) / (p : ℚ) ^ m -
        (harmonic n / (p : ℚ) ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 m,
            bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
              (((N - 1).choose (2 * k - 1) : ℕ) : ℚ) * ((n * p : ℕ) : ℚ) ^ (2 * k)) =
        (harmonic (p * n) / (p : ℚ) ^ m - harmonic n / (p : ℚ) ^ (m + 1)) -
          ∑ k ∈ Finset.Icc 1 m,
            bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
              (((N - 1).choose (2 * k - 1) : ℕ) : ℚ) * ((n * p : ℕ) : ℚ) ^ (2 * k) := by
    ring
  rw [hDiffEq]
  exact hEulerSum.trans_sub hp hRemO

private lemma padicBigO_bernoulli_sq_totient_step {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) :
    PadicBigO p 1
      ((bernoulli (p ^ 2 * (p - 1) - 2) / 2 *
          ((p ^ 2 * (p - 1) - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 +
        (bernoulli (p ^ 2 * (p - 1) - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
          ((((p ^ 2 * (p - 1) - 1).choose 3 * n ^ 4 : ℕ) : ℚ))) -
        (-(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2))) := by
  set N : ℕ := p ^ 2 * (p - 1)
  have hNGe4 : 4 ≤ N := by
    dsimp only [N]
    calc 4 = 1 * 4 := by norm_num
      _ ≤ p ^ 2 * (p - 1) := Nat.mul_le_mul (Nat.one_le_pow 2 p (by omega)) (by omega)
  have hNEven : Even N := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨p ^ 2 * t, ?_⟩
    dsimp only [N]
    rw [show p - 1 = 2 * t by omega]
    ring
  have hN4Even : Even (N - 4) := by
    obtain ⟨t, ht⟩ := hNEven
    exact ⟨t - 2, by omega⟩
  have hk2O : PadicBigO p 1
      ((bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
        ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ))) := by
    have hCore := padicBigO_even_bernoulli_div_two_mul hp hp5 hN4Even (k := 2) (m := 2)
      (by decide) (by decide)
    rw [Nat.cast_ofNat, show 2 * 2 = 4 by rfl] at hCore
    exact hCore.mul_natCast hp _
  have hN1Cast : ((N - 1 : ℕ) : ℚ) = -1 + (p : ℚ) ^ 2 * ((p - 1 : ℕ) : ℚ) := by
    have hZ : ((N - 1 : ℕ) : ℤ) = -1 + (p : ℤ) ^ 2 * ((p - 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by omega : 1 ≤ N)]
      dsimp only [N]
      push_cast
      ring
    exact_mod_cast hZ
  have hN2Even : Even (N - 2) := by
    obtain ⟨t, ht⟩ := hNEven
    exact ⟨t - 1, by omega⟩
  have hBN2Div2 : PadicBigO p (-1) (bernoulli (N - 2) / 2) := by
    have : Fact p.Prime := ⟨hp⟩
    have hBN2Ne : bernoulli (N - 2) ≠ 0 := bernoulli_even_ne_zero hN2Even
    have hBN2Val : (-1 : ℤ) ≤ padicValRat p (bernoulli (N - 2)) := by
      obtain ⟨t, ht⟩ := hN2Even
      rw [ht, ← two_mul]
      exact neg_one_le_padicValRat_bernoulli_two_mul hp t
    refine PadicBigO.of_le_padicValRat ?_
    rw [padicValRat.div hBN2Ne two_ne_zero, padicValRat_two_eq_zero hp5, sub_zero]
    exact hBN2Val
  set remNat : ℕ := (p - 1) * n ^ 2
  have hk1RemO : PadicBigO p 1 ((p : ℚ) ^ 2 * (bernoulli (N - 2) / 2 * (remNat : ℚ))) := by
    have hScaled := (hBN2Div2.mul_natCast hp remNat).mul_prime_pow hp (m := 2)
    rwa [show (-1 : ℤ) + ((2 : ℕ) : ℤ) = 1 by decide] at hScaled
  have hKum := (padicBigO_neg_bernoulli_totient_sub_two_div_two hp hp5 (m := 2)
    (by decide)).mul_natCast hp (n ^ 2)
  have hEq :
      (bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 +
        (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
          ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ))) -
        (-(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)) =
      (-(bernoulli (N - 2) / 2) - (-(bernoulli (p - 3) / 3))) * (((n ^ 2 : ℕ) : ℚ)) +
        (p : ℚ) ^ 2 * (bernoulli (N - 2) / 2 * (remNat : ℚ)) +
        (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
          ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ)) := by
    dsimp only [remNat]
    rw [hN1Cast]
    push_cast
    ring
  rw [hEq]
  exact (hKum.add hp hk1RemO).add hp hk2O

/-! ### Wolstenholme Primes and Glaisher's Modulo-$p^3$ Harmonic Congruence -/

/-- A natural number $p$ is a **Wolstenholme prime**
(`Papers.«arxiv-2303.15010».IsWolstenholmePrime p`) if $p$ is a prime with $p \ge 5$ and $p$
divides the numerator of the Bernoulli number $B_{p-3}$. Requiring $5 \le p$ ensures $p - 3 \ge 2$
is a positive even Bernoulli index and avoids natural subtraction truncation at $p = 2$. -/
def IsWolstenholmePrime (p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ (bernoulli (p - 3)).num

/-- Definitional unfolding of `Papers.«arxiv-2303.15010».IsWolstenholmePrime`. -/
theorem isWolstenholmePrime_def (p : ℕ) :
    IsWolstenholmePrime p = (p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ (bernoulli (p - 3)).num) := by
  rfl

/-- Characterization of `Papers.«arxiv-2303.15010».IsWolstenholmePrime`. -/
@[simp, grind =]
theorem isWolstenholmePrime_iff {p : ℕ} :
    IsWolstenholmePrime p ↔ p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ (bernoulli (p - 3)).num := by
  exact Iff.rfl

/-- A prime $p \ge 5$ is a Wolstenholme prime if and only if $1 \le \nu_p(B_{p-3})$. -/
theorem isWolstenholmePrime_iff_one_le_padicValRat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsWolstenholmePrime p ↔ 1 ≤ padicValRat p (bernoulli (p - 3)) := by
  obtain ⟨_, _, hBNe, _⟩ := bernoulli_prime_sub_three_props hp hp5
  have hDvdIff := prime_pow_dvd_num_iff_le_padicValRat hp (le_refl 1) hBNe
  rw [pow_one, Int.ofNat_one] at hDvdIff
  simp [hp, hp5, hDvdIff]

/-- A prime $p \ge 5$ is a Wolstenholme prime if and only if $B_{p-3} = O(p)$. -/
theorem isWolstenholmePrime_iff_padicBigO {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsWolstenholmePrime p ↔ PadicBigO p 1 (bernoulli (p - 3)) := by
  obtain ⟨_, _, hBNe, _⟩ := bernoulli_prime_sub_three_props hp hp5
  rw [isWolstenholmePrime_iff_one_le_padicValRat hp hp5, padicBigO_iff,
    or_iff_right hBNe]

/-- For every non-Wolstenholme prime $p \ge 5$, the Bernoulli number $B_{p-3}$ is nonzero and has
$p$-adic valuation $\nu_p(B_{p-3}) = 0$. -/
theorem padicValRat_bernoulli_sub_three_eq_zero_of_not_isWolstenholmePrime {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) :
    bernoulli (p - 3) ≠ 0 ∧ padicValRat p (bernoulli (p - 3)) = 0 := by
  obtain ⟨_, _, hBNe, hB0⟩ := bernoulli_prime_sub_three_props hp hp5
  have hNotGe1 : ¬ 1 ≤ padicValRat p (bernoulli (p - 3)) :=
    mt (isWolstenholmePrime_iff_one_le_padicValRat hp hp5).mpr hNW
  exact ⟨hBNe, by omega⟩

/-- **Glaisher's harmonic congruence**: for every prime $p \ge 5$,
$H(p - 1) - \left(-\frac{p^2 B_{p-3}}{3}\right) = O(p^3)$. -/
theorem padicBigO_three_harmonic_pred_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PadicBigO p 3 (harmonic (p - 1) - (-(p : ℚ) ^ 2 * bernoulli (p - 3) / 3)) := by
  have hStep := (padicBigO_faulhaber_harmonic_step hp hp5 (m := 2) (by decide) 1).mul_prime_pow
    hp (m := 2)
  have hRed := (padicBigO_bernoulli_sq_totient_step hp hp5 1).mul_prime_pow hp (m := 2)
  rw [show (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 by decide] at hStep hRed
  set N : ℕ := p ^ 2 * (p - 1)
  have hpNe : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2Ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hpNe
  have hHarmP : harmonic (p * 1) = harmonic (p - 1) + ((p : ℚ))⁻¹ := by
    conv_lhs => rw [mul_one, show p = (p - 1) + 1 by omega]
    rw [harmonic_succ,
      show ((p - 1 + 1 : ℕ) : ℚ) = (p : ℚ) by exact_mod_cast (by omega : p - 1 + 1 = p)]
  have hHarm1 : harmonic 1 = 1 := by simp
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hCh1 : (N - 1).choose (2 * 1 - 1) = N - 1 := Nat.choose_one_right (N - 1)
  have hAlg :
      (p : ℚ) ^ 2 *
        (harmonic (p * 1) / (p : ℚ) ^ 2 -
          (harmonic 1 / (p : ℚ) ^ (2 + 1) +
            ∑ k ∈ Finset.Icc 1 2,
              bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ 2) *
                (((N - 1).choose (2 * k - 1) : ℕ) : ℚ) * ((1 * p : ℕ) : ℚ) ^ (2 * k))) =
        harmonic (p - 1) -
          (p : ℚ) ^ 2 *
            (bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2 +
              (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
                ((((N - 1).choose 3 * 1 ^ 4 : ℕ) : ℚ))) := by
    rw [hHarmP, hHarm1, hIcc12, Finset.sum_pair (by decide), hCh1, one_mul]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.one_pow, mul_one]
    push_cast
    field_simp [hpNe, hp2Ne]
    ring
  rw [hAlg] at hStep
  have hRedEq :
      (p : ℚ) ^ 2 *
        ((bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2 +
          (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
            ((((N - 1).choose 3 * 1 ^ 4 : ℕ) : ℚ))) -
          (-(bernoulli (p - 3) / 3 * ((1 : ℕ) : ℚ) ^ 2))) =
      (p : ℚ) ^ 2 *
        (bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * ((1 : ℕ) : ℚ) ^ 2 +
          (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
            ((((N - 1).choose 3 * 1 ^ 4 : ℕ) : ℚ))) -
        (-(p : ℚ) ^ 2 * bernoulli (p - 3) / 3) := by
    push_cast
    ring
  rw [hRedEq] at hRed
  exact hStep.trans_sub hp hRed

/-- A prime $p$ is a Wolstenholme prime if and only if $3 \le \nu_p(H(p - 1))$. -/
theorem isWolstenholmePrime_iff_three_le_padicValRat_harmonic {p : ℕ} (hp : p.Prime) :
    IsWolstenholmePrime p ↔ 3 ≤ padicValRat p (harmonic (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp5 : 5 ≤ p
  · have hGlaisher := padicBigO_three_harmonic_pred_prime hp hp5
    set Y : ℚ := -(p : ℚ) ^ 2 * bernoulli (p - 3) / 3
    obtain ⟨_, _, hBNe, _⟩ := bernoulli_prime_sub_three_props hp hp5
    have h3Ne : (3 : ℚ) ≠ 0 := by norm_num
    have hp2Ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hNegP2Ne : -(p : ℚ) ^ 2 ≠ 0 := neg_ne_zero.mpr hp2Ne
    have hYNe : Y ≠ 0 := div_ne_zero (mul_ne_zero hNegP2Ne hBNe) h3Ne
    have hvY : padicValRat p Y = 2 + padicValRat p (bernoulli (p - 3)) := by
      dsimp only [Y]
      rw [padicValRat.div (mul_ne_zero hNegP2Ne hBNe) h3Ne,
        padicValRat.mul hNegP2Ne hBNe, padicValRat.neg, padicValRat.pow,
        padicValRat.self hp.one_lt, mul_one, padicValRat_three_eq_zero hp5, sub_zero]
      omega
    have hHarmNe : harmonic (p - 1) ≠ 0 := harmonic_ne_zero (by omega)
    rw [isWolstenholmePrime_iff_one_le_padicValRat hp hp5]
    refine ⟨fun hB1 ↦ ?_, fun hH3 ↦ ?_⟩
    · have hYO : PadicBigO p 3 Y :=
        PadicBigO.of_le_padicValRat (by omega)
      have hHO : PadicBigO p 3 (harmonic (p - 1)) := by
        simpa only [sub_add_cancel] using hGlaisher.add hp hYO
      exact hHO.le_padicValRat hHarmNe
    · have hHO : PadicBigO p 3 (harmonic (p - 1)) :=
        PadicBigO.of_le_padicValRat hH3
      have hYO : PadicBigO p 3 Y := by
        simpa only [sub_add_cancel] using hGlaisher.symm_sub.add hp hHO
      have hY3 : 3 ≤ padicValRat p Y := hYO.le_padicValRat hYNe
      omega
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · have hH : harmonic (2 - 1) = 1 := by simp
      rw [hH]
      simp [IsWolstenholmePrime]
    · have hH : harmonic (3 - 1) = 3 / 2 := by
        norm_num [harmonic_succ, harmonic_zero]
      have hVal : padicValRat 3 (3 / 2 : ℚ) = 1 := by
        rw [padicValRat.div (by norm_num) (by norm_num),
          show (3 : ℚ) = ((3 : ℕ) : ℚ) by rfl, padicValRat.self (by decide),
          show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, padicValRat.of_nat,
          multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero, sub_zero]
      rw [hH, hVal]
      simp [IsWolstenholmePrime]
    · exact absurd hp (by decide)

/-- A prime $p$ is a Wolstenholme prime if and only if $p^3$ divides the numerator of
$H(p - 1)$. -/
theorem isWolstenholmePrime_iff_prime_cube_dvd_harmonic_num {p : ℕ} (hp : p.Prime) :
    IsWolstenholmePrime p ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  have hHarmNe : harmonic (p - 1) ≠ 0 :=
    harmonic_ne_zero (by have := hp.two_le; omega)
  have hDvd := (prime_pow_dvd_num_iff_le_padicValRat hp (by decide : 1 ≤ 3) hHarmNe).symm
  exact (isWolstenholmePrime_iff_three_le_padicValRat_harmonic hp).trans (by simpa using hDvd)

/-- Concrete negative benchmark: $5$ is not a Wolstenholme prime ($B_2 = 1/6$). -/
theorem not_isWolstenholmePrime_five : ¬ IsWolstenholmePrime 5 := by
  rw [isWolstenholmePrime_iff, show 5 - 3 = 2 by rfl, bernoulli_two]
  norm_num

/-- Concrete negative benchmark: $7$ is not a Wolstenholme prime ($B_4 = -1/30$). -/
theorem not_isWolstenholmePrime_seven : ¬ IsWolstenholmePrime 7 := by
  have hB4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  rw [isWolstenholmePrime_iff, show 7 - 3 = 4 by rfl, hB4]
  norm_num

/-- Concrete negative benchmark: $11$ is not a Wolstenholme prime ($B_8 = -1/30$). -/
theorem not_isWolstenholmePrime_eleven : ¬ IsWolstenholmePrime 11 := by
  have hB3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
  have hB4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hB5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have hB6 : bernoulli 6 = 1 / 42 := by
    have h7 := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
      bernoulli_one, bernoulli_two, hB3, hB4, hB5, mul_zero, add_zero] at h7
    norm_num [Nat.choose] at h7
    linarith
  have hB7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by decide)
  have hB8 : bernoulli 8 = -1 / 30 := by
    have h9 := sum_bernoulli 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
      bernoulli_one, bernoulli_two, hB3, hB4, hB5, hB6, hB7, mul_zero, add_zero] at h9
    norm_num [Nat.choose] at h9
    linarith
  rw [isWolstenholmePrime_iff, show 11 - 3 = 8 by rfl, hB8]
  norm_num

/-! ### Prime-Power Harmonic Sum Expansion Modulo $p$ -/

/-- Individual summand
$\frac{B_{p^h(p-1) - 2k}}{2 k p^h} \binom{p^h(p-1) - 1}{2k - 1} p^{2k(m - h)} n^{2k}$
in the modulo-$p$ prime-power expansion of $H(p^m n)$. -/
def harmonicPrimePowTerm (p m h k n : ℕ) : ℚ :=
  bernoulli (p ^ h * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ h) *
    (((p ^ h * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
    (p : ℚ) ^ (2 * k * (m - h)) * (n : ℚ) ^ (2 * k)

/-- Definitional unfolding of `Papers.«arxiv-2303.15010».harmonicPrimePowTerm`. -/
theorem harmonicPrimePowTerm_def (p m h k n : ℕ) :
    harmonicPrimePowTerm p m h k n =
      bernoulli (p ^ h * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ h) *
        (((p ^ h * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
        (p : ℚ) ^ (2 * k * (m - h)) * (n : ℚ) ^ (2 * k) := by
  rfl

/-- Double sum
$\sum_{h=2}^{m-1} \sum_{k=1}^h \frac{B_{p^h(p-1) - 2k}}{2 k p^h}
  \binom{p^h(p-1) - 1}{2k - 1} p^{2k(m - h)} n^{2k}$
governing $H(p^m n) - H(n) / p^m$ modulo $O(p)$. -/
def harmonicPrimePowSum (p m n : ℕ) : ℚ :=
  ∑ h ∈ Finset.Ico 2 m, ∑ k ∈ Finset.Icc 1 h, harmonicPrimePowTerm p m h k n

/-- Definitional unfolding of `Papers.«arxiv-2303.15010».harmonicPrimePowSum`. -/
theorem harmonicPrimePowSum_def (p m n : ℕ) :
    harmonicPrimePowSum p m n =
      ∑ h ∈ Finset.Ico 2 m, ∑ k ∈ Finset.Icc 1 h, harmonicPrimePowTerm p m h k n := by
  rfl

/-- For $m \le 2$, the outer range `Finset.Ico 2 m` is empty, so
`harmonicPrimePowSum p m n = 0`. -/
@[simp]
theorem harmonicPrimePowSum_of_le_two {p m : ℕ} (hm : m ≤ 2) (n : ℕ) :
    harmonicPrimePowSum p m n = 0 := by
  simp [harmonicPrimePowSum, Finset.Ico_eq_empty_of_le hm]

/-- Single-step Euler–Faulhaber reduction for $H(pn) / p^m$: for every prime $p \ge 5$, integer
$m \ge 1$, and $n \in \mathbb{N}$,
$$\frac{H(pn)}{p^m} - \left(\frac{H(n)}{p^{m+1}} + \sum_{k=1}^m
  \frac{B_{p^m(p-1) - 2k}}{2 k p^m} \binom{p^m(p-1) - 1}{2k - 1} (n p)^{2k}\right) = O(p).$$ -/
theorem padicBigO_harmonic_mul_div_prime_pow {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    (n : ℕ) :
    PadicBigO p 1
      (harmonic (p * n) / (p : ℚ) ^ m -
        (harmonic n / (p : ℚ) ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 m,
            bernoulli (p ^ m * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
              (((p ^ m * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
              ((n * p : ℕ) : ℚ) ^ (2 * k))) := by
  exact padicBigO_faulhaber_harmonic_step hp hp5 hm n

private lemma padicBigO_harmonic_mul_div_prime_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    PadicBigO p 1 (harmonic (p * n) / (p : ℚ) - harmonic n / (p : ℚ) ^ 2) := by
  have hStep := padicBigO_harmonic_mul_div_prime_pow hp hp5 (le_refl 1) n
  rw [Finset.Icc_self, Finset.sum_singleton, pow_one, pow_one] at hStep
  set A : ℕ := p * (p - 1) - 2 * 1
  have hProdGe : 20 ≤ p * (p - 1) := by
    calc 20 = 5 * 4 := by decide
      _ ≤ p * (p - 1) := Nat.mul_le_mul hp5 (by omega)
  have hAEven : Even A := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨p * t - 1, ?_⟩
    dsimp only [A]
    have hmul : p * (p - 1) = 2 * (p * t) := by
      rw [show p - 1 = 2 * t by omega]
      ring
    omega
  have hAndvd : ¬ (p - 1) ∣ A := by
    intro hdvd
    have hsub := Nat.dvd_sub (dvd_mul_left (p - 1) p) hdvd
    rw [show p * (p - 1) - A = 2 by dsimp only [A]; omega] at hsub
    have := Nat.le_of_dvd (by decide) hsub
    omega
  have hB0 : PadicBigO p 0 (bernoulli A) :=
    PadicBigO.of_le_padicValRat (zero_le_padicValRat_bernoulli_of_not_dvd hp hAEven hAndvd)
  have hpNe : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set kNat : ℕ := (p * (p - 1) - 1).choose (2 * 1 - 1) * n ^ 2
  have hTermEq :
      bernoulli A / (2 * ((1 : ℕ) : ℚ) * (p : ℚ)) *
        (((p * (p - 1) - 1).choose (2 * 1 - 1) : ℕ) : ℚ) *
        ((n * p : ℕ) : ℚ) ^ (2 * 1) =
      (p : ℚ) ^ (1 : ℕ) * (bernoulli A * ((1 : ℚ) / 2) * (kNat : ℚ)) := by
    dsimp only [kNat]
    push_cast
    field_simp [hpNe]
  have hChi1O : PadicBigO p 1
      (bernoulli A / (2 * ((1 : ℕ) : ℚ) * (p : ℚ)) *
        (((p * (p - 1) - 1).choose (2 * 1 - 1) : ℕ) : ℚ) *
        ((n * p : ℕ) : ℚ) ^ (2 * 1)) := by
    rw [hTermEq]
    have hScaled := ((hB0.mul_of_nonneg hp (padicBigO_zero_inv_two hp hp5)).mul_natCast hp
      kNat).mul_prime_pow hp (m := 1)
    rwa [show (0 : ℤ) + ((1 : ℕ) : ℤ) = 1 by decide] at hScaled
  have hEq : harmonic (p * n) / (p : ℚ) - harmonic n / (p : ℚ) ^ 2 =
      (harmonic (p * n) / (p : ℚ) -
        (harmonic n / (p : ℚ) ^ (1 + 1) +
          bernoulli A / (2 * ((1 : ℕ) : ℚ) * (p : ℚ)) *
            (((p * (p - 1) - 1).choose (2 * 1 - 1) : ℕ) : ℚ) *
            ((n * p : ℕ) : ℚ) ^ (2 * 1))) +
      bernoulli A / (2 * ((1 : ℕ) : ℚ) * (p : ℚ)) *
        (((p * (p - 1) - 1).choose (2 * 1 - 1) : ℕ) : ℚ) *
        ((n * p : ℕ) : ℚ) ^ (2 * 1) := by
    ring
  rw [hEq]
  exact hStep.add hp hChi1O

private lemma harmonicPrimePowSum_succ_eq {p m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    harmonicPrimePowSum p (m + 1) n =
      harmonicPrimePowSum p m (p * n) +
        ∑ k ∈ Finset.Icc 1 m,
          bernoulli (p ^ m * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
            (((p ^ m * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
            ((n * p : ℕ) : ℚ) ^ (2 * k) := by
  rw [harmonicPrimePowSum_def, Finset.sum_Ico_succ_top hm, harmonicPrimePowSum_def]
  congr 1
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hhm : h ≤ m := (Finset.mem_Ico.mp hh).2.le
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [harmonicPrimePowTerm_def]
    rw [show m + 1 - h = (m - h) + 1 by omega, mul_add, mul_one, pow_add,
      Nat.cast_mul, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [harmonicPrimePowTerm_def, Nat.add_sub_cancel_left, mul_one]
    rw [Nat.cast_mul, mul_pow]
    ring

/-- Prime-power harmonic expansion modulo $O(p)$ in bundled `harmonicPrimePowSum` form: for every
prime $p \ge 5$ and all non-negative integers $m, n \in \mathbb{N}$,
$$H(p^m n) - \left(\frac{H(n)}{p^m} + \mathrm{harmonicPrimePowSum}\ p\ m\ n\right) = O(p).$$ -/
theorem padicBigO_harmonic_prime_pow_mul_sub_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (m n : ℕ) :
    PadicBigO p 1
      (harmonic (p ^ m * n) - (harmonic n / (p : ℚ) ^ m + harmonicPrimePowSum p m n)) := by
  induction m generalizing n with
  | zero =>
    simp
  | succ m ih =>
    rcases m with _ | _ | m'
    · -- `m + 1 = 1`
      rw [harmonicPrimePowSum_of_le_two (by decide : 1 ≤ 2), add_zero, pow_one, pow_one]
      have h1 := (padicBigO_harmonic_mul_div_prime_one hp hp5 n).mul_prime_pow hp (m := 1)
      have hpNe : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hAlg : (p : ℚ) ^ (1 : ℕ) * (harmonic (p * n) / (p : ℚ) - harmonic n / (p : ℚ) ^ 2) =
          harmonic (p * n) - harmonic n / (p : ℚ) := by
        field_simp [hpNe]
      rw [hAlg] at h1
      exact h1.mono (by decide : (1 : ℤ) ≤ 1 + ((1 : ℕ) : ℤ))
    · -- `m + 1 = 2`
      rw [harmonicPrimePowSum_of_le_two (by decide : 2 ≤ 2), add_zero]
      have hOuter : PadicBigO p 1 (harmonic (p * (p * n)) - harmonic (p * n) / (p : ℚ)) := by
        simpa [harmonicPrimePowSum_of_le_two (by decide : 1 ≤ 2)] using ih (p * n)
      have hInner := padicBigO_harmonic_mul_div_prime_one hp hp5 n
      rw [show p ^ 2 * n = p * (p * n) by ring]
      exact hOuter.trans_sub hp hInner
    · -- `m + 1 = m' + 3` (`2 ≤ m' + 2`)
      set m : ℕ := m' + 2
      have hm2 : 2 ≤ m := by dsimp only [m]; omega
      have hIH := ih (p * n)
      rw [show p ^ m * (p * n) = p ^ (m + 1) * n by rw [pow_succ]; ring] at hIH
      have hStep1 := padicBigO_harmonic_mul_div_prime_pow hp hp5 (by omega : 1 ≤ m) n
      have hStep1Shift :
          PadicBigO p 1
            ((harmonic (p * n) / (p : ℚ) ^ m + harmonicPrimePowSum p m (p * n)) -
              (harmonic n / (p : ℚ) ^ (m + 1) + harmonicPrimePowSum p (m + 1) n)) := by
        rw [harmonicPrimePowSum_succ_eq hm2 n,
          show (harmonic (p * n) / (p : ℚ) ^ m + harmonicPrimePowSum p m (p * n)) -
              (harmonic n / (p : ℚ) ^ (m + 1) +
                (harmonicPrimePowSum p m (p * n) +
                  ∑ k ∈ Finset.Icc 1 m,
                    bernoulli (p ^ m * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
                      (((p ^ m * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
                      ((n * p : ℕ) : ℚ) ^ (2 * k))) =
            harmonic (p * n) / (p : ℚ) ^ m -
              (harmonic n / (p : ℚ) ^ (m + 1) +
                ∑ k ∈ Finset.Icc 1 m,
                  bernoulli (p ^ m * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ m) *
                    (((p ^ m * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
                    ((n * p : ℕ) : ℚ) ^ (2 * k)) by ring]
        exact hStep1
      exact hIH.trans_sub hp hStep1Shift

/-- Explicit double-sum prime-power harmonic formula modulo $O(p)$: for every prime $p \ge 5$ and
all non-negative integers $m, n \in \mathbb{N}$,
$$H(p^m n) - \left(\frac{H(n)}{p^m} + \sum_{h=2}^{m-1} \sum_{k=1}^h
  \frac{B_{p^h(p-1) - 2k}}{2 k p^h} \binom{p^h(p-1) - 1}{2k - 1}
  p^{2k(m - h)} n^{2k}\right) = O(p).$$ -/
theorem padicBigO_harmonic_prime_pow_mul_sub {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m n : ℕ) :
    PadicBigO p 1
      (harmonic (p ^ m * n) -
        (harmonic n / (p : ℚ) ^ m +
          ∑ h ∈ Finset.Ico 2 m, ∑ k ∈ Finset.Icc 1 h,
            bernoulli (p ^ h * (p - 1) - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ h) *
              (((p ^ h * (p - 1) - 1).choose (2 * k - 1) : ℕ) : ℚ) *
              (p : ℚ) ^ (2 * k * (m - h)) * (n : ℚ) ^ (2 * k))) := by
  exact padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 m n

/-! ### Cubic Specialization and Double-Sum $p$-adic Valuation Bounds -/

/-- Specialization of the prime-power harmonic expansion at $m = 3$: for every prime $p \ge 5$ and
every $n \in \mathbb{N}$,
$$H(p^3 n) - \left(\frac{H(n)}{p^3} - \frac{B_{p-3}}{3} n^2\right) = O(p).$$ -/
theorem padicBigO_harmonic_prime_cube_mul {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    PadicBigO p 1
      (harmonic (p ^ 3 * n) -
        (harmonic n / (p : ℚ) ^ 3 - bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)) := by
  have hMain := padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 3 n
  have hRed := padicBigO_bernoulli_sq_totient_step hp hp5 n
  have hIco : Finset.Ico 2 3 = ({2} : Finset ℕ) := by decide
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  set N : ℕ := p ^ 2 * (p - 1)
  have hCh1 : (N - 1).choose (2 * 1 - 1) = N - 1 := Nat.choose_one_right (N - 1)
  have hSum3 : harmonicPrimePowSum p 3 n =
      bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 +
        (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
          ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ)) := by
    rw [harmonicPrimePowSum_def, hIco, Finset.sum_singleton, hIcc, Finset.sum_pair (by decide),
      harmonicPrimePowTerm_def, harmonicPrimePowTerm_def, hCh1]
    simp only [Nat.reduceSub, Nat.reduceMul, mul_one]
    have hp2Ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
    dsimp only [N]
    push_cast
    field_simp [hp2Ne]
  refine hMain.trans_sub hp ?_
  rw [hSum3,
    show (harmonic n / (p : ℚ) ^ 3 +
        (bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 +
          (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
            ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ)))) -
      (harmonic n / (p : ℚ) ^ 3 - bernoulli (p - 3) / 3 * (n : ℚ) ^ 2) =
      (bernoulli (N - 2) / 2 * ((N - 1 : ℕ) : ℚ) * (n : ℚ) ^ 2 +
        (bernoulli (N - 4) / (2 * (2 : ℚ) * (p : ℚ) ^ 2) * (p : ℚ) ^ 4) *
          ((((N - 1).choose 3 * n ^ 4 : ℕ) : ℚ))) -
        (-(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)) by ring]
  exact hRed

private lemma padicBigO_harmonicPrimePowTerm_off_diag {p m h k j n : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hh2 : 2 ≤ h) (hhm : h + 1 ≤ m) (hk1 : 1 ≤ k) (hkh : k ≤ h)
    (hne : ¬ (h = m - 1 ∧ k = 1)) :
    PadicBigO p (2 * (j : ℤ) + 4 - (m : ℤ)) (harmonicPrimePowTerm p m h k (p ^ j * n)) := by
  have : Fact p.Prime := ⟨hp⟩
  set N : ℕ := p ^ h * (p - 1)
  have hph_ge : h + 1 ≤ p ^ h := one_add_le_prime_pow hp5 h
  have hN_ge : 4 * (h + 1) ≤ N := by
    dsimp only [N]
    calc 4 * (h + 1) = (h + 1) * 4 := by ring
      _ ≤ p ^ h * (p - 1) := Nat.mul_le_mul hph_ge (by omega)
  have hNEven : Even N := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨p ^ h * t, ?_⟩
    dsimp only [N]
    rw [show p - 1 = 2 * t by omega]
    ring
  have hSubEven : Even (N - 2 * k) := by
    obtain ⟨t, ht⟩ := hNEven
    exact ⟨t - k, by omega⟩
  have hBNe : bernoulli (N - 2 * k) ≠ 0 := bernoulli_even_ne_zero hSubEven
  have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphNe : (p : ℚ) ^ h ≠ 0 := pow_ne_zero h (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hDenNe : (2 : ℚ) * (k : ℚ) * (p : ℚ) ^ h ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hkNe) hphNe
  set E : ℕ := 2 * k * (m - h + j)
  have hPowNe : (p : ℚ) ^ E ≠ 0 := pow_ne_zero E (Nat.cast_ne_zero.mpr hp.ne_zero)
  set C : ℕ := (N - 1).choose (2 * k - 1) * n ^ (2 * k)
  have hPowCombine :
      (p : ℚ) ^ (2 * k * (m - h)) * ((p : ℚ) ^ j) ^ (2 * k) = (p : ℚ) ^ E := by
    rw [← pow_mul, ← pow_add]
    congr 1
    dsimp only [E]
    ring
  have hFactor : harmonicPrimePowTerm p m h k (p ^ j * n) =
      (bernoulli (N - 2 * k) / (2 * (k : ℚ) * (p : ℚ) ^ h) * (p : ℚ) ^ E) * (C : ℚ) := by
    rw [harmonicPrimePowTerm_def]
    dsimp only [N, C]
    push_cast
    rw [mul_pow, ← hPowCombine]
    ring
  rw [hFactor]
  refine (PadicBigO.of_le_padicValRat ?_).mul_natCast hp C
  rw [padicValRat.mul (div_ne_zero hBNe hDenNe) hPowNe,
    padicValRat.div hBNe hDenNe,
    padicValRat.mul (mul_ne_zero two_ne_zero hkNe) hphNe,
    padicValRat.mul two_ne_zero hkNe, padicValRat_two_eq_zero hp5, zero_add,
    padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one, mul_one,
    padicValRat.of_nat]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · -- `k = 1`, so `h ≠ m - 1`, hence `h + 2 ≤ m`.
    have hhm2 : h + 2 ≤ m := by omega
    have hndvd : ¬ (p - 1) ∣ (N - 2 * 1) := by
      intro hdvd
      have hsub := Nat.dvd_sub (dvd_mul_left (p - 1) (p ^ h)) hdvd
      rw [show N - (N - 2 * 1) = 2 by omega] at hsub
      have := Nat.le_of_dvd (by decide) hsub
      omega
    have hB0 : (0 : ℤ) ≤ padicValRat p (bernoulli (N - 2 * 1)) :=
      zero_le_padicValRat_bernoulli_of_not_dvd hp hSubEven hndvd
    have hm1 : multiplicity p 1 = 0 := by simp
    rw [hm1]
    dsimp only [E]
    omega
  · -- `2 ≤ k`
    have hBVal : (-1 : ℤ) ≤ padicValRat p (bernoulli (N - 2 * k)) := by
      obtain ⟨t, ht⟩ := hSubEven
      rw [ht, ← two_mul]
      exact neg_one_le_padicValRat_bernoulli_two_mul hp t
    have hm_le : multiplicity p k + 2 ≤ k := multiplicity_add_two_le hp5 hk2
    have hE : (E : ℤ) = 2 * (k : ℤ) * ((m : ℤ) - (h : ℤ) + (j : ℤ)) := by
      dsimp only [E]
      have hle : h ≤ m := by omega
      push_cast [Nat.cast_sub hle]
      ring
    rw [hE]
    have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
    have hmhZ : (1 : ℤ) ≤ (m : ℤ) - (h : ℤ) := by omega
    have hjZ : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    have hmZ : (multiplicity p k : ℤ) ≤ (k : ℤ) - 2 := by omega
    nlinarith

private lemma padicBigO_harmonicPrimePowSum_sub_diag {p m j n : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hm : 3 ≤ m) :
    PadicBigO p (2 * (j : ℤ) + 4 - (m : ℤ))
      (harmonicPrimePowSum p m (p ^ j * n) -
        harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n)) := by
  have hIcoEq : Finset.Ico 2 m = Finset.Ico 2 ((m - 1) + 1) :=
    congrArg (Finset.Ico 2) (by omega)
  have hSplitOuter : harmonicPrimePowSum p m (p ^ j * n) =
      (∑ h ∈ Finset.Ico 2 (m - 1),
          ∑ k ∈ Finset.Icc 1 h, harmonicPrimePowTerm p m h k (p ^ j * n)) +
        ∑ k ∈ Finset.Icc 1 (m - 1), harmonicPrimePowTerm p m (m - 1) k (p ^ j * n) := by
    rw [harmonicPrimePowSum_def, hIcoEq, Finset.sum_Ico_succ_top (by omega : 2 ≤ m - 1)]
  have hMem1 : 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hSplitInner :
      (∑ k ∈ Finset.Icc 1 (m - 1), harmonicPrimePowTerm p m (m - 1) k (p ^ j * n)) =
        harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n) +
          ∑ k ∈ (Finset.Icc 1 (m - 1)).erase 1,
            harmonicPrimePowTerm p m (m - 1) k (p ^ j * n) :=
    (Finset.add_sum_erase _ _ hMem1).symm
  have hDiffEq :
      harmonicPrimePowSum p m (p ^ j * n) -
        harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n) =
      (∑ h ∈ Finset.Ico 2 (m - 1),
          ∑ k ∈ Finset.Icc 1 h, harmonicPrimePowTerm p m h k (p ^ j * n)) +
        ∑ k ∈ (Finset.Icc 1 (m - 1)).erase 1,
          harmonicPrimePowTerm p m (m - 1) k (p ^ j * n) := by
    rw [hSplitOuter, hSplitInner]
    ring
  rw [hDiffEq]
  refine PadicBigO.add hp ?_ ?_
  · refine PadicBigO.sum hp _ fun h hh ↦ ?_
    obtain ⟨hh2, hhm1⟩ := Finset.mem_Ico.mp hh
    refine PadicBigO.sum hp _ fun k hk ↦ ?_
    obtain ⟨hk1, hkh⟩ := Finset.mem_Icc.mp hk
    exact padicBigO_harmonicPrimePowTerm_off_diag hp hp5 hh2 (by omega) hk1 hkh (by omega)
  · refine PadicBigO.sum hp _ fun k hk ↦ ?_
    obtain ⟨hkNe1, hkIcc⟩ := Finset.mem_erase.mp hk
    obtain ⟨hk1, hkh⟩ := Finset.mem_Icc.mp hkIcc
    exact padicBigO_harmonicPrimePowTerm_off_diag hp hp5 (by omega) (by omega) hk1 hkh
      fun ⟨_, hkEq1⟩ ↦ hkNe1 hkEq1

private lemma harmonicPrimePowTerm_diag_eq {p m j n : ℕ} (hp : p.Prime) (hm : 3 ≤ m) :
    harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n) =
      (bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2) *
        ((p ^ (m - 1) * (p - 1) - 1 : ℕ) : ℚ) *
        (p : ℚ) ^ (2 * (j : ℤ) + 3 - (m : ℤ)) * (n : ℚ) ^ 2 := by
  have hpNe : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hCh1 : (p ^ (m - 1) * (p - 1) - 1).choose (2 * 1 - 1) = p ^ (m - 1) * (p - 1) - 1 :=
    Nat.choose_one_right _
  rw [harmonicPrimePowTerm_def, hCh1]
  simp only [Nat.mul_one, show m - (m - 1) = 1 by omega]
  rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul,
    show 2 * (j : ℤ) + 3 - (m : ℤ) = ((2 + j * 2 : ℕ) : ℤ) - ((m - 1 : ℕ) : ℤ) by
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring,
    zpow_sub₀ hpNe, zpow_natCast, zpow_natCast, pow_add]
  field_simp [hpNe]
  push_cast
  ring

/-- For every non-Wolstenholme prime $p \ge 5$, integer $m \ge 3$, $j \in \mathbb{N}$, and
$n \in \mathbb{N}$ with $p \nmid n$, the double sum `harmonicPrimePowSum p m (p ^ j * n)` is
nonzero and has exact $p$-adic valuation $2j + 3 - m$ (attained uniquely at $(h, k) = (m - 1, 1)$).
-/
theorem padicValRat_harmonicPrimePowSum_nonWolstenholme {p m j n : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hm : 3 ≤ m) (hn : ¬ p ∣ n) :
    harmonicPrimePowSum p m (p ^ j * n) ≠ 0 ∧
      padicValRat p (harmonicPrimePowSum p m (p ^ j * n)) = 2 * (j : ℤ) + 3 - (m : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hBNe, hvB⟩ :=
    padicValRat_bernoulli_sub_three_eq_zero_of_not_isWolstenholmePrime hp hp5 hNW
  have h3Ne : (3 : ℚ) ≠ 0 := by norm_num
  have hRhsNe : -(bernoulli (p - 3) / 3) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hBNe h3Ne)
  have hvRhs : padicValRat p (-(bernoulli (p - 3) / 3)) = 0 := by
    rw [padicValRat.neg, padicValRat.div hBNe h3Ne, hvB, padicValRat_three_eq_zero hp5, sub_zero]
  have hKum := padicBigO_neg_bernoulli_totient_sub_two_div_two hp hp5 (by omega : 2 ≤ m - 1)
  obtain ⟨hNegB2Ne, hvNegB2⟩ :=
    hKum.padicValRat_eq_of_lt hp hRhsNe (by rw [hvRhs]; decide)
  have hB2Ne : bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2 ≠ 0 := neg_ne_zero.mp hNegB2Ne
  have hvB2 : padicValRat p (bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2) = 0 := by
    rw [← padicValRat.neg, hvNegB2, hvRhs]
  set M1 : ℕ := p ^ (m - 1) * (p - 1) - 1
  have hM1Ne0 : M1 ≠ 0 := by
    dsimp only [M1]
    have hge : 4 ≤ p ^ (m - 1) * (p - 1) := by
      calc 4 = 1 * 4 := by norm_num
        _ ≤ p ^ (m - 1) * (p - 1) :=
          Nat.mul_le_mul (Nat.one_le_pow _ _ hp.pos) (by omega)
    omega
  have hM1NotDvd : ¬ p ∣ M1 := by
    intro hdvd
    have hDvdTot : p ∣ p ^ (m - 1) * (p - 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (p - 1)
    have hDvd1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hDvdTot hdvd
      rwa [show p ^ (m - 1) * (p - 1) - M1 = 1 by dsimp only [M1]; omega] at hsub
    exact hp.not_dvd_one hDvd1
  obtain ⟨hM1QNe, hvM1⟩ := padicValRat_natCast_eq_zero_of_not_dvd hM1Ne0 hM1NotDvd
  have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ dvd_zero p)
  have hn2NotDvd : ¬ p ∣ n ^ 2 := fun hdvd ↦ hn (hp.dvd_of_dvd_pow hdvd)
  obtain ⟨hn2QNe, hvn2⟩ :=
    padicValRat_natCast_eq_zero_of_not_dvd (pow_ne_zero 2 hn0) hn2NotDvd
  rw [Nat.cast_pow] at hn2QNe hvn2
  set e : ℤ := 2 * (j : ℤ) + 3 - (m : ℤ)
  have hpeNe : (p : ℚ) ^ e ≠ 0 := zpow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hDiagEq := harmonicPrimePowTerm_diag_eq (j := j) (n := n) hp hm
  set D : ℚ := harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n)
  have hDNe : D ≠ 0 := by
    rw [hDiagEq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB2Ne hM1QNe) hpeNe) hn2QNe
  have hvD : padicValRat p D = e := by
    rw [hDiagEq,
      padicValRat.mul (mul_ne_zero (mul_ne_zero hB2Ne hM1QNe) hpeNe) hn2QNe,
      padicValRat.mul (mul_ne_zero hB2Ne hM1QNe) hpeNe,
      padicValRat.mul hB2Ne hM1QNe,
      hvB2, hvM1, hvn2, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]
    omega
  have hOffO := padicBigO_harmonicPrimePowSum_sub_diag (j := j) (n := n) hp hp5 hm
  obtain ⟨hSumNe, hvSum⟩ :=
    hOffO.padicValRat_eq_of_lt hp hDNe (by rw [hvD]; dsimp only [e]; omega)
  exact ⟨hSumNe, hvSum.trans hvD⟩

/-- For every Wolstenholme prime $p \ge 5$ and all $m, j, n \in \mathbb{N}$, the double sum
`harmonicPrimePowSum p m (p ^ j * n)` satisfies $O(p^{2j + 4 - m})$. -/
theorem padicBigO_harmonicPrimePowSum_isWolstenholmePrime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hW : IsWolstenholmePrime p) (m j n : ℕ) :
    PadicBigO p (2 * (j : ℤ) + 4 - (m : ℤ)) (harmonicPrimePowSum p m (p ^ j * n)) := by
  by_cases hm : 3 ≤ m
  · have hBO : PadicBigO p 1 (bernoulli (p - 3)) :=
      (isWolstenholmePrime_iff_padicBigO hp hp5).mp hW
    have hRhsO : PadicBigO p 1 (-(bernoulli (p - 3) / 3)) := by
      have hDiv : bernoulli (p - 3) / 3 = bernoulli (p - 3) * ((1 : ℚ) / 3) := by ring
      rw [hDiv]
      exact (hBO.mul_of_nonneg hp (padicBigO_zero_inv_three hp hp5)).neg
    have hKum := padicBigO_neg_bernoulli_totient_sub_two_div_two hp hp5 (by omega : 2 ≤ m - 1)
    have hNegB2O : PadicBigO p 1 (-(bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2)) := by
      simpa only [sub_add_cancel] using hKum.add hp hRhsO
    have hB2O : PadicBigO p 1 (bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2) :=
      (padicBigO_neg p 1 _).mp hNegB2O
    have hDiagO : PadicBigO p (2 * (j : ℤ) + 4 - (m : ℤ))
        (harmonicPrimePowTerm p m (m - 1) 1 (p ^ j * n)) := by
      rw [harmonicPrimePowTerm_diag_eq hp hm]
      have hScaled := hB2O.mul_prime_zpow hp (m := 2 * (j : ℤ) + 3 - (m : ℤ))
      rw [show (1 : ℤ) + (2 * (j : ℤ) + 3 - (m : ℤ)) = 2 * (j : ℤ) + 4 - (m : ℤ) by ring]
        at hScaled
      have hMulNat :=
        (hScaled.mul_natCast hp (p ^ (m - 1) * (p - 1) - 1)).mul_natCast hp (n ^ 2)
      have hRearr :
          (p : ℚ) ^ (2 * (j : ℤ) + 3 - (m : ℤ)) *
            (bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2) *
            ((p ^ (m - 1) * (p - 1) - 1 : ℕ) : ℚ) * (((n ^ 2 : ℕ) : ℚ)) =
          bernoulli (p ^ (m - 1) * (p - 1) - 2) / 2 *
            ((p ^ (m - 1) * (p - 1) - 1 : ℕ) : ℚ) *
            (p : ℚ) ^ (2 * (j : ℤ) + 3 - (m : ℤ)) * (n : ℚ) ^ 2 := by
        push_cast
        ring
      rwa [hRearr] at hMulNat
    have hOffO := padicBigO_harmonicPrimePowSum_sub_diag (j := j) (n := n) hp hp5 hm
    simpa only [sub_add_cancel] using hOffO.add hp hDiagO
  · rw [harmonicPrimePowSum_of_le_two (by omega : m ≤ 2)]
    exact padicBigO_zero p _

end Papers.arxiv_2303_15010
