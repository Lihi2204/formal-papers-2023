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

public import Papers.arxiv_2303_15010.HarmonicDescent
public import Papers.arxiv_2303_15010.PowerSumFormula

/-!
# Boyd's $(p = 11, n = 848)$ Harmonic Benchmark and Non-Wolstenholme Threshold Counterexample

Exact $11$-adic evaluation of the harmonic benchmark $(p, n) = (11, 848)$ cited from Boyd (1994)
and unconditional counterexample to the printed piecewise threshold in Theorem 2.5(3) for
Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`), formalized in Lean with
standard axioms:

1. **Order-$4$ $11$-adic evaluation of $H(848)$**:
   decomposes $848 = 11 \cdot 77 + 1$ and $77 = 11 \cdot 7$ via
   `Papers.«arxiv-2303.15010».harmonic_mul_eq_div_add_sum` and applies a fifth-order
   geometric-series expansion of $\frac{1}{11 \ell + k}$ over $1 \le k \le 10$ to establish
   $H(848) - 9 \cdot 11^3 = O(11^4)$ (`Papers.«arxiv-2303.15010».padicBigO_four_harmonic_848`) and
   hence $\nu_{11}(H(848)) = 3$ (`Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_848`).
2. **Complete $11$-adic valuation profile of $H(11^m \cdot 848)$**:
   combines `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_cube_mul` at $p = 11$,
   $B_8 = -1/30$, `Papers.«arxiv-2303.15010».padicBigO_harmonic_prime_sq_mul_sub_div`, and
   `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul` to prove
   $\nu_{11}(H(11^m \cdot 848)) = 3 - m$ for every $m \in \mathbb{N}$
   (`Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_pow_mul_848`).
3. **Inhabitation of the non-Wolstenholme valuation-$3$ hypotheses and threshold counterexample**:
   verifies that $(p, n) = (11, 848)$ satisfies all hypotheses of Theorem 2.5(3)
   (`Papers.«arxiv-2303.15010».eleven_848_satisfies_nonWolstenholme_hypotheses`) and refutes the
   printed piecewise cutoff $\frac{M}{3} + 1$ under both $m \ge 1$
   (`Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample`) and all
   $m \in \mathbb{N}$
   (`Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample_all_nat`).

## Main declarations

* `Papers.«arxiv-2303.15010».padicBigO_four_harmonic_848`
* `Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_848`
* `Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_pow_mul_848`
* `Papers.«arxiv-2303.15010».eleven_848_satisfies_nonWolstenholme_hypotheses`
* `Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample`
* `Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample_all_nat`

## Source correspondence

* `main.tex`, Section 1 (line 136):
  Boyd's occurrence $\nu_{11}(H(848)) = 3$, formalized by
  `Papers.«arxiv-2303.15010».padicBigO_four_harmonic_848` and
  `Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_848`.
* `main.tex`, Section 2, Theorem 2.5(3) (`\label{non-W-primes}`,
  lines 204–221) and Section 4.1 (lines 701–718):
  `Papers.«arxiv-2303.15010».padicValRat_eleven_harmonic_pow_mul_848`,
  `Papers.«arxiv-2303.15010».eleven_848_satisfies_nonWolstenholme_hypotheses`,
  `Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample`,
  `Papers.«arxiv-2303.15010».nonWolstenholme_printed_threshold_counterexample_all_nat`.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Auxiliary $11$-adic Valuation and Polynomial Summation Lemmas -/

private lemma prime_eleven : Nat.Prime 11 := by
  decide

private lemma padicBigO_zero_inv_natCast_of_not_dvd {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    PadicBigO p 0 ((m : ℚ)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  refine PadicBigO.of_le_padicValRat ?_
  rw [← one_div, padicValRat.div one_ne_zero (Nat.cast_ne_zero.mpr hm0), padicValRat.one,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hm, Nat.cast_zero, sub_zero]

private lemma padicBigO_prime_pow_mul_intCast_div {p b k : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b)
    (c : ℤ) :
    PadicBigO p (k : ℤ) (((p : ℚ) ^ k * (c : ℚ)) / (b : ℚ)) := by
  rw [div_eq_mul_inv, mul_assoc]
  have hInv : PadicBigO p 0 ((b : ℚ)⁻¹) :=
    padicBigO_zero_inv_natCast_of_not_dvd hp hb
  have hProd : PadicBigO p 0 ((c : ℚ) * (b : ℚ)⁻¹) :=
    hInv.intCast_mul hp c
  simpa only [zero_add] using hProd.mul_prime_pow hp (m := k)

private lemma sum_range_id_rat (N : ℕ) :
    (∑ l ∈ Finset.range N, (l : ℚ)) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_rat (N : ℕ) :
    (∑ l ∈ Finset.range N, (l : ℚ) ^ 2) =
      (N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_cube_rat (N : ℕ) :
    (∑ l ∈ Finset.range N, (l : ℚ) ^ 3) = ((N : ℚ) * ((N : ℚ) - 1) / 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-! ### Ten-Term Power Sums and Fifth-Order Block Approximation -/

private def tenPowerHarmonic (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) 10, ((k : ℚ)⁻¹) ^ j

private lemma sum_Icc_one_ten (f : ℕ → ℚ) :
    (∑ k ∈ Finset.Icc 1 10, f k) =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have hIcc : Finset.Icc 1 10 = Finset.Ico 1 11 := by decide
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  ring

private lemma tenPowerHarmonic_vals :
    tenPowerHarmonic 1 = 7381 / 2520 ∧
      tenPowerHarmonic 2 = 1968329 / 1270080 ∧
      tenPowerHarmonic 3 = 19164113947 / 16003008000 ∧
      tenPowerHarmonic 4 = 43635917056897 / 40327580160000 := by
  simp only [tenPowerHarmonic, sum_Icc_one_ten]
  norm_num

private lemma padicBigO_one_tenPowerHarmonic_five :
    PadicBigO 11 1 (tenPowerHarmonic 5) := by
  have hEq : tenPowerHarmonic 5 =
      ((11 : ℚ) ^ (1 : ℕ) * ((9579657190450721 : ℤ) : ℚ)) /
        ((101625502003200000 : ℕ) : ℚ) := by
    simp only [tenPowerHarmonic, sum_Icc_one_ten]
    norm_num
  rw [hEq]
  exact padicBigO_prime_pow_mul_intCast_div prime_eleven (by omega) 9579657190450721

private def blockApprox (N : ℕ) : ℚ :=
  (N : ℚ) * tenPowerHarmonic 1 -
    11 * ((N : ℚ) * ((N : ℚ) - 1) / 2) * tenPowerHarmonic 2 +
    11 ^ 2 * ((N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1) / 6) * tenPowerHarmonic 3 -
    11 ^ 3 * ((N : ℚ) * ((N : ℚ) - 1) / 2) ^ 2 * tenPowerHarmonic 4

private lemma padicBigO_five_blockSum_sub_blockApprox (N : ℕ) :
    PadicBigO 11 5
      ((∑ l ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) -
        blockApprox N) := by
  set polyTerm : ℕ → ℕ → ℚ := fun l k ↦
    (k : ℚ)⁻¹ - ((l : ℚ) * 11) * ((k : ℚ)⁻¹) ^ 2 +
      ((l : ℚ) * 11) ^ 2 * ((k : ℚ)⁻¹) ^ 3 -
      ((l : ℚ) * 11) ^ 3 * ((k : ℚ)⁻¹) ^ 4 +
      ((l : ℚ) * 11) ^ 4 * ((k : ℚ)⁻¹) ^ 5
  have hTaylor :
      PadicBigO 11 5
        ((∑ l ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) -
          ∑ l ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 10, polyTerm l k) := by
    refine PadicBigO.sum_sub prime_eleven (Finset.range N) fun l _ ↦ ?_
    refine PadicBigO.sum_sub prime_eleven (Finset.Icc 1 10) fun k hk ↦ ?_
    obtain ⟨hk1, hk10⟩ := Finset.mem_Icc.mp hk
    have hndk : ¬ 11 ∣ k := by omega
    have hndlk : ¬ 11 ∣ (l * 11 + k) := by omega
    have hndDen : ¬ 11 ∣ (k ^ 5 * (l * 11 + k)) := fun hd ↦
      (prime_eleven.dvd_mul.mp hd).elim (fun hk5 ↦ hndk (prime_eleven.dvd_of_dvd_pow hk5)) hndlk
    have hRemEq : ((l * 11 + k : ℕ) : ℚ)⁻¹ - polyTerm l k =
        ((11 : ℚ) ^ (5 : ℕ) * ((-(l : ℤ) ^ 5 : ℤ) : ℚ)) /
          (((k ^ 5 * (l * 11 + k) : ℕ) : ℚ)) := by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlk0 : ((l * 11 + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [polyTerm]
      push_cast
      field_simp [hk0, hlk0]
      ring
    rw [hRemEq]
    exact padicBigO_prime_pow_mul_intCast_div prime_eleven hndDen (-(l : ℤ) ^ 5)
  have hInnerSum : ∀ l : ℕ,
      (∑ k ∈ Finset.Icc 1 10, polyTerm l k) =
        tenPowerHarmonic 1 -
          11 * (l : ℚ) * tenPowerHarmonic 2 +
          11 ^ 2 * (l : ℚ) ^ 2 * tenPowerHarmonic 3 -
          11 ^ 3 * (l : ℚ) ^ 3 * tenPowerHarmonic 4 +
          11 ^ 4 * (l : ℚ) ^ 4 * tenPowerHarmonic 5 := by
    intro l
    have hRewrite : ∀ k : ℕ, polyTerm l k =
        ((k : ℚ)⁻¹) ^ 1 -
          (11 * (l : ℚ)) * ((k : ℚ)⁻¹) ^ 2 +
          (11 ^ 2 * (l : ℚ) ^ 2) * ((k : ℚ)⁻¹) ^ 3 -
          (11 ^ 3 * (l : ℚ) ^ 3) * ((k : ℚ)⁻¹) ^ 4 +
          (11 ^ 4 * (l : ℚ) ^ 4) * ((k : ℚ)⁻¹) ^ 5 := by
      intro k
      dsimp only [polyTerm]
      ring
    simp_rw [hRewrite]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl
  have hOuterSum :
      (∑ l ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 10, polyTerm l k) - blockApprox N =
        ((11 : ℚ) ^ (4 : ℕ) * tenPowerHarmonic 5) *
          (((∑ l ∈ Finset.range N, l ^ 4 : ℕ) : ℚ)) := by
    simp_rw [hInnerSum]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hFactor2 : (∑ l ∈ Finset.range N, 11 * (l : ℚ) * tenPowerHarmonic 2) =
        11 * (∑ l ∈ Finset.range N, (l : ℚ)) * tenPowerHarmonic 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have hFactor3 : (∑ l ∈ Finset.range N, 11 ^ 2 * (l : ℚ) ^ 2 * tenPowerHarmonic 3) =
        11 ^ 2 * (∑ l ∈ Finset.range N, (l : ℚ) ^ 2) * tenPowerHarmonic 3 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have hFactor4 : (∑ l ∈ Finset.range N, 11 ^ 3 * (l : ℚ) ^ 3 * tenPowerHarmonic 4) =
        11 ^ 3 * (∑ l ∈ Finset.range N, (l : ℚ) ^ 3) * tenPowerHarmonic 4 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have hFactor5 : (∑ l ∈ Finset.range N, 11 ^ 4 * (l : ℚ) ^ 4 * tenPowerHarmonic 5) =
        ((11 : ℚ) ^ (4 : ℕ) * tenPowerHarmonic 5) *
          (((∑ l ∈ Finset.range N, l ^ 4 : ℕ) : ℚ)) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hFactor2, hFactor3, hFactor4, hFactor5, sum_range_id_rat, sum_range_sq_rat,
      sum_range_cube_rat, blockApprox]
    ring
  have hFifthO :
      PadicBigO 11 5
        ((∑ l ∈ Finset.range N, ∑ k ∈ Finset.Icc 1 10, polyTerm l k) - blockApprox N) := by
    rw [hOuterSum]
    have hScaled := padicBigO_one_tenPowerHarmonic_five.mul_prime_pow prime_eleven (m := 4)
    rw [show (1 : ℤ) + ((4 : ℕ) : ℤ) = 5 by decide] at hScaled
    exact hScaled.mul_natCast prime_eleven _
  exact hTaylor.trans_sub prime_eleven hFifthO

/-! ### Exact $11$-adic Evaluation of $H(848)$ and $H(11^m \cdot 848)$ -/

/-- Fourth-order $11$-adic congruence for Boyd's benchmark $H(848)$:
$H(848) - 9 \cdot 11^3 = O(11^4)$. -/
theorem padicBigO_four_harmonic_848 :
    PadicBigO 11 4 (harmonic 848 - 9 * (11 : ℚ) ^ 3) := by
  have hDecomp848 : harmonic 848 =
      harmonic 7 / 121 +
        (∑ l ∈ Finset.range 7, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) / 11 +
        (∑ l ∈ Finset.range 77, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) +
        (848 : ℚ)⁻¹ := by
    have h848 : harmonic 848 = harmonic (11 * 77) + (848 : ℚ)⁻¹ := by
      rw [show (848 : ℕ) = 11 * 77 + 1 by rfl, harmonic_succ,
        show ((11 * 77 + 1 : ℕ) : ℚ) = 848 by norm_num]
    have h847 := harmonic_mul_eq_div_add_sum (by decide : 1 ≤ 11) 77
    have h77 := harmonic_mul_eq_div_add_sum (by decide : 1 ≤ 11) 7
    rw [show 11 - 1 = 10 by rfl] at h847 h77
    rw [show 11 * 7 = 77 by rfl] at h77
    rw [h848, h847, h77, Nat.cast_ofNat]
    ring
  have hBlock7 :
      PadicBigO 11 4
        ((∑ l ∈ Finset.range 7, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) / 11 -
          blockApprox 7 / 11) := by
    rw [← sub_div]
    simpa only [Nat.cast_ofNat, pow_one] using
      (padicBigO_five_blockSum_sub_blockApprox 7).div_prime_pow prime_eleven (k := 4) (m := 1)
  have hBlock77 :
      PadicBigO 11 4
        ((∑ l ∈ Finset.range 77, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) -
          blockApprox 77) :=
    (padicBigO_five_blockSum_sub_blockApprox 77).mono (by decide : (4 : ℤ) ≤ 5)
  have hH7 : harmonic 7 = 363 / 140 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  obtain ⟨hS1, hS2, hS3, hS4⟩ := tenPowerHarmonic_vals
  have hEval :
      PadicBigO 11 4
        ((harmonic 7 / 121 + blockApprox 7 / 11 + blockApprox 77 + (848 : ℚ)⁻¹) -
          9 * (11 : ℚ) ^ 3) := by
    have hEq :
        (harmonic 7 / 121 + blockApprox 7 / 11 + blockApprox 77 + (848 : ℚ)⁻¹) -
            9 * (11 : ℚ) ^ 3 =
          ((11 : ℚ) ^ (4 : ℕ) * ((-36670915101405412873 : ℤ) : ℚ)) /
            ((43619627520000 : ℕ) : ℚ) := by
      rw [hH7, blockApprox, blockApprox, hS1, hS2, hS3, hS4]
      norm_num
    rw [hEq]
    exact padicBigO_prime_pow_mul_intCast_div prime_eleven (by omega) (-36670915101405412873)
  have hSplit :
      harmonic 848 - 9 * (11 : ℚ) ^ 3 =
        ((∑ l ∈ Finset.range 7, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) / 11 -
            blockApprox 7 / 11) +
          ((∑ l ∈ Finset.range 77, ∑ k ∈ Finset.Icc 1 10, ((l * 11 + k : ℕ) : ℚ)⁻¹) -
            blockApprox 77) +
          ((harmonic 7 / 121 + blockApprox 7 / 11 + blockApprox 77 + (848 : ℚ)⁻¹) -
            9 * (11 : ℚ) ^ 3) := by
    rw [hDecomp848]
    ring
  rw [hSplit]
  exact (hBlock7.add prime_eleven hBlock77).add prime_eleven hEval

/-- Exact $11$-adic valuation of Boyd's benchmark harmonic number: $\nu_{11}(H(848)) = 3$. -/
theorem padicValRat_eleven_harmonic_848 : padicValRat 11 (harmonic 848) = 3 := by
  have : Fact (Nat.Prime 11) := ⟨prime_eleven⟩
  set y : ℚ := 9 * (11 : ℚ) ^ 3
  have hy0 : y ≠ 0 := by norm_num [y]
  have hv9 : padicValRat 11 (9 : ℚ) = 0 := by
    rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by rfl, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero]
  have hvy : padicValRat 11 y = 3 := by
    dsimp only [y]
    rw [padicValRat.mul (by norm_num) (by norm_num), hv9, zero_add,
      show (11 : ℚ) = ((11 : ℕ) : ℚ) by rfl, padicValRat.pow,
      padicValRat.self (by decide), mul_one]
    rfl
  exact (padicBigO_four_harmonic_848.padicValRat_eq_of_lt prime_eleven hy0
    (by rw [hvy]; decide)).2.trans hvy

private lemma bernoulli_eight : bernoulli 8 = -1 / 30 := by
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
  have h9 := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, hB3, hB4, hB5, hB6, hB7, mul_zero, add_zero] at h9
  norm_num [Nat.choose] at h9
  linarith

private lemma padicValRat_eleven_harmonic_cube_mul_848 :
    padicValRat 11 (harmonic (11 ^ 3 * 848)) = 0 := by
  have : Fact (Nat.Prime 11) := ⟨prime_eleven⟩
  have hCube := padicBigO_harmonic_prime_cube_mul prime_eleven (by decide : 5 ≤ 11) 848
  have hDiv3 : PadicBigO 11 1 (harmonic 848 / (11 : ℚ) ^ 3 - 9) := by
    have hRaw := padicBigO_four_harmonic_848.div_prime_pow prime_eleven (k := 1) (m := 3)
    have hEq : (harmonic 848 - 9 * (11 : ℚ) ^ 3) / ((11 : ℕ) : ℚ) ^ 3 =
        harmonic 848 / (11 : ℚ) ^ 3 - 9 := by
      push_cast
      ring
    rwa [hEq] at hRaw
  have hShift :
      PadicBigO 11 1
        ((harmonic 848 / ((11 : ℕ) : ℚ) ^ 3 - bernoulli (11 - 3) / 3 * ((848 : ℕ) : ℚ) ^ 2) -
          (9 - bernoulli 8 / 3 * (848 : ℚ) ^ 2)) := by
    have hEq :
        (harmonic 848 / ((11 : ℕ) : ℚ) ^ 3 - bernoulli (11 - 3) / 3 * ((848 : ℕ) : ℚ) ^ 2) -
            (9 - bernoulli 8 / 3 * (848 : ℚ) ^ 2) =
          harmonic 848 / (11 : ℚ) ^ 3 - 9 := by
      rw [show 11 - 3 = 8 by rfl]
      push_cast
      ring
    rwa [hEq]
  have hCombined := hCube.trans_sub prime_eleven hShift
  have hTargetEq : (9 : ℚ) - bernoulli 8 / 3 * (848 : ℚ) ^ 2 = 359957 / 45 := by
    rw [bernoulli_eight]
    norm_num
  rw [hTargetEq] at hCombined
  have hy0 : (359957 / 45 : ℚ) ≠ 0 := by norm_num
  have hvy : padicValRat 11 (359957 / 45 : ℚ) = 0 := by
    rw [padicValRat.div (by norm_num) (by norm_num),
      show (359957 : ℚ) = ((359957 : ℕ) : ℚ) by rfl,
      show (45 : ℚ) = ((45 : ℕ) : ℚ) by rfl,
      padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), sub_self]
  exact (hCombined.padicValRat_eq_of_lt prime_eleven hy0 (by rw [hvy]; decide)).2.trans hvy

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

private lemma padicValRat_eleven_harmonic_mul_848 :
    padicValRat 11 (harmonic (11 * 848)) = 2 := by
  have : Fact (Nat.Prime 11) := ⟨prime_eleven⟩
  have hSq := padicBigO_harmonic_prime_sq_mul_sub_div prime_eleven (by decide : 5 ≤ 11) (11 * 848)
  rw [show 11 ^ 2 * (11 * 848) = 11 ^ 3 * 848 by rfl] at hSq
  have hH3Ne : harmonic (11 ^ 3 * 848) ≠ 0 := harmonic_ne_zero (by decide)
  have hv0 := padicValRat_eleven_harmonic_cube_mul_848
  have hDivVal : padicValRat 11 (harmonic (11 * 848) / ((11 : ℕ) : ℚ) ^ 2) = 0 :=
    (hSq.symm_sub.padicValRat_eq_of_lt prime_eleven hH3Ne (by rw [hv0]; decide)).2.trans hv0
  have hH1Ne : harmonic (11 * 848) ≠ 0 := harmonic_ne_zero (by decide)
  rw [padicValRat.div hH1Ne (by norm_num), padicValRat.pow, padicValRat.self (by decide),
    mul_one] at hDivVal
  omega

/-- Complete $11$-adic valuation profile along the $11$-power tower above $848$: for every
$m \in \mathbb{N}$, $\nu_{11}(H(11^m \cdot 848)) = 3 - m$. -/
theorem padicValRat_eleven_harmonic_pow_mul_848 (m : ℕ) :
    padicValRat 11 (harmonic (11 ^ m * 848)) = 3 - (m : ℤ) := by
  rcases m with _ | k
  · rw [pow_zero, one_mul, Nat.cast_zero, sub_zero]
    exact padicValRat_eleven_harmonic_848
  · have hMulEq : 11 ^ (k + 1) * 848 = 11 ^ k * (11 * 848) := by
      rw [pow_succ, mul_assoc]
    have hv1 : padicValRat 11 (harmonic (11 * 848)) ≤ 2 :=
      padicValRat_eleven_harmonic_mul_848.le
    rw [hMulEq, padicValRat_harmonic_prime_pow_mul prime_eleven (by decide : 5 ≤ 11)
      (by decide : 1 ≤ 11 * 848) hv1 k, padicValRat_eleven_harmonic_mul_848]
    push_cast
    ring

/-! ### Non-Wolstenholme Hypothesis Inhabitation and Printed-Threshold Counterexamples -/

/-- The pair $(p, n) = (11, 848)$ satisfies all standing and case hypotheses for a
non-Wolstenholme prime with $\nu_p(H(n)) = 3$ and eventual valuation drop below $3$: $11 \ge 5$ is
a non-Wolstenholme prime, $11 \nmid 848$, $\nu_{11}(H(848)) = 3$, and there exists $m \ge 1$ with
$\nu_{11}(H(11^m \cdot 848)) \le 2$. -/
theorem eleven_848_satisfies_nonWolstenholme_hypotheses :
    Nat.Prime 11 ∧ 5 ≤ 11 ∧ ¬ IsWolstenholmePrime 11 ∧ ¬ 11 ∣ 848 ∧
      padicValRat 11 (harmonic 848) = 3 ∧
      ∃ m : ℕ, 1 ≤ m ∧ padicValRat 11 (harmonic (11 ^ m * 848)) ≤ 2 := by
  refine ⟨prime_eleven, by decide, not_isWolstenholmePrime_eleven, by decide,
    padicValRat_eleven_harmonic_848, 1, le_rfl, ?_⟩
  have hv1 := padicValRat_eleven_harmonic_pow_mul_848 1
  omega

private lemma not_exists_printed_threshold_pos :
    ¬ ∃ M : ℕ, padicValRat 11 (harmonic (11 ^ M * 848)) = 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        (((m : ℚ) ≤ (M : ℚ) / 3 + 1 →
            padicValRat 11 (harmonic (11 ^ m * 848)) = 2 * (m : ℤ) + 3) ∧
          ((M : ℚ) / 3 + 1 < (m : ℚ) →
            padicValRat 11 (harmonic (11 ^ m * 848)) = (M : ℤ) - (m : ℤ))) := by
  rintro ⟨M, hM0, hFormula⟩
  rw [padicValRat_eleven_harmonic_pow_mul_848 M] at hM0
  have hM3 : M = 3 := by omega
  subst hM3
  have h1 := (hFormula 1 le_rfl).1 (by norm_num)
  rw [padicValRat_eleven_harmonic_pow_mul_848 1] at h1
  omega

/-- Unconditional counterexample at $(p, n) = (11, 848)$ to the printed piecewise cutoff
$m \le \frac{M}{3} + 1$ versus $m > \frac{M}{3} + 1$ over positive integers $m \ge 1$: all
non-Wolstenholme valuation-$3$ descent hypotheses hold, yet no $M \in \mathbb{N}$ satisfies
$\nu_{11}(H(11^M \cdot 848)) = 0$ together with the printed piecewise valuation formula for all
$m \ge 1$. -/
theorem nonWolstenholme_printed_threshold_counterexample :
    Nat.Prime 11 ∧ 5 ≤ 11 ∧ ¬ IsWolstenholmePrime 11 ∧ ¬ 11 ∣ 848 ∧
      padicValRat 11 (harmonic 848) = 3 ∧
      (∃ m : ℕ, 1 ≤ m ∧ padicValRat 11 (harmonic (11 ^ m * 848)) ≤ 2) ∧
      ¬ ∃ M : ℕ, padicValRat 11 (harmonic (11 ^ M * 848)) = 0 ∧
        ∀ m : ℕ, 1 ≤ m →
          (((m : ℚ) ≤ (M : ℚ) / 3 + 1 →
              padicValRat 11 (harmonic (11 ^ m * 848)) = 2 * (m : ℤ) + 3) ∧
            ((M : ℚ) / 3 + 1 < (m : ℚ) →
              padicValRat 11 (harmonic (11 ^ m * 848)) = (M : ℤ) - (m : ℤ))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eleven_848_satisfies_nonWolstenholme_hypotheses
  exact ⟨h1, h2, h3, h4, h5, h6, not_exists_printed_threshold_pos⟩

/-- Counterexample at $(p, n) = (11, 848)$ to the printed piecewise cutoff
$m \le \frac{M}{3} + 1$ versus $m > \frac{M}{3} + 1$ quantified over all natural numbers
$m \in \mathbb{N}$: no $M \in \mathbb{N}$ satisfies $\nu_{11}(H(11^M \cdot 848)) = 0$ together with
the printed piecewise valuation formula for every $m \in \mathbb{N}$. -/
theorem nonWolstenholme_printed_threshold_counterexample_all_nat :
    ¬ ∃ M : ℕ, padicValRat 11 (harmonic (11 ^ M * 848)) = 0 ∧
      ∀ m : ℕ,
        (((m : ℚ) ≤ (M : ℚ) / 3 + 1 →
            padicValRat 11 (harmonic (11 ^ m * 848)) = 2 * (m : ℤ) + 3) ∧
          ((M : ℚ) / 3 + 1 < (m : ℚ) →
            padicValRat 11 (harmonic (11 ^ m * 848)) = (M : ℤ) - (m : ℤ))) := by
  rintro ⟨M, hM0, hFormula⟩
  rw [padicValRat_eleven_harmonic_pow_mul_848 M] at hM0
  have hM3 : M = 3 := by omega
  subst hM3
  have h1 := (hFormula 1).1 (by norm_num)
  rw [padicValRat_eleven_harmonic_pow_mul_848 1] at h1
  omega

end Papers.arxiv_2303_15010
