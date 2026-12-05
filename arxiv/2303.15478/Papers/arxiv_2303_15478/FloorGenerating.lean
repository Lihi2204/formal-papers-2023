module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Data.Int.LucasBinet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Floor Generating Functions, Gibonacci Recurrence, and Binomial-Moment Infrastructure

This module develops the core floor-function generating functions over `[RCLike 𝕜]` (covering both
`ℝ` and `ℂ`), the generalized Fibonacci ("gibonacci") sequence `(gibonacci a b n)_{n ∈ ℕ}` unifying
`Nat.fib` and `Nat.lucas`, bilateral Lucas and golden-ratio unit-disc bounds, and the
shifted-binomial (`intChoose`) and binomial-moment algebraic infrastructure used across the
formalization of `arXiv:2303.15478v1`.

## Main declarations

* `gibonacci`: second-order recurrence `G_0 = a`, `G_1 = b`, `G_{n + 2} = G_n + G_{n + 1}` on any
  `AddCommMonoid`, specializing to `Nat.fib` (`gibonacci_zero_one_eq_fib`) and `Nat.lucas`
  (`gibonacci_two_one_eq_lucas`), with Fibonacci representation `gibonacci_succ_eq`.
* `intChoose`: integer-lower-index binomial coefficient (`m.choose k.toNat` for `0 ≤ k`, `0` for
  `k < 0`), satisfying unconditional Pascal recursion (`intChoose_succ_succ`, `succ_intChoose`) and
  shifted finite-sum reindexing (`sum_Icc_zero_intChoose_smul`,
  `sum_Icc_one_intChoose_smul_of_zero`, `sum_Icc_one_intChoose_smul_of_pos`).
* `four_mul_div_two_cast`, `eight_mul_div_two_cast_sq`, `neg_one_pow_div_two_complex`,
  `sum_range_choose_mul_pow`, `sum_range_choose_mul_cast_mul_pow`,
  `sum_range_choose_mul_cast_mul_sub_one_mul_pow`: closed-form parity decompositions for
  `⌊j / 2⌋`, `⌊j / 2⌋ ^ 2`, and `(-1) ^ ⌊j / 2⌋`, together with binomial power moments up to order
  two.
* `hasSum_div_two_add_one_mul_gibonacci_div_two_pow`,
  `tsum_div_two_add_one_mul_gibonacci_div_two_pow`,
  `hasSum_div_two_add_one_mul_fib_div_two_pow`,
  `tsum_div_two_add_one_mul_fib_div_two_pow`,
  `hasSum_div_two_add_one_mul_lucas_div_two_pow`,
  `tsum_div_two_add_one_mul_lucas_div_two_pow`: Frontczak's gibonacci, Fibonacci, and Lucas floor
  series.
* `hasSum_div_mul_pow`, `hasSum_div_mul_neg_one_pow_mul_pow`, `summable_div_mul_pow_iff`,
  `tsum_div_mul_pow`, `tsum_div_mul_neg_one_pow_mul_pow`, `hasSum_nat_div_mul_pow`,
  `tsum_nat_div_mul_pow`, `hasSum_neg_one_pow_mul_nat_div_mul_pow`,
  `tsum_neg_one_pow_mul_nat_div_mul_pow`, `hasSum_nat_div_sq_mul_pow`, `tsum_nat_div_sq_mul_pow`,
  `hasSum_neg_one_pow_mul_nat_div_sq_mul_pow`, `tsum_neg_one_pow_mul_nat_div_sq_mul_pow`,
  `hasSum_neg_one_pow_div_mul_pow`, `tsum_neg_one_pow_div_mul_pow`,
  `hasSum_floor_add_one_div_mul_pow_of_neg`, `tsum_floor_add_one_div_mul_pow_of_neg`,
  `hasSum_neg_one_pow_mul_floor_add_one_div_mul_pow_of_neg`,
  `tsum_neg_one_pow_mul_floor_add_one_div_mul_pow_of_neg`,
  `hasSum_ceil_add_one_div_mul_pow_of_pos`, `tsum_ceil_add_one_div_mul_pow_of_pos`,
  `hasSum_ceil_div_mul_pow_of_neg`, `tsum_ceil_div_mul_pow_of_neg`,
  `hasSum_neg_one_pow_mul_ceil_add_one_div_mul_pow_of_pos`,
  `tsum_neg_one_pow_mul_ceil_add_one_div_mul_pow_of_pos`,
  `hasSum_neg_one_pow_mul_ceil_div_mul_pow_of_neg`,
  `tsum_neg_one_pow_mul_ceil_div_mul_pow_of_neg`,
  `hasSum_div_two_mul_choose_mul_zpow`, `tsum_div_two_mul_choose_mul_zpow`,
  `hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow`,
  `tsum_neg_one_pow_mul_div_two_mul_choose_mul_zpow`: unified generating functions over
  `[RCLike 𝕜]` (covering `ℝ` and `ℂ`) for `a_{⌊n / k⌋}`, `⌊n / k⌋`, `⌊n / k⌋ ^ 2`,
  `(-1) ^ ⌊n / k⌋`, negative-divisor floors, ceilings, and binomial-weighted floor powers.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`):
  * Section 1 (`\label{binet}`, lines 88–118) — `gibonacci`, `gibonacci_def`, `gibonacci_zero`,
    `gibonacci_one`, `gibonacci_add_two`, `gibonacci_zero_one_eq_fib`,
    `gibonacci_two_one_eq_lucas`, `gibonacci_succ_eq`,
    `hasSum_div_two_add_one_mul_gibonacci_div_two_pow`,
    `tsum_div_two_add_one_mul_gibonacci_div_two_pow`,
    `hasSum_div_two_add_one_mul_fib_div_two_pow`,
    `tsum_div_two_add_one_mul_fib_div_two_pow`,
    `hasSum_div_two_add_one_mul_lucas_div_two_pow`,
    `tsum_div_two_add_one_mul_lucas_div_two_pow`.
  * Section 2, negative-divisor floor and ceiling remarks, `\label{eq.ax69bx3}` — unified
    `[RCLike 𝕜]` generating functions and floor/ceiling quotient identities.
  * Section 4, `\label{example2}` & Section 5, `\label{F+}` — `hasSum_nat_div_sq_mul_pow`,
    `tsum_nat_div_sq_mul_pow`, `hasSum_neg_one_pow_mul_nat_div_sq_mul_pow`,
    `tsum_neg_one_pow_mul_nat_div_sq_mul_pow`, `hasSum_neg_one_pow_div_mul_pow`,
    `tsum_neg_one_pow_div_mul_pow`.
  * Sections 3–5 finite shifted-binomial and moment infrastructure — `intChoose` API,
    `four_mul_div_two_cast`, `eight_mul_div_two_cast_sq`, `neg_one_pow_div_two_complex`,
    `sum_range_choose_mul_pow`, `sum_range_choose_mul_cast_mul_pow`,
    `sum_range_choose_mul_cast_mul_sub_one_mul_pow`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Bilateral Lucas and golden-ratio unit-disc helpers -/

section BilateralLucasHelpers

private lemma neg_one_zpow_eq_pow_natAbs {K : Type*} [DivisionRing K] (n : ℤ) :
    (-1 : K) ^ n = (-1 : K) ^ n.natAbs := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp
  · rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, Int.natAbs_neg, Int.natAbs_natCast]

/-- Reflection formula for `Int.fib` cast into any division ring `K`:
`(Int.fib (-n) : K) = (-1) ^ (n - 1) * (Int.fib n : K)`. -/
theorem coe_fib_neg_zpow {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.fib (-n) : K) = (-1 : K) ^ (n - 1) * (Int.fib n : K) := by
  have hpar : Even (n - 1) ↔ ¬Even n := by
    rw [Int.even_sub]
    simp
  by_cases hn : Even n
  · have hn1 : ¬Even (n - 1) := by simpa [hpar] using hn
    simp [Int.fib_neg, neg_one_zpow_eq_ite, hn, hn1]
  · have hn1 : Even (n - 1) := hpar.mpr hn
    simp [Int.fib_neg, neg_one_zpow_eq_ite, hn, hn1]

/-- For every even integer `n ∈ ℤ`, `Int.lucas n` is strictly positive. -/
theorem intLucas_pos_of_even {n : ℤ} (hn : Even n) : 0 < Int.lucas n := by
  obtain ⟨k, rfl⟩ := hn
  simpa only [← two_mul] using Int.lucas_two_mul_pos k

/-- Centered Lucas decomposition `5 * Int.fib n = Int.lucas (n - 1) + Int.lucas (n + 1)` for all
`n ∈ ℤ`. -/
theorem five_mul_fib_eq_lucas_sub_one_add_lucas_add_one (n : ℤ) :
    5 * Int.fib n = Int.lucas (n - 1) + Int.lucas (n + 1) := by
  have h1 := Int.two_mul_lucas_add n 1
  simp only [Int.fib_one, mul_one, Int.lucas_one] at h1
  have h2 := Int.lucas_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h2
  omega

/-- Norm identity `(Int.lucas n) ^ 2 - 5 * (Int.fib n) ^ 2 = 4 * (-1) ^ n` in any division ring
`K`. -/
theorem coe_lucas_sq_sub_five_mul_fib_sq {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.lucas n : K) ^ 2 - 5 * (Int.fib n : K) ^ 2 = 4 * (-1 : K) ^ n := by
  have h := congrArg (Int.cast (R := K)) (Int.lucas_sq_sub_five_mul_fib_sq n)
  push_cast at h
  rwa [← neg_one_zpow_eq_pow_natAbs] at h

/-- Lucas index-doubling identity `(Int.lucas (2 * n)) = (Int.lucas n) ^ 2 - 2 * (-1) ^ n` in any
division ring `K`. -/
theorem coe_lucas_two_mul {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.lucas (2 * n) : K) = (Int.lucas n : K) ^ 2 - 2 * (-1 : K) ^ n := by
  have h := congrArg (Int.cast (R := K)) (Int.lucas_two_mul n)
  push_cast at h
  rwa [← neg_one_zpow_eq_pow_natAbs] at h

/-- Linear expression of `2 * φ ^ n` in terms of `Int.lucas n` and `Int.fib n`. -/
theorem two_mul_goldenRatio_zpow (n : ℤ) :
    2 * φ ^ n = (Int.lucas n : ℝ) + √5 * (Int.fib n : ℝ) := by
  rw [Real.coe_intLucas_eq, Real.coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]
  ring

/-- Linear expression of `2 * ψ ^ n` in terms of `Int.lucas n` and `Int.fib n`. -/
theorem two_mul_goldenConj_zpow (n : ℤ) :
    2 * ψ ^ n = (Int.lucas n : ℝ) - √5 * (Int.fib n : ℝ) := by
  rw [Real.coe_intLucas_eq, Real.coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]
  ring

private lemma abs_div_add_lt_one_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a / (a + b)| < 1 := by
  have hab : 0 < a + b := add_pos ha hb
  rw [abs_of_pos (div_pos ha hab), div_lt_one hab]
  linarith

private lemma goldenConj_zpow_pos_of_even {m : ℤ} (hm : Even m) : 0 < ψ ^ m := by
  obtain ⟨k, rfl⟩ := hm
  rw [zpow_add₀ Real.goldenConj_ne_zero]
  exact mul_self_pos.mpr (zpow_ne_zero k Real.goldenConj_ne_zero)

private lemma goldenConj_zpow_neg_of_odd {m : ℤ} (hm : Odd m) : ψ ^ m < 0 := by
  obtain ⟨k, rfl⟩ := hm
  have h2k : Even (2 * k) := even_two_mul k
  rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one]
  exact mul_neg_of_pos_of_neg (goldenConj_zpow_pos_of_even h2k) Real.goldenConj_neg

/-- For even `m ∈ ℤ`, `|φ ^ m / L_m| < 1`. -/
theorem abs_goldenRatio_zpow_div_lucas_lt_one {m : ℤ} (hm : Even m) :
    |φ ^ m / (Int.lucas m : ℝ)| < 1 := by
  rw [Real.coe_intLucas_eq]
  exact abs_div_add_lt_one_of_pos (zpow_pos Real.goldenRatio_pos m)
    (goldenConj_zpow_pos_of_even hm)

/-- For even `m ∈ ℤ`, `|ψ ^ m / L_m| < 1`. -/
theorem abs_goldenConj_zpow_div_lucas_lt_one {m : ℤ} (hm : Even m) :
    |ψ ^ m / (Int.lucas m : ℝ)| < 1 := by
  rw [Real.coe_intLucas_eq, add_comm]
  exact abs_div_add_lt_one_of_pos (goldenConj_zpow_pos_of_even hm)
    (zpow_pos Real.goldenRatio_pos m)

/-- For odd `m ∈ ℤ`, `|φ ^ m / (√5 * F_m)| < 1`. -/
theorem abs_goldenRatio_zpow_div_sqrt_five_mul_fib_lt_one {m : ℤ} (hm : Odd m) :
    |φ ^ m / (√5 * (Int.fib m : ℝ))| < 1 := by
  rw [Real.coe_intFib_eq, mul_div_cancel₀ _ (by positivity), sub_eq_add_neg]
  exact abs_div_add_lt_one_of_pos (zpow_pos Real.goldenRatio_pos m)
    (neg_pos.mpr (goldenConj_zpow_neg_of_odd hm))

/-- For odd `m ∈ ℤ`, `|ψ ^ m / (√5 * F_m)| < 1`. -/
theorem abs_goldenConj_zpow_div_sqrt_five_mul_fib_lt_one {m : ℤ} (hm : Odd m) :
    |ψ ^ m / (√5 * (Int.fib m : ℝ))| < 1 := by
  rw [Real.coe_intFib_eq, mul_div_cancel₀ _ (by positivity)]
  have hneg : |ψ ^ m / (φ ^ m - ψ ^ m)| = |-ψ ^ m / (-ψ ^ m + φ ^ m)| := by
    rw [← abs_neg, neg_div]
    ring_nf
  rw [hneg]
  exact abs_div_add_lt_one_of_pos (neg_pos.mpr (goldenConj_zpow_neg_of_odd hm))
    (zpow_pos Real.goldenRatio_pos m)

end BilateralLucasHelpers

/-! ### Gibonacci sequence -/

section Gibonacci

/-- Generalized Fibonacci ("gibonacci") sequence `(G_n)_{n ∈ ℕ}` with initial values `G_0 = a` and
`G_1 = b` and recurrence `G_{n + 2} = G_n + G_{n + 1}`, defined via state-pair iteration. -/
def gibonacci {R : Type*} [AddCommMonoid R] (a b : R) (n : ℕ) : R :=
  ((fun p : R × R ↦ (p.snd, p.fst + p.snd))^[n] (a, b)).fst

/-- Explicit recursive characterization of `gibonacci`. -/
theorem gibonacci_def {R : Type*} [AddCommMonoid R] (a b : R) (n : ℕ) :
    gibonacci a b n = match n with
      | 0 => a
      | 1 => b
      | n + 2 => gibonacci a b n + gibonacci a b (n + 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => simp [gibonacci, Function.iterate_succ_apply']

/-- Base value `gibonacci a b 0 = a`. -/
@[simp, grind =]
theorem gibonacci_zero {R : Type*} [AddCommMonoid R] (a b : R) : gibonacci a b 0 = a := by
  rfl

/-- Base value `gibonacci a b 1 = b`. -/
@[simp, grind =]
theorem gibonacci_one {R : Type*} [AddCommMonoid R] (a b : R) : gibonacci a b 1 = b := by
  rfl

/-- Second-order recurrence `gibonacci a b (n + 2) = gibonacci a b n + gibonacci a b (n + 1)`. -/
@[simp, grind =]
theorem gibonacci_add_two {R : Type*} [AddCommMonoid R] (a b : R) (n : ℕ) :
    gibonacci a b (n + 2) = gibonacci a b n + gibonacci a b (n + 1) := by
  simp [gibonacci, Function.iterate_succ_apply']

/-- With initial values `a = 0` and `b = 1`, `gibonacci` agrees with `Nat.fib`. -/
theorem gibonacci_zero_one_eq_fib (n : ℕ) : gibonacci (0 : ℕ) 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 => rw [gibonacci_add_two, ih0, ih1, Nat.fib_add_two]

/-- With initial values `a = 2` and `b = 1`, `gibonacci` agrees with `Nat.lucas`. -/
theorem gibonacci_two_one_eq_lucas (n : ℕ) : gibonacci (2 : ℕ) 1 n = Nat.lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [gibonacci_add_two, ih0, ih1, Nat.lucas_add_two]

/-- Representation of `gibonacci a b (n + 1)` as a linear combination of consecutive Fibonacci
numbers: `gibonacci a b (n + 1) = a * fib n + b * fib (n + 1)`. -/
theorem gibonacci_succ_eq {R : Type*} [Semiring R] (a b : R) (n : ℕ) :
    gibonacci a b (n + 1) = a * (Nat.fib n : R) + b * (Nat.fib (n + 1) : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [show (1 : ℕ) + 1 = 2 from rfl]
  | more n ih0 ih1 =>
    have hf1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, gibonacci_add_two, ih0,
      show n + 1 + 1 = n + 2 from rfl]
    rw [show n + 1 + 1 = n + 2 from rfl] at ih1
    rw [ih1, show n + 1 + 2 = n + 2 + 1 from rfl, hf2, hf1]
    push_cast
    simp only [mul_add]
    abel

end Gibonacci

/-! ### Shifted binomial coefficients and finite moment identities -/

section IntChoose

/-- Integer-lower-index binomial coefficient `binom(m, k)` for `m : ℕ` and `k : ℤ`, equal to
`m.choose k.toNat` when `0 ≤ k` and `0` when `k < 0`. -/
def intChoose (m : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then m.choose k.toNat else 0

/-- Unfolding characterization of `intChoose`. -/
theorem intChoose_def (m : ℕ) (k : ℤ) :
    intChoose m k = if 0 ≤ k then m.choose k.toNat else 0 := by
  rfl

/-- On nonnegative integer lower indices `(k : ℤ)`, `intChoose` agrees with `Nat.choose`. -/
@[simp, grind =]
theorem intChoose_natCast (m k : ℕ) : intChoose m (k : ℤ) = m.choose k := by
  simp [intChoose]

/-- `intChoose` vanishes for strictly negative lower indices `k < 0`. -/
@[simp, grind =]
theorem intChoose_of_neg (m : ℕ) {k : ℤ} (hk : k < 0) : intChoose m k = 0 := by
  simp [intChoose, not_le.mpr hk]

/-- `intChoose` vanishes when the lower index strictly exceeds `m`. -/
@[simp]
theorem intChoose_of_gt {m : ℕ} {k : ℤ} (hmk : (m : ℤ) < k) : intChoose m k = 0 := by
  rw [intChoose]
  split_ifs with hk
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- At lower index `0 : ℤ`, `intChoose m 0 = 1`. -/
@[simp, grind =]
theorem intChoose_zero_right (m : ℕ) : intChoose m 0 = 1 := by
  simp [intChoose]

/-- Pascal's identity for `intChoose` at shifted lower index `k + 1`, valid for all `k : ℤ`. -/
theorem intChoose_succ_succ (m : ℕ) (k : ℤ) :
    intChoose (m + 1) (k + 1) = intChoose m k + intChoose m (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · rw [intChoose_of_neg _ (by omega), intChoose_of_neg _ (by omega),
      intChoose_of_neg _ (by omega)]
  · simp
  · lift k to ℕ using by omega
    exact_mod_cast Nat.choose_succ_succ m k

/-- Pascal's identity `intChoose (m + 1) k = intChoose m (k - 1) + intChoose m k` for all
`k : ℤ`. -/
theorem succ_intChoose (m : ℕ) (k : ℤ) :
    intChoose (m + 1) k = intChoose m (k - 1) + intChoose m k := by
  simpa using intChoose_succ_succ m (k - 1)

/-- Reindexing a finite sum weighted by `intChoose m (j - s)` over `Finset.Icc 0 N` when
`m + s ≤ N`. -/
theorem sum_Icc_zero_intChoose_smul {M : Type*} [AddCommMonoid M] {m s N : ℕ} (hN : m + s ≤ N)
    (g : ℕ → M) :
    ∑ j ∈ Finset.Icc 0 N, (intChoose m ((j : ℤ) - (s : ℤ))) • g j =
      ∑ i ∈ Finset.range (m + 1), (m.choose i) • g (i + s) := by
  have hsub : Finset.Icc s (m + s) ⊆ Finset.Icc 0 N := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun j _ ↦ j - s) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨i + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hjs : (j : ℤ) - (s : ℤ) = ((j - s : ℕ) : ℤ) := by omega
      rw [hjs, intChoose_natCast, Nat.sub_add_cancel hj.1]
  · intro j hj hjnot
    rw [Finset.mem_Icc] at hj hjnot
    rcases lt_or_ge j s with hlt | hge
    · rw [intChoose_of_neg _ (by omega), zero_smul]
    · rw [intChoose_of_gt (by omega), zero_smul]

/-- Reindexing a finite sum weighted by `intChoose m (j - s)` over `Finset.Icc 1 N` when
`m + s ≤ N` and `g 0 = 0`. -/
theorem sum_Icc_one_intChoose_smul_of_zero {M : Type*} [AddCommMonoid M] {m s N : ℕ}
    (hN : m + s ≤ N) {g : ℕ → M} (hg0 : g 0 = 0) :
    ∑ j ∈ Finset.Icc 1 N, (intChoose m ((j : ℤ) - (s : ℤ))) • g j =
      ∑ i ∈ Finset.range (m + 1), (m.choose i) • g (i + s) := by
  rw [← sum_Icc_zero_intChoose_smul hN g]
  have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), hg0, smul_zero, zero_add]

/-- Reindexing a finite sum weighted by `intChoose m (j - s)` over `Finset.Icc 1 N` when
`m + s ≤ N` and `1 ≤ s`. -/
theorem sum_Icc_one_intChoose_smul_of_pos {M : Type*} [AddCommMonoid M] {m s N : ℕ}
    (hN : m + s ≤ N) (hs : 1 ≤ s) (g : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 N, (intChoose m ((j : ℤ) - (s : ℤ))) • g j =
      ∑ i ∈ Finset.range (m + 1), (m.choose i) • g (i + s) := by
  rw [← sum_Icc_zero_intChoose_smul hN g]
  have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), intChoose_of_neg _ (by omega), zero_smul, zero_add]

end IntChoose

section FloorAndMoments

/-- Parity decomposition `4 * ⌊j / 2⌋ = 2 * j - 1 + (-1) ^ j` in any ring. -/
theorem four_mul_div_two_cast {R : Type*} [Ring R] (j : ℕ) :
    4 * ((j / 2 : ℕ) : R) = 2 * (j : R) - 1 + (-1 : R) ^ j := by
  have hz : 4 * ((j / 2 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 + (-1 : ℤ) ^ j := by
    rcases j.even_or_odd' with ⟨q, rfl | rfl⟩
    · have hdiv : 2 * q / 2 = q := by omega
      rw [hdiv, pow_mul, neg_one_sq, one_pow]
      push_cast
      ring
    · have hdiv : (2 * q + 1) / 2 = q := by omega
      rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      push_cast
      ring
  have hcast := congrArg (Int.castRingHom R) hz
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_one, map_ofNat,
    Int.coe_castRingHom, Int.cast_natCast] at hcast
  exact hcast

/-- Parity decomposition `8 * ⌊j / 2⌋ ^ 2 = 2 * j * (j - 1) + (1 - (-1) ^ j) + 2 * j * (-1) ^ j`
in any commutative ring. -/
theorem eight_mul_div_two_cast_sq {R : Type*} [CommRing R] (j : ℕ) :
    8 * (((j / 2 : ℕ) : R) ^ 2) =
      2 * (j : R) * ((j : R) - 1) + (1 - (-1 : R) ^ j) + 2 * (j : R) * (-1 : R) ^ j := by
  rcases j.even_or_odd' with ⟨q, rfl | rfl⟩
  · have hdiv : 2 * q / 2 = q := by omega
    rw [hdiv, pow_mul, neg_one_sq, one_pow]
    push_cast
    ring
  · have hdiv : (2 * q + 1) / 2 = q := by omega
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    push_cast
    ring

/-- Complex fourth-root-of-unity decomposition of `(-1) ^ ⌊j / 2⌋`. -/
theorem neg_one_pow_div_two_complex (j : ℕ) :
    (-1 : ℂ) ^ (j / 2) =
      ((1 - Complex.I) / 2) * Complex.I ^ j + ((1 + Complex.I) / 2) * (-Complex.I) ^ j := by
  rcases j.even_or_odd' with ⟨q, rfl | rfl⟩
  · have hdiv : 2 * q / 2 = q := by omega
    rw [hdiv, pow_mul Complex.I, pow_mul (-Complex.I), neg_sq, Complex.I_sq]
    ring
  · have hdiv : (2 * q + 1) / 2 = q := by omega
    rw [hdiv, pow_add, pow_one, pow_mul Complex.I, pow_add, pow_one, pow_mul (-Complex.I), neg_sq,
      Complex.I_sq]
    linear_combination ((-1 : ℂ) ^ q) * Complex.I_sq

/-- Zeroth binomial power moment `∑_{j = 0}^n binom(n, j) b^{n - j} c^j = (b + c)^n`. -/
theorem sum_range_choose_mul_pow {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * b ^ (n - j) * c ^ j = (b + c) ^ n := by
  rw [add_comm b c, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- First binomial power moment `∑_{j = 0}^n binom(n, j) j b^{n - j} c^j = n c (b + c)^{n - 1}`. -/
theorem sum_range_choose_mul_cast_mul_pow {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (j : R) * b ^ (n - j) * c ^ j =
      (n : R) * c * (b + c) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero,
      Nat.add_sub_cancel]
    have hcongr :
        ∑ k ∈ Finset.range (m + 1),
            ((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) * b ^ (m + 1 - (k + 1)) *
              c ^ (k + 1) =
          ((m + 1 : ℕ) : R) * c *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * b ^ (m - k) * c ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hch : (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k :=
        (Nat.add_one_mul_choose_eq m k).symm
      have hcast : ((m + 1).choose (k + 1) : R) * ((k + 1 : ℕ) : R) =
          ((m + 1 : ℕ) : R) * (m.choose k : R) := by
        simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hch
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, hcast]
      ring
    rw [hcongr, sum_range_choose_mul_pow]

/-- Second factorial binomial power moment
`∑_{j = 0}^n binom(n, j) j (j - 1) b^{n - j} c^j = n (n - 1) c^2 (b + c)^{n - 2}`. -/
theorem sum_range_choose_mul_cast_mul_sub_one_mul_pow {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (j : R) * ((j : R) - 1) * b ^ (n - j) * c ^ j =
      (n : R) * ((n : R) - 1) * c ^ 2 * (b + c) ^ (n - 2) := by
  cases n with
  | zero => simp
  | succ n1 =>
    cases n1 with
    | zero => simp [Finset.sum_range_succ]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hzero : ((m + 1 + 1).choose (0 + 1) : R) * ((0 + 1 : ℕ) : R) *
          (((0 + 1 : ℕ) : R) - 1) * b ^ (m + 1 + 1 - (0 + 1)) * c ^ (0 + 1) = 0 := by simp
      rw [Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, add_zero, hzero, add_zero]
      have hcongr :
          ∑ k ∈ Finset.range (m + 1),
              ((m + 2).choose (k + 2) : R) * ((k + 2 : ℕ) : R) * (((k + 2 : ℕ) : R) - 1) *
                b ^ (m + 2 - (k + 2)) * c ^ (k + 2) =
            ((m + 2 : ℕ) : R) * (((m + 2 : ℕ) - 1) : R) * c ^ 2 *
              ∑ k ∈ Finset.range (m + 1), (m.choose k : R) * b ^ (m - k) * c ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hch1 : (m + 2).choose (k + 2) * (k + 2) = (m + 2) * (m + 1).choose (k + 1) :=
          (Nat.add_one_mul_choose_eq (m + 1) (k + 1)).symm
        have hch2 : (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k :=
          (Nat.add_one_mul_choose_eq m k).symm
        have hch :
            (m + 2).choose (k + 2) * (k + 2) * (k + 1) = (m + 2) * (m + 1) * m.choose k := by
          rw [hch1, mul_assoc, hch2, mul_assoc]
        have hcast : ((m + 2).choose (k + 2) : R) * ((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R) =
            ((m + 2 : ℕ) : R) * ((m + 1 : ℕ) : R) * (m.choose k : R) := by
          simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hch
        have hk1 : (((k + 2 : ℕ) : R) - 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
        have hm1 : (((m + 2 : ℕ) : R) - 1) = ((m + 1 : ℕ) : R) := by push_cast; ring
        rw [show m + 2 - (k + 2) = m - k by omega, hk1, hm1, hcast,
          show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ]
        ring
      change ∑ k ∈ Finset.range (m + 1),
          ((m + 2).choose (k + 2) : R) * ((k + 2 : ℕ) : R) * (((k + 2 : ℕ) : R) - 1) *
            b ^ (m + 2 - (k + 2)) * c ^ (k + 2) =
        ((m + 2 : ℕ) : R) * (((m + 2 : ℕ) - 1) : R) * c ^ 2 * (b + c) ^ (m + 2 - 2)
      rw [hcongr, sum_range_choose_mul_pow, show m + 2 - 2 = m from rfl]

end FloorAndMoments

/-! ### Floor and ceiling identities for integer quotients -/

section FloorCeilIdentities

/-- For a strictly negative integer `k < 0` and any `n : ℤ`,
`⌊(n : ℝ) / (k : ℝ)⌋ = -1 - ⌊((n : ℝ) - 1) / (-(k : ℝ))⌋`. -/
theorem floor_div_of_neg {k : ℤ} (hk : k < 0) (n : ℤ) :
    ⌊(n : ℝ) / (k : ℝ)⌋ = -1 - ⌊((n : ℝ) - 1) / (-(k : ℝ))⌋ := by
  let q := ⌊((n : ℝ) - 1) / (-(k : ℝ))⌋
  have hq : ⌊((n : ℝ) - 1) / (-(k : ℝ))⌋ = q := rfl
  have hm : (0 : ℝ) < -(k : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hk)
  have hle_z : q * (-k) ≤ n - 1 := by exact_mod_cast (le_div_iff₀ hm).mp (hq ▸ Int.floor_le _)
  have hlt_z : n - 1 < (q + 1) * (-k) := by
    exact_mod_cast (div_lt_iff₀ hm).mp (hq ▸ Int.lt_floor_add_one _)
  have hb1 : ((-1 - q : ℤ) : ℝ) * (-(k : ℝ)) ≤ -(n : ℝ) := by
    exact_mod_cast (by linarith : (-1 - q) * (-k) ≤ -n)
  have hb2 : -(n : ℝ) < (((-1 - q : ℤ) : ℝ) + 1) * (-(k : ℝ)) := by
    exact_mod_cast (by linarith : -n < (-1 - q + 1) * (-k))
  rw [hq, show (n : ℝ) / (k : ℝ) = (-(n : ℝ)) / (-(k : ℝ)) by rw [neg_div_neg_eq],
    Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hm).mpr hb1, (div_lt_iff₀ hm).mpr hb2⟩

/-- For a positive integer `1 ≤ k` and any `n : ℤ`,
`⌊(n : ℝ) / (k : ℝ)⌋ = ⌈((n : ℝ) + 1) / (k : ℝ)⌉ - 1`. -/
theorem floor_div_eq_ceil_add_one_div_sub_one {k : ℤ} (hk : 1 ≤ k) (n : ℤ) :
    ⌊(n : ℝ) / (k : ℝ)⌋ = ⌈((n : ℝ) + 1) / (k : ℝ)⌉ - 1 := by
  let q := ⌊(n : ℝ) / (k : ℝ)⌋
  have hq : ⌊(n : ℝ) / (k : ℝ)⌋ = q := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr (by omega)
  have hle_z : q * k ≤ n := by exact_mod_cast (le_div_iff₀ hk_pos).mp (hq ▸ Int.floor_le _)
  have hlt_z : n < (q + 1) * k := by
    exact_mod_cast (div_lt_iff₀ hk_pos).mp (hq ▸ Int.lt_floor_add_one _)
  have hc1 : (q : ℝ) * (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : q * k < n + 1)
  have hc2 : (n : ℝ) + 1 ≤ ((q + 1 : ℤ) : ℝ) * (k : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ (q + 1) * k)
  have hceil : ⌈((n : ℝ) + 1) / (k : ℝ)⌉ = q + 1 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, (div_le_iff₀ hk_pos).mpr hc2⟩
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_right]
    exact (lt_div_iff₀ hk_pos).mpr hc1
  rw [hq, hceil]; omega

/-- For a negative integer `k ≤ -1` and any `n : ℤ`,
`⌊((n : ℝ) + 1) / (k : ℝ)⌋ = ⌈(n : ℝ) / (k : ℝ)⌉ - 1`. -/
theorem floor_add_one_div_eq_ceil_div_sub_one {k : ℤ} (hk : k ≤ -1) (n : ℤ) :
    ⌊((n : ℝ) + 1) / (k : ℝ)⌋ = ⌈(n : ℝ) / (k : ℝ)⌉ - 1 := by
  let q := ⌊((n : ℝ) + 1) / (k : ℝ)⌋
  have hq : ⌊((n : ℝ) + 1) / (k : ℝ)⌋ = q := rfl
  have hm : (0 : ℝ) < -(k : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr (by omega))
  have hrew : ((n : ℝ) + 1) / (k : ℝ) = (-(n : ℝ) - 1) / (-(k : ℝ)) := by
    rw [← neg_div_neg_eq]; ring
  have hle_z : q * (-k) ≤ -n - 1 := by
    exact_mod_cast (le_div_iff₀ hm).mp (hrew ▸ hq ▸ Int.floor_le (((n : ℝ) + 1) / (k : ℝ)))
  have hlt_z : -n - 1 < (q + 1) * (-k) := by
    exact_mod_cast (div_lt_iff₀ hm).mp
      (hrew ▸ hq ▸ Int.lt_floor_add_one (((n : ℝ) + 1) / (k : ℝ)))
  have hc1 : (q : ℝ) * (-(k : ℝ)) < -(n : ℝ) := by exact_mod_cast (by omega : q * (-k) < -n)
  have hc2 : -(n : ℝ) ≤ ((q + 1 : ℤ) : ℝ) * (-(k : ℝ)) := by
    exact_mod_cast (by omega : -n ≤ (q + 1) * (-k))
  have hceil : ⌈(n : ℝ) / (k : ℝ)⌉ = q + 1 := by
    rw [show (n : ℝ) / (k : ℝ) = (-(n : ℝ)) / (-(k : ℝ)) by rw [neg_div_neg_eq], Int.ceil_eq_iff]
    refine ⟨?_, (div_le_iff₀ hm).mpr hc2⟩
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_right]
    exact (lt_div_iff₀ hm).mpr hc1
  rw [hq, hceil]; omega

end FloorCeilIdentities

/-! ### Floor and ceiling generating functions over `[RCLike 𝕜]` -/

section GeneratingFunctions

private def natDivModEquiv (k : ℕ) (hk : 1 ≤ k) : ℕ ≃ Fin k × ℕ where
  toFun n := (⟨n % k, Nat.mod_lt n hk⟩, n / k)
  invFun p := k * p.2 + p.1.1
  left_inv n := Nat.div_add_mod n k
  right_inv := fun ⟨⟨r, hr⟩, q⟩ ↦ by
    ext <;> dsimp <;> rw [add_comm]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr, zero_add]

private theorem norm_pow_lt_one {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) : ‖z ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)

private theorem floor_nat_div_nat (n m : ℕ) : ⌊(n : ℝ) / (m : ℝ)⌋ = ((n / m : ℕ) : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- Ordinary generating function of `(a_{⌊n / k⌋})_{n ≥ 0}` on the open unit disk `‖z‖ < 1` over
any `RCLike` scalar field `𝕜` (`HasSum` form). -/
theorem hasSum_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z S : 𝕜}
    (hz : ‖z‖ < 1) {a : ℕ → 𝕜} (hS : HasSum (fun n : ℕ ↦ a n * (z ^ k) ^ n) S) :
    HasSum (fun n : ℕ ↦ a (n / k) * z ^ n) ((1 - z ^ k) / (1 - z) * S) := by
  let g : Fin k → Fin k × ℕ → 𝕜 := fun r p ↦
    if p.1 = r then z ^ r.1 * (a p.2 * (z ^ k) ^ p.2) else 0
  have hg : ∀ r : Fin k, HasSum (g r) (z ^ r.1 * S) := fun r ↦ by
    have hinj : Function.Injective (fun q : ℕ ↦ (r, q)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hinj.hasSum_iff ?_).mp (by simpa [Function.comp_def, g] using hS.mul_left (z ^ r.1))
    intro p hp
    simp [g, show p.1 ≠ r from fun hr ↦ hp ⟨p.2, Prod.ext hr.symm rfl⟩]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin k))) fun r _ ↦ hg r
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hrhs : ∑ r : Fin k, z ^ r.1 * S = (1 - z ^ k) / (1 - z) * S := by
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i) k, geom_sum_eq hz1 k]
    have : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    congr 1; field_simp; ring
  have hpt : (fun p : Fin k × ℕ ↦ ∑ r : Fin k, g r p) =
      fun p ↦ a p.2 * z ^ (k * p.2 + p.1.1) := by
    ext ⟨r₀, q⟩
    change (∑ r : Fin k, if r₀ = r then z ^ r.1 * (a q * (z ^ k) ^ q) else 0) =
      a q * z ^ (k * q + r₀.1)
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ r₀)).elim,
      pow_add, pow_mul]; ring
  rw [hrhs, hpt] at hsum
  refine ((natDivModEquiv k hk).hasSum_iff.mpr hsum).congr_fun fun n ↦ ?_
  dsimp [natDivModEquiv]; rw [Nat.div_add_mod]

/-- Ordinary generating function of `((-1)^n a_{⌊n / k⌋})_{n ≥ 0}` on the open unit disk `‖z‖ < 1`
over any `RCLike` scalar field `𝕜` (`HasSum` form). -/
theorem hasSum_div_mul_neg_one_pow_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z S : 𝕜}
    (hz : ‖z‖ < 1) {a : ℕ → 𝕜} (hS : HasSum (fun n : ℕ ↦ a n * ((-1 : 𝕜) ^ k * z ^ k) ^ n) S) :
    HasSum (fun n : ℕ ↦ a (n / k) * (-1 : 𝕜) ^ n * z ^ n)
      ((1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) / (1 + z) * S) := by
  have hpow : (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have h := hasSum_div_mul_pow hk (by simpa using hz : ‖-z‖ < 1) (hpow.symm ▸ hS)
  have hrhs : (1 - (-z) ^ k) / (1 - -z) * S =
      (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) / (1 + z) * S := by
    rw [hpow, pow_succ, sub_neg_eq_add]; congr 2; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- For `1 ≤ k` and `‖z‖ < 1` in `[RCLike 𝕜]`, `(a_{⌊n / k⌋} z^n)_{n ≥ 0}` is summable if and only
if `(a_n (z^k)^n)_{n ≥ 0}` is summable. -/
theorem summable_div_mul_pow_iff {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (a : ℕ → 𝕜) :
    Summable (fun n : ℕ ↦ a (n / k) * z ^ n) ↔
      Summable (fun n : ℕ ↦ a n * (z ^ k) ^ n) := by
  have hinj : Function.Injective (fun q : ℕ ↦ k * q) := mul_right_injective₀ (by omega)
  refine ⟨fun h ↦ (h.comp_injective hinj).congr fun q ↦ ?_,
    fun h ↦ (hasSum_div_mul_pow hk hz h.hasSum).summable⟩
  dsimp [Function.comp_def]; rw [Nat.mul_div_right q hk, pow_mul]

/-- Infinite-sum identity `∑' n, a (n / k) * z ^ n = (1 - z ^ k) / (1 - z) * ∑' n, a n * (z^k)^n`
for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < 1)
    (a : ℕ → 𝕜) :
    ∑' n : ℕ, a (n / k) * z ^ n =
      (1 - z ^ k) / (1 - z) * ∑' n : ℕ, a n * (z ^ k) ^ n := by
  by_cases h : Summable (fun n : ℕ ↦ a n * (z ^ k) ^ n)
  · exact (hasSum_div_mul_pow hk hz h.hasSum).tsum_eq
  · rw [tsum_eq_zero_of_not_summable fun hs ↦ h ((summable_div_mul_pow_iff hk hz a).mp hs),
      tsum_eq_zero_of_not_summable h, mul_zero]

/-- Alternating infinite-sum identity for `((-1)^n a_{⌊n / k⌋} z^n)_{n ≥ 0}` when `1 ≤ k` and
`‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_div_mul_neg_one_pow_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) (a : ℕ → 𝕜) :
    ∑' n : ℕ, a (n / k) * (-1 : 𝕜) ^ n * z ^ n =
      (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) / (1 + z) *
        ∑' n : ℕ, a n * ((-1 : 𝕜) ^ k * z ^ k) ^ n := by
  have hpow : (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have h := tsum_div_mul_pow hk (by simpa using hz : ‖-z‖ < 1) a
  have hlhs : (∑' n : ℕ, a (n / k) * (-z) ^ n) =
      ∑' n : ℕ, a (n / k) * (-1 : 𝕜) ^ n * z ^ n :=
    tsum_congr fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring
  rw [hlhs, hpow, sub_neg_eq_add] at h
  rw [h, pow_succ]; congr 2; ring

/-- Power series evaluation `∑_{n = 0}^∞ ⌊n / k⌋ z^n = z^k / ((1 - z)(1 - z^k))` on `‖z‖ < 1` for
`1 ≤ k` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_nat_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n / k : ℕ) : 𝕜) * z ^ n) (z ^ k / ((1 - z) * (1 - z ^ k))) := by
  have hzk : ‖z ^ k‖ < 1 := norm_pow_lt_one hk hz
  have hbase : HasSum (fun n : ℕ ↦ (n : 𝕜) * (z ^ k) ^ n) (z ^ k / (1 - z ^ k) ^ 2) := by
    simpa using hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hzk
  have h := hasSum_div_mul_pow hk hz hbase
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzk1 : 1 - z ^ k ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hzk
  have hrhs : (1 - z ^ k) / (1 - z) * (z ^ k / (1 - z ^ k) ^ 2) =
      z ^ k / ((1 - z) * (1 - z ^ k)) := by field_simp
  rwa [hrhs] at h

/-- Power series evaluation `∑' n, ⌊n / k⌋ z^n = z^k / ((1 - z)(1 - z^k))` on `‖z‖ < 1` for
`1 ≤ k` over `[RCLike 𝕜]`. -/
theorem tsum_nat_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, ((n / k : ℕ) : 𝕜) * z ^ n = z ^ k / ((1 - z) * (1 - z ^ k)) :=
  (hasSum_nat_div_mul_pow hk hz).tsum_eq

/-- Alternating power series evaluation for `((-1)^n ⌊n / k⌋ z^n)_{n ≥ 0}` on `‖z‖ < 1` when
`1 ≤ k` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_nat_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * ((n / k : ℕ) : 𝕜) * z ^ n)
      ((-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k))) := by
  have h := hasSum_nat_div_mul_pow hk (by simpa using hz : ‖-z‖ < 1)
  have hpow : (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hrhs : (-z) ^ k / ((1 - -z) * (1 - (-z) ^ k)) =
      (-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k)) := by
    rw [hpow, pow_succ, sub_neg_eq_add]; congr 2; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- Alternating power series evaluation for `((-1)^n ⌊n / k⌋ z^n)_{n ≥ 0}` on `‖z‖ < 1` when
`1 ≤ k` over `[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_nat_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : 𝕜) ^ n * ((n / k : ℕ) : 𝕜) * z ^ n =
      (-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k)) :=
  (hasSum_neg_one_pow_mul_nat_div_mul_pow hk hz).tsum_eq

/-- Negative-divisor floor power series `∑_{n = 0}^∞ ⌊(n + 1) / k⌋ z^n = z^k / ((1 - z)(1 - z^k))`
for `k < 0`, `‖z‖ < 1`, and `z ≠ 0` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_floor_add_one_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : k < 0)
    {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n)
      (z ^ k / ((1 - z) * (1 - z ^ k))) := by
  set m := (-k).toNat
  have hm : 1 ≤ m := by omega
  have hkm : k = -(m : ℤ) := by omega
  have hcomb := ((hasSum_geometric_of_norm_lt_one hz).add (hasSum_nat_div_mul_pow hm hz)).neg
  have hpt : (fun n : ℕ ↦ -(z ^ n + ((n / m : ℕ) : 𝕜) * z ^ n)) =
      fun n : ℕ ↦ (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n := by
    ext n
    have hfl := floor_div_of_neg hk ((n : ℤ) + 1)
    have hn1 : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hmk : -((k : ℤ) : ℝ) = (m : ℝ) := by rw [hkm]; push_cast; ring
    rw [hn1, add_sub_cancel_right, hmk, floor_nat_div_nat] at hfl
    rw [hfl, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]; ring
  rw [hpt] at hcomb
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzm_lt : ‖z ^ m‖ < 1 := norm_pow_lt_one hm hz
  have hzm1 : 1 - z ^ m ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hzm_lt
  have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hzk : z ^ k = (z ^ m)⁻¹ := by rw [hkm, zpow_neg, zpow_natCast]
  have hzm1' : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ hzm1 (by rw [h1, sub_self])
  have hrhs : -((1 - z)⁻¹ + z ^ m / ((1 - z) * (1 - z ^ m))) =
      z ^ k / ((1 - z) * (1 - z ^ k)) := by
    have h1 : -((1 - z)⁻¹ + z ^ m / ((1 - z) * (1 - z ^ m))) = 1 / ((1 - z) * (z ^ m - 1)) := by
      field_simp; ring
    have hzk1 : 1 - (z ^ m)⁻¹ = (z ^ m - 1) / z ^ m := by field_simp
    rw [h1, hzk, hzk1]; field_simp
  rwa [hrhs] at hcomb

/-- Negative-divisor floor power series `∑' n, ⌊(n + 1) / k⌋ z^n = z^k / ((1 - z)(1 - z^k))`
for `k < 0`, `‖z‖ < 1`, and `z ≠ 0` over `[RCLike 𝕜]`. -/
theorem tsum_floor_add_one_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : k < 0)
    {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∑' n : ℕ, (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n = z ^ k / ((1 - z) * (1 - z ^ k)) :=
  (hasSum_floor_add_one_div_mul_pow_of_neg hk hz hz0).tsum_eq

/-- Alternating negative-divisor floor power series for `k < 0`, `‖z‖ < 1`, and `z ≠ 0` over
`[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_floor_add_one_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : k < 0) {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n)
      ((-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k))) := by
  have h := hasSum_floor_add_one_div_mul_pow_of_neg hk (by simpa using hz : ‖-z‖ < 1)
    (neg_ne_zero.mpr hz0)
  have hpow : (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_zpow]
  have hk1 : (-1 : 𝕜) ^ (k + 1) = -((-1 : 𝕜) ^ k) := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hrhs : (-z) ^ k / ((1 - -z) * (1 - (-z) ^ k)) =
      (-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k)) := by
    rw [hpow, hk1, sub_neg_eq_add]; congr 2; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- Alternating negative-divisor floor power series for `k < 0`, `‖z‖ < 1`, and `z ≠ 0` over
`[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_floor_add_one_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : k < 0) {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∑' n : ℕ, (-1 : 𝕜) ^ n * (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n =
      (-1 : 𝕜) ^ k * z ^ k / ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k)) :=
  (hasSum_neg_one_pow_mul_floor_add_one_div_mul_pow_of_neg hk hz hz0).tsum_eq

/-- Positive-divisor ceiling power series
`∑_{n = 0}^∞ ⌈(n + 1) / k⌉ z^n = 1 / ((1 - z)(1 - z^k))` for `1 ≤ k` and `‖z‖ < 1` over
`[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_ceil_add_one_div_mul_pow_of_pos {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (⌈((n : ℝ) + 1) / (k : ℝ)⌉ : 𝕜) * z ^ n)
      (1 / ((1 - z) * (1 - z ^ k))) := by
  set m := k.toNat
  have hm : 1 ≤ m := by omega
  have hkm : k = (m : ℤ) := by omega
  have hcomb := (hasSum_nat_div_mul_pow hm hz).add (hasSum_geometric_of_norm_lt_one hz)
  have hpt : (fun n : ℕ ↦ ((n / m : ℕ) : 𝕜) * z ^ n + z ^ n) =
      fun n : ℕ ↦ (⌈((n : ℝ) + 1) / (k : ℝ)⌉ : 𝕜) * z ^ n := by
    ext n
    have hfc := floor_div_eq_ceil_add_one_div_sub_one hk (n : ℤ)
    have hfl_nat : ⌊((n : ℤ) : ℝ) / (k : ℝ)⌋ = ((n / m : ℕ) : ℤ) := by
      rw [hkm, Int.cast_natCast, Int.cast_natCast]; exact floor_nat_div_nat n m
    rw [Int.cast_natCast] at hfc hfl_nat
    rw [show ⌈((n : ℝ) + 1) / (k : ℝ)⌉ = ((n / m : ℕ) : ℤ) + 1 by omega, Int.cast_add,
      Int.cast_natCast, Int.cast_one]; ring
  rw [hpt] at hcomb
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzm_lt : ‖z ^ m‖ < 1 := norm_pow_lt_one hm hz
  have hzm1 : 1 - z ^ m ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hzm_lt
  have hrhs : z ^ m / ((1 - z) * (1 - z ^ m)) + (1 - z)⁻¹ = 1 / ((1 - z) * (1 - z ^ k)) := by
    rw [hkm, zpow_natCast]; field_simp; ring
  rwa [hrhs] at hcomb

/-- Positive-divisor ceiling power series `∑' n, ⌈(n + 1) / k⌉ z^n = 1 / ((1 - z)(1 - z^k))`
for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_ceil_add_one_div_mul_pow_of_pos {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (⌈((n : ℝ) + 1) / (k : ℝ)⌉ : 𝕜) * z ^ n = 1 / ((1 - z) * (1 - z ^ k)) :=
  (hasSum_ceil_add_one_div_mul_pow_of_pos hk hz).tsum_eq

/-- Negative-divisor ceiling power series `∑_{n = 0}^∞ ⌈n / k⌉ z^n = 1 / ((1 - z)(1 - z^k))` for
`k ≤ -1`, `‖z‖ < 1`, and `z ≠ 0` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_ceil_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : k ≤ -1) {z : 𝕜}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (⌈(n : ℝ) / (k : ℝ)⌉ : 𝕜) * z ^ n) (1 / ((1 - z) * (1 - z ^ k))) := by
  have hcomb := (hasSum_floor_add_one_div_mul_pow_of_neg (by omega : k < 0) hz hz0).add
    (hasSum_geometric_of_norm_lt_one hz)
  have hpt : (fun n : ℕ ↦ (⌊((n : ℝ) + 1) / (k : ℝ)⌋ : 𝕜) * z ^ n + z ^ n) =
      fun n : ℕ ↦ (⌈(n : ℝ) / (k : ℝ)⌉ : 𝕜) * z ^ n := by
    ext n
    have hfc := floor_add_one_div_eq_ceil_div_sub_one hk (n : ℤ)
    rw [Int.cast_natCast] at hfc
    rw [show ⌈(n : ℝ) / (k : ℝ)⌉ = ⌊((n : ℝ) + 1) / (k : ℝ)⌋ + 1 by omega, Int.cast_add,
      Int.cast_one]; ring
  rw [hpt] at hcomb
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzk1 : 1 - z ^ k ≠ 0 := by
    set m := (-k).toNat
    have hzm_lt : ‖z ^ m‖ < 1 := norm_pow_lt_one (by omega) hz
    have hzm1 : 1 - z ^ m ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hzm_lt
    rw [show k = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
    exact fun h1 ↦ hzm1 (by rw [inv_eq_one.mp (sub_eq_zero.mp h1).symm, sub_self])
  have hrhs : z ^ k / ((1 - z) * (1 - z ^ k)) + (1 - z)⁻¹ = 1 / ((1 - z) * (1 - z ^ k)) := by
    field_simp; ring
  rwa [hrhs] at hcomb

/-- Negative-divisor ceiling power series `∑' n, ⌈n / k⌉ z^n = 1 / ((1 - z)(1 - z^k))` for
`k ≤ -1`, `‖z‖ < 1`, and `z ≠ 0` over `[RCLike 𝕜]`. -/
theorem tsum_ceil_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ} (hk : k ≤ -1) {z : 𝕜}
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∑' n : ℕ, (⌈(n : ℝ) / (k : ℝ)⌉ : 𝕜) * z ^ n = 1 / ((1 - z) * (1 - z ^ k)) :=
  (hasSum_ceil_div_mul_pow_of_neg hk hz hz0).tsum_eq

/-- Alternating positive-divisor ceiling power series for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`
(`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_ceil_add_one_div_mul_pow_of_pos {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (⌈((n : ℝ) + 1) / (k : ℝ)⌉ : 𝕜) * z ^ n)
      (1 / ((1 + z) * (1 - (-1 : 𝕜) ^ k * z ^ k))) := by
  have h := hasSum_ceil_add_one_div_mul_pow_of_pos hk (by simpa using hz : ‖-z‖ < 1)
  rw [show (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
    sub_neg_eq_add] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- Alternating positive-divisor ceiling power series for `1 ≤ k` and `‖z‖ < 1` over
`[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_ceil_add_one_div_mul_pow_of_pos {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : 1 ≤ k) {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : 𝕜) ^ n * (⌈((n : ℝ) + 1) / (k : ℝ)⌉ : 𝕜) * z ^ n =
      1 / ((1 + z) * (1 - (-1 : 𝕜) ^ k * z ^ k)) :=
  (hasSum_neg_one_pow_mul_ceil_add_one_div_mul_pow_of_pos hk hz).tsum_eq

/-- Alternating negative-divisor ceiling power series for `k ≤ -1`, `‖z‖ < 1`, and `z ≠ 0` over
`[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_ceil_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : k ≤ -1) {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (⌈(n : ℝ) / (k : ℝ)⌉ : 𝕜) * z ^ n)
      (1 / ((1 + z) * (1 - (-1 : 𝕜) ^ k * z ^ k))) := by
  have h := hasSum_ceil_div_mul_pow_of_neg hk (by simpa using hz : ‖-z‖ < 1)
    (neg_ne_zero.mpr hz0)
  rw [show (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
    sub_neg_eq_add] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- Alternating negative-divisor ceiling power series for `k ≤ -1`, `‖z‖ < 1`, and `z ≠ 0` over
`[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_ceil_div_mul_pow_of_neg {𝕜 : Type*} [RCLike 𝕜] {k : ℤ}
    (hk : k ≤ -1) {z : 𝕜} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∑' n : ℕ, (-1 : 𝕜) ^ n * (⌈(n : ℝ) / (k : ℝ)⌉ : 𝕜) * z ^ n =
      1 / ((1 + z) * (1 - (-1 : 𝕜) ^ k * z ^ k)) :=
  (hasSum_neg_one_pow_mul_ceil_div_mul_pow_of_neg hk hz hz0).tsum_eq

/-- Binomial-weighted floor power series `∑_{n = 0}^∞ ⌊n / 2⌋ binom(n, m) z^{n - m}` on `‖z‖ < 1`
over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_div_two_mul_choose_mul_zpow {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n / 2 : ℕ) : 𝕜) * (n.choose m : 𝕜) * z ^ ((n : ℤ) - (m : ℤ)))
      (-3 / (4 * (1 - z) ^ (m + 1)) + (-1 : 𝕜) ^ m / (4 * (1 + z) ^ (m + 1)) +
        ((m : 𝕜) + 1) / (2 * (1 - z) ^ (m + 2))) := by
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun i hi ↦ by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero, zero_mul],
    sub_zero]
  have hcomb := (((hasSum_choose_mul_geometric_of_norm_lt_one m hz).mul_left (-3 / 4 : 𝕜)).add
    ((hasSum_choose_mul_geometric_of_norm_lt_one m (r := -z) (by simpa using hz)).mul_left
      ((-1 : 𝕜) ^ m / 4))).add
    ((hasSum_choose_mul_geometric_of_norm_lt_one (m + 1) hz).mul_left (((m : 𝕜) + 1) / 2))
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzp1 : 1 + z ≠ 0 := fun h0 ↦ by simp [eq_neg_of_add_eq_zero_right h0] at hz
  have hrhs : (-3 / 4 : 𝕜) * (1 / (1 - z) ^ (m + 1)) +
      ((-1 : 𝕜) ^ m / 4) * (1 / (1 - -z) ^ (m + 1)) +
        (((m : 𝕜) + 1) / 2) * (1 / (1 - z) ^ (m + 1 + 1)) =
      -3 / (4 * (1 - z) ^ (m + 1)) + (-1 : 𝕜) ^ m / (4 * (1 + z) ^ (m + 1)) +
        ((m : 𝕜) + 1) / (2 * (1 - z) ^ (m + 2)) := by rw [sub_neg_eq_add]; field_simp
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hfl := four_mul_div_two_cast (R := 𝕜) (k + m)
  have hch : (((k + m + 1 : ℕ) : 𝕜)) * ((k + m).choose m : 𝕜) =
      ((k + m + 1).choose (m + 1) : 𝕜) * (((m + 1 : ℕ) : 𝕜)) := by
    simpa only [Nat.cast_mul] using
      congrArg (Nat.cast (R := 𝕜)) (Nat.add_one_mul_choose_eq (k + m) m)
  rw [pow_add (-1 : 𝕜) k m, show ((k + m : ℕ) : 𝕜) = (k : 𝕜) + (m : 𝕜) by push_cast; ring] at hfl
  rw [show ((k + m + 1 : ℕ) : 𝕜) = (k : 𝕜) + (m : 𝕜) + 1 by push_cast; ring,
    show ((m + 1 : ℕ) : 𝕜) = (m : 𝕜) + 1 by push_cast; ring] at hch
  rw [show z ^ (((k + m : ℕ) : ℤ) - (m : ℤ)) = z ^ k by
      rw [Nat.cast_add, add_sub_cancel_right, zpow_natCast],
    show (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k by rw [neg_eq_neg_one_mul, mul_pow],
    show k + (m + 1) = k + m + 1 by omega]
  linear_combination (1 / 4 : 𝕜) * ((k + m).choose m : 𝕜) * z ^ k * hfl +
    (1 / 2 : 𝕜) * z ^ k * hch

/-- Binomial-weighted floor power series `∑' n, ⌊n / 2⌋ binom(n, m) z^{n - m}` on `‖z‖ < 1` over
`[RCLike 𝕜]`. -/
theorem tsum_div_two_mul_choose_mul_zpow {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, ((n / 2 : ℕ) : 𝕜) * (n.choose m : 𝕜) * z ^ ((n : ℤ) - (m : ℤ)) =
      -3 / (4 * (1 - z) ^ (m + 1)) + (-1 : 𝕜) ^ m / (4 * (1 + z) ^ (m + 1)) +
        ((m : 𝕜) + 1) / (2 * (1 - z) ^ (m + 2)) :=
  (hasSum_div_two_mul_choose_mul_zpow m hz).tsum_eq

/-- Alternating binomial-weighted floor power series
`∑_{n = 0}^∞ (-1)^{n + 1} ⌊n / 2⌋ binom(n, m) z^{n - m}` on `‖z‖ < 1` over `[RCLike 𝕜]`
(`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (-1 : 𝕜) ^ (n + 1) * ((n / 2 : ℕ) : 𝕜) * (n.choose m : 𝕜) * z ^ ((n : ℤ) - (m : ℤ)))
      ((-1 : 𝕜) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
        (-1 : 𝕜) ^ m * ((m : 𝕜) + 1) / (2 * (1 + z) ^ (m + 2))) := by
  have h := (hasSum_div_two_mul_choose_mul_zpow m (z := -z) (by simpa using hz)).mul_left
    (-((-1 : 𝕜) ^ m))
  have hm_sq : (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrhs : -((-1 : 𝕜) ^ m) * (-3 / (4 * (1 - -z) ^ (m + 1)) +
      (-1 : 𝕜) ^ m / (4 * (1 + -z) ^ (m + 1)) +
        ((m : 𝕜) + 1) / (2 * (1 - -z) ^ (m + 2))) =
      (-1 : 𝕜) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
        (-1 : 𝕜) ^ m * ((m : 𝕜) + 1) / (2 * (1 + z) ^ (m + 2)) := by
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    linear_combination -(1 / (4 * (1 - z) ^ (m + 1))) * hm_sq
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rcases lt_or_ge n m with hlt | hge
  · simp [Nat.choose_eq_zero_of_lt hlt]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hzk : ∀ w : 𝕜, w ^ (((m + k : ℕ) : ℤ) - (m : ℤ)) = w ^ k := fun w ↦ by
      rw [Nat.cast_add, add_sub_cancel_left, zpow_natCast]
    rw [hzk (-z), hzk z, neg_eq_neg_one_mul z, mul_pow, pow_add (-1 : 𝕜) (m + k) 1,
      pow_add (-1 : 𝕜) m k, pow_one]; ring

/-- Alternating binomial-weighted floor power series
`∑' n, (-1)^{n + 1} ⌊n / 2⌋ binom(n, m) z^{n - m}` on `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_div_two_mul_choose_mul_zpow {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ,
        (-1 : 𝕜) ^ (n + 1) * ((n / 2 : ℕ) : 𝕜) * (n.choose m : 𝕜) * z ^ ((n : ℤ) - (m : ℤ)) =
      (-1 : 𝕜) ^ m * 3 / (4 * (1 + z) ^ (m + 1)) - 1 / (4 * (1 - z) ^ (m + 1)) -
        (-1 : 𝕜) ^ m * ((m : 𝕜) + 1) / (2 * (1 + z) ^ (m + 2)) :=
  (hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow m hz).tsum_eq

/-- Squared-floor power series `∑_{n = 0}^∞ ⌊n / k⌋^2 z^n = z^k (1 + z^k) / ((1 - z)(1 - z^k)^2)`
for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (((n / k : ℕ) : 𝕜) ^ 2) * z ^ n)
      (z ^ k * (1 + z ^ k) / ((1 - z) * (1 - z ^ k) ^ 2)) := by
  have hzk : ‖z ^ k‖ < 1 := norm_pow_lt_one hk hz
  have hzk1 : 1 - z ^ k ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hzk
  have hbase : HasSum (fun n : ℕ ↦ ((n : 𝕜) ^ 2) * (z ^ k) ^ n)
      (z ^ k * (1 + z ^ k) / (1 - z ^ k) ^ 3) := by
    have hadd := (hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 hzk).add
      (hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hzk)
    have hrhs : (Nat.factorial 2 : 𝕜) * (z ^ k) ^ 2 / (1 - z ^ k) ^ (2 + 1) +
        (Nat.factorial 1 : 𝕜) * (z ^ k) ^ 1 / (1 - z ^ k) ^ (1 + 1) =
        z ^ k * (1 + z ^ k) / (1 - z ^ k) ^ 3 := by
      simp only [Nat.factorial]; push_cast; field_simp; ring
    rw [hrhs] at hadd
    refine hadd.congr_fun fun n ↦ ?_
    have hdesc : n.descFactorial 2 + n.descFactorial 1 = n ^ 2 := by
      rcases n with _ | m <;> simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [← add_mul, show (n.descFactorial 2 : 𝕜) + (n.descFactorial 1 : 𝕜) = (n : 𝕜) ^ 2 by
      exact_mod_cast hdesc]
  have h := hasSum_div_mul_pow hk hz hbase
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hrhs2 : (1 - z ^ k) / (1 - z) * (z ^ k * (1 + z ^ k) / (1 - z ^ k) ^ 3) =
      z ^ k * (1 + z ^ k) / ((1 - z) * (1 - z ^ k) ^ 2) := by field_simp
  rwa [hrhs2] at h

/-- Squared-floor power series `∑' n, ⌊n / k⌋^2 z^n = z^k (1 + z^k) / ((1 - z)(1 - z^k)^2)` for
`1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (((n / k : ℕ) : 𝕜) ^ 2) * z ^ n =
      z ^ k * (1 + z ^ k) / ((1 - z) * (1 - z ^ k) ^ 2) :=
  (hasSum_nat_div_sq_mul_pow hk hz).tsum_eq

/-- Alternating squared-floor power series for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`
(`HasSum` form). -/
theorem hasSum_neg_one_pow_mul_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (((n / k : ℕ) : 𝕜) ^ 2) * z ^ n)
      ((-1 : 𝕜) ^ k * z ^ k * (1 + (-1 : 𝕜) ^ k * z ^ k) /
        ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) ^ 2)) := by
  have h := hasSum_nat_div_sq_mul_pow hk (by simpa using hz : ‖-z‖ < 1)
  have hpow : (-z) ^ k = (-1 : 𝕜) ^ k * z ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hrhs : (-z) ^ k * (1 + (-z) ^ k) / ((1 - -z) * (1 - (-z) ^ k) ^ 2) =
      (-1 : 𝕜) ^ k * z ^ k * (1 + (-1 : 𝕜) ^ k * z ^ k) /
        ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) ^ 2) := by
    rw [hpow, pow_succ, sub_neg_eq_add]; congr 2; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul z, mul_pow]; ring

/-- Alternating squared-floor power series for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_mul_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k)
    {z : 𝕜} (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : 𝕜) ^ n * (((n / k : ℕ) : 𝕜) ^ 2) * z ^ n =
      (-1 : 𝕜) ^ k * z ^ k * (1 + (-1 : 𝕜) ^ k * z ^ k) /
        ((1 + z) * (1 + (-1 : 𝕜) ^ (k + 1) * z ^ k) ^ 2) :=
  (hasSum_neg_one_pow_mul_nat_div_sq_mul_pow hk hz).tsum_eq

/-- Sign-block power series `∑_{n = 0}^∞ (-1)^{⌊n / k⌋} z^n = (1 - z^k) / ((1 - z)(1 + z^k))`
for `1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]` (`HasSum` form). -/
theorem hasSum_neg_one_pow_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ (n / k) * z ^ n) ((1 - z ^ k) / ((1 - z) * (1 + z ^ k))) := by
  have hzk : ‖-(z ^ k)‖ < 1 := by simpa using norm_pow_lt_one hk hz
  have hbase : HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * (z ^ k) ^ n) ((1 + z ^ k)⁻¹) := by
    have hg := hasSum_geometric_of_norm_lt_one hzk
    rw [sub_neg_eq_add] at hg
    exact hg.congr_fun fun n ↦ by rw [neg_eq_neg_one_mul (z ^ k), mul_pow]
  have h := hasSum_div_mul_pow hk hz hbase
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hz
  have hzkp1 : 1 + z ^ k ≠ 0 := fun h0 ↦ by
    have : -(z ^ k) = 1 := by rw [eq_neg_of_add_eq_zero_right h0, neg_neg]
    simp [this] at hzk
  have hrhs : (1 - z ^ k) / (1 - z) * (1 + z ^ k)⁻¹ =
      (1 - z ^ k) / ((1 - z) * (1 + z ^ k)) := by field_simp
  rwa [hrhs] at h

/-- Sign-block power series `∑' n, (-1)^{⌊n / k⌋} z^n = (1 - z^k) / ((1 - z)(1 + z^k))` for
`1 ≤ k` and `‖z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_neg_one_pow_div_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} (hk : 1 ≤ k) {z : 𝕜}
    (hz : ‖z‖ < 1) :
    ∑' n : ℕ, (-1 : 𝕜) ^ (n / k) * z ^ n = ((1 - z ^ k) / ((1 - z) * (1 + z ^ k))) :=
  (hasSum_neg_one_pow_div_mul_pow hk hz).tsum_eq

end GeneratingFunctions

/-! ### Frontczak's gibonacci, Fibonacci, and Lucas floor series -/

section FrontczakSeries

private theorem hasSum_div_two_add_one_mul_golden_div_two_pow {r : ℝ} (hr_lt : |r / 2| < 1)
    (hsq : r ^ 2 = r + 1) :
    HasSum (fun n : ℕ ↦ ((((n + 1) / 2 : ℕ) : ℝ) + 1) * (r / 2) ^ (n + 1))
      ((32 * r + 19) / 5) := by
  have hr2_eq : (r / 2) ^ 2 = (r + 1) / 4 := by linear_combination hsq / 4
  have h1_r2 : 1 - (r / 2) ^ 2 = (3 - r) / 4 := by rw [hr2_eq]; ring
  have h3r : 3 - r ≠ 0 := by
    intro h0
    have : r = 3 := by linarith
    rw [this] at hr_lt
    norm_num at hr_lt
  have hrel : r ^ 2 - r - 1 = 0 := by linarith
  have hdiv : HasSum (fun n : ℕ ↦ ((n + 1) / 2 : ℕ) * (r / 2) ^ (n + 1))
      ((r / 2) ^ 2 / ((1 - r / 2) * (1 - (r / 2) ^ 2))) := by
    have h0 := hasSum_nat_div_mul_pow (𝕜 := ℝ) (k := 2) (by omega)
      (by rwa [Real.norm_eq_abs])
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one] using h0
  have hgeom : HasSum (fun n : ℕ ↦ (r / 2) ^ (n + 1)) ((1 - r / 2)⁻¹ - 1) := by
    have h0 := hasSum_geometric_of_abs_lt_one hr_lt
    rw [← hasSum_nat_add_iff' 1] at h0
    simpa [Finset.sum_range_one] using h0
  have hcomb := hdiv.add hgeom
  have h2r : 2 - r ≠ 0 := by
    intro h0
    have : r = 2 := by linarith
    rw [this] at hr_lt
    norm_num at hr_lt
  have hrhs : (r / 2) ^ 2 / ((1 - r / 2) * (1 - (r / 2) ^ 2)) + ((1 - r / 2)⁻¹ - 1) =
      (32 * r + 19) / 5 := by
    rw [h1_r2, hr2_eq, show 1 - r / 2 = (2 - r) / 2 by ring]
    field_simp
    linear_combination (-32 * r + 104) * hrel
  rw [hrhs] at hcomb
  exact hcomb.congr_fun fun n ↦ by ring

private theorem fib_term_linear (x y c d : ℝ) (hinv1 : x * (-y) = 1) (hinv2 : y * (-x) = 1)
    (n : ℕ) :
    (-y / c) * (d * x ^ (n + 1) / 2 ^ (n + 1)) - (-x / c) * (d * y ^ (n + 1) / 2 ^ (n + 1)) =
      d * ((x ^ n - y ^ n) / c) / 2 ^ (n + 1) := by
  have hx : (-y) * x ^ (n + 1) = x ^ n := by
    rw [pow_succ', ← mul_assoc, mul_comm (-y) x, hinv1, one_mul]
  have hy : (-x) * y ^ (n + 1) = y ^ n := by
    rw [pow_succ', ← mul_assoc, mul_comm (-x) y, hinv2, one_mul]
  calc
    (-y / c) * (d * x ^ (n + 1) / 2 ^ (n + 1)) - (-x / c) * (d * y ^ (n + 1) / 2 ^ (n + 1))
      = d * (((-y) * x ^ (n + 1) - (-x) * y ^ (n + 1)) / c) / 2 ^ (n + 1) := by ring
    _ = d * ((x ^ n - y ^ n) / c) / 2 ^ (n + 1) := by rw [hx, hy]

private theorem fib_succ_term_linear (x y c d : ℝ) (n : ℕ) :
    (1 / c) * (d * x ^ (n + 1) / 2 ^ (n + 1)) - (1 / c) * (d * y ^ (n + 1) / 2 ^ (n + 1)) =
      d * ((x ^ (n + 1) - y ^ (n + 1)) / c) / 2 ^ (n + 1) := by
  ring

/-- Frontczak's gibonacci floor series (`HasSum` form):
`∑_{n = 0}^∞ (⌊n / 2⌋ + 1) G_n / 2^n = 8 * (3 * a + 4 * b) / 5`. -/
theorem hasSum_div_two_add_one_mul_gibonacci_div_two_pow (a b : ℝ) :
    HasSum (fun n : ℕ ↦ ((((n / 2 : ℕ) : ℝ) + 1) * gibonacci a b n / (2 : ℝ) ^ n))
      (8 * (3 * a + 4 * b) / 5) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.zero_div, Nat.cast_zero, zero_add, gibonacci_zero,
    one_mul, pow_zero, div_one]
  have hphi_lt : |φ / 2| < 1 := by
    rw [abs_of_pos (by linarith [Real.goldenRatio_pos])]; linarith [Real.goldenRatio_lt_two]
  have hpsi_lt : |ψ / 2| < 1 := by
    rw [abs_lt]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
  have hf_phi := hasSum_div_two_add_one_mul_golden_div_two_pow hphi_lt Real.goldenRatio_sq
  have hf_psi := hasSum_div_two_add_one_mul_golden_div_two_pow hpsi_lt Real.goldenConj_sq
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hdiff : φ - ψ = √5 := Real.goldenRatio_sub_goldenConj
  have hprod : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
  have hfib1 : HasSum (fun n : ℕ ↦ ((((n + 1) / 2 : ℕ) : ℝ) + 1) *
      (Nat.fib (n + 1) : ℝ) / (2 : ℝ) ^ (n + 1)) (32 / 5 : ℝ) := by
    have hlin := (hf_phi.mul_left (1 / √5)).sub (hf_psi.mul_left (1 / √5))
    have hr : 1 / √5 * ((32 * φ + 19) / 5) - 1 / √5 * ((32 * ψ + 19) / 5) = 32 / 5 := by
      field_simp; linear_combination 32 * hdiff
    rw [hr] at hlin
    refine hlin.congr_fun fun n ↦ ?_
    rw [Real.coe_fib_eq (n + 1)]
    have h := (fib_succ_term_linear φ ψ √5 ((((n + 1) / 2 : ℕ) : ℝ) + 1) n).symm
    rw [div_pow φ 2 (n + 1), div_pow ψ 2 (n + 1)]
    convert h using 2 <;> ring
  have hfib0 : HasSum (fun n : ℕ ↦ ((((n + 1) / 2 : ℕ) : ℝ) + 1) *
      (Nat.fib n : ℝ) / (2 : ℝ) ^ (n + 1)) (19 / 5 : ℝ) := by
    have hlin := (hf_phi.mul_left (-ψ / √5)).sub (hf_psi.mul_left (-φ / √5))
    have hr : -ψ / √5 * ((32 * φ + 19) / 5) - -φ / √5 * ((32 * ψ + 19) / 5) = 19 / 5 := by
      field_simp; linear_combination 19 * hdiff
    rw [hr] at hlin
    refine hlin.congr_fun fun n ↦ ?_
    rw [Real.coe_fib_eq n]
    have h := (fib_term_linear φ ψ √5 ((((n + 1) / 2 : ℕ) : ℝ) + 1)
      (by linarith [hprod]) (by linarith [hprod]) n).symm
    rw [div_pow φ 2 (n + 1), div_pow ψ 2 (n + 1)]
    convert h using 2 <;> ring
  have hcomb := (hfib0.mul_left a).add (hfib1.mul_left b)
  have hrhs : a * (19 / 5) + b * (32 / 5) = 8 * (3 * a + 4 * b) / 5 - a := by ring
  rw [hrhs] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [gibonacci_succ_eq a b n]; ring

/-- Frontczak's gibonacci floor series (`tsum` form):
`∑' n, (⌊n / 2⌋ + 1) G_n / 2^n = 8 * (3 * a + 4 * b) / 5`. -/
theorem tsum_div_two_add_one_mul_gibonacci_div_two_pow (a b : ℝ) :
    ∑' n : ℕ, ((((n / 2 : ℕ) : ℝ) + 1) * gibonacci a b n / (2 : ℝ) ^ n) =
      8 * (3 * a + 4 * b) / 5 :=
  (hasSum_div_two_add_one_mul_gibonacci_div_two_pow a b).tsum_eq

/-- Frontczak's Fibonacci floor series `∑_{n = 0}^∞ (⌊n / 2⌋ + 1) F_n / 2^n = 32 / 5`
(`HasSum` form). -/
theorem hasSum_div_two_add_one_mul_fib_div_two_pow :
    HasSum (fun n : ℕ ↦ ((((n / 2 : ℕ) : ℝ) + 1) * (Nat.fib n : ℝ) / (2 : ℝ) ^ n))
      (32 / 5 : ℝ) := by
  have h := hasSum_div_two_add_one_mul_gibonacci_div_two_pow 0 1
  norm_num at h
  refine h.congr_fun fun n ↦ ?_
  have hg : gibonacci (0 : ℝ) 1 n = (Nat.fib n : ℝ) := by
    rcases n with _ | m
    · simp
    · rw [gibonacci_succ_eq]; simp
  rw [hg]

/-- Frontczak's Fibonacci floor series `∑' n, (⌊n / 2⌋ + 1) F_n / 2^n = 32 / 5`. -/
theorem tsum_div_two_add_one_mul_fib_div_two_pow :
    ∑' n : ℕ, ((((n / 2 : ℕ) : ℝ) + 1) * (Nat.fib n : ℝ) / (2 : ℝ) ^ n) = 32 / 5 :=
  hasSum_div_two_add_one_mul_fib_div_two_pow.tsum_eq

/-- Frontczak's Lucas floor series `∑_{n = 0}^∞ (⌊n / 2⌋ + 1) L_n / 2^n = 16`
(`HasSum` form). -/
theorem hasSum_div_two_add_one_mul_lucas_div_two_pow :
    HasSum (fun n : ℕ ↦ ((((n / 2 : ℕ) : ℝ) + 1) * (Nat.lucas n : ℝ) / (2 : ℝ) ^ n)) 16 := by
  have h := hasSum_div_two_add_one_mul_gibonacci_div_two_pow 2 1
  norm_num at h
  refine h.congr_fun fun n ↦ ?_
  have hg : gibonacci (2 : ℝ) 1 n = (Nat.lucas n : ℝ) := by
    rcases n with _ | m
    · simp
    · rw [gibonacci_succ_eq]
      have h2 := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_fib_succ (m + 1))
      have hf := congrArg (Nat.cast (R := ℝ)) (Nat.fib_add_two (n := m))
      push_cast at h2 hf
      linarith
  rw [hg]

/-- Frontczak's Lucas floor series `∑' n, (⌊n / 2⌋ + 1) L_n / 2^n = 16`. -/
theorem tsum_div_two_add_one_mul_lucas_div_two_pow :
    ∑' n : ℕ, ((((n / 2 : ℕ) : ℝ) + 1) * (Nat.lucas n : ℝ) / (2 : ℝ) ^ n) = 16 :=
  hasSum_div_two_add_one_mul_lucas_div_two_pow.tsum_eq

end FrontczakSeries

end Papers.arxiv_2303_15478
