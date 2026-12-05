module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
T. M. A. Fink, "Number of ordered factorizations and recursive divisors", arXiv:2307.16691,
https://arxiv.org/abs/2307.16691. Original paper copyright (c) 2023 T. M. A. Fink, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2307_16691.Defs
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Convolution Series and Hypergeometric Form of `\kappa_0` and `K`

This module formalizes the proof of Theorem 1 and the Section 5 `K(n)` Dirichlet-convolution
series of `arXiv:2307.16691`:

1. **Iterated convolution expansion (Eq. (3), Eq. (4), and Section 5 `K(n)` series)**:
   - Exact inductive partial-sum identities for `2 ^ N * kappaZero n` and `(kappaZero n : ℝ)` in
     terms of the Piltz divisor functions `piltzTau (i + 1) n` and the remainder
     `(piltzTau N * kappaZero) n / 2 ^ N`.
   - Polynomial upper bound `piltzTau N d ≤ (N + Ω d) ^ Ω d` for `d ≠ 0` and vanishing of the
     normalized remainder as `N → ∞`.
   - Convergent infinite series `kappaZero n = ∑' i, piltzTau (i + 1) n / 2 ^ (i + 1)` and the
     Section 5 series `kalmarK n - ε(n) / 2 = ∑' i, piltzTau (i + 1) n / 2 ^ (i + 2)` over `ℝ`
     and `ℂ`.
2. **Infinite binomial series representation**:
   - Intrinsic prime-factor product series for `kappaZero n` (`n ≠ 0`) and `2 * kalmarK n`
     (`2 ≤ n`), arbitrary `Fin ω`-indexed prime-power series, and the squarefree product
     specialization `kappaZero (∏ k, p k) = ∑' i, (i + 1) ^ ω / 2 ^ (i + 1)`.
3. **Generalized hypergeometric `{}_\omega F_{\omega-1}` representation**:
   - Pochhammer-to-binomial bridge `(a + 1)_i = i! * C(a + i, a)` and evaluation of
     `Hypergeometric.generalizedCoeff` at upper parameters `α k + 1` and lower parameters `1`.
   - Closed-form `{}_\omega F_{\omega-1}` representation of `kappaZero n` and `2 * kalmarK n` over
     `ℝ` and `ℂ` (both `Fin (m + 1)`-indexed and intrinsic `n ≥ 2` forms), together with the
     `n = 1` (`ω = 0`) geometric-series check and the `ω = 1` (`n = p ^ a`) evaluation
     `{}_1 F_0(a + 1; ; 1 / 2) / 2 = 2 ^ a`.

## Main declarations

* `ArithmeticFunction.two_pow_mul_kappaZero_eq_sum_piltzTau`,
  `ArithmeticFunction.kappaZero_eq_sum_piltzTau_div_two_pow_add`,
  `ArithmeticFunction.piltzTau_le_add_cardFactors_pow`,
  `ArithmeticFunction.cast_piltzTau_le_add_cardFactors_pow`,
  `ArithmeticFunction.tendsto_piltzTau_mul_kappaZero_div_two_pow`,
  `ArithmeticFunction.hasSum_piltzTau_div_two_pow`,
  `ArithmeticFunction.kappaZero_eq_tsum_piltzTau`,
  `ArithmeticFunction.hasSum_kalmarK_sub_half_one_eq_piltzTau`,
  `ArithmeticFunction.kalmarK_eq_half_one_add_tsum_piltzTau`.
* `ArithmeticFunction.hasSum_kappaZero_primeFactors`,
  `ArithmeticFunction.kappaZero_eq_tsum_primeFactors`,
  `ArithmeticFunction.hasSum_two_mul_kalmarK_primeFactors`,
  `ArithmeticFunction.two_mul_kalmarK_eq_tsum_primeFactors`,
  `ArithmeticFunction.hasSum_kappaZero_prime_pow`,
  `ArithmeticFunction.kappaZero_eq_tsum_prime_pow`,
  `ArithmeticFunction.hasSum_two_mul_kalmarK_prime_pow`,
  `ArithmeticFunction.two_mul_kalmarK_eq_tsum_prime_pow`,
  `ArithmeticFunction.hasSum_kappaZero_prod_primes`.
* `ArithmeticFunction.ascPochhammer_eval_add_one_nat`,
  `ArithmeticFunction.generalizedCoeff_add_one_one`,
  `ArithmeticFunction.hasSum_generalizedCoeff_kappaZero_prime_pow`,
  `ArithmeticFunction.kappaZero_eq_hypergeometric_prime_pow`,
  `ArithmeticFunction.two_mul_kalmarK_eq_hypergeometric_prime_pow`,
  `ArithmeticFunction.kappaZero_eq_hypergeometric_of_equiv`,
  `ArithmeticFunction.two_mul_kalmarK_eq_hypergeometric_of_equiv`,
  `ArithmeticFunction.kappaZero_eq_hypergeometric`,
  `ArithmeticFunction.two_mul_kalmarK_eq_hypergeometric`,
  `ArithmeticFunction.kappaZero_one_eq_half_tsum_two_pow`,
  `ArithmeticFunction.two_mul_kalmarK_one_ne_kappaZero_one`,
  `ArithmeticFunction.kappaZero_prime_pow_eq_hypergeometric`,
  `ArithmeticFunction.hypergeometric_one_zero_half_eq_two_pow`.

## Source correspondence

* `paper6.tex`:
  - Section 3 (Eq. (3), Eq. (4), Eq. (5)): iterated convolution partial sums,
    remainder convergence, and infinite `\tau_i` series.
  - Section 2, Theorem 1 and Section 3 (lines 205–214, 340–353): infinite binomial-product series
    and `{}_\omega F_{\omega-1}` hypergeometric form.
  - Section 5 (Eq. (8), lines 453–457, 481): `K(n)` series
    `(\varepsilon + \sum \tau_i / 2^i) / 2` and squarefree prime-product series.
-/

@[expose] public section

open Finset Filter Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Omega Topology

namespace Papers.arxiv_2307_16691

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-! ### 1. Iterated Convolution Expansion and Infinite `τ_i` Series -/

private lemma two_smul_piltzTau_mul_kappaZero (N : ℕ) :
    2 • (piltzTau N * kappaZero) = piltzTau (N + 1) + piltzTau (N + 1) * kappaZero := by
  rw [← mul_smul_comm, two_smul_kappaZero, mul_add, ← mul_assoc, piltzTau_def, piltzTau_def,
    ← _root_.pow_succ]

/-- Inductive partial-sum identity over `ℕ` for iterating `2 • κ₀ = ζ + ζ * κ₀`:
`2 ^ N * κ₀(n) = ∑_{i=0}^{N-1} 2 ^ (N - 1 - i) * τ_{i+1}(n) + (τ_N * κ₀)(n)`. -/
theorem two_pow_mul_kappaZero_eq_sum_piltzTau (N n : ℕ) :
    2 ^ N * kappaZero n =
      ∑ i ∈ Finset.range N, 2 ^ (N - 1 - i) * piltzTau (i + 1) n + (piltzTau N * kappaZero) n := by
  induction N with
  | zero => simp [piltzTau_zero]
  | succ N ih =>
    rw [_root_.pow_succ', mul_assoc, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    have hsum :
        ∑ i ∈ Finset.range N, 2 * (2 ^ (N - 1 - i) * piltzTau (i + 1) n) =
          ∑ i ∈ Finset.range N, 2 ^ (N + 1 - 1 - i) * piltzTau (i + 1) n := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hexp : N - 1 - i + 1 = N + 1 - 1 - i := by omega
      rw [← mul_assoc, ← _root_.pow_succ', hexp]
    have htail :
        2 * (piltzTau N * kappaZero) n =
          2 ^ (N + 1 - 1 - N) * piltzTau (N + 1) n + (piltzTau (N + 1) * kappaZero) n := by
      have hconv := DFunLike.congr_fun (two_smul_piltzTau_mul_kappaZero N) n
      simp only [smul_apply, smul_eq_mul, add_apply] at hconv
      rw [hconv, Nat.add_sub_cancel, Nat.sub_self, _root_.pow_zero, one_mul]
    rw [hsum, htail]
    ring

/-- Real-valued division form of the iterated convolution expansion:
`(κ₀(n) : ℝ) = ∑_{i=0}^{N-1} τ_{i+1}(n) / 2 ^ (i + 1) + (τ_N * κ₀)(n) / 2 ^ N`. -/
theorem kappaZero_eq_sum_piltzTau_div_two_pow_add (N n : ℕ) :
    (kappaZero n : ℝ) =
      ∑ i ∈ Finset.range N, (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 1) +
        ((piltzTau N * kappaZero) n : ℝ) / 2 ^ N := by
  have hnat :
      (2 ^ N * kappaZero n : ℝ) =
        ((∑ i ∈ Finset.range N, 2 ^ (N - 1 - i) * piltzTau (i + 1) n +
          (piltzTau N * kappaZero) n : ℕ) : ℝ) := by
    exact_mod_cast two_pow_mul_kappaZero_eq_sum_piltzTau N n
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  calc
    (kappaZero n : ℝ) = ((2 : ℝ) ^ N * (kappaZero n : ℝ)) / (2 : ℝ) ^ N := by
      rw [mul_div_cancel_left₀ _ h2N]
    _ = ((∑ i ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - i) * (piltzTau (i + 1) n : ℝ)) +
          ((piltzTau N * kappaZero) n : ℝ)) / (2 : ℝ) ^ N := by
      push_cast at hnat ⊢
      exact congrArg (· / (2 : ℝ) ^ N) hnat
    _ = (∑ i ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - i) * (piltzTau (i + 1) n : ℝ) / (2 : ℝ) ^ N) +
          ((piltzTau N * kappaZero) n : ℝ) / (2 : ℝ) ^ N := by
      rw [add_div, Finset.sum_div]
    _ = ∑ i ∈ Finset.range N, (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 1) +
          ((piltzTau N * kappaZero) n : ℝ) / 2 ^ N := by
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiN : i < N := Finset.mem_range.mp hi
      have hexp : (N - 1 - i) + (i + 1) = N := by omega
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1 - i) * (2 : ℝ) ^ (i + 1) := by
        rw [← pow_add, hexp]
      have h2i : (2 : ℝ) ^ (N - 1 - i) ≠ 0 := by positivity
      rw [hpow, mul_div_mul_left _ _ h2i]

/-- Polynomial upper bound `τ_N(d) ≤ (N + Ω(d)) ^ Ω(d)` for every `N : ℕ` and `d ≠ 0`. -/
theorem piltzTau_le_add_cardFactors_pow (N : ℕ) {d : ℕ} (hd : d ≠ 0) :
    piltzTau N d ≤ (N + Ω d) ^ Ω d := by
  have hOm : Ω d = ∑ p ∈ d.primeFactors, d.factorization p := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [piltzTau_apply_eq_prod_primeFactors N hd, hOm, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hle_Om : d.factorization p ≤ ∑ q ∈ d.primeFactors, d.factorization q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  have hbase : d.factorization p + N - 1 ≤ N + ∑ q ∈ d.primeFactors, d.factorization q := by
    omega
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hbase _)

/-- Real-valued polynomial upper bound `(τ_N(d) : ℝ) ≤ ((N + Ω(d) : ℕ) : ℝ) ^ Ω(d)` for
`d ≠ 0`. -/
theorem cast_piltzTau_le_add_cardFactors_pow (N : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (piltzTau N d : ℝ) ≤ ((N + Ω d : ℕ) : ℝ) ^ Ω d := by
  exact_mod_cast piltzTau_le_add_cardFactors_pow N hd

private lemma pow_add_le_pow_add {N a b : ℕ} (hab : a ≤ b) : (N + a) ^ a ≤ (N + b) ^ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simpa using Nat.one_le_pow b (N + b) (by omega)
  · exact (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) hab)

/-- The normalized remainder `(τ_N * κ₀)(n) / 2 ^ N` tends to `0` as `N → ∞`. -/
theorem tendsto_piltzTau_mul_kappaZero_div_two_pow (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ((piltzTau N * kappaZero) n : ℝ) / 2 ^ N) atTop (𝓝 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hbound :
        ∀ N : ℕ,
          (piltzTau N * kappaZero) n ≤
            (∑ x ∈ n.divisorsAntidiagonal, kappaZero x.2) * (N + Ω n) ^ Ω n := by
      intro N
      rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hn)
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn)
      have hOm : Ω x.1 ≤ Ω n := by
        have hsum : Ω n = Ω x.1 + Ω x.2 := by rw [← hmul, cardFactors_mul hx1 hx2]
        omega
      have hle : piltzTau N x.1 ≤ (N + Ω n) ^ Ω n :=
        (piltzTau_le_add_cardFactors_pow N hx1).trans (pow_add_le_pow_add hOm)
      simpa [mul_comm] using Nat.mul_le_mul_right (kappaZero x.2) hle
    let C : ℝ := ((∑ x ∈ n.divisorsAntidiagonal, kappaZero x.2 : ℕ) : ℝ)
    have hlim_base :
        Tendsto (fun M : ℕ ↦ (M : ℝ) ^ Ω n / (2 : ℝ) ^ M) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt (Ω n) (by norm_num)
    have hlim_shift :
        Tendsto
          (fun N : ℕ ↦ (C * (2 : ℝ) ^ Ω n) * (((N + Ω n : ℕ) : ℝ) ^ Ω n / (2 : ℝ) ^ (N + Ω n)))
          atTop (𝓝 0) := by
      simpa using (hlim_base.comp (tendsto_add_atTop_nat (Ω n))).const_mul (C * (2 : ℝ) ^ Ω n)
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hlim_shift
    have hleR : ((piltzTau N * kappaZero) n : ℝ) ≤ C * ((N + Ω n : ℕ) : ℝ) ^ Ω n := by
      have h := Nat.cast_le (α := ℝ).mpr (hbound N)
      simpa [C] using h
    have h2Om : (2 : ℝ) ^ Ω n ≠ 0 := by positivity
    have hid :
        (C * ((N + Ω n : ℕ) : ℝ) ^ Ω n) / (2 : ℝ) ^ N =
          (C * (2 : ℝ) ^ Ω n) * (((N + Ω n : ℕ) : ℝ) ^ Ω n / (2 : ℝ) ^ (N + Ω n)) := by
      rw [pow_add]
      field_simp [h2Om]
    exact (div_le_div_of_nonneg_right hleR (by positivity)).trans_eq hid

/-- Convergent infinite series representation of `κ₀(n)` via Piltz divisor functions:
`∑_{i=0}^\infty τ_{i+1}(n) / 2 ^ (i + 1) = κ₀(n)` over `ℝ`. -/
theorem hasSum_piltzTau_div_two_pow (n : ℕ) :
    HasSum (fun i : ℕ ↦ (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 1)) (kappaZero n : ℝ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by positivity)]
  have hpart :
      (fun N : ℕ ↦ ∑ i ∈ Finset.range N, (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 1)) =
        fun N : ℕ ↦ (kappaZero n : ℝ) - ((piltzTau N * kappaZero) n : ℝ) / 2 ^ N := by
    ext N
    linarith [kappaZero_eq_sum_piltzTau_div_two_pow_add N n]
  rw [hpart]
  simpa using tendsto_const_nhds.sub (tendsto_piltzTau_mul_kappaZero_div_two_pow n)

/-- Infinite series evaluation `(κ₀(n) : ℝ) = ∑' i, τ_{i+1}(n) / 2 ^ (i + 1)`. -/
theorem kappaZero_eq_tsum_piltzTau (n : ℕ) :
    (kappaZero n : ℝ) = ∑' i : ℕ, (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 1) :=
  (hasSum_piltzTau_div_two_pow n).tsum_eq.symm

/-- Complex `HasSum` series representation `∑_{i=0}^\infty (τ_{i+1}(n) : ℂ) / 2 ^ (i + 1) =
κ₀(n)`. -/
theorem hasSum_piltzTau_div_two_pow_complex (n : ℕ) :
    HasSum (fun i : ℕ ↦ (piltzTau (i + 1) n : ℂ) / 2 ^ (i + 1)) (kappaZero n : ℂ) := by
  simpa using Complex.hasSum_ofReal.mpr (hasSum_piltzTau_div_two_pow n)

/-- Complex infinite series evaluation `(κ₀(n) : ℂ) = ∑' i, (τ_{i+1}(n) : ℂ) / 2 ^ (i + 1)`. -/
theorem kappaZero_eq_tsum_piltzTau_complex (n : ℕ) :
    (kappaZero n : ℂ) = ∑' i : ℕ, (piltzTau (i + 1) n : ℂ) / 2 ^ (i + 1) :=
  (hasSum_piltzTau_div_two_pow_complex n).tsum_eq.symm

/-- Convergent infinite series representation for `K(n)` over `ℝ`:
`∑_{i=0}^\infty τ_{i+1}(n) / 2 ^ (i + 2) = K(n) - ε(n) / 2`. -/
theorem hasSum_kalmarK_sub_half_one_eq_piltzTau (n : ℕ) :
    HasSum (fun i : ℕ ↦ (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 2))
      ((kalmarK n : ℝ) - ((1 : ArithmeticFunction ℕ) n : ℝ) / 2) := by
  have hrel := DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero n
  simp only [smul_apply, smul_eq_mul, add_apply] at hrel
  have hr : (2 : ℝ) * (kalmarK n : ℝ) = ((1 : ArithmeticFunction ℕ) n : ℝ) + (kappaZero n : ℝ) := by
    exact_mod_cast hrel
  have hval : (kappaZero n : ℝ) / 2 = (kalmarK n : ℝ) - ((1 : ArithmeticFunction ℕ) n : ℝ) / 2 := by
    linarith
  have hsum := (hasSum_piltzTau_div_two_pow n).div_const 2
  rw [hval] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [div_div, ← _root_.pow_succ]

/-- Infinite series evaluation for `K(n)` over `ℝ`:
`(K(n) : ℝ) = ε(n) / 2 + ∑' i, τ_{i+1}(n) / 2 ^ (i + 2)`. -/
theorem kalmarK_eq_half_one_add_tsum_piltzTau (n : ℕ) :
    (kalmarK n : ℝ) =
      ((1 : ArithmeticFunction ℕ) n : ℝ) / 2 +
        ∑' i : ℕ, (piltzTau (i + 1) n : ℝ) / 2 ^ (i + 2) := by
  linarith [(hasSum_kalmarK_sub_half_one_eq_piltzTau n).tsum_eq]

/-- Complex `HasSum` series representation for `K(n)`:
`∑_{i=0}^\infty (τ_{i+1}(n) : ℂ) / 2 ^ (i + 2) = (K(n) : ℂ) - (ε(n) : ℂ) / 2`. -/
theorem hasSum_kalmarK_sub_half_one_eq_piltzTau_complex (n : ℕ) :
    HasSum (fun i : ℕ ↦ (piltzTau (i + 1) n : ℂ) / 2 ^ (i + 2))
      ((kalmarK n : ℂ) - ((1 : ArithmeticFunction ℕ) n : ℂ) / 2) := by
  simpa using Complex.hasSum_ofReal.mpr (hasSum_kalmarK_sub_half_one_eq_piltzTau n)

/-- Complex infinite series evaluation for `K(n)`:
`(K(n) : ℂ) = (ε(n) : ℂ) / 2 + ∑' i, (τ_{i+1}(n) : ℂ) / 2 ^ (i + 2)`. -/
theorem kalmarK_eq_half_one_add_tsum_piltzTau_complex (n : ℕ) :
    (kalmarK n : ℂ) =
      ((1 : ArithmeticFunction ℕ) n : ℂ) / 2 +
        ∑' i : ℕ, (piltzTau (i + 1) n : ℂ) / 2 ^ (i + 2) := by
  have h := congrArg Complex.ofReal (kalmarK_eq_half_one_add_tsum_piltzTau n)
  simpa [Complex.ofReal_tsum] using h

/-! ### 2. Infinite Binomial Series Form -/

/-- Intrinsic prime-factor infinite binomial series for `κ₀(n)` (`n ≠ 0`) over `ℝ`. -/
theorem hasSum_kappaZero_primeFactors {n : ℕ} (hn : n ≠ 0) :
    HasSum
      (fun i : ℕ ↦
        (1 / 2 : ℝ) * (1 / 2) ^ i *
          ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℝ))
      (kappaZero n : ℝ) := by
  refine (hasSum_piltzTau_div_two_pow n).congr_fun fun i ↦ ?_
  have htau :
      piltzTau (i + 1) n =
        ∏ p ∈ n.primeFactors, (n.factorization p + i).choose (n.factorization p) := by
    simpa [Nat.add_assoc] using piltzTau_apply_eq_prod_primeFactors (i + 1) hn
  have htauR :
      (piltzTau (i + 1) n : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℝ) := by
    exact_mod_cast htau
  rw [htauR, ← _root_.pow_succ', one_div, inv_pow, inv_mul_eq_div]

/-- `tsum` form of the intrinsic prime-factor binomial series for `κ₀(n)` (`n ≠ 0`) over `ℝ`. -/
theorem kappaZero_eq_tsum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℝ) =
      (1 / 2 : ℝ) *
        ∑' i : ℕ,
          (1 / 2 : ℝ) ^ i *
            ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℝ) := by
  rw [← tsum_mul_left, ← (hasSum_kappaZero_primeFactors hn).tsum_eq]
  exact tsum_congr fun i ↦ by ring

/-- Intrinsic prime-factor infinite binomial series for `2 * K(n)` (`2 ≤ n`) over `ℝ`. -/
theorem hasSum_two_mul_kalmarK_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    HasSum
      (fun i : ℕ ↦
        (1 / 2 : ℝ) * (1 / 2) ^ i *
          ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℝ))
      (2 * (kalmarK n : ℝ)) := by
  have hk : (kappaZero n : ℝ) = 2 * (kalmarK n : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  rw [← hk]
  exact hasSum_kappaZero_primeFactors (by omega : n ≠ 0)

/-- `tsum` form of the intrinsic prime-factor binomial series for `2 * K(n)` (`2 ≤ n`) over
`ℝ`. -/
theorem two_mul_kalmarK_eq_tsum_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℝ) =
      (1 / 2 : ℝ) *
        ∑' i : ℕ,
          (1 / 2 : ℝ) ^ i *
            ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℝ) := by
  have hk : (kappaZero n : ℝ) = 2 * (kalmarK n : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_tsum_primeFactors (by omega : n ≠ 0))

/-- Complex `HasSum` prime-factor binomial series for `κ₀(n)` (`n ≠ 0`). -/
theorem hasSum_kappaZero_primeFactors_complex {n : ℕ} (hn : n ≠ 0) :
    HasSum
      (fun i : ℕ ↦
        (1 / 2 : ℂ) * (1 / 2) ^ i *
          ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℂ))
      (kappaZero n : ℂ) := by
  simpa using Complex.hasSum_ofReal.mpr (hasSum_kappaZero_primeFactors hn)

/-- Complex `tsum` prime-factor binomial series for `κ₀(n)` (`n ≠ 0`). -/
theorem kappaZero_eq_tsum_primeFactors_complex {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℂ) =
      (1 / 2 : ℂ) *
        ∑' i : ℕ,
          (1 / 2 : ℂ) ^ i *
            ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℂ) := by
  have h := congrArg Complex.ofReal (kappaZero_eq_tsum_primeFactors hn)
  simpa [Complex.ofReal_tsum] using h

/-- Complex `HasSum` prime-factor binomial series for `2 * K(n)` (`2 ≤ n`). -/
theorem hasSum_two_mul_kalmarK_primeFactors_complex {n : ℕ} (hn : 2 ≤ n) :
    HasSum
      (fun i : ℕ ↦
        (1 / 2 : ℂ) * (1 / 2) ^ i *
          ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℂ))
      (2 * (kalmarK n : ℂ)) := by
  have hk : (kappaZero n : ℂ) = 2 * (kalmarK n : ℂ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  rw [← hk]
  exact hasSum_kappaZero_primeFactors_complex (by omega : n ≠ 0)

/-- Complex `tsum` prime-factor binomial series for `2 * K(n)` (`2 ≤ n`). -/
theorem two_mul_kalmarK_eq_tsum_primeFactors_complex {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℂ) =
      (1 / 2 : ℂ) *
        ∑' i : ℕ,
          (1 / 2 : ℂ) ^ i *
            ∏ p ∈ n.primeFactors, ((n.factorization p + i).choose (n.factorization p) : ℂ) := by
  have hk : (kappaZero n : ℂ) = 2 * (kalmarK n : ℂ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_tsum_primeFactors_complex (by omega : n ≠ 0))

/-- Arbitrary `Fin ω`-indexed prime-power infinite binomial series for `κ₀(∏ k, p k ^ α k)` over
`ℝ`. -/
theorem hasSum_kappaZero_prime_pow {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    HasSum
      (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℝ))
      (kappaZero (∏ k : Fin ω, p k ^ α k) : ℝ) := by
  refine (hasSum_piltzTau_div_two_pow (∏ k : Fin ω, p k ^ α k)).congr_fun fun i ↦ ?_
  have htau :
      piltzTau (i + 1) (∏ k : Fin ω, p k ^ α k) = ∏ k : Fin ω, (α k + i).choose (α k) := by
    simpa [Nat.add_assoc] using piltzTau_apply_eq_prod_of_prime_pow (i + 1) hp_inj hp
  have htauR :
      (piltzTau (i + 1) (∏ k : Fin ω, p k ^ α k) : ℝ) =
        ∏ k : Fin ω, ((α k + i).choose (α k) : ℝ) := by
    exact_mod_cast htau
  rw [htauR, ← _root_.pow_succ', one_div, inv_pow, inv_mul_eq_div]

/-- `tsum` form of the `Fin ω`-indexed prime-power binomial series for `κ₀` over `ℝ`. -/
theorem kappaZero_eq_tsum_prime_pow {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k ^ α k) : ℝ) =
      (1 / 2 : ℝ) *
        ∑' i : ℕ, (1 / 2 : ℝ) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℝ) := by
  rw [← tsum_mul_left, ← (hasSum_kappaZero_prime_pow α hp_inj hp).tsum_eq]
  exact tsum_congr fun i ↦ by ring

/-- Arbitrary `Fin ω`-indexed prime-power infinite binomial series for `2 * K(∏ k, p k ^ α k)` when
`2 ≤ ∏ k, p k ^ α k`, over `ℝ`. -/
theorem hasSum_two_mul_kalmarK_prime_pow {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    HasSum
      (fun i : ℕ ↦ (1 / 2 : ℝ) * (1 / 2) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℝ))
      (2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ)) := by
  have hk : (kappaZero (∏ k : Fin ω, p k ^ α k) : ℝ) =
      2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  rw [← hk]
  exact hasSum_kappaZero_prime_pow α hp_inj hp

/-- `tsum` form of the `Fin ω`-indexed prime-power binomial series for `2 * K` when
`2 ≤ ∏ k, p k ^ α k`, over `ℝ`. -/
theorem two_mul_kalmarK_eq_tsum_prime_pow {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ) =
      (1 / 2 : ℝ) *
        ∑' i : ℕ, (1 / 2 : ℝ) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℝ) := by
  have hk : (kappaZero (∏ k : Fin ω, p k ^ α k) : ℝ) =
      2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_tsum_prime_pow α hp_inj hp)

/-- Complex `HasSum` `Fin ω`-indexed prime-power binomial series for `κ₀`. -/
theorem hasSum_kappaZero_prime_pow_complex {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    HasSum
      (fun i : ℕ ↦ (1 / 2 : ℂ) * (1 / 2) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℂ))
      (kappaZero (∏ k : Fin ω, p k ^ α k) : ℂ) := by
  simpa using Complex.hasSum_ofReal.mpr (hasSum_kappaZero_prime_pow α hp_inj hp)

/-- Complex `tsum` `Fin ω`-indexed prime-power binomial series for `κ₀`. -/
theorem kappaZero_eq_tsum_prime_pow_complex {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k ^ α k) : ℂ) =
      (1 / 2 : ℂ) *
        ∑' i : ℕ, (1 / 2 : ℂ) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℂ) := by
  have h := congrArg Complex.ofReal (kappaZero_eq_tsum_prime_pow α hp_inj hp)
  simpa [Complex.ofReal_tsum] using h

/-- Complex `HasSum` `Fin ω`-indexed prime-power binomial series for `2 * K` when
`2 ≤ ∏ k, p k ^ α k`. -/
theorem hasSum_two_mul_kalmarK_prime_pow_complex {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    HasSum
      (fun i : ℕ ↦ (1 / 2 : ℂ) * (1 / 2) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℂ))
      (2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℂ)) := by
  have hk : (kappaZero (∏ k : Fin ω, p k ^ α k) : ℂ) =
      2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℂ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  rw [← hk]
  exact hasSum_kappaZero_prime_pow_complex α hp_inj hp

/-- Complex `tsum` `Fin ω`-indexed prime-power binomial series for `2 * K` when
`2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_kalmarK_eq_tsum_prime_pow_complex {ω : ℕ} {p : Fin ω → ℕ} (α : Fin ω → ℕ)
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℂ) =
      (1 / 2 : ℂ) *
        ∑' i : ℕ, (1 / 2 : ℂ) ^ i * ∏ k : Fin ω, ((α k + i).choose (α k) : ℂ) := by
  have hk : (kappaZero (∏ k : Fin ω, p k ^ α k) : ℂ) =
      2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℂ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_tsum_prime_pow_complex α hp_inj hp)

/-- Squarefree specialization: for `ω` distinct primes `p`,
`∑_{i=0}^\infty (i + 1) ^ ω / 2 ^ (i + 1) = κ₀(∏ k, p k)`. -/
theorem hasSum_kappaZero_prod_primes {ω : ℕ} {p : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ ω / 2 ^ (i + 1))
      (kappaZero (∏ k : Fin ω, p k) : ℝ) := by
  have h := hasSum_kappaZero_prime_pow (fun _ ↦ 1) hp_inj hp
  simp only [pow_one] at h
  refine h.congr_fun fun i ↦ ?_
  have hchoose : (1 + i).choose 1 = i + 1 := by rw [Nat.choose_one_right, add_comm]
  simp only [hchoose, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← _root_.pow_succ', one_div, inv_pow, inv_mul_eq_div]

/-! ### 3. Pochhammer-to-Binomial Bridge and `{}_\omega F_{\omega-1}` Form -/

/-- Pochhammer-to-binomial identity: `(a + 1)_i = i! * C(a + i, a)` over any semiring `K`. -/
theorem ascPochhammer_eval_add_one_nat (K : Type*) [Semiring K] (a i : ℕ) :
    (ascPochhammer K i).eval ((a + 1 : ℕ) : K) = (i.factorial : K) * ((a + i).choose a : K) := by
  have hnat1 : a.factorial * (ascPochhammer ℕ i).eval (a + 1) = (a + i).factorial := by
    simpa [Nat.cast_id] using factorial_mul_ascPochhammer ℕ a i
  have hnat2 : a.factorial * (i.factorial * (a + i).choose a) = (a + i).factorial := by
    have hch := Nat.add_choose_mul_factorial_mul_factorial i a
    rw [add_comm i a] at hch
    nlinarith [hch]
  have hnat : (ascPochhammer ℕ i).eval (a + 1) = i.factorial * (a + i).choose a :=
    Nat.mul_left_cancel (Nat.factorial_pos a) (hnat1.trans hnat2.symm)
  have hcast := congrArg (Nat.cast (R := K)) hnat
  simpa using hcast

/-- Evaluation of `Hypergeometric.generalizedCoeff` at upper parameters `α k + 1` and lower
parameters `1` over any characteristic-zero field `K`. -/
theorem generalizedCoeff_add_one_one {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (α : Fin (m + 1) → ℕ) (z : K) (i : ℕ) :
    Hypergeometric.generalizedCoeff (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : K))
        (fun _ ↦ (1 : K) : Fin m → K) z i =
      z ^ i * ∏ k : Fin (m + 1), ((α k + i).choose (α k) : K) := by
  rw [Hypergeometric.generalizedCoeff_def]
  have hnum :
      (∏ k : Fin (m + 1), (ascPochhammer K i).eval ((α k + 1 : ℕ) : K)) =
        (i.factorial : K) ^ (m + 1) * ∏ k : Fin (m + 1), ((α k + i).choose (α k) : K) := by
    simp_rw [ascPochhammer_eval_add_one_nat, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hden :
      (i.factorial : K) * (∏ _ : Fin m, (ascPochhammer K i).eval (1 : K)) =
        (i.factorial : K) ^ (m + 1) := by
    simp_rw [ascPochhammer_eval_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← _root_.pow_succ']
  have hfac : (i.factorial : K) ^ (m + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
  rw [hnum, hden]
  calc
    ((i.factorial : K) ^ (m + 1) * (∏ k : Fin (m + 1), ((α k + i).choose (α k) : K)) * z ^ i) /
        (i.factorial : K) ^ (m + 1) =
      (∏ k : Fin (m + 1), ((α k + i).choose (α k) : K)) * z ^ i := by
      rw [mul_assoc, mul_div_cancel_left₀ _ hfac]
    _ = z ^ i * ∏ k : Fin (m + 1), ((α k + i).choose (α k) : K) := mul_comm _ _

/-- `HasSum` convergence of the `{}_{m+1} F_m` hypergeometric series to
`2 * κ₀(∏ k, p k ^ α k)` over `ℝ`. -/
theorem hasSum_generalizedCoeff_kappaZero_prime_pow {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    HasSum
      (Hypergeometric.generalizedCoeff (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℝ))
        (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ))
      (2 * (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℝ)) := by
  have h := (hasSum_kappaZero_prime_pow α hp_inj hp).mul_left 2
  refine h.congr_fun fun i ↦ ?_
  rw [generalizedCoeff_add_one_one]
  ring

/-- Complex `HasSum` convergence of the `{}_{m+1} F_m` hypergeometric series to
`2 * κ₀(∏ k, p k ^ α k)`. -/
theorem hasSum_generalizedCoeff_kappaZero_prime_pow_complex {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    HasSum
      (Hypergeometric.generalizedCoeff (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℂ))
        (fun _ ↦ (1 : ℂ) : Fin m → ℂ) (1 / 2 : ℂ))
      (2 * (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℂ)) := by
  have h := Complex.hasSum_ofReal.mpr (hasSum_generalizedCoeff_kappaZero_prime_pow α hp_inj hp)
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at h
  refine h.congr_fun fun i ↦ ?_
  simpa [Function.comp_def] using
    (Hypergeometric.map_generalizedCoeff Complex.ofRealHom
      (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℝ))
      (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) i).symm

/-- Generalized hypergeometric `{}_\omega F_{\omega-1}` form of `κ₀` for `Fin (m + 1)`-indexed
prime powers over `ℝ`:
`κ₀(∏ k, p k ^ α k) = (1 / 2) * {}_{m+1} F_m (α₀+1, …, α_m+1; 1, …, 1; 1/2)`. -/
theorem kappaZero_eq_hypergeometric_prime_pow {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) := by
  rw [Hypergeometric.generalized_def,
    (hasSum_generalizedCoeff_kappaZero_prime_pow α hp_inj hp).tsum_eq]
  ring

/-- Generalized hypergeometric `{}_\omega F_{\omega-1}` form for `2 * K(∏ k, p k ^ α k)` when
`2 ≤ ∏ k, p k ^ α k`, over `ℝ`. -/
theorem two_mul_kalmarK_eq_hypergeometric_prime_pow {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin (m + 1), p k ^ α k) :
    2 * (kalmarK (∏ k : Fin (m + 1), p k ^ α k) : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) := by
  have hk : (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℝ) =
      2 * (kalmarK (∏ k : Fin (m + 1), p k ^ α k) : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_hypergeometric_prime_pow α hp_inj hp)

private lemma ofReal_generalized {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ((Hypergeometric.generalized a (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) : ℝ) : ℂ) =
      Hypergeometric.generalized (fun k ↦ (a k : ℂ)) (fun _ ↦ (1 : ℂ) : Fin m → ℂ)
        (1 / 2 : ℂ) := by
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def, Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  simpa [Function.comp_def] using
    Hypergeometric.map_generalizedCoeff Complex.ofRealHom a
      (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) i

/-- Complex generalized hypergeometric `{}_\omega F_{\omega-1}` form of `κ₀` for
`Fin (m + 1)`-indexed prime powers. -/
theorem kappaZero_eq_hypergeometric_prime_pow_complex {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin (m + 1), p k ^ α k) : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin m → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (kappaZero_eq_hypergeometric_prime_pow α hp_inj hp)
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ofReal_generalized] at h
  exact h

/-- Complex generalized hypergeometric `{}_\omega F_{\omega-1}` form for `2 * K(∏ k, p k ^ α k)`
when `2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_kalmarK_eq_hypergeometric_prime_pow_complex {m : ℕ} {p : Fin (m + 1) → ℕ}
    (α : Fin (m + 1) → ℕ) (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (hn : 2 ≤ ∏ k : Fin (m + 1), p k ^ α k) :
    2 * (kalmarK (∏ k : Fin (m + 1), p k ^ α k) : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized (fun k : Fin (m + 1) ↦ ((α k + 1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin m → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (two_mul_kalmarK_eq_hypergeometric_prime_pow α hp_inj hp hn)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_one, ofReal_generalized] at h
  exact h

/-- Intrinsic `{}_\omega F_{\omega-1}` form of `κ₀(n)` for any enumeration
`e : Fin (m + 1) ≃ n.primeFactors` (`n ≠ 0`) over `ℝ`. -/
theorem kappaZero_eq_hypergeometric_of_equiv {n m : ℕ} (hn : n ≠ 0)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    (kappaZero n : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized
          (fun k : Fin (m + 1) ↦ ((n.factorization (e k).1 + 1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) := by
  let p : Fin (m + 1) → ℕ := fun k ↦ (e k).1
  let α : Fin (m + 1) → ℕ := fun k ↦ n.factorization (p k)
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hp : ∀ k, (p k).Prime := fun k ↦ Nat.prime_of_mem_primeFactors (e k).2
  have hprod : (∏ k : Fin (m + 1), p k ^ α k) = n := by
    calc
      (∏ k : Fin (m + 1), p k ^ α k) =
          ∏ q : n.primeFactors, (q : ℕ) ^ n.factorization q :=
        Fintype.prod_equiv e _ (fun q : n.primeFactors ↦ (q : ℕ) ^ n.factorization q) fun _ ↦ rfl
      _ = n := (Nat.prod_primeFactors_coe_pow_factorization hn).symm
  simpa only [hprod] using kappaZero_eq_hypergeometric_prime_pow α hp_inj hp

/-- Intrinsic `{}_\omega F_{\omega-1}` form of `2 * K(n)` for any enumeration
`e : Fin (m + 1) ≃ n.primeFactors` (`2 ≤ n`) over `ℝ`. -/
theorem two_mul_kalmarK_eq_hypergeometric_of_equiv {n m : ℕ} (hn : 2 ≤ n)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    2 * (kalmarK n : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized
          (fun k : Fin (m + 1) ↦ ((n.factorization (e k).1 + 1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin m → ℝ) (1 / 2 : ℝ) := by
  have hk : (kappaZero n : ℝ) = 2 * (kalmarK n : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_hypergeometric_of_equiv (by omega : n ≠ 0) e)

/-- Complex intrinsic `{}_\omega F_{\omega-1}` form of `κ₀(n)` for any enumeration
`e : Fin (m + 1) ≃ n.primeFactors` (`n ≠ 0`). -/
theorem kappaZero_eq_hypergeometric_of_equiv_complex {n m : ℕ} (hn : n ≠ 0)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    (kappaZero n : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized
          (fun k : Fin (m + 1) ↦ ((n.factorization (e k).1 + 1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin m → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (kappaZero_eq_hypergeometric_of_equiv hn e)
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ofReal_generalized] at h
  exact h

/-- Complex intrinsic `{}_\omega F_{\omega-1}` form of `2 * K(n)` for any enumeration
`e : Fin (m + 1) ≃ n.primeFactors` (`2 ≤ n`). -/
theorem two_mul_kalmarK_eq_hypergeometric_of_equiv_complex {n m : ℕ} (hn : 2 ≤ n)
    (e : Fin (m + 1) ≃ n.primeFactors) :
    2 * (kalmarK n : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized
          (fun k : Fin (m + 1) ↦ ((n.factorization (e k).1 + 1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin m → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (two_mul_kalmarK_eq_hypergeometric_of_equiv hn e)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_one, ofReal_generalized] at h
  exact h

/-- Canonical intrinsic `{}_\omega F_{\omega-1}` form of `κ₀(n)` (`2 ≤ n`) over `ℝ`, indexed by
`n.primeFactors.equivFin` with `ω = n.primeFactors.card`. -/
theorem kappaZero_eq_hypergeometric {n : ℕ} (hn : 2 ≤ n) :
    (kappaZero n : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized
          (fun k : Fin ((n.primeFactors.card - 1) + 1) ↦
            ((n.factorization
              (n.primeFactors.equivFin.symm
                (k.cast (Nat.sub_add_cancel
                  (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
              1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin (n.primeFactors.card - 1) → ℝ) (1 / 2 : ℝ) := by
  let hcard : (n.primeFactors.card - 1) + 1 = n.primeFactors.card :=
    Nat.sub_add_cancel (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))
  let e : Fin ((n.primeFactors.card - 1) + 1) ≃ n.primeFactors :=
    (finCongr hcard).trans n.primeFactors.equivFin.symm
  exact kappaZero_eq_hypergeometric_of_equiv (by omega : n ≠ 0) e

/-- Canonical intrinsic `{}_\omega F_{\omega-1}` form of `2 * K(n)` (`2 ≤ n`) over `ℝ`, indexed by
`n.primeFactors.equivFin` with `ω = n.primeFactors.card`. -/
theorem two_mul_kalmarK_eq_hypergeometric {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℝ) =
      (1 / 2 : ℝ) *
        Hypergeometric.generalized
          (fun k : Fin ((n.primeFactors.card - 1) + 1) ↦
            ((n.factorization
              (n.primeFactors.equivFin.symm
                (k.cast (Nat.sub_add_cancel
                  (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
              1 : ℕ) : ℝ))
          (fun _ ↦ (1 : ℝ) : Fin (n.primeFactors.card - 1) → ℝ) (1 / 2 : ℝ) := by
  have hk : (kappaZero n : ℝ) = 2 * (kalmarK n : ℝ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK hn
  exact hk.symm.trans (kappaZero_eq_hypergeometric hn)

/-- Complex canonical intrinsic `{}_\omega F_{\omega-1}` form of `κ₀(n)` (`2 ≤ n`). -/
theorem kappaZero_eq_hypergeometric_complex {n : ℕ} (hn : 2 ≤ n) :
    (kappaZero n : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized
          (fun k : Fin ((n.primeFactors.card - 1) + 1) ↦
            ((n.factorization
              (n.primeFactors.equivFin.symm
                (k.cast (Nat.sub_add_cancel
                  (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
              1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin (n.primeFactors.card - 1) → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (kappaZero_eq_hypergeometric hn)
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ofReal_generalized] at h
  exact h

/-- Complex canonical intrinsic `{}_\omega F_{\omega-1}` form of `2 * K(n)` (`2 ≤ n`). -/
theorem two_mul_kalmarK_eq_hypergeometric_complex {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℂ) =
      (1 / 2 : ℂ) *
        Hypergeometric.generalized
          (fun k : Fin ((n.primeFactors.card - 1) + 1) ↦
            ((n.factorization
              (n.primeFactors.equivFin.symm
                (k.cast (Nat.sub_add_cancel
                  (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))))).1 +
              1 : ℕ) : ℂ))
          (fun _ ↦ (1 : ℂ) : Fin (n.primeFactors.card - 1) → ℂ) (1 / 2 : ℂ) := by
  have h := congrArg Complex.ofReal (two_mul_kalmarK_eq_hypergeometric hn)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_one, ofReal_generalized] at h
  exact h

/-- Base case `n = 1` (`ω = 0`): `κ₀(1) = 1 = (1 / 2) * ∑' i, (1 / 2) ^ i`. -/
theorem kappaZero_one_eq_half_tsum_two_pow :
    (kappaZero 1 : ℝ) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
  simpa using kappaZero_eq_tsum_primeFactors one_ne_zero

/-- Boundary separation at `n = 1`: `2 * K(1) = 2 ≠ 1 = κ₀(1)`. -/
theorem two_mul_kalmarK_one_ne_kappaZero_one : 2 * kalmarK 1 ≠ kappaZero 1 := by
  rw [kalmarK_one, kappaZero_one]
  decide

/-- Prime-power `ω = 1` specialization: `κ₀(p ^ a) = (1 / 2) * {}_1 F_0(a + 1; ; 1 / 2)`. -/
theorem kappaZero_prime_pow_eq_hypergeometric {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (kappaZero (p ^ a) : ℝ) =
      (1 / 2 : ℝ) * Hypergeometric.generalized ![((a + 1 : ℕ) : ℝ)] ![] (1 / 2 : ℝ) := by
  have h := kappaZero_eq_hypergeometric_prime_pow (m := 0)
    (p := fun _ ↦ p) (fun _ ↦ a) (fun i j _ ↦ Fin.ext (by omega)) (fun _ ↦ hp)
  have hprod : (∏ _ : Fin 1, p ^ a) = p ^ a := by simp
  have hup : (fun _ : Fin 1 ↦ ((a + 1 : ℕ) : ℝ)) = ![((a + 1 : ℕ) : ℝ)] := by
    funext k
    fin_cases k
    rfl
  have hlo : (fun _ ↦ (1 : ℝ) : Fin 0 → ℝ) = ![] := Subsingleton.elim _ _
  rw [hprod, hup, hlo] at h
  exact h

/-- Exact `ω = 1` hypergeometric witness: `{}_1 F_0(a + 1; ; 1 / 2) / 2 = 2 ^ a`. -/
theorem hypergeometric_one_zero_half_eq_two_pow (a : ℕ) :
    (1 / 2 : ℝ) *
        Hypergeometric.generalized ![((a + 1 : ℕ) : ℝ)] ![] (1 / 2 : ℝ) =
      (2 : ℝ) ^ a := by
  rw [← kappaZero_prime_pow_eq_hypergeometric Nat.prime_two a, kappaZero_prime_pow Nat.prime_two]
  norm_cast

end ArithmeticFunction

end Papers.arxiv_2307_16691
