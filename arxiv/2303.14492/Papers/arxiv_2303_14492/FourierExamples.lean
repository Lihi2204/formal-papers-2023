module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2303_14492.FourierSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Papers.arxiv_2303_14492.ContinuousZero
import Papers.arxiv_2303_14492.FourierSolutions
import Papers.arxiv_2303_14492.LogSinFourier

/-!
# Examples of Periodic Fourier Solutions and Non-Solutions

This module formalizes the Section 4 examples of `arXiv:2303.14492v1` under standard Lean axioms:
the binary digit-sum series $f_1$, the odd-part series $f_2$ (including a divergence counterexample
at $n = 2, x = 0$ and the repaired convergence for $n \ge 3$), the lacunary power-of-two series
$f_3$ together with its $\mathscr{C}^{n - 1} \setminus \mathscr{C}^n$ regularity proof via
Corollary `\ref{coll1}`, and the function $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ solving
$(\mathbb{E}_{1, a})$ on $\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for all $a \ge 1$.

## Main declarations

- `Papers.arxiv_2303_14492.binaryDigitSum`, `Papers.arxiv_2303_14492.exampleFunc1`:
  $f_1(x) = \sum_{k = 1}^\infty \frac{s_2(k)}{k^n} \cos(2\pi k x)$, solving $(\mathbb{E}_{n, 2})$
  and failing $(\mathbb{E}_{n, a})$ when $a \ge 2$ is not a power of $2$ (in particular $a = 3$)
  for $n \ge 2$.
- `Papers.arxiv_2303_14492.oddPartNat`, `Papers.arxiv_2303_14492.exampleFunc2`:
  $f_2(x) = \sum_{k = 1}^\infty \frac{\mathrm{odd}(k)}{k^n} \cos(2\pi k x)$, together with the
  $n = 2, x = 0$ divergence counterexample and the repaired $n \ge 3$ theorem.
- `Papers.arxiv_2303_14492.powTwoIndicator`, `Papers.arxiv_2303_14492.exampleFunc3`,
  `Papers.arxiv_2303_14492.exampleFunc3_contDiff_sub_one`,
  `Papers.arxiv_2303_14492.exampleFunc3_not_contDiff`: $f_3$, its lacunary form, Raabe
  membership/non-membership, and $\mathscr{C}^{n - 1} \setminus \mathscr{C}^n$ regularity.
- `Papers.arxiv_2303_14492.logTwoAbsSin_satisfiesRaabeOn`: $x \mapsto \log(2\lvert\sin(\pi
  x)\rvert)$ solves $(\mathbb{E}_{1, a})$ on $\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for
  every $a \ge 1$.

## Source correspondence

- Examples (`main.tex:476-497`): `exampleFunc1`, `exampleFunc2`, `exampleFunc3`, and their Raabe
  and regularity theorems.
- Final example (`main.tex:533-539`): `logTwoAbsSin_satisfiesRaabeOn`.

## Formalization Notes

- At `main.tex:477, 483`, the paper specifies $n \ge 2$ for the examples, which suffices for $f_1$
  ($s_2(k) = O(\log k)$) and $n \ge 1$ suffices for $f_3$, whereas for $f_2$ at $n = 2$ and $x = 0$,
  the odd-indexed terms give $\mathrm{odd}(2m + 1)/(2m + 1)^2 = 1/(2m + 1)$, so the defining
  series diverges to $+\infty$ (`exampleFunc2_partialSum_two_zero_tendsto_atTop`); everywhere
  convergence requires $n \ge 3$.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2303_14492

private lemma periodic_cos_tsum (c : ℕ → ℝ) :
    Function.Periodic
      (fun x : ℝ ↦ ∑' k : ℕ, c k * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) 1 := by
  intro x
  refine tsum_congr fun k ↦ ?_
  have hcos : Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x + 1)) =
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
    rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x + 1) =
      2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x + (((k + 1 : ℕ) : ℝ)) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  rw [hcos]

private lemma satisfiesRaabe_two_of_cos_coeff {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) {u : ℕ → ℕ}
    (hf_exp : HasTrigFourierExpansionOn Set.univ f 0
      (fun k : ℕ ↦ (u k : ℝ) / (k : ℝ) ^ n) (fun _ : ℕ ↦ 0))
    (hu2 : ∀ k : ℕ, u (2 * k) = u k) :
    SatisfiesRaabe ℝ n 2 f := by
  refine (fourier_satisfiesRaabe_iff hn le_rfl hf_per hf_exp).mpr ?_
  refine ⟨fun k ↦ (u k : ℝ), fun _ ↦ 0, ?_, fun _ _ ↦ rfl, fun x ↦ ?_⟩
  · intro k _
    dsimp only
    exact_mod_cast hu2 k
  · have hg := ((hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf_exp).2.2.2.2 x (Set.mem_univ x)
    refine hg.congr fun N ↦ ?_
    rw [trigPartialSum_apply, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma not_satisfiesRaabe_of_cos_coeff {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) {u : ℕ → ℕ}
    (hf_exp : HasTrigFourierExpansionOn Set.univ f 0
      (fun k : ℕ ↦ (u k : ℝ) / (k : ℝ) ^ n) (fun _ : ℕ ↦ 0))
    (hu1 : u 1 = 1) (hua : u a ≠ 1) :
    ¬ SatisfiesRaabe ℝ n a f := by
  intro hr
  have hcoeff := (hasTrigFourierExpansionOn_satisfiesRaabe_coeff hn ha hf_per hf_exp hr).2.1 1
    le_rfl
  have ha_pow_ne : (a : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  rw [Nat.mul_one] at hcoeff
  have heq : (u a : ℝ) / (a : ℝ) ^ n = 1 / (a : ℝ) ^ n := by simpa [hu1] using hcoeff
  have hreal : (u a : ℝ) = 1 := (div_left_inj₀ ha_pow_ne).mp heq
  have hnat : u a = 1 := by exact_mod_cast hreal
  exact hua hnat

/-! ### Example 1: Sum of Binary Digits $s_2(k)$ and $f_1$ -/

/-- Sum of the binary digits $s_2(k)$ of a natural number $k$. -/
def binaryDigitSum (k : ℕ) : ℕ :=
  (Nat.digits 2 k).sum

theorem binaryDigitSum_def (k : ℕ) :
    binaryDigitSum k = (Nat.digits 2 k).sum := by
  rfl

@[simp]
theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := by
  simp [binaryDigitSum]

@[simp]
theorem binaryDigitSum_one : binaryDigitSum 1 = 1 := by
  decide

/-- For every natural number $k$, $s_2(2k) = s_2(k)$. -/
theorem binaryDigitSum_two_mul (k : ℕ) : binaryDigitSum (2 * k) = binaryDigitSum k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [binaryDigitSum_def, binaryDigitSum_def, Nat.digits_base_mul (by decide : 1 < 2) hk,
      List.sum_cons, zero_add]

private lemma binaryDigitSum_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < binaryDigitSum k := by
  have hne : Nat.digits 2 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne'
  have hlast_mem : (Nat.digits 2 k).getLast hne ∈ Nat.digits 2 k := List.getLast_mem hne
  have hlast_ne : (Nat.digits 2 k).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 hk.ne'
  have hle : (Nat.digits 2 k).getLast hne ≤ (Nat.digits 2 k).sum :=
    List.le_sum_of_mem hlast_mem
  have : 0 < (Nat.digits 2 k).getLast hne := Nat.pos_of_ne_zero hlast_ne
  rw [binaryDigitSum_def]
  omega

/-- A positive integer $k \ge 1$ has binary digit sum $s_2(k) = 1$ if and only if $k$ is a power
of $2$. -/
theorem binaryDigitSum_eq_one_iff {k : ℕ} (hk : 1 ≤ k) :
    binaryDigitSum k = 1 ↔ ∃ m : ℕ, k = 2 ^ m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
    · have hk2 : 1 ≤ k / 2 := by omega
      have hdiv_lt : k / 2 < k := Nat.div_lt_self hk (by decide)
      have hmul : k = 2 * (k / 2) := by omega
      rw [hmul, binaryDigitSum_two_mul, ih (k / 2) hdiv_lt hk2]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by rw [pow_succ', ← hm]⟩
      · rintro ⟨m, hm⟩
        cases m with
        | zero => simp at hm
        | succ m => exact ⟨m, by rw [pow_succ'] at hm; omega⟩
    · have hdig : Nat.digits 2 k = 1 :: Nat.digits 2 (k / 2) := by
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega), hodd]
      have hsum : binaryDigitSum k = 1 + binaryDigitSum (k / 2) := by
        rw [binaryDigitSum_def, hdig, List.sum_cons]
        rfl
      rw [hsum]
      constructor
      · intro h
        have hzero : binaryDigitSum (k / 2) = 0 := by omega
        have hk2_zero : k / 2 = 0 := by
          by_contra hne
          have hpos := binaryDigitSum_pos_of_pos (Nat.pos_of_ne_zero hne)
          omega
        exact ⟨0, by omega⟩
      · rintro ⟨m, hm⟩
        cases m with
        | zero => simp at hm; simp [hm]
        | succ m =>
          have : 2 ∣ k := by rw [hm, pow_succ']; exact dvd_mul_right 2 (2 ^ m)
          omega

private lemma sq_add_one_le_four_mul_pow_two : ∀ m : ℕ, (m + 1) ^ 2 ≤ 4 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | m + 3 => by
    have ih := sq_add_one_le_four_mul_pow_two (m + 2)
    have hstep : ((m + 3) + 1) ^ 2 ≤ 2 * ((m + 2) + 1) ^ 2 := by
      simp only [pow_two]
      nlinarith
    calc ((m + 3) + 1) ^ 2 ≤ 2 * ((m + 2) + 1) ^ 2 := hstep
      _ ≤ 2 * (4 * 2 ^ (m + 2)) := by gcongr
      _ = 4 * 2 ^ (m + 3) := by rw [pow_succ']; ring

private lemma binaryDigitSum_le_two_mul_sqrt (k : ℕ) :
    (binaryDigitSum k : ℝ) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hdig_le : binaryDigitSum k ≤ (Nat.digits 2 k).length := by
      have hmem : ∀ d ∈ Nat.digits 2 k, d ≤ 1 := fun d hd ↦
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by decide : 1 < 2) hd)
      have hsum : (Nat.digits 2 k).sum ≤ ((Nat.digits 2 k).map fun _ ↦ 1).sum := by
        simpa using List.sum_le_sum (l := Nat.digits 2 k) (f := id) (g := fun _ ↦ 1) hmem
      simpa [binaryDigitSum_def] using hsum
    have hlen : (Nat.digits 2 k).length = Nat.log 2 k + 1 :=
      Nat.length_digits 2 k (by decide) hk0
    have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
    have hsqN : (binaryDigitSum k) ^ 2 ≤ 4 * k := by
      calc (binaryDigitSum k) ^ 2 ≤ (Nat.log 2 k + 1) ^ 2 := by
            rw [← hlen]; exact Nat.pow_le_pow_left hdig_le 2
        _ ≤ 4 * 2 ^ Nat.log 2 k := sq_add_one_le_four_mul_pow_two (Nat.log 2 k)
        _ ≤ 4 * k := Nat.mul_le_mul_left 4 hpow
    have hsqR : ((binaryDigitSum k : ℝ)) ^ 2 ≤ (2 * (k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hr : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (k : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]
        norm_num
      rw [mul_pow, hr]
      norm_num
      exact_mod_cast hsqN
    have hrhs_nn : 0 ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    exact le_of_sq_le_sq hsqR hrhs_nn

private lemma summable_binaryDigitSum_div_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ |(binaryDigitSum (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n| + |(0 : ℝ)|) := by
  have hp : (1 : ℝ) < (n : ℝ) - 1 / 2 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum_tail : Summable (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 / 2))⁻¹) :=
    ((_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_tail
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hbd := binaryDigitSum_le_two_mul_sqrt (k + 1)
  have hdiv : (binaryDigitSum (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n ≤
      2 * (((k + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 / 2))⁻¹ := by
    rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) n, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
    calc (binaryDigitSum (k + 1) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := hbd
      _ = 2 * ((((k + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 / 2))⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (n : ℝ)) := by
          congr 1
          rw [← Real.rpow_neg hk_pos.le, ← Real.rpow_add hk_pos]
          congr 1
          ring
      _ = (2 * (((k + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 / 2))⁻¹) * ((k + 1 : ℕ) : ℝ) ^ (n : ℝ) := by
          ring
  rw [abs_zero, add_zero, abs_of_nonneg (by positivity)]
  exact hdiv

/-- Example function $f_1(x) := \sum_{k = 1}^\infty \frac{s_2(k)}{k^n} \cos(2\pi k x)$
(`main.tex:479`). -/
def exampleFunc1 (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (binaryDigitSum (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
    Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)

theorem exampleFunc1_def (n : ℕ) (x : ℝ) :
    exampleFunc1 n x = ∑' k : ℕ, (binaryDigitSum (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
  rfl

/-- $f_1$ is $1$-periodic on $\mathbb{R}$. -/
theorem exampleFunc1_periodic (n : ℕ) : Function.Periodic (exampleFunc1 n) 1 :=
  periodic_cos_tsum fun k ↦ (binaryDigitSum (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n

/-- Fourier-series expansion of $f_1$ on $\mathbb{R}$ for $n \ge 2$. -/
theorem exampleFunc1_hasTrigFourierExpansion {n : ℕ} (hn : 2 ≤ n) :
    HasTrigFourierExpansionOn Set.univ (exampleFunc1 n) 0
      (fun k : ℕ ↦ (binaryDigitSum k : ℝ) / (k : ℝ) ^ n) (fun _ : ℕ ↦ 0) := by
  refine hasTrigFourierExpansionOn_of_summable Set.univ (summable_binaryDigitSum_div_pow hn) ?_
  intro x
  simp [exampleFunc1]

/-- For every $n \ge 2$, $f_1$ solves Equation $(\mathbb{E}_{n, 2})$. -/
theorem exampleFunc1_satisfiesRaabe_two {n : ℕ} (hn : 2 ≤ n) :
    SatisfiesRaabe ℝ n 2 (exampleFunc1 n) :=
  satisfiesRaabe_two_of_cos_coeff (by omega) (exampleFunc1_periodic n)
    (exampleFunc1_hasTrigFourierExpansion hn) binaryDigitSum_two_mul

/-- For every $n \ge 2$ and every integer $a \ge 2$ that is not a power of $2$, $f_1$ does not
solve Equation $(\mathbb{E}_{n, a})$. -/
theorem exampleFunc1_not_satisfiesRaabe {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a)
    (hna : ¬ ∃ m : ℕ, a = 2 ^ m) :
    ¬ SatisfiesRaabe ℝ n a (exampleFunc1 n) :=
  not_satisfiesRaabe_of_cos_coeff (by omega) ha (exampleFunc1_periodic n)
    (exampleFunc1_hasTrigFourierExpansion hn) binaryDigitSum_one
    fun h ↦ hna ((binaryDigitSum_eq_one_iff (by omega)).mp h)

/-- In particular, $f_1$ does not solve Equation $(\mathbb{E}_{n, 3})$ for $n \ge 2$
(`main.tex:480-481`). -/
theorem exampleFunc1_not_satisfiesRaabe_three {n : ℕ} (hn : 2 ≤ n) :
    ¬ SatisfiesRaabe ℝ n 3 (exampleFunc1 n) := by
  refine exampleFunc1_not_satisfiesRaabe hn (by decide) ?_
  rintro ⟨m, hm⟩
  have hle := binaryDigitSum_eq_one_iff (k := 3) (by decide) |>.mpr ⟨m, hm⟩
  have h2 : binaryDigitSum 3 = 2 := by decide
  omega

/-! ### Example 2: Odd Part $\mathrm{odd}(k)$ and $f_2$ (with $n = 2$ Counterexample) -/

/-- The odd part $\mathrm{odd}(k)$ of a natural number $k$ (the greatest odd divisor of $k$ for
$k \ge 1$). -/
def oddPartNat (k : ℕ) : ℕ :=
  ordCompl[2] k

theorem oddPartNat_def (k : ℕ) : oddPartNat k = ordCompl[2] k := by
  rfl

@[simp]
theorem oddPartNat_zero : oddPartNat 0 = 0 := by
  simp [oddPartNat]

@[simp]
theorem oddPartNat_one : oddPartNat 1 = 1 := by
  simp [oddPartNat]

/-- For every natural number $k$, $\mathrm{odd}(2k) = \mathrm{odd}(k)$. -/
theorem oddPartNat_two_mul (k : ℕ) : oddPartNat (2 * k) = oddPartNat k := by
  simpa [oddPartNat] using Nat.ordCompl_self_pow_mul k 1 Nat.prime_two

/-- A positive integer $k \ge 1$ has odd part $\mathrm{odd}(k) = 1$ if and only if $k$ is a power
of $2$. -/
theorem oddPartNat_eq_one_iff {k : ℕ} (hk : 1 ≤ k) :
    oddPartNat k = 1 ↔ ∃ m : ℕ, k = 2 ^ m := by
  constructor
  · intro h
    refine ⟨k.factorization 2, ?_⟩
    have hfac := Nat.ordProj_mul_ordCompl_eq_self k 2
    change 2 ^ (k.factorization 2) * oddPartNat k = k at hfac
    rw [h, mul_one] at hfac
    exact hfac.symm
  · rintro ⟨m, rfl⟩
    exact Nat.ordCompl_self_pow Nat.prime_two

/-- Example function $f_2(x) := \sum_{k = 1}^\infty \frac{\mathrm{odd}(k)}{k^n} \cos(2\pi k x)$
(`main.tex:483`). -/
def exampleFunc2 (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
    Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)

theorem exampleFunc2_def (n : ℕ) (x : ℝ) :
    exampleFunc2 n x = ∑' k : ℕ, (oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
  rfl

/-- $f_2$ is $1$-periodic on $\mathbb{R}$. -/
theorem exampleFunc2_periodic (n : ℕ) : Function.Periodic (exampleFunc2 n) 1 :=
  periodic_cos_tsum fun k ↦ (oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n

private lemma oddPartNat_two_mul_add_one (m : ℕ) : oddPartNat (2 * m + 1) = 2 * m + 1 := by
  rw [oddPartNat_def, Nat.ordCompl_eq_self_iff_zero_or_not_dvd (2 * m + 1) Nat.prime_two]
  right
  omega

/-- Source erratum (`main.tex:477, 483`): for $n = 2$ and $x = 0$, the partial sums of the defining
series for $f_2$ diverge to $+\infty$ because $\mathrm{odd}(2m + 1)/(2m + 1)^2 = 1/(2m + 1)$. -/
theorem exampleFunc2_partialSum_two_zero_tendsto_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0))
      Filter.atTop Filter.atTop := by
  have hlower : ∀ N : ℕ,
      (1 / 2 : ℝ) * (∑ m ∈ Finset.range (N / 2), (1 / ((m : ℝ) + 1))) ≤
        ∑ k ∈ Finset.Icc 1 N,
          (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0) := by
    intro N
    have hmap : ∑ m ∈ Finset.range (N / 2),
          ((oddPartNat (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
            Real.cos (2 * Real.pi * ((2 * m + 1 : ℕ) : ℝ) * 0)) ≤
        ∑ k ∈ Finset.Icc 1 N,
          (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0) := by
      have hinj : ∀ m₁ ∈ Finset.range (N / 2), ∀ m₂ ∈ Finset.range (N / 2),
          2 * m₁ + 1 = 2 * m₂ + 1 → m₁ = m₂ := fun _ _ _ _ h ↦ by omega
      let term : ℕ → ℝ := fun k ↦
        (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0)
      change (∑ m ∈ Finset.range (N / 2), term (2 * m + 1)) ≤ ∑ k ∈ Finset.Icc 1 N, term k
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ?_)
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc]
        omega
      · simp only [term, mul_zero, Real.cos_zero, mul_one]
        positivity
    refine le_trans ?_ hmap
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    simp only [mul_zero, Real.cos_zero, mul_one, oddPartNat_two_mul_add_one]
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hrew : ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 =
        1 / (2 * (m : ℝ) + 1) := by
      push_cast; field_simp
    rw [hrew]
    have hle : 2 * (m : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    have hinv := one_div_le_one_div_of_le hpos hle
    have hmul : (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1)) = 1 / (2 * ((m : ℝ) + 1)) := by field_simp
    linarith
  have hdiv2 : Filter.Tendsto (fun N : ℕ ↦ N / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun N hN ↦ Nat.le_div_two_iff_mul_two_le.mpr (by omega)⟩
  have hharm : Filter.Tendsto
      (fun N : ℕ ↦ (1 / 2 : ℝ) * (∑ m ∈ Finset.range (N / 2), (1 / ((m : ℝ) + 1))))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp hdiv2).const_mul_atTop (by norm_num)
  exact Filter.tendsto_atTop_mono hlower hharm

/-- At $n = 2$ and $x = 0$, the partial sums of the series defining $f_2$ do not converge to any
real limit. -/
theorem exampleFunc2_two_zero_not_convergent :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0))
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have htop := exampleFunc2_partialSum_two_zero_tendsto_atTop
  have h1 : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ k ∈ Finset.Icc 1 N,
        (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0)) < L + 1 :=
    hL (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      L + 1 ≤ ∑ k ∈ Finset.Icc 1 N,
        (oddPartNat k : ℝ) / (k : ℝ) ^ 2 * Real.cos (2 * Real.pi * (k : ℝ) * 0) :=
    htop (Filter.Ici_mem_atTop (L + 1))
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  linarith

/-- At $n = 2$ and $x = 0$, the defining series of $f_2$ is not summable. -/
theorem not_summable_exampleFunc2_two_zero :
    ¬ Summable (fun k : ℕ ↦
      (oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * 0)) := by
  intro hs
  obtain ⟨L, hL⟩ := hs
  refine exampleFunc2_two_zero_not_convergent ⟨L, ?_⟩
  refine hL.tendsto_sum_nat.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]

private lemma summable_oddPartNat_div_pow {n : ℕ} (hn : 3 ≤ n) :
    Summable (fun k : ℕ ↦ |(oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n| + |(0 : ℝ)|) := by
  have hnm1 : 1 < n - 1 := by omega
  have hsum_tail : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (n - 1)) :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hnm1)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_tail
  rw [abs_zero, add_zero, abs_of_nonneg (by positivity)]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle : (oddPartNat (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.ordCompl_le (k + 1) 2
  calc (oddPartNat (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n
      ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n := div_le_div_of_nonneg_right hle (by positivity)
    _ = 1 / ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
        have hpow : ((k + 1 : ℕ) : ℝ) ^ n = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ m => simp [pow_succ']
        rw [hpow]
        field_simp [hk_pos.ne']

/-- Fourier-series expansion of $f_2$ on $\mathbb{R}$ for $n \ge 3$. -/
theorem exampleFunc2_hasTrigFourierExpansion {n : ℕ} (hn : 3 ≤ n) :
    HasTrigFourierExpansionOn Set.univ (exampleFunc2 n) 0
      (fun k : ℕ ↦ (oddPartNat k : ℝ) / (k : ℝ) ^ n) (fun _ : ℕ ↦ 0) := by
  refine hasTrigFourierExpansionOn_of_summable Set.univ (summable_oddPartNat_div_pow hn) ?_
  intro x
  simp [exampleFunc2]

/-- For every $n \ge 3$, $f_2$ solves Equation $(\mathbb{E}_{n, 2})$. -/
theorem exampleFunc2_satisfiesRaabe_two {n : ℕ} (hn : 3 ≤ n) :
    SatisfiesRaabe ℝ n 2 (exampleFunc2 n) :=
  satisfiesRaabe_two_of_cos_coeff (by omega) (exampleFunc2_periodic n)
    (exampleFunc2_hasTrigFourierExpansion hn) oddPartNat_two_mul

/-- For every $n \ge 3$ and every integer $a \ge 2$ that is not a power of $2$, $f_2$ does not
solve Equation $(\mathbb{E}_{n, a})$ (`main.tex:484-485`). -/
theorem exampleFunc2_not_satisfiesRaabe {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a)
    (hna : ¬ ∃ m : ℕ, a = 2 ^ m) :
    ¬ SatisfiesRaabe ℝ n a (exampleFunc2 n) :=
  not_satisfiesRaabe_of_cos_coeff (by omega) ha (exampleFunc2_periodic n)
    (exampleFunc2_hasTrigFourierExpansion hn) oddPartNat_one
    fun h ↦ hna ((oddPartNat_eq_one_iff (by omega)).mp h)

/-! ### Example 3: Lacunary Series $f_3$ and $\mathscr{C}^{n - 1} \setminus \mathscr{C}^n$
Regularity -/

/-- Indicator sequence $\mu_k = 1$ if $k$ is a power of $2$, and $0$ otherwise (`main.tex:487`).
-/
def powTwoIndicator (k : ℕ) : ℕ := by
  classical
  exact if ∃ m : ℕ, k = 2 ^ m then 1 else 0

theorem powTwoIndicator_def (k : ℕ) :
    powTwoIndicator k = @ite ℕ (∃ m : ℕ, k = 2 ^ m) (Classical.propDecidable _) 1 0 := by
  rfl

@[simp]
theorem powTwoIndicator_zero : powTwoIndicator 0 = 0 := by
  classical
  rw [powTwoIndicator_def, ite_eq_right_iff]
  rintro ⟨m, hm⟩
  exact False.elim ((pow_pos (by decide : 0 < 2) m).ne' hm.symm)

@[simp]
theorem powTwoIndicator_pow_two (m : ℕ) : powTwoIndicator (2 ^ m) = 1 := by
  classical
  rw [powTwoIndicator_def, ite_eq_left_iff]
  intro h
  exact (h ⟨m, rfl⟩).elim

/-- $\mu_k = 1$ if and only if $k$ is a power of $2$. -/
theorem powTwoIndicator_eq_one_iff (k : ℕ) :
    powTwoIndicator k = 1 ↔ ∃ m : ℕ, k = 2 ^ m := by
  classical
  rw [powTwoIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- For every natural number $k$, $\mu_{2k} = \mu_k$. -/
theorem powTwoIndicator_two_mul (k : ℕ) : powTwoIndicator (2 * k) = powTwoIndicator k := by
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp only [powTwoIndicator_def]
    have heqv : (∃ m : ℕ, 2 * k = 2 ^ m) ↔ (∃ m : ℕ, k = 2 ^ m) := by
      constructor
      · rintro ⟨m, hm⟩
        cases m with
        | zero => simp at hm
        | succ m => exact ⟨m, by rw [pow_succ'] at hm; omega⟩
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by rw [pow_succ', ← hm]⟩
    simp [heqv]

/-- Example function $f_3(x) := \sum_{k = 1}^\infty \frac{\mu_k}{k^n} \cos(2\pi k x)$
(`main.tex:494`). -/
def exampleFunc3 (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
    Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)

theorem exampleFunc3_def (n : ℕ) (x : ℝ) :
    exampleFunc3 n x = ∑' k : ℕ, (powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
  rfl

/-- $f_3$ is $1$-periodic on $\mathbb{R}$. -/
theorem exampleFunc3_periodic (n : ℕ) : Function.Periodic (exampleFunc3 n) 1 :=
  periodic_cos_tsum fun k ↦ (powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n

private lemma summable_powTwoIndicator_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Summable
      (fun k : ℕ ↦ |(powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n| + |(0 : ℝ)|) := by
  have hr_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by positivity
  have hr_lt : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast (by calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn)
    exact (div_lt_one (by positivity)).mpr h2
  have hgeom : Summable (fun l : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ n) ^ l) :=
    summable_geometric_of_lt_one hr_nonneg hr_lt
  refine summable_of_sum_range_le
    (c := ∑' l : ℕ, ((1 : ℝ) / (2 : ℝ) ^ n) ^ l) (fun _ ↦ by positivity) fun N ↦ ?_
  classical
  let φ : ℕ → ℕ := fun l ↦ 2 ^ l - 1
  let S : Finset ℕ := (Finset.range N).filter (fun k ↦ ∃ m : ℕ, k + 1 = 2 ^ m)
  have hfilt : ∑ k ∈ Finset.range N,
      (|(powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n| + |(0 : ℝ)|) =
      ∑ k ∈ S, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k ↦ ∃ m : ℕ, k + 1 = 2 ^ m)]
    have hzero : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬ ∃ m : ℕ, k + 1 = 2 ^ m),
        (|(powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n| + |(0 : ℝ)|) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnot : ¬ ∃ m : ℕ, k + 1 = 2 ^ m := (Finset.mem_filter.mp hk).2
      have hind : powTwoIndicator (k + 1) = 0 := by
        rw [powTwoIndicator_def, ite_eq_right_iff]
        intro h; exact (hnot h).elim
      simp [hind]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases (Finset.mem_filter.mp hk).2 with ⟨m, hm⟩
    have hind : powTwoIndicator (k + 1) = 1 := by rw [hm, powTwoIndicator_pow_two]
    rw [abs_zero, add_zero, hind, Nat.cast_one, abs_of_nonneg (by positivity)]
  have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, φ a = φ b → a = b := by
    intro a _ b _ hab
    change 2 ^ a - 1 = 2 ^ b - 1 at hab
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hpow : (2 : ℕ) ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hS_sub : S ⊆ (Finset.range N).image φ := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkN, ⟨m, hm⟩⟩
    rw [Finset.mem_range] at hkN
    have hm_lt : m < N := by
      have hle1 : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
      omega
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    dsimp [φ]; omega
  have hle1 : ∑ k ∈ S, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n) ≤
      ∑ k ∈ (Finset.range N).image φ, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ by positivity)
  have hle2 : ∑ k ∈ (Finset.range N).image φ, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n) =
      ∑ l ∈ Finset.range N, ((1 : ℝ) / (2 : ℝ) ^ n) ^ l := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    have hadd : φ l + 1 = 2 ^ l := by dsimp [φ]; omega
    rw [hadd]
    push_cast
    rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]
  rw [hfilt]
  exact le_trans hle1 (hle2 ▸ hgeom.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity))

/-- Lacunary series identity
$f_3(x) = \sum_{\ell = 0}^\infty \frac{\cos(2^{\ell + 1}\pi x)}{2^{\ell n}}$
(`main.tex:494`) for every $n \in \mathbb{N}_0$. -/
theorem exampleFunc3_eq_lacunary (n : ℕ) (x : ℝ) :
    exampleFunc3 n x =
      ∑' l : ℕ, Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * x) / (2 : ℝ) ^ (l * n) := by
  classical
  let φ : ℕ → ℕ := fun l ↦ 2 ^ l - 1
  have hinj : Function.Injective φ := by
    intro a b hab
    change 2 ^ a - 1 = 2 ^ b - 1 at hab
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hpow : (2 : ℕ) ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hsupp : Function.support
      (fun k : ℕ ↦ (powTwoIndicator (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ n *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) ⊆ Set.range φ := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hno : ¬ ∃ m : ℕ, k + 1 = 2 ^ m := by
      rintro ⟨m, hm⟩
      exact hnot ⟨m, by dsimp [φ]; omega⟩
    have hind : powTwoIndicator (k + 1) = 0 := by
      rw [powTwoIndicator_def, ite_eq_right_iff]
      intro h; exact (hno h).elim
    exact hk (by simp [hind])
  rw [exampleFunc3_def, ← hinj.tsum_eq hsupp]
  refine tsum_congr fun l ↦ ?_
  have hl1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
  have hadd : φ l + 1 = 2 ^ l := by dsimp [φ]; omega
  rw [hadd, powTwoIndicator_pow_two, Nat.cast_one]
  have hcast : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by push_cast; rfl
  rw [hcast, ← pow_mul]
  have hcos_arg : 2 * Real.pi * (2 : ℝ) ^ l * x = (2 : ℝ) ^ (l + 1) * Real.pi * x := by
    rw [pow_succ']; ring
  rw [hcos_arg, one_div, mul_comm, ← div_eq_mul_inv]

/-- Fourier-series expansion of $f_3$ on $\mathbb{R}$ for $n \ge 1$. -/
theorem exampleFunc3_hasTrigFourierExpansion {n : ℕ} (hn : 1 ≤ n) :
    HasTrigFourierExpansionOn Set.univ (exampleFunc3 n) 0
      (fun k : ℕ ↦ (powTwoIndicator k : ℝ) / (k : ℝ) ^ n) (fun _ : ℕ ↦ 0) := by
  refine hasTrigFourierExpansionOn_of_summable Set.univ (summable_powTwoIndicator_div_pow hn) ?_
  intro x
  simp [exampleFunc3]

/-- For every $n \ge 1$, $f_3$ solves Equation $(\mathbb{E}_{n, 2})$. -/
theorem exampleFunc3_satisfiesRaabe_two {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesRaabe ℝ n 2 (exampleFunc3 n) :=
  satisfiesRaabe_two_of_cos_coeff hn (exampleFunc3_periodic n)
    (exampleFunc3_hasTrigFourierExpansion hn) powTwoIndicator_two_mul

/-- For every $n \ge 1$ and every integer $a \ge 2$ that is not a power of $2$, $f_3$ does not
solve Equation $(\mathbb{E}_{n, a})$ (`main.tex:495-496`). -/
theorem exampleFunc3_not_satisfiesRaabe {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    (hna : ¬ ∃ m : ℕ, a = 2 ^ m) :
    ¬ SatisfiesRaabe ℝ n a (exampleFunc3 n) :=
  not_satisfiesRaabe_of_cos_coeff hn ha (exampleFunc3_periodic n)
    (exampleFunc3_hasTrigFourierExpansion hn) (powTwoIndicator_pow_two 0)
    fun h ↦ hna ((powTwoIndicator_eq_one_iff a).mp h)

private lemma iteratedDeriv_cos_mul_add :
    ∀ (k : ℕ) (c θ : ℝ),
      _root_.iteratedDeriv k (fun y : ℝ ↦ Real.cos (c * y + θ)) =
        fun x : ℝ ↦ c ^ k * Real.cos (c * x + (θ + (k : ℝ) * (Real.pi / 2)))
  | 0, c, θ => by
    ext x; simp
  | k + 1, c, θ => by
    have hderiv : _root_.deriv (fun y : ℝ ↦ Real.cos (c * y + θ)) =
        fun y : ℝ ↦ c * Real.cos (c * y + (θ + Real.pi / 2)) := by
      ext y
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s + θ)) (-Real.sin (c * y + θ) * c) y := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos (c * y + θ)).comp y
          (((hasDerivAt_id' y).const_mul c).add_const θ)
      rw [hd.deriv, show c * y + (θ + Real.pi / 2) = (c * y + θ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
      ring
    ext x
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
      iteratedDeriv_cos_mul_add k c (θ + Real.pi / 2)]
    dsimp only
    push_cast
    rw [pow_succ']
    ring_nf

/-- Regularity lower bound (`main.tex:496`): $f_3 \in \mathscr{C}^{n - 1}(\mathbb{R}, \mathbb{R})$
for every $n \ge 1$. -/
theorem exampleFunc3_contDiff_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ (n - 1 : ℕ) (exampleFunc3 n) := by
  have heq : exampleFunc3 n = fun x : ℝ ↦
      ∑' l : ℕ, Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * x) / (2 : ℝ) ^ (l * n) :=
    funext (exampleFunc3_eq_lacunary n)
  rw [heq]
  set N : ℕ∞ := ((n - 1 : ℕ) : ℕ∞)
  let f : ℕ → ℝ → ℝ := fun l x ↦ Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * x) / (2 : ℝ) ^ (l * n)
  let v : ℕ → ℕ → ℝ := fun k l ↦ (2 * Real.pi) ^ k * ((1 / (2 : ℝ) ^ (n - k)) ^ l)
  have hf_smooth : ∀ l : ℕ, ContDiff ℝ N (f l) := fun l ↦ by
    dsimp [f]
    fun_prop
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ N → Summable (v k) := by
    intro k hk
    have hk_le : k ≤ n - 1 := WithTop.coe_le_coe.mp hk
    have hnk : 1 ≤ n - k := by omega
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (n - k) := by
      exact_mod_cast (by calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by decide) hnk)
    have hgeom : Summable (fun l : ℕ ↦ (1 / (2 : ℝ) ^ (n - k)) ^ l) :=
      summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hpow)
    exact hgeom.mul_left ((2 * Real.pi) ^ k)
  have hf_bound : ∀ (k l : ℕ) (x : ℝ), (k : ℕ∞) ≤ N →
      ‖iteratedFDeriv ℝ k (f l) x‖ ≤ v k l := by
    intro k l x hk
    have hk_le : k ≤ n - 1 := WithTop.coe_le_coe.mp hk
    have hk_n : k ≤ n := by omega
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hfl : f l = fun y : ℝ ↦ ((2 : ℝ) ^ (l * n))⁻¹ *
        Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * y + 0) := by
      ext y; dsimp [f]; rw [add_zero, div_eq_inv_mul]
    rw [hfl, iteratedDeriv_const_mul_field, iteratedDeriv_cos_mul_add]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), ← mul_assoc]
    have hcos_le :
        |Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * x + (0 + (k : ℝ) * (Real.pi / 2)))| ≤ 1 :=
      Real.abs_cos_le_one _
    calc ((2 : ℝ) ^ (l * n))⁻¹ * ((2 : ℝ) ^ (l + 1) * Real.pi) ^ k *
          |Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * x + (0 + (k : ℝ) * (Real.pi / 2)))|
        ≤ ((2 : ℝ) ^ (l * n))⁻¹ * ((2 : ℝ) ^ (l + 1) * Real.pi) ^ k * 1 := by
          gcongr
      _ = v k l := by
          dsimp [v]
          have hln : l * n = l * k + l * (n - k) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hk_n]
          rw [mul_one, mul_pow, ← pow_mul, hln, pow_add, one_div_pow, ← pow_mul, mul_comm (n - k) l,
            mul_pow]
          have hlk : (l + 1) * k = l * k + k := by ring
          rw [hlk, pow_add]
          have hne1 : (2 : ℝ) ^ (l * k) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ (l * (n - k)) ≠ 0 := by positivity
          field_simp [hne1, hne2]
  exact contDiff_tsum hf_smooth hv_sum hf_bound

/-- Regularity upper bound (`main.tex:496`): $f_3 \notin \mathscr{C}^n(\mathbb{R}, \mathbb{R})$ for
every $n \ge 1$. -/
theorem exampleFunc3_not_contDiff {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContDiff ℝ n (exampleFunc3 n) := by
  intro hsmooth
  obtain ⟨c, hc⟩ :=
    (contDiff_satisfiesRaabe_iff n (by decide : 2 ≤ 2) hsmooth).mp
      (exampleFunc3_satisfiesRaabe_two hn)
  have hc0 : c = 0 := by
    have hper : exampleFunc3 n (1 + 1) - exampleFunc3 n 1 = 0 := by
      rw [exampleFunc3_periodic n 1, sub_self]
    have hb := bernoulliFun_add_one_sub n 1
    rw [hc (1 + 1), hc 1, ← mul_sub, hb, one_pow, mul_one] at hper
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp hper).resolve_right hn_ne
  have hf0_zero : exampleFunc3 n 0 = 0 := by
    rw [hc 0, hc0, zero_mul]
  have hf0_pos : 0 < exampleFunc3 n 0 := by
    rw [exampleFunc3_eq_lacunary n 0]
    have hr_lt : (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
      have h2 : (1 : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast (by calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn)
      exact (div_lt_one (by positivity)).mpr h2
    have hsum : Summable (fun l : ℕ ↦
        Real.cos ((2 : ℝ) ^ (l + 1) * Real.pi * 0) / (2 : ℝ) ^ (l * n)) := by
      have hg : Summable (fun l : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ n) ^ l) :=
        summable_geometric_of_lt_one (by positivity) hr_lt
      refine hg.congr fun l ↦ ?_
      simp [← pow_mul, mul_comm]
    have hle := hsum.le_tsum 0 (fun l _ ↦ by simp only [mul_zero, Real.cos_zero]; positivity)
    have hterm0 : Real.cos ((2 : ℝ) ^ (0 + 1) * Real.pi * 0) / (2 : ℝ) ^ (0 * n) = 1 := by simp
    linarith
  linarith

/-! ### Final Example: $\log(2\lvert\sin(\pi x)\rvert)$ -/

/-- Final example (`main.tex:533-539`): the $1$-periodic function
$x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ solves $(\mathbb{E}_{1, a})$ on
$\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for every integer $a \ge 1$. -/
theorem logTwoAbsSin_satisfiesRaabeOn {a : ℕ} (ha : 1 ≤ a) :
    SatisfiesRaabeOn {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)} 1 a
      (fun x : ℝ ↦ Real.log (2 * |Real.sin (Real.pi * x)|)) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · exact satisfiesRaabeOn_one _ 1 _
  · have hall := (fourier_satisfiesRaabeOn_all_iff le_rfl periodic_logTwoAbsSin
      hasTrigFourierExpansionOn_logTwoAbsSin).mpr ?_
    · exact hall a ha2
    · refine ⟨-1, 0, fun x hx ↦ ?_⟩
      refine (logTwoAbsSin_fourier_series hx).congr fun N ↦ ?_
      simp_rw [pow_one]
      rw [neg_one_mul, zero_mul, add_zero, ← Finset.sum_neg_distrib]

end Papers.arxiv_2303_14492
