module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmet Daşdemir and Ahmet Emin, "Fibonacci or Lucas numbers that are products of two Lucas numbers
or two Fibonacci numbers", arXiv:2312.02577 (v1), https://arxiv.org/abs/2312.02577. Original paper
copyright (c) 2023 Ahmet Daşdemir and Ahmet Emin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import Mathlib.Algebra.Order.Round

/-!
# Dujella–Pethö Convergent Reduction Lemma and Sharpness Witness

This module provides the self-contained Dujella–Pethö inhomogeneous continued-fraction reduction
lemma (`dujellaPethoEps`, `dujellaPetho_lt_log_div_of_convergent`,
`not_dujellaPetho_of_convergent`, `not_dujellaPetho_pos_of_convergent`) together with the
concrete $\sqrt{2}$ convergent computation and negative-$m$ counterexample witness used in
`Papers.arxiv_2312_02577.BasicTools`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02577

/-- The Dujella–Pethö distance-to-nearest-integer residual
$\varepsilon = \|\mu q\|_{\mathbb{Z}} - M \|\tau q\|_{\mathbb{Z}}$, where
$\|x\|_{\mathbb{Z}} = |x - \mathrm{round}(x)|$. -/
noncomputable def dujellaPethoEps (M : ℕ) (τ μ : ℝ) (q : ℕ) : ℝ :=
  |μ * (q : ℝ) - (round (μ * (q : ℝ)) : ℝ)| -
    (M : ℝ) * |τ * (q : ℝ) - (round (τ * (q : ℝ)) : ℝ)|

/-- Direct exponent upper bound from Dujella–Pethö convergent reduction: if
$6 M < q_j(\tau)$, $0 < A$, $1 < B$, $\varepsilon = \|\mu q_j(\tau)\|_{\mathbb{Z}} -
M \|\tau q_j(\tau)\|_{\mathbb{Z}} > 0$, $|m| \le M$, and $|m \tau - n + \mu| < A B^{-k}$,
then $k < \log(A q_j(\tau) / \varepsilon) / \log B$. -/
theorem dujellaPetho_lt_log_div_of_convergent {τ : ℝ} (_hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-k)) :
    (k : ℝ) < Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B := by
  set q : ℕ := (τ.convergent j).den
  set ε : ℝ := dujellaPethoEps M τ μ q
  have hq_pos_nat : 0 < q := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos_nat
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  set r : ℤ := round (τ * (q : ℝ))
  have hround_le :
      |μ * (q : ℝ) - (round (μ * (q : ℝ)) : ℝ)| ≤
        |μ * (q : ℝ) - ((n * (q : ℤ) - m * r : ℤ) : ℝ)| :=
    round_le (μ * (q : ℝ)) (n * (q : ℤ) - m * r)
  have hident :
      μ * (q : ℝ) - ((n * (q : ℤ) - m * r : ℤ) : ℝ) =
        ((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (τ * (q : ℝ) - (r : ℝ)) := by
    push_cast
    ring
  have htri :
      |μ * (q : ℝ) - ((n * (q : ℤ) - m * r : ℤ) : ℝ)| ≤
        (q : ℝ) * |(m : ℝ) * τ - (n : ℝ) + μ| +
          |(m : ℝ)| * |τ * (q : ℝ) - (r : ℝ)| := by
    rw [hident]
    calc |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ) - (m : ℝ) * (τ * (q : ℝ) - (r : ℝ))|
        ≤ |((m : ℝ) * τ - (n : ℝ) + μ) * (q : ℝ)| + |(m : ℝ) * (τ * (q : ℝ) - (r : ℝ))| :=
          abs_sub _ _
      _ = |(m : ℝ) * τ - (n : ℝ) + μ| * |(q : ℝ)| + |(m : ℝ)| * |τ * (q : ℝ) - (r : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ = (q : ℝ) * |(m : ℝ) * τ - (n : ℝ) + μ| + |(m : ℝ)| * |τ * (q : ℝ) - (r : ℝ)| := by
          rw [abs_of_pos hq_pos, mul_comm _ (q : ℝ)]
  have hm_le : |(m : ℝ)| ≤ (M : ℝ) := by
    have hnat : (m.natAbs : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm
    simpa [Int.cast_abs] using hnat
  have hm_mul :
      |(m : ℝ)| * |τ * (q : ℝ) - (r : ℝ)| ≤ (M : ℝ) * |τ * (q : ℝ) - (r : ℝ)| :=
    mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
  have hε_le : ε ≤ (q : ℝ) * |(m : ℝ) * τ - (n : ℝ) + μ| := by
    dsimp [ε, dujellaPethoEps]
    linarith
  have hε_lt : ε < (q : ℝ) * (A * B ^ (-k)) :=
    hε_le.trans_lt (mul_lt_mul_of_pos_left hineq hq_pos)
  have hBk_pos : 0 < B ^ k := zpow_pos hB_pos k
  have hBk_lt : B ^ k < A * (q : ℝ) / ε := by
    rw [lt_div_iff₀ hε]
    rw [zpow_neg] at hε_lt
    have hmul := mul_lt_mul_of_pos_right hε_lt hBk_pos
    have hcancel : (q : ℝ) * (A * (B ^ k)⁻¹) * B ^ k = A * (q : ℝ) := by
      field_simp [hBk_pos.ne']
    linarith
  have hlog_lt : Real.log (B ^ k) < Real.log (A * (q : ℝ) / ε) :=
    Real.log_lt_log hBk_pos hBk_lt
  rw [Real.log_zpow] at hlog_lt
  exact (lt_div_iff₀ hlogB_pos).mpr hlog_lt

/-- Two-sided Dujella–Pethö convergent reduction lemma. -/
theorem not_dujellaPetho_of_convergent {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm : m.natAbs ≤ M)
    (hk : Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B ≤ (k : ℝ)) :
    ¬(|(m : ℝ) * τ - n + μ| < A * B ^ (-k)) := fun hineq ↦
  not_lt_of_ge hk (dujellaPetho_lt_log_div_of_convergent hτ hq hA hB hε hm hineq)

/-- One-sided Dujella–Pethö convergent reduction lemma for $0 \le m \le M$. -/
theorem not_dujellaPetho_pos_of_convergent {τ : ℝ} (hτ : Irrational τ) {M j : ℕ}
    (hq : 6 * M < (τ.convergent j).den) {μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M τ μ (τ.convergent j).den)
    {m n k : ℤ} (hm0 : 0 ≤ m) (hmM : m ≤ M)
    (hk : Real.log (A * (τ.convergent j).den /
      dujellaPethoEps M τ μ (τ.convergent j).den) / Real.log B ≤ (k : ℝ)) :
    ¬(0 < (m : ℝ) * τ - n + μ ∧ (m : ℝ) * τ - n + μ < A * B ^ (-k)) := by
  rintro ⟨hpos, hlt⟩
  have hm_abs : m.natAbs ≤ M := by omega
  have habs : |(m : ℝ) * τ - n + μ| < A * B ^ (-k) := by
    rwa [abs_of_pos hpos]
  exact not_dujellaPetho_of_convergent hτ hq hA hB hε hm_abs hk habs

private lemma floor_sqrt_two : ⌊Real.sqrt 2⌋ = 1 := by
  rw [Int.floor_eq_iff]
  norm_num

private lemma floor_sqrt_two_add_one : ⌊Real.sqrt 2 + 1⌋ = 2 := by
  rw [show (Real.sqrt 2 + 1) = Real.sqrt 2 + ((1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast,
    floor_sqrt_two]
  norm_num

private lemma inv_fract_sqrt_two : (Int.fract (Real.sqrt 2))⁻¹ = Real.sqrt 2 + 1 := by
  rw [Int.fract, floor_sqrt_two, Int.cast_one]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    intro h
    have : Real.sqrt 2 = 1 := sub_eq_zero.mp h
    nlinarith
  field_simp [hne]
  nlinarith

private lemma inv_fract_sqrt_two_add_one :
    (Int.fract (Real.sqrt 2 + 1))⁻¹ = Real.sqrt 2 + 1 := by
  have hfr : Int.fract (Real.sqrt 2 + 1) = Int.fract (Real.sqrt 2) := by
    simp
  rw [hfr]
  exact inv_fract_sqrt_two

/-- The $3$-rd continued-fraction convergent of $\sqrt{2}$ is $17 / 12$. -/
theorem convergent_sqrt_two_three : (Real.sqrt 2).convergent 3 = 17 / 12 := by
  have h0 : (Real.sqrt 2 + 1).convergent 0 = 2 := by
    rw [Real.convergent_zero, floor_sqrt_two_add_one]
    norm_num
  have h1 : (Real.sqrt 2 + 1).convergent 1 = 5 / 2 := by
    rw [Real.convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one, h0]
    norm_num
  have h2 : (Real.sqrt 2 + 1).convergent 2 = 12 / 5 := by
    rw [Real.convergent_succ, floor_sqrt_two_add_one, inv_fract_sqrt_two_add_one, h1]
    norm_num
  rw [Real.convergent_succ, floor_sqrt_two, inv_fract_sqrt_two, h2]
  norm_num

/-- Concrete witness at $\tau = \sqrt{2}$, $j = 3$ ($q = 12$), $M = 1$, $\mu = 1 / 24$,
$A = 1$, $B = 2$, and $(m, n, k) = (-17, -24, 6)$ showing that omitting $0 \le m$ breaks the
one-sided Dujella–Pethö lemma. -/
theorem neg_int_dujellaPetho_sqrt_two_witness :
    Irrational (Real.sqrt 2) ∧
      ((Real.sqrt 2).convergent 3).den = 12 ∧
      6 * 1 < ((Real.sqrt 2).convergent 3).den ∧
      0 < dujellaPethoEps 1 (Real.sqrt 2) (1 / 24 : ℝ) 12 ∧
      (-17 : ℤ) ≤ (1 : ℤ) ∧
      Real.log ((1 : ℝ) * (12 : ℕ) / dujellaPethoEps 1 (Real.sqrt 2) (1 / 24 : ℝ) 12) /
        Real.log 2 ≤ (6 : ℝ) ∧
      0 < ((-17 : ℤ) : ℝ) * Real.sqrt 2 - (-24 : ℤ) + (1 / 24 : ℝ) ∧
      ((-17 : ℤ) : ℝ) * Real.sqrt 2 - (-24 : ℤ) + (1 / 24 : ℝ) <
        (1 : ℝ) * (2 : ℝ) ^ (-(6 : ℤ)) := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hden : ((Real.sqrt 2).convergent 3).den = 12 := by
    let r : ℚ := ⟨17, 12, by decide, by decide⟩
    have hr : (17 / 12 : ℚ) = r := by
      rw [← Rat.num_div_den r]
      norm_num [r]
    rw [convergent_sqrt_two_three, hr]
  have hround_half : round ((1 / 24 : ℝ) * (12 : ℕ)) = 1 := by
    have hEq : (1 / 24 : ℝ) * (12 : ℕ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hEq, round_two_inv]
  have hround_12s2 : round (Real.sqrt 2 * (12 : ℕ)) = 17 := by
    rw [round_eq_iff]
    constructor <;> norm_num <;> nlinarith
  have h12s2_lt : Real.sqrt 2 * 12 < 17 := by nlinarith
  have hε_eq : dujellaPethoEps 1 (Real.sqrt 2) (1 / 24 : ℝ) 12 = 12 * Real.sqrt 2 - 33 / 2 := by
    rw [dujellaPethoEps, hround_half, hround_12s2]
    have h1 : |(1 / 24 : ℝ) * (12 : ℕ) - (1 : ℤ)| = 1 / 2 := by norm_num
    have h2 : |Real.sqrt 2 * (12 : ℕ) - (17 : ℤ)| = 17 - 12 * Real.sqrt 2 := by
      have hneg : Real.sqrt 2 * ((12 : ℕ) : ℝ) - ((17 : ℤ) : ℝ) < 0 := by
        push_cast
        linarith
      rw [abs_of_neg hneg]
      push_cast
      ring
    rw [h1, h2]
    norm_num
    ring
  have hε_gt : (2 / 5 : ℝ) < dujellaPethoEps 1 (Real.sqrt 2) (1 / 24 : ℝ) 12 := by
    rw [hε_eq]
    nlinarith
  have hε_pos : 0 < dujellaPethoEps 1 (Real.sqrt 2) (1 / 24 : ℝ) 12 := by linarith
  refine ⟨irrational_sqrt_two, hden, by omega, hε_pos, by omega, ?_, ?_, ?_⟩
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [div_le_iff₀ hlog2_pos]
    have h6log : (6 : ℝ) * Real.log 2 = Real.log 64 := by
      have h := Real.log_pow (2 : ℝ) 6
      norm_num at h
      linarith
    rw [h6log]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hε_pos]
    norm_num
    linarith
  · push_cast
    nlinarith
  · push_cast
    have h2m6 : (2 : ℝ) ^ (-(6 : ℤ)) = 1 / 64 := by norm_num
    rw [h2m6]
    nlinarith

end Papers.arxiv_2312_02577
