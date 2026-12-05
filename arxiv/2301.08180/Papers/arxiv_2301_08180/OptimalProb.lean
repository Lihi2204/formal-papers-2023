module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Papers.arxiv_2301_08180.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal Transmission Probabilities and Asymptotic Attempt Rates

Throughput optimization over `p ∈ (0, ∞)` under Rule `(L)` for both Scenario `(MC)` and
Scenario `(IB)`, characterization and uniqueness of the optimal attempt rate `a_* = b p_*`,
sharp upper and lower bounds in `κ`, high-channel asymptotics `a_*(κ) / κ → 1`, and formal
counterexamples to the misstated bound `b p_* < κ - 1` at `κ ∈ {1, 2, 3}` (together with its
sharp repair for `κ ≥ 4`) from Wolfgang König and Charles Kwofie, *The throughput in
multi-channel (slotted) ALOHA: large deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- **Scenario `(MC)` optimization (`§1.4.3`)**: `hasDerivAt_alohaThroughputMC`,
  `alohaThroughputMC_div`, `alohaThroughputMC_le_div_exp`,
  `eq_div_of_alohaThroughputMC_eq_div_exp`, `isMaxOn_alohaThroughputMC`,
  `eq_div_of_isMaxOn_alohaThroughputMC`, `strictMonoOn_alohaThroughputMC`,
  `strictAntiOn_alohaThroughputMC`.
- **Scenario `(IB)` derivative & optimal `p_*` (`Lemma 1.14`, `§3.1`)**:
  `hasDerivAt_alohaThroughputIB`, `alohaOptimalAttemptRate`, `alohaOptimalAttemptRate_spec`,
  `alohaOptimalAttemptRate_unique`, `alohaOptimalProb`, `strictMonoOn_alohaThroughputIB`,
  `strictAntiOn_alohaThroughputIB`, `isMaxOn_alohaThroughputIB`, `eq_alohaOptimalProb_of_isMaxOn`.
- **Bounds & asymptotics**: `alohaOptimalAttemptRate_le`, `alohaOptimalAttemptRate_lt`,
  `rpow_sub_one_div_le_alohaOptimalAttemptRate`, `rpow_le_alohaOptimalAttemptRate`,
  `tendsto_alohaOptimalAttemptRate_div`.
- **Source-erratum counterexamples & repair (`main.tex:492, 752`)**:
  `alohaOptimalAttemptRate_one`, `sub_one_lt_alohaOptimalAttemptRate_of_le_three`,
  `not_mul_alohaOptimalProb_lt_sub_one_at_one`, `not_mul_alohaOptimalProb_lt_sub_one_at_two`,
  `not_mul_alohaOptimalProb_lt_sub_one_at_three`, `alohaOptimalAttemptRate_lt_sub_one`,
  `mul_alohaOptimalProb_lt_sub_one_of_four_le`.

## Source correspondence

- `main.tex`, §1.4.3: optimal `p = κ / b`
  with throughput `κ / e` in Scenario `(MC)`.
- `main.tex`, §1.4.3 &
  §3.1: derivative of `s_{IB}(p, κ)`,
  uniqueness and monotonicity around `p_*`, bounds, and `a_*(κ) / κ → 1`.

## Formalization Notes

- At `main.tex:492` (`Lemma 1.14`) and `main.tex:752` (`§3.1`), the source states `b p_* < κ - 1`
  for all `κ`. In fact `a_*(1) = 1 > 0`, `a_*(2) > 1`, and `a_*(3) > 2`, while `a_*(κ) < κ - 1`
  holds for all `κ ≥ 4`; see `not_mul_alohaOptimalProb_lt_sub_one_at_one`,
  `not_mul_alohaOptimalProb_lt_sub_one_at_two`, `not_mul_alohaOptimalProb_lt_sub_one_at_three`, and
  `mul_alohaOptimalProb_lt_sub_one_of_four_le`. -/

public section
noncomputable section

namespace Papers.arxiv_2301_08180

open Filter Set Topology
open scoped Topology

/-! ### 1. Optimal transmission probability in Scenario `(MC)` (`§1.4.3`) -/

/-- Derivative of `p' ↦ alohaThroughputMC b p' κ` at `p`. -/
theorem hasDerivAt_alohaThroughputMC (b p : ℝ) (κ : ℕ) :
    HasDerivAt (fun p' ↦ alohaThroughputMC b p' κ)
      (b * (1 - b * p / (κ : ℝ)) * Real.exp (-(b * p / (κ : ℝ)))) p := by
  have hfn : (fun p' ↦ alohaThroughputMC b p' κ) =
      fun p' ↦ p' * b * Real.exp (-(b * p' / (κ : ℝ))) := funext fun _ ↦ alohaThroughputMC_def
  rw [hfn]
  have h1 : HasDerivAt (fun p' : ℝ ↦ p' * b) b p := by simpa using (hasDerivAt_id p).mul_const b
  have h2 : HasDerivAt (fun p' : ℝ ↦ -(b * p' / (κ : ℝ))) (-b / (κ : ℝ)) p := by
    have hlin : (fun p' : ℝ ↦ -(b * p' / (κ : ℝ))) = fun p' ↦ (-b / (κ : ℝ)) * p' :=
      funext fun p' ↦ by ring
    rw [hlin]
    simpa using (hasDerivAt_id p).const_mul (-b / (κ : ℝ))
  convert h1.mul h2.exp using 1
  ring

/-- At `p = κ / b` (`b ≠ 0`, `1 ≤ κ`), the `(MC)` throughput equals `κ / exp 1`. -/
theorem alohaThroughputMC_div {b : ℝ} (hb : b ≠ 0) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaThroughputMC b ((κ : ℝ) / b) κ = (κ : ℝ) / Real.exp 1 := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hκ)
  rw [alohaThroughputMC_def, div_mul_cancel₀ _ hb, mul_div_cancel₀ _ hb, div_self hκ0,
    Real.exp_neg, div_eq_mul_inv]

/-- Global upper bound `alohaThroughputMC b p κ ≤ κ / exp 1` for `0 < b` and `1 ≤ κ`. -/
theorem alohaThroughputMC_le_div_exp {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaThroughputMC b p κ ≤ (κ : ℝ) / Real.exp 1 := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  set x : ℝ := b * p / (κ : ℝ)
  have hexp : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  have hexp' : x * Real.exp (-x) ≤ (Real.exp 1)⁻¹ := by
    calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [alohaThroughputMC_def]
  calc p * b * Real.exp (-(b * p / (κ : ℝ)))
      = (κ : ℝ) * (x * Real.exp (-x)) := by
        simp only [x]; field_simp [hκpos.ne']
    _ ≤ (κ : ℝ) * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hexp' hκpos.le
    _ = (κ : ℝ) / Real.exp 1 := (div_eq_mul_inv _ _).symm

/-- Uniqueness of the `(MC)` maximizer: `alohaThroughputMC b p κ = κ / exp 1` forces `p = κ / b`. -/
theorem eq_div_of_alohaThroughputMC_eq_div_exp {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (h : alohaThroughputMC b p κ = (κ : ℝ) / Real.exp 1) : p = (κ : ℝ) / b := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  set x : ℝ := b * p / (κ : ℝ)
  have hx_eq : x * Real.exp (-x) = (Real.exp 1)⁻¹ := by
    have hmul : (κ : ℝ) * (x * Real.exp (-x)) = (κ : ℝ) * (Real.exp 1)⁻¹ := by
      calc (κ : ℝ) * (x * Real.exp (-x))
          = alohaThroughputMC b p κ := by rw [alohaThroughputMC_def]; simp only [x]; field_simp
        _ = (κ : ℝ) * (Real.exp 1)⁻¹ := by rw [h, div_eq_mul_inv]
    exact mul_left_cancel₀ hκpos.ne' hmul
  have hexp_eq : Real.exp (x - 1) = (x - 1) + 1 := by
    have h1 : Real.exp (x - 1) * Real.exp (-x) = x * Real.exp (-x) := by
      rw [← Real.exp_add, show x - 1 + -x = -1 by ring, Real.exp_neg 1, hx_eq]
    have h2 : Real.exp (x - 1) = x := mul_right_cancel₀ (Real.exp_ne_zero (-x)) h1
    linarith
  have hx1 : x - 1 = 0 := by
    by_contra hne
    linarith [Real.add_one_lt_exp hne]
  have hx : b * p / (κ : ℝ) = 1 := sub_eq_zero.mp hx1
  exact (eq_div_iff hb.ne').mpr (by linarith [(div_eq_one_iff_eq hκpos.ne').mp hx])

/-- For `0 < b` and `1 ≤ κ`, `p ↦ alohaThroughputMC b p κ` attains its maximum on `Ioi 0`
at `p = κ / b`. -/
theorem isMaxOn_alohaThroughputMC {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    IsMaxOn (fun p ↦ alohaThroughputMC b p κ) (Set.Ioi 0) ((κ : ℝ) / b) := by
  intro p _
  dsimp only
  rw [alohaThroughputMC_div hb.ne' hκ]
  exact alohaThroughputMC_le_div_exp hb hκ

/-- Any maximizer of `p' ↦ alohaThroughputMC b p' κ` on `Ioi 0` equals `κ / b`. -/
theorem eq_div_of_isMaxOn_alohaThroughputMC {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hp : p ∈ Set.Ioi 0)
    (hmax : IsMaxOn (fun p' ↦ alohaThroughputMC b p' κ) (Set.Ioi 0) p) :
    p = (κ : ℝ) / b := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have hmem : (κ : ℝ) / b ∈ Set.Ioi 0 := div_pos hκpos hb
  have hle₁ : alohaThroughputMC b ((κ : ℝ) / b) κ ≤ alohaThroughputMC b p κ := hmax hmem
  have hle₂ : alohaThroughputMC b p κ ≤ alohaThroughputMC b ((κ : ℝ) / b) κ :=
    isMaxOn_alohaThroughputMC hb hκ hp
  rw [alohaThroughputMC_div hb.ne' hκ] at hle₁ hle₂
  exact eq_div_of_alohaThroughputMC_eq_div_exp hb hκ (le_antisymm hle₂ hle₁)

/-- `p ↦ alohaThroughputMC b p κ` is strictly increasing on `(-∞, κ / b]` for `0 < b`, `1 ≤ κ`. -/
theorem strictMonoOn_alohaThroughputMC {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictMonoOn (fun p ↦ alohaThroughputMC b p κ) (Set.Iic ((κ : ℝ) / b)) := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun p _ ↦ (hasDerivAt_alohaThroughputMC b p κ).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Iic] at hp
  rw [(hasDerivAt_alohaThroughputMC b p κ).deriv]
  have hbp : b * p < (κ : ℝ) := by linarith [(lt_div_iff₀ hb).mp hp]
  have hlt : b * p / (κ : ℝ) < 1 := (div_lt_one hκpos).mpr hbp
  exact mul_pos (mul_pos hb (sub_pos.mpr hlt)) (Real.exp_pos _)

/-- `p ↦ alohaThroughputMC b p κ` is strictly decreasing on `[κ / b, ∞)` for `0 < b`, `1 ≤ κ`. -/
theorem strictAntiOn_alohaThroughputMC {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictAntiOn (fun p ↦ alohaThroughputMC b p κ) (Set.Ici ((κ : ℝ) / b)) := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun p _ ↦ (hasDerivAt_alohaThroughputMC b p κ).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Ici] at hp
  rw [(hasDerivAt_alohaThroughputMC b p κ).deriv]
  have hbp : (κ : ℝ) < b * p := by linarith [(div_lt_iff₀ hb).mp hp]
  have hlt : 1 < b * p / (κ : ℝ) := (one_lt_div hκpos).mpr hbp
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb (sub_neg.mpr hlt)) (Real.exp_pos _)

/-! ### 2. Derivative of `(IB)` throughput and characterizing polynomial (`§3.1`) -/

private lemma hasDerivAt_truncExpSum (κ : ℕ) (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ i ∈ Finset.range κ, x ^ i / (i.factorial : ℝ))
      (∑ i ∈ Finset.range (κ - 1), a ^ i / (i.factorial : ℝ)) a := by
  cases κ with
  | zero => simp [hasDerivAt_const]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℝ))
        (∑ i ∈ Finset.range (m + 1), ((i : ℝ) * a ^ (i - 1)) / (i.factorial : ℝ)) a :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i a).div_const _
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp

/-- Derivative formula for `p' ↦ alohaThroughputIB b p' κ` when `1 ≤ κ`. -/
theorem hasDerivAt_alohaThroughputIB (b p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    HasDerivAt (fun p' ↦ alohaThroughputIB b p' κ)
      (b * Real.exp (-(b * p)) *
        (∑ i ∈ Finset.range κ, (b * p) ^ i / (i.factorial : ℝ) -
          (b * p) ^ κ / ((κ - 1).factorial : ℝ))) p := by
  have hfn : (fun p' ↦ alohaThroughputIB b p' κ) = fun p' ↦
      b * p' * Real.exp (-(b * p')) * ∑ i ∈ Finset.range κ, (b * p') ^ i / (i.factorial : ℝ) :=
    funext fun p' ↦ alohaThroughputIB_eq_mul_sum_range b p' hκ
  rw [hfn]
  set a : ℝ := b * p
  set P : ℝ := ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ)
  set P' : ℝ := ∑ i ∈ Finset.range (κ - 1), a ^ i / (i.factorial : ℝ)
  have ha : HasDerivAt (fun p' : ℝ ↦ b * p') b p := by
    simpa using (hasDerivAt_id p).const_mul b
  have h1 : HasDerivAt (fun p' : ℝ ↦ b * p' * Real.exp (-(b * p')))
      (b * Real.exp (-a) + a * (Real.exp (-a) * (-b))) p := ha.mul ha.neg.exp
  have h2 : HasDerivAt (fun p' : ℝ ↦ ∑ i ∈ Finset.range κ, (b * p') ^ i / (i.factorial : ℝ))
      (P' * b) p := (hasDerivAt_truncExpSum κ a).comp p ha
  have hP_split : P = P' + a ^ (κ - 1) / ((κ - 1).factorial : ℝ) := by
    have hκeq : κ = (κ - 1) + 1 := (Nat.sub_add_cancel hκ).symm
    dsimp only [P, P']
    nth_rw 1 [hκeq]
    rw [Finset.sum_range_succ]
  have hpow : a * (a ^ (κ - 1) / ((κ - 1).factorial : ℝ)) =
      a ^ κ / ((κ - 1).factorial : ℝ) := by
    rw [mul_div_assoc', ← pow_succ', Nat.sub_add_cancel hκ]
  convert h1.mul h2 using 1
  symm
  calc (b * Real.exp (-a) + a * (Real.exp (-a) * (-b))) * P + a * Real.exp (-a) * (P' * b)
      = b * Real.exp (-a) * ((1 - a) * P + a * P') := by ring
    _ = b * Real.exp (-a) * (P - a * (P - P')) := by ring
    _ = b * Real.exp (-a) * (P - a ^ κ / ((κ - 1).factorial : ℝ)) := by
        rw [hP_split, add_sub_cancel_left, hpow]

private def optPolyVal (κ : ℕ) (a : ℝ) : ℝ :=
  a ^ κ - ((κ - 1).factorial : ℝ) * ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ)

private lemma optPolyVal_eq_zero_iff (κ : ℕ) (a : ℝ) :
    optPolyVal κ a = 0 ↔
      a ^ κ / ((κ - 1).factorial : ℝ) = ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) := by
  have hfac : ((κ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [optPolyVal, sub_eq_zero, div_eq_iff hfac, mul_comm]

private lemma optPolyVal_lt_zero_iff (κ : ℕ) (a : ℝ) :
    optPolyVal κ a < 0 ↔
      a ^ κ / ((κ - 1).factorial : ℝ) < ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) := by
  have hfac : (0 : ℝ) < ((κ - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [optPolyVal, sub_lt_zero, div_lt_iff₀ hfac, mul_comm]

private lemma zero_lt_optPolyVal_iff (κ : ℕ) (a : ℝ) :
    0 < optPolyVal κ a ↔
      ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ) < a ^ κ / ((κ - 1).factorial : ℝ) := by
  have hfac : (0 : ℝ) < ((κ - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [optPolyVal, sub_pos, lt_div_iff₀ hfac, mul_comm]

private lemma continuous_optPolyVal (κ : ℕ) : Continuous (optPolyVal κ) := by
  unfold optPolyVal
  fun_prop

private lemma optPolyVal_zero_lt {κ : ℕ} (hκ : 1 ≤ κ) : optPolyVal κ 0 < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hκ)
  simp only [optPolyVal, zero_pow (Nat.succ_ne_zero m), zero_sub, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _),
    zero_div, Finset.sum_const_zero, zero_add, mul_one, Left.neg_neg_iff]
  exact Nat.cast_pos.mpr (Nat.factorial_pos m)

private lemma nat_factorial_div_factorial_le_pow {m i : ℕ} (hi : i ≤ m) :
    m.factorial / i.factorial ≤ m ^ (m - i) := by
  induction m, hi using Nat.le_induction with
  | base => simp [Nat.div_self (Nat.factorial_pos i)]
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hk),
      show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) _))

private lemma factorial_div_factorial_le_pow {κ i : ℕ} (hi : i < κ) :
    (((κ - 1).factorial : ℝ) / (i.factorial : ℝ)) ≤ (κ : ℝ) ^ (κ - 1 - i) := by
  have hle : i ≤ κ - 1 := Nat.le_sub_one_of_lt hi
  have hdiv : i.factorial ∣ (κ - 1).factorial := Nat.factorial_dvd_factorial hle
  rw [← Nat.cast_div hdiv (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), ← Nat.cast_pow]
  exact Nat.cast_le.mpr ((nat_factorial_div_factorial_le_pow hle).trans
    (Nat.pow_le_pow_left (Nat.sub_le κ 1) _))

private lemma optPolyVal_natCast_nonneg {κ : ℕ} (hκ : 1 ≤ κ) : 0 ≤ optPolyVal κ (κ : ℝ) := by
  simp only [optPolyVal, sub_nonneg]
  calc ((κ - 1).factorial : ℝ) * ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i / (i.factorial : ℝ)
      = ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i * (((κ - 1).factorial : ℝ) / (i.factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i * (κ : ℝ) ^ (κ - 1 - i) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (factorial_div_factorial_le_pow (Finset.mem_range.mp hi)) (by positivity)
    _ = ∑ _i ∈ Finset.range κ, (κ : ℝ) ^ (κ - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
    _ = (κ : ℝ) ^ κ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hκ]

private lemma optPolyVal_div_pow_eq {κ : ℕ} {a : ℝ} (ha : 0 < a) :
    optPolyVal κ a / a ^ κ = 1 - ∑ i ∈ Finset.range κ,
      (((κ - 1).factorial : ℝ) / (i.factorial : ℝ)) * (a ^ (κ - i))⁻¹ := by
  have hpow : a ^ κ ≠ 0 := (pow_pos ha κ).ne'
  rw [optPolyVal, sub_div, div_self hpow, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ κ := le_of_lt (Finset.mem_range.mp hi)
  have hsub : a ^ (κ - i) ≠ 0 := (pow_pos ha (κ - i)).ne'
  rw [← pow_sub_mul_pow a hik, mul_comm (a ^ (κ - i)) (a ^ i), div_eq_mul_inv]
  field_simp [hsub, (pow_pos ha i).ne']

private lemma strictMonoOn_optPolyVal_div_pow {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictMonoOn (fun a ↦ optPolyVal κ a / a ^ κ) (Set.Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  rw [optPolyVal_div_pow_eq ha, optPolyVal_div_pow_eq hb, sub_lt_sub_iff_left]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr hκ, ?_⟩
  · have hpos : 0 < ((κ - 1).factorial : ℝ) / (i.factorial : ℝ) := by positivity
    have hki : 1 ≤ κ - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    have hlt : a ^ (κ - i) < b ^ (κ - i) := pow_lt_pow_left₀ hab ha.le (Nat.pos_iff_ne_zero.mp hki)
    exact (mul_lt_mul_of_pos_left (inv_strictAnti₀ (pow_pos ha _) hlt) hpos).le
  · have hpos : 0 < ((κ - 1).factorial : ℝ) / ((0 : ℕ).factorial : ℝ) := by positivity
    have hlt : a ^ (κ - 0) < b ^ (κ - 0) :=
      pow_lt_pow_left₀ hab ha.le (Nat.pos_iff_ne_zero.mp hκ)
    exact mul_lt_mul_of_pos_left (inv_strictAnti₀ (pow_pos ha _) hlt) hpos

private lemma exists_optPolyVal_eq_zero {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ (κ : ℝ) ∧ optPolyVal κ a = 0 := by
  have h0 : optPolyVal κ 0 < 0 := optPolyVal_zero_lt hκ
  have hκval : 0 ≤ optPolyVal κ (κ : ℝ) := optPolyVal_natCast_nonneg hκ
  have hmem : (0 : ℝ) ∈ Set.Icc (optPolyVal κ 0) (optPolyVal κ (κ : ℝ)) := ⟨h0.le, hκval⟩
  obtain ⟨a, ha_mem, ha_eq⟩ :=
    intermediate_value_Icc (Nat.cast_nonneg κ) (continuous_optPolyVal κ).continuousOn hmem
  refine ⟨a, ?_, ha_mem.2, ha_eq⟩
  rcases eq_or_lt_of_le ha_mem.1 with rfl | hpos
  · linarith
  · exact hpos

/-! ### 3. Optimal attempt rate `a_*` and optimal probability `p_*` (`Lemma 1.14`) -/

/-- Unique positive solution `a_*(κ)` to `a^κ / (κ - 1)! = ∑_{i < κ} a^i / i!` for `1 ≤ κ`
(and `0` at `κ = 0`). -/
def alohaOptimalAttemptRate (κ : ℕ) : ℝ :=
  if hκ : 1 ≤ κ then Classical.choose (exists_optPolyVal_eq_zero hκ) else 0

/-- At `κ = 0`, `alohaOptimalAttemptRate 0 = 0`. -/
@[simp, grind =] theorem alohaOptimalAttemptRate_zero : alohaOptimalAttemptRate 0 = 0 := by
  simp [alohaOptimalAttemptRate]

/-- For `1 ≤ κ`, `alohaOptimalAttemptRate κ` is strictly positive and solves
`a^κ / (κ - 1)! = ∑_{i < κ} a^i / i!`. -/
theorem alohaOptimalAttemptRate_spec {κ : ℕ} (hκ : 1 ≤ κ) :
    0 < alohaOptimalAttemptRate κ ∧
      (alohaOptimalAttemptRate κ) ^ κ / ((κ - 1).factorial : ℝ) =
        ∑ i ∈ Finset.range κ, (alohaOptimalAttemptRate κ) ^ i / (i.factorial : ℝ) := by
  have hdef : alohaOptimalAttemptRate κ = Classical.choose (exists_optPolyVal_eq_zero hκ) := by
    simp [alohaOptimalAttemptRate, hκ]
  obtain ⟨hpos, _, heq⟩ := Classical.choose_spec (exists_optPolyVal_eq_zero hκ)
  rw [hdef]
  exact ⟨hpos, (optPolyVal_eq_zero_iff κ _).mp heq⟩

/-- Positivity `0 < alohaOptimalAttemptRate κ` for `1 ≤ κ`. -/
theorem alohaOptimalAttemptRate_pos {κ : ℕ} (hκ : 1 ≤ κ) : 0 < alohaOptimalAttemptRate κ :=
  (alohaOptimalAttemptRate_spec hκ).1

/-- Defining equation `a_*^κ / (κ - 1)! = ∑_{i < κ} a_*^i / i!` for `alohaOptimalAttemptRate κ`
(`1 ≤ κ`). -/
theorem alohaOptimalAttemptRate_eq {κ : ℕ} (hκ : 1 ≤ κ) :
    (alohaOptimalAttemptRate κ) ^ κ / ((κ - 1).factorial : ℝ) =
      ∑ i ∈ Finset.range κ, (alohaOptimalAttemptRate κ) ^ i / (i.factorial : ℝ) :=
  (alohaOptimalAttemptRate_spec hκ).2

/-- Uniqueness of the positive root `alohaOptimalAttemptRate κ` of
`a^κ / (κ - 1)! = ∑_{i < κ} a^i / i!` for `1 ≤ κ`. -/
theorem alohaOptimalAttemptRate_unique {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ} (ha : 0 < a)
    (heq : a ^ κ / ((κ - 1).factorial : ℝ) = ∑ i ∈ Finset.range κ, a ^ i / (i.factorial : ℝ)) :
    a = alohaOptimalAttemptRate κ := by
  have h1 : optPolyVal κ a = 0 := (optPolyVal_eq_zero_iff κ a).mpr heq
  have h2 : optPolyVal κ (alohaOptimalAttemptRate κ) = 0 :=
    (optPolyVal_eq_zero_iff κ _).mpr (alohaOptimalAttemptRate_eq hκ)
  have hdiv : optPolyVal κ a / a ^ κ =
      optPolyVal κ (alohaOptimalAttemptRate κ) / (alohaOptimalAttemptRate κ) ^ κ := by
    rw [h1, h2, zero_div, zero_div]
  exact (strictMonoOn_optPolyVal_div_pow hκ).injOn ha (alohaOptimalAttemptRate_pos hκ) hdiv

/-- Exact value `alohaOptimalAttemptRate 1 = 1` at `κ = 1`. -/
@[simp, grind =] theorem alohaOptimalAttemptRate_one : alohaOptimalAttemptRate 1 = 1 := by
  symm
  refine alohaOptimalAttemptRate_unique le_rfl zero_lt_one ?_
  simp

private lemma optPolyVal_lt_zero_of_lt {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ} (ha₀ : 0 < a)
    (ha : a < alohaOptimalAttemptRate κ) : optPolyVal κ a < 0 := by
  have hmono : optPolyVal κ a / a ^ κ <
      optPolyVal κ (alohaOptimalAttemptRate κ) / (alohaOptimalAttemptRate κ) ^ κ :=
    strictMonoOn_optPolyVal_div_pow hκ ha₀ (alohaOptimalAttemptRate_pos hκ) ha
  have h2 : optPolyVal κ (alohaOptimalAttemptRate κ) = 0 :=
    (optPolyVal_eq_zero_iff κ _).mpr (alohaOptimalAttemptRate_eq hκ)
  rw [h2, zero_div] at hmono
  by_contra hnonneg
  linarith [div_nonneg (not_lt.mp hnonneg) (pow_pos ha₀ κ).le]

private lemma zero_lt_optPolyVal_of_gt {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha : alohaOptimalAttemptRate κ < a) : 0 < optPolyVal κ a := by
  have ha₀ : 0 < a := (alohaOptimalAttemptRate_pos hκ).trans ha
  have hmono : optPolyVal κ (alohaOptimalAttemptRate κ) / (alohaOptimalAttemptRate κ) ^ κ <
      optPolyVal κ a / a ^ κ :=
    strictMonoOn_optPolyVal_div_pow hκ (alohaOptimalAttemptRate_pos hκ) ha₀ ha
  have h2 : optPolyVal κ (alohaOptimalAttemptRate κ) = 0 :=
    (optPolyVal_eq_zero_iff κ _).mpr (alohaOptimalAttemptRate_eq hκ)
  rw [h2, zero_div] at hmono
  exact (div_pos_iff_of_pos_right (pow_pos ha₀ κ)).mp hmono

private lemma lt_alohaOptimalAttemptRate_of_optPolyVal_neg {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha₀ : 0 < a) (hneg : optPolyVal κ a < 0) : a < alohaOptimalAttemptRate κ := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
  · linarith [(optPolyVal_eq_zero_iff κ _).mpr (alohaOptimalAttemptRate_eq hκ)]
  · linarith [zero_lt_optPolyVal_of_gt hκ hgt]

private lemma alohaOptimalAttemptRate_le_of_optPolyVal_nonneg {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha₀ : 0 < a) (hnonneg : 0 ≤ optPolyVal κ a) : alohaOptimalAttemptRate κ ≤ a := by
  by_contra hlt
  linarith [optPolyVal_lt_zero_of_lt hκ ha₀ (not_le.mp hlt)]

private lemma alohaOptimalAttemptRate_lt_of_optPolyVal_pos {κ : ℕ} (hκ : 1 ≤ κ) {a : ℝ}
    (ha₀ : 0 < a) (hpos : 0 < optPolyVal κ a) : alohaOptimalAttemptRate κ < a := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
  · linarith [(optPolyVal_eq_zero_iff κ _).mpr (alohaOptimalAttemptRate_eq hκ)]
  · linarith [optPolyVal_lt_zero_of_lt hκ ha₀ hlt]

/-- Optimal Rule `(L)` transmission probability `p_*(b, κ) = a_*(κ) / b` for Scenario `(IB)`. -/
def alohaOptimalProb (b : ℝ) (κ : ℕ) : ℝ := alohaOptimalAttemptRate κ / b

theorem alohaOptimalProb_def {b : ℝ} {κ : ℕ} :
    alohaOptimalProb b κ = alohaOptimalAttemptRate κ / b := (rfl)

/-- Positivity `0 < alohaOptimalProb b κ` for `0 < b` and `1 ≤ κ`. -/
theorem alohaOptimalProb_pos {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    0 < alohaOptimalProb b κ :=
  div_pos (alohaOptimalAttemptRate_pos hκ) hb

/-- Product identity `b * alohaOptimalProb b κ = alohaOptimalAttemptRate κ` for `b ≠ 0`. -/
@[simp, grind =] theorem mul_alohaOptimalProb {b : ℝ} (hb : b ≠ 0) (κ : ℕ) :
    b * alohaOptimalProb b κ = alohaOptimalAttemptRate κ := by
  rw [alohaOptimalProb_def, mul_div_cancel₀ _ hb]

/-- For `0 < b` and `1 ≤ κ`, `p ↦ alohaThroughputIB b p κ` is strictly increasing on
`[0, alohaOptimalProb b κ]`. -/
theorem strictMonoOn_alohaThroughputIB {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictMonoOn (fun p ↦ alohaThroughputIB b p κ) (Set.Icc 0 (alohaOptimalProb b κ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun p _ ↦ (hasDerivAt_alohaThroughputIB b p hκ).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Icc] at hp
  rw [(hasDerivAt_alohaThroughputIB b p hκ).deriv]
  have ha₀ : 0 < b * p := mul_pos hb hp.1
  have halt : b * p < alohaOptimalAttemptRate κ := by
    calc b * p < b * alohaOptimalProb b κ := mul_lt_mul_of_pos_left hp.2 hb
      _ = alohaOptimalAttemptRate κ := mul_alohaOptimalProb hb.ne' κ
  have hsum : 0 < ∑ i ∈ Finset.range κ, (b * p) ^ i / (i.factorial : ℝ) -
      (b * p) ^ κ / ((κ - 1).factorial : ℝ) :=
    sub_pos.mpr ((optPolyVal_lt_zero_iff κ (b * p)).mp (optPolyVal_lt_zero_of_lt hκ ha₀ halt))
  exact mul_pos (mul_pos hb (Real.exp_pos _)) hsum

/-- For `0 < b` and `1 ≤ κ`, `p ↦ alohaThroughputIB b p κ` is strictly decreasing on
`[alohaOptimalProb b κ, ∞)`. -/
theorem strictAntiOn_alohaThroughputIB {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    StrictAntiOn (fun p ↦ alohaThroughputIB b p κ) (Set.Ici (alohaOptimalProb b κ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun p _ ↦ (hasDerivAt_alohaThroughputIB b p hκ).continuousAt.continuousWithinAt)
    fun p hp ↦ ?_
  rw [interior_Ici] at hp
  rw [(hasDerivAt_alohaThroughputIB b p hκ).deriv]
  have hagt : alohaOptimalAttemptRate κ < b * p := by
    calc alohaOptimalAttemptRate κ
        = b * alohaOptimalProb b κ := (mul_alohaOptimalProb hb.ne' κ).symm
      _ < b * p := mul_lt_mul_of_pos_left hp hb
  have hsum : ∑ i ∈ Finset.range κ, (b * p) ^ i / (i.factorial : ℝ) -
      (b * p) ^ κ / ((κ - 1).factorial : ℝ) < 0 :=
    sub_neg.mpr ((zero_lt_optPolyVal_iff κ (b * p)).mp (zero_lt_optPolyVal_of_gt hκ hagt))
  exact mul_neg_of_pos_of_neg (mul_pos hb (Real.exp_pos _)) hsum

/-- For `0 < b` and `1 ≤ κ`, `p ↦ alohaThroughputIB b p κ` attains its global maximum on `Ioi 0`
at `alohaOptimalProb b κ`. -/
theorem isMaxOn_alohaThroughputIB {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ) :
    IsMaxOn (fun p ↦ alohaThroughputIB b p κ) (Set.Ioi 0) (alohaOptimalProb b κ) := by
  intro p hp
  rcases le_total p (alohaOptimalProb b κ) with hle | hge
  · exact (strictMonoOn_alohaThroughputIB hb hκ).monotoneOn ⟨hp.le, hle⟩
      ⟨(alohaOptimalProb_pos hb hκ).le, le_rfl⟩ hle
  · exact (strictAntiOn_alohaThroughputIB hb hκ).antitoneOn le_rfl hge hge

/-- Uniqueness of the `(IB)` maximizer on `Ioi 0`: any maximizer equals `alohaOptimalProb b κ`. -/
theorem eq_alohaOptimalProb_of_isMaxOn {b p : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 1 ≤ κ)
    (hp : p ∈ Set.Ioi 0)
    (hmax : IsMaxOn (fun p' ↦ alohaThroughputIB b p' κ) (Set.Ioi 0) p) :
    p = alohaOptimalProb b κ := by
  have hpstar : alohaOptimalProb b κ ∈ Set.Ioi 0 := alohaOptimalProb_pos hb hκ
  rcases lt_trichotomy p (alohaOptimalProb b κ) with hlt | rfl | hgt
  · exact absurd (hmax hpstar)
      (not_le.mpr (strictMonoOn_alohaThroughputIB hb hκ ⟨hp.le, hlt.le⟩ ⟨hpstar.le, le_rfl⟩ hlt))
  · rfl
  · exact absurd (hmax hpstar)
      (not_le.mpr (strictAntiOn_alohaThroughputIB hb hκ le_rfl hgt.le hgt))

/-! ### 4. Sharp upper and lower bounds and asymptotics for `alohaOptimalAttemptRate` -/

/-- Upper bound `alohaOptimalAttemptRate κ ≤ κ` for all `1 ≤ κ`. -/
theorem alohaOptimalAttemptRate_le {κ : ℕ} (hκ : 1 ≤ κ) :
    alohaOptimalAttemptRate κ ≤ (κ : ℝ) :=
  alohaOptimalAttemptRate_le_of_optPolyVal_nonneg hκ (Nat.cast_pos.mpr hκ)
    (optPolyVal_natCast_nonneg hκ)

/-- Strict upper bound `alohaOptimalAttemptRate κ < κ` for all `2 ≤ κ`. -/
theorem alohaOptimalAttemptRate_lt {κ : ℕ} (hκ : 2 ≤ κ) :
    alohaOptimalAttemptRate κ < (κ : ℝ) := by
  have hκ₁ : 1 ≤ κ := le_trans (by decide) hκ
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ₁
  refine alohaOptimalAttemptRate_lt_of_optPolyVal_pos hκ₁ hκpos ?_
  simp only [optPolyVal, sub_pos]
  have hstrict : (((κ - 1).factorial : ℝ) / ((0 : ℕ).factorial : ℝ)) < (κ : ℝ) ^ (κ - 1 - 0) := by
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero, ← Nat.cast_pow]
    have hle : (κ - 1).factorial ≤ (κ - 1) ^ (κ - 1) := by
      simpa using nat_factorial_div_factorial_le_pow (Nat.zero_le (κ - 1))
    have hsublt : κ - 1 < κ := Nat.sub_lt hκ₁ zero_lt_one
    have hsubne : κ - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hκ
    exact Nat.cast_lt.mpr (hle.trans_lt (Nat.pow_lt_pow_left hsublt hsubne))
  calc ((κ - 1).factorial : ℝ) * ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i / (i.factorial : ℝ)
      = ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i * (((κ - 1).factorial : ℝ) / (i.factorial : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ < ∑ i ∈ Finset.range κ, (κ : ℝ) ^ i * (κ : ℝ) ^ (κ - 1 - i) := by
        refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
          (factorial_div_factorial_le_pow (Finset.mem_range.mp hi)) (by positivity))
          ⟨0, Finset.mem_range.mpr hκ₁, by simpa using hstrict⟩
    _ = ∑ _i ∈ Finset.range κ, (κ : ℝ) ^ (κ - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
    _ = (κ : ℝ) ^ κ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← pow_succ', Nat.sub_add_cancel hκ₁]

private lemma nat_pow_le_factorial_div_factorial {m i : ℕ} (hi : i ≤ m) :
    (i + 1) ^ (m - i) ≤ m.factorial / i.factorial := by
  induction m, hi using Nat.le_induction with
  | base => simp [Nat.div_self (Nat.factorial_pos i)]
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hk),
      show k + 1 - i = (k - i) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private lemma pow_le_factorial_div_factorial {κ i : ℕ} (hi : i < κ) :
    ((i + 1 : ℝ)) ^ (κ - 1 - i) ≤ (((κ - 1).factorial : ℝ) / (i.factorial : ℝ)) := by
  have hle : i ≤ κ - 1 := Nat.le_sub_one_of_lt hi
  have hdiv : i.factorial ∣ (κ - 1).factorial := Nat.factorial_dvd_factorial hle
  rw [← Nat.cast_div hdiv (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  exact_mod_cast nat_pow_le_factorial_div_factorial hle

/-- Lower bound `(i + 1)^{1 - 1 / (κ - i)} ≤ alohaOptimalAttemptRate κ` for every `i < κ`. -/
theorem rpow_sub_one_div_le_alohaOptimalAttemptRate {κ i : ℕ} (hi : i < κ) :
    ((i + 1 : ℝ)) ^ (1 - 1 / ((κ - i : ℕ) : ℝ)) ≤ alohaOptimalAttemptRate κ := by
  have hκ : 1 ≤ κ := Nat.one_le_of_lt hi
  have hi1 : (0 : ℝ) < (i + 1 : ℝ) := by positivity
  have hki : (0 : ℝ) < ((κ - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  set a : ℝ := ((i + 1 : ℝ)) ^ (1 - 1 / ((κ - i : ℕ) : ℝ))
  have ha₀ : 0 < a := Real.rpow_pos_of_pos hi1 _
  have hapow : a ^ (κ - i) = (i + 1 : ℝ) ^ (κ - 1 - i) := by
    rw [← Real.rpow_natCast a (κ - i), ← Real.rpow_mul hi1.le,
      sub_mul, one_mul, div_mul_cancel₀ _ hki.ne', ← Real.rpow_natCast (i + 1 : ℝ) (κ - 1 - i)]
    have h1 : ((κ - i : ℕ) : ℝ) = (κ : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi)
    have h2 : ((κ - 1 - i : ℕ) : ℝ) = (κ : ℝ) - 1 - (i : ℝ) := by
      rw [Nat.cast_sub (Nat.le_sub_one_of_lt hi), Nat.cast_sub hκ, Nat.cast_one]
    congr 1
    linarith
  have hterm : a ^ i * (i + 1 : ℝ) ^ (κ - 1 - i) ≤
      ((κ - 1).factorial : ℝ) * ∑ j ∈ Finset.range κ, a ^ j / (j.factorial : ℝ) := by
    let f : ℕ → ℝ := fun j ↦ a ^ j * (((κ - 1).factorial : ℝ) / (j.factorial : ℝ))
    have hle_single : f i ≤ ∑ j ∈ Finset.range κ, f j :=
      Finset.single_le_sum (fun j _ ↦ by dsimp only [f]; positivity) (Finset.mem_range.mpr hi)
    calc a ^ i * (i + 1 : ℝ) ^ (κ - 1 - i)
        ≤ f i :=
          mul_le_mul_of_nonneg_left (pow_le_factorial_div_factorial hi) (pow_nonneg ha₀.le i)
      _ ≤ ∑ j ∈ Finset.range κ, f j := hle_single
      _ = ((κ - 1).factorial : ℝ) * ∑ j ∈ Finset.range κ, a ^ j / (j.factorial : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [f]; ring
  have hpow_split : a ^ κ = a ^ i * a ^ (κ - i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have hnonpos : optPolyVal κ a ≤ 0 := by
    rw [optPolyVal, sub_nonpos, hpow_split, hapow]
    exact hterm
  rcases eq_or_lt_of_le hnonpos with heq | hneg
  · exact (alohaOptimalAttemptRate_unique hκ ha₀ ((optPolyVal_eq_zero_iff κ a).mp heq)).le
  · exact (lt_alohaOptimalAttemptRate_of_optPolyVal_neg hκ ha₀ hneg).le

/-- Explicit lower bound `(κ - √κ)^{1 - κ^{-1/2}} ≤ alohaOptimalAttemptRate κ` for all `1 ≤ κ`. -/
theorem rpow_le_alohaOptimalAttemptRate {κ : ℕ} (hκ : 1 ≤ κ) :
    ((κ : ℝ) - Real.sqrt (κ : ℝ)) ^ (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      alohaOptimalAttemptRate κ := by
  rcases eq_or_lt_of_le hκ with rfl | hκ₂
  · simp [alohaOptimalAttemptRate_one]
  have hκ' : 2 ≤ κ := hκ₂
  have hκpos : (0 : ℝ) < (κ : ℝ) := by positivity
  have hsqrt_gt_one : 1 < Real.sqrt (κ : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hκ')
  have hsqrt_lt : Real.sqrt (κ : ℝ) < (κ : ℝ) := by
    nlinarith [Real.sq_sqrt hκpos.le, show (2 : ℝ) ≤ (κ : ℝ) by exact_mod_cast hκ']
  set m : ℕ := Nat.ceil (Real.sqrt (κ : ℝ))
  have hm_ge_two : 2 ≤ m := Nat.succ_le_of_lt (Nat.one_lt_cast.mp
    (hsqrt_gt_one.trans_le (Nat.le_ceil _)))
  have hm_le_κ : m ≤ κ := Nat.ceil_le.mpr hsqrt_lt.le
  set i : ℕ := κ - m
  have hi_lt : i < κ := Nat.sub_lt (by omega) (by omega)
  have hki : κ - i = m := Nat.sub_sub_self hm_le_κ
  have hm_lt : (m : ℝ) < Real.sqrt (κ : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hbase_lt : (κ : ℝ) - Real.sqrt (κ : ℝ) < (i + 1 : ℝ) := by
    have : (i : ℝ) = (κ : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_κ
    linarith
  have hbase_pos : 0 < (κ : ℝ) - Real.sqrt (κ : ℝ) := sub_pos.mpr hsqrt_lt
  have hbase_ge_one : (1 : ℝ) ≤ (i + 1 : ℝ) := by exact_mod_cast Nat.succ_pos i
  have hinv_le : (1 : ℝ) / ((κ - i : ℕ) : ℝ) ≤ (κ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hki, Real.rpow_neg hκpos.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (zero_lt_one.trans hsqrt_gt_one) (Nat.le_ceil _)
  have hexp_le : 1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - 1 / ((κ - i : ℕ) : ℝ) :=
    sub_le_sub_left hinv_le 1
  have hexp_pos : 0 < 1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [sub_pos, Real.rpow_neg hκpos.le, ← Real.sqrt_eq_rpow]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt_one
  calc ((κ : ℝ) - Real.sqrt (κ : ℝ)) ^ (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ (i + 1 : ℝ) ^ (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Real.rpow_le_rpow hbase_pos.le hbase_lt.le hexp_pos.le
    _ ≤ (i + 1 : ℝ) ^ (1 - 1 / ((κ - i : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge_one hexp_le
    _ ≤ alohaOptimalAttemptRate κ := rpow_sub_one_div_le_alohaOptimalAttemptRate hi_lt

private lemma tendsto_rpow_lower_div_atTop :
    Tendsto (fun κ : ℕ ↦
      ((κ : ℝ) - Real.sqrt (κ : ℝ)) ^ (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) / (κ : ℝ))
      atTop (𝓝 1) := by
  have hκ_atTop : Tendsto (fun κ : ℕ ↦ (κ : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h_half_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h_inv_sqrt : Tendsto (fun κ : ℕ ↦ (κ : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop h_half_pos).comp hκ_atTop
  have h_log_rpow : Tendsto (fun κ : ℕ ↦ (κ : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (κ : ℝ))
      atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop h_half_pos).tendsto_div_nhds_zero.comp hκ_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with κ hκ
    have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
    simp only [Function.comp_apply, Real.rpow_neg hκpos.le, inv_mul_eq_div]
  have h_one_sub : Tendsto (fun κ : ℕ ↦ 1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_inv_sqrt
  have h_log_one_sub :
      Tendsto (fun κ : ℕ ↦ (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x * Real.log x) 1 :=
      continuousAt_id.mul (Real.continuousAt_log one_ne_zero)
    have h0 : Tendsto (fun κ : ℕ ↦
        (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 (1 * Real.log 1)) := hcont.tendsto.comp h_one_sub
    rwa [Real.log_one, mul_zero] at h0
  have h_sum_zero :
      Tendsto (fun κ : ℕ ↦ -((κ : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (κ : ℝ)) +
        (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 0) := by
    simpa using h_log_rpow.neg.add h_log_one_sub
  have h_exp :
      Tendsto (fun κ : ℕ ↦ Real.exp (-((κ : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (κ : ℝ)) +
        (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)))))
        atTop (𝓝 1) := by
    have h0 : Tendsto (fun κ : ℕ ↦ Real.exp (-((κ : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (κ : ℝ)) +
        (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) * Real.log (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)))))
        atTop (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp h_sum_zero
    rwa [Real.exp_zero] at h0
  refine h_exp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with κ hκ
  have hκpos : (0 : ℝ) < (κ : ℝ) := by positivity
  have hsqrt_lt : Real.sqrt (κ : ℝ) < (κ : ℝ) := by
    nlinarith [Real.sq_sqrt hκpos.le, show (2 : ℝ) ≤ (κ : ℝ) by exact_mod_cast hκ]
  have hsub_pos : 0 < (κ : ℝ) - Real.sqrt (κ : ℝ) := sub_pos.mpr hsqrt_lt
  have hfactor : (κ : ℝ) - Real.sqrt (κ : ℝ) = (κ : ℝ) * (1 - (κ : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [mul_sub, mul_one, Real.rpow_neg hκpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      sub_right_inj, eq_div_iff (Real.sqrt_pos.mpr hκpos).ne', Real.mul_self_sqrt hκpos.le]
  have h1sub_pos : 0 < 1 - (κ : ℝ) ^ (-(1 / 2 : ℝ)) :=
    pos_of_mul_pos_right (hfactor ▸ hsub_pos) hκpos.le
  symm
  rw [hfactor, Real.rpow_def_of_pos (mul_pos hκpos h1sub_pos),
    Real.log_mul hκpos.ne' h1sub_pos.ne', div_eq_mul_inv]
  conv_lhs => arg 2; rw [← Real.exp_log hκpos]
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- High-channel asymptotic equivalence `a_*(κ) / κ → 1` as `κ → ∞`. -/
theorem tendsto_alohaOptimalAttemptRate_div :
    Tendsto (fun κ : ℕ ↦ alohaOptimalAttemptRate κ / (κ : ℝ)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_rpow_lower_div_atTop tendsto_const_nhds
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with κ hκ
    exact div_le_div_of_nonneg_right (rpow_le_alohaOptimalAttemptRate hκ) (Nat.cast_nonneg κ)
  · filter_upwards [eventually_ge_atTop 1] with κ hκ
    exact (div_le_one (Nat.cast_pos.mpr hκ)).mpr (alohaOptimalAttemptRate_le hκ)

/-! ### 5. Source-erratum counterexamples and sharp repair for `b p_* < κ - 1` -/

/-- For `1 ≤ κ ≤ 3`, `κ - 1 < alohaOptimalAttemptRate κ` (refuting `b p_* < κ - 1`). -/
theorem sub_one_lt_alohaOptimalAttemptRate_of_le_three {κ : ℕ} (hκ₁ : 1 ≤ κ) (hκ₃ : κ ≤ 3) :
    (κ : ℝ) - 1 < alohaOptimalAttemptRate κ := by
  interval_cases κ
  · rw [alohaOptimalAttemptRate_one]; norm_num
  · refine lt_alohaOptimalAttemptRate_of_optPolyVal_neg (by decide) (by norm_num) ?_
    norm_num [optPolyVal, Finset.sum_range_succ]
  · refine lt_alohaOptimalAttemptRate_of_optPolyVal_neg (by decide) (by norm_num) ?_
    norm_num [optPolyVal, Finset.sum_range_succ]

/-- Counterexample at `κ = 1` to `b p_* < κ - 1` for every `0 < b`. -/
theorem not_mul_alohaOptimalProb_lt_sub_one_at_one {b : ℝ} (hb : 0 < b) :
    ¬ (b * alohaOptimalProb b 1 < (1 : ℝ) - 1) := by
  rw [mul_alohaOptimalProb hb.ne' 1, alohaOptimalAttemptRate_one]
  norm_num

/-- Counterexample at `κ = 2` to `b p_* < κ - 1` for every `0 < b`. -/
theorem not_mul_alohaOptimalProb_lt_sub_one_at_two {b : ℝ} (hb : 0 < b) :
    ¬ (b * alohaOptimalProb b 2 < (2 : ℝ) - 1) := by
  rw [mul_alohaOptimalProb hb.ne' 2]
  exact not_lt.mpr (sub_one_lt_alohaOptimalAttemptRate_of_le_three (by decide) (by decide)).le

/-- Counterexample at `κ = 3` to `b p_* < κ - 1` for every `0 < b`. -/
theorem not_mul_alohaOptimalProb_lt_sub_one_at_three {b : ℝ} (hb : 0 < b) :
    ¬ (b * alohaOptimalProb b 3 < (3 : ℝ) - 1) := by
  rw [mul_alohaOptimalProb hb.ne' 3]
  exact not_lt.mpr (sub_one_lt_alohaOptimalAttemptRate_of_le_three (by decide) (by decide)).le

private lemma nat_factorial_div_succ_mul (m k : ℕ) (hkm : k < m) :
    m.factorial / (m - (k + 1)).factorial = (m.factorial / (m - k).factorial) * (m - k) := by
  set r : ℕ := m - (k + 1)
  have hrk : m - k = r + 1 := by omega
  have hdvd : (r + 1).factorial ∣ m.factorial := Nat.factorial_dvd_factorial (by omega)
  have hprod : ((m.factorial / (r + 1).factorial) * (r + 1)) * r.factorial = m.factorial := by
    rw [mul_assoc, ← Nat.factorial_succ, Nat.div_mul_cancel hdvd]
  rw [hrk]
  conv_lhs => rw [← hprod]
  exact Nat.mul_div_cancel _ (Nat.factorial_pos r)

private lemma fallingRatio_le_three {m j : ℕ} (hm : 3 ≤ m) (hj₃ : 3 ≤ j) (hjm : j ≤ m) :
    (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) ≤
      (((m.factorial / (m - 3).factorial : ℕ) : ℝ) / (m : ℝ) ^ 3) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  induction j, hj₃ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hkm : k < m := Nat.lt_of_succ_le hjm
    have ih' := ih (le_of_lt hkm)
    have hstep : (((m.factorial / (m - (k + 1)).factorial : ℕ) : ℝ) / (m : ℝ) ^ (k + 1)) ≤
        (((m.factorial / (m - k).factorial : ℕ) : ℝ) / (m : ℝ) ^ k) := by
      rw [nat_factorial_div_succ_mul m k hkm, Nat.cast_mul, pow_succ]
      have hdiv_eq : ((m.factorial / (m - k).factorial : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) /
          ((m : ℝ) ^ k * (m : ℝ)) =
          (((m.factorial / (m - k).factorial : ℕ) : ℝ) / (m : ℝ) ^ k) *
            (((m - k : ℕ) : ℝ) / (m : ℝ)) := by ring
      rw [hdiv_eq]
      have hle_one : ((m - k : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
        (div_le_one hmpos).mpr (Nat.cast_le.mpr (Nat.sub_le m k))
      exact mul_le_of_le_one_right (by positivity) hle_one
    exact hstep.trans ih'

/-- Sharp upper bound `alohaOptimalAttemptRate κ < κ - 1` for all `4 ≤ κ`. -/
theorem alohaOptimalAttemptRate_lt_sub_one {κ : ℕ} (hκ : 4 ≤ κ) :
    alohaOptimalAttemptRate κ < (κ : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, κ = m + 1 := ⟨κ - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 3 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hcast]
  refine alohaOptimalAttemptRate_lt_of_optPolyVal_pos (by omega) hmpos ?_
  simp only [optPolyVal, Nat.add_sub_cancel, sub_pos]
  have hrefl : ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) =
      ∑ j ∈ Finset.range (m + 1), (m : ℝ) ^ (m - j) / ((m - j).factorial : ℝ) := by
    rw [← Finset.sum_range_reflect (fun i ↦ (m : ℝ) ^ i / (i.factorial : ℝ)) (m + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m.factorial : ℝ) * ((m : ℝ) ^ (m - j) / ((m - j).factorial : ℝ)) =
        (m : ℝ) ^ m * (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) := by
    intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hdvd : (m - j).factorial ∣ m.factorial := Nat.factorial_dvd_factorial (Nat.sub_le m j)
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      ← pow_sub_mul_pow (m : ℝ) hjm]
    field_simp [(pow_pos hmpos j).ne', (pow_pos hmpos (m - j)).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))]
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) < (m : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ m + 1 by omega)]
    have h1 : m.factorial / (m - 1).factorial = m := by
      simpa [Nat.div_self (Nat.factorial_pos m)] using nat_factorial_div_succ_mul m 0 (by omega)
    have h2 : m.factorial / (m - 2).factorial = m * (m - 1) := by
      simpa [h1] using nat_factorial_div_succ_mul m 1 (by omega)
    have h3 : m.factorial / (m - 3).factorial = m * (m - 1) * (m - 2) := by
      simpa [h2] using nat_factorial_div_succ_mul m 2 (by omega)
    have hhead : ∑ j ∈ Finset.range 3,
        (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) =
        1 + 1 + ((m * (m - 1) : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
        Nat.div_self (Nat.factorial_pos m), Nat.cast_one, pow_zero, div_one, pow_one, h1, h2,
        div_self hmpos.ne']
      ring
    have htail : ∑ j ∈ Finset.Ico 3 (m + 1),
        (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) ≤
        ((m - 2 : ℕ) : ℝ) * (((m * (m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 3) := by
      calc ∑ j ∈ Finset.Ico 3 (m + 1),
            (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j)
          ≤ ∑ _j ∈ Finset.Ico 3 (m + 1),
              (((m.factorial / (m - 3).factorial : ℕ) : ℝ) / (m : ℝ) ^ 3) :=
            Finset.sum_le_sum fun j hj ↦ fallingRatio_le_three hm
              (Finset.mem_Ico.mp hj).1 (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)
        _ = ((m - 2 : ℕ) : ℝ) * (((m * (m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, Nat.card_Ico, show m + 1 - 3 = m - 2 by omega, nsmul_eq_mul, h3]
    rw [hhead]
    have hm_real : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hc1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (show 1 ≤ m by omega)
    have hc2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      exact_mod_cast Nat.cast_sub (show 2 ≤ m by omega)
    have hnum : (1 + 1 + ((m * (m - 1) : ℕ) : ℝ) / (m : ℝ) ^ 2) +
        ((m - 2 : ℕ) : ℝ) * (((m * (m - 1) * (m - 2) : ℕ) : ℝ) / (m : ℝ) ^ 3) < (m : ℝ) := by
      push_cast
      rw [hc1, hc2]
      refine lt_of_mul_lt_mul_right ?_ (pow_pos hmpos 3).le
      have hclear : (1 + 1 + (m : ℝ) * ((m : ℝ) - 1) / (m : ℝ) ^ 2 +
          ((m : ℝ) - 2) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / (m : ℝ) ^ 3)) *
          (m : ℝ) ^ 3 =
          2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 * ((m : ℝ) - 1) +
            ((m : ℝ) - 2) ^ 2 * (m : ℝ) * ((m : ℝ) - 1) := by
        field_simp [hmpos.ne']
        ring
      rw [hclear]
      nlinarith [sq_nonneg ((m : ℝ) - 3)]
    linarith
  calc (m.factorial : ℝ) * ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ)
      = ∑ j ∈ Finset.range (m + 1),
          (m.factorial : ℝ) * ((m : ℝ) ^ (m - j) / ((m - j).factorial : ℝ)) := by
        rw [hrefl, Finset.mul_sum]
    _ = (m : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
          (((m.factorial / (m - j).factorial : ℕ) : ℝ) / (m : ℝ) ^ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    _ < (m : ℝ) ^ m * (m : ℝ) := mul_lt_mul_of_pos_left hsplit (pow_pos hmpos m)
    _ = (m : ℝ) ^ (m + 1) := (pow_succ (m : ℝ) m).symm

/-- Sharp repair for `4 ≤ κ`: `b * alohaOptimalProb b κ < κ - 1` holds for all `0 < b`
and `4 ≤ κ`. -/
theorem mul_alohaOptimalProb_lt_sub_one_of_four_le {b : ℝ} (hb : 0 < b) {κ : ℕ} (hκ : 4 ≤ κ) :
    b * alohaOptimalProb b κ < (κ : ℝ) - 1 := by
  rw [mul_alohaOptimalProb hb.ne' κ]
  exact alohaOptimalAttemptRate_lt_sub_one hκ

end Papers.arxiv_2301_08180
