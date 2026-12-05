module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Schweiger, "On Moebius maps which are
   characterised by the configuration ot their dual maps", arXiv:2311.14978 (v1),
   https://arxiv.org/abs/2311.14978. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2311_14978.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Piecewise Fractional Linear Maps of Type `(-, +, +)`

Formalization of Section 3 (`lines 220-287`) of Fritz Schweiger, *On Moebius maps which are
characterised by the configuration of their dual maps* (`arXiv:2311.14978`, 2023).

## Main declarations
- `mppTwoBranchM1`, `mppTwoBranchM2`, `mppTwoBranchDensity`, `caseMPP_twoBranch_invariant`:
  two-branch map `V_α(x) = (1 - x) / (2 - x)`, `V_ν(x) = (1 + (ν - 1)*x) / (2 + (ν - 2)*x)` and
  its invariant density `h(x) = 1 / ((1 + (ν - 2)*x) * (ν + (1 - ν)*x))`.
- `shiftedFib`, `caseMPP_Valpha_iterate`, `caseMPP_oneStep_partialSum`, `caseMPP_fib_ratio_tendsto`,
  `mppOneStepXi`, `mppOneStepDensity`, `caseMPP_oneStep_closedForm_invariant`: shifted Fibonacci
  numbers `F_{-2} = 1, F_{-1} = 0, F_n = Nat.fib (n + 1)`, iterates `V_α^n(x)`, telescoping
  partial sums, ratio limit `F_n / F_{n-2} → φ + 1`, and closed-form 1-step extension density
  `g(x) = 1 / ((1 + (ν - 2)*x) * (1 + ξ₀ * x))` with `ξ₀ = (-3 + √5) / 2`.
- `mppThreeM1`, `mppThreeM2`, `mppThreeM3`, `caseMPP_hasSigns`, `mppXi`, `caseMPP_dual_fixedPoints`:
  three-branch family of type `(-, +, +)` and fixed points `η ∈ {-1, v - 2}` of `V_v*` and
  `ξ = (m - 4 + √(m^2 + 4)) / 2` of `V_m*`.
- `caseMPP_lemma9_eta_cond`, `caseMPP_lemma10_xi_cond`, `caseMPP_lemma11_xi_eq_eta`,
  `caseMPP_lemma12_eta_neg_one`: Lemmas 9-12 analyzing the dual matching conditions
  `V_l*(η) = V_m*(η)` and `V_l*(ξ) = V_v*(ξ)`.
- `caseMPP_example1a`, `caseMPP_example1b`, `caseMPP_example2`: Examples 1(a), 1(b), and 2.
- `caseMPP_theorem3_exceptionalDual`: Theorem 3 establishing the exceptional dual configuration
  and closed-form two-pole invariant density `g(x) = 1 / ((1 + (v - 2)*x) * (1 + ξ * x))`.

## Source correspondence
- Compiled `main.tex` (`arXiv:2311.14978`), Section 3 (lines 220-287): Lemmas 9-12, Examples 1-2,
  and Theorem 3.
-/

@[expose] public section

namespace Papers.arxiv_2311_14978

/-! ### Two-Branch Map `(V_α, V_ν)` and Invariant Density -/

/-- Decreasing branch matrix `M_α = [[2, -1], [1, -1]]` for `V_α(x) = (1 - x) / (2 - x)`
(`line 223`). -/
def mppTwoBranchM1 : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (-1) 1 (-1)

/-- Unfolding lemma for `mppTwoBranchM1`. -/
theorem mppTwoBranchM1_def : mppTwoBranchM1 = mobiusMatrix 2 (-1) 1 (-1) := rfl

/-- Increasing branch matrix `M_ν = [[2, ν - 2], [1, ν - 1]]` for
`V_ν(x) = (1 + (ν - 1)*x) / (2 + (ν - 2)*x)` (`line 223`). -/
def mppTwoBranchM2 (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (ν - 2) 1 (ν - 1)

/-- Unfolding lemma for `mppTwoBranchM2`. -/
theorem mppTwoBranchM2_def (ν : ℝ) :
    mppTwoBranchM2 ν = mobiusMatrix 2 (ν - 2) 1 (ν - 1) := rfl

/-- Invariant density `h(x) = 1 / ((1 + (ν - 2)*x) * (ν + (1 - ν)*x))` of the two-branch
`(-, +)` map (`line 223`). -/
noncomputable def mppTwoBranchDensity (ν x : ℝ) : ℝ :=
  1 / ((1 + (ν - 2) * x) * (ν + (1 - ν) * x))

/-- Unfolding lemma for `mppTwoBranchDensity`. -/
theorem mppTwoBranchDensity_def (ν x : ℝ) :
    mppTwoBranchDensity ν x = 1 / ((1 + (ν - 2) * x) * (ν + (1 - ν) * x)) := rfl

/-- Verification that `mppTwoBranchDensity ν` is an invariant density for `(V_α, V_ν)` on
`{x ∈ (0, 1) | 1 + (ν - 2) * x ≠ 0}` whenever `ν > 0` (`line 223`). -/
theorem caseMPP_twoBranch_invariant {ν : ℝ} (hν : 0 < ν) :
    IsInvariantDensityTwoM mppTwoBranchM1 (mppTwoBranchM2 ν) (mppTwoBranchDensity ν)
      {x ∈ Set.Ioo (0 : ℝ) 1 | 1 + (ν - 2) * x ≠ 0} := by
  intro x hx
  rcases hx with ⟨⟨hx0, hx1⟩, hxν⟩
  have hd1 : 2 - x ≠ 0 := by linarith
  have hd2 : 2 + (ν - 2) * x ≠ 0 := by
    have : 2 + (ν - 2) * x = 2 * (1 - x) + ν * x := by ring
    nlinarith
  have ha : 1 + (ν - 2) * x ≠ 0 := hxν
  have hb : ν + (1 - ν) * x ≠ 0 := by
    have : ν + (1 - ν) * x = ν * (1 - x) + x := by ring
    nlinarith
  have hc : 1 + ν - x ≠ 0 := by linarith
  simp only [mppTwoBranchM1, mppTwoBranchM2, mppTwoBranchDensity,
    mobiusEval_matrix, mobiusJacobian_matrix]
  have h1a : 1 + (ν - 2) * ((1 + (-1) * x) / (2 + (-1) * x)) =
      (ν + (1 - ν) * x) / (2 - x) := by
    have h2 : 2 + (-1) * x = 2 - x := by ring
    rw [h2, mul_div_assoc', add_div' _ _ _ hd1]
    congr 1; ring
  have h1b : ν + (1 - ν) * ((1 + (-1) * x) / (2 + (-1) * x)) =
      (1 + ν - x) / (2 - x) := by
    have h2 : 2 + (-1) * x = 2 - x := by ring
    rw [h2, mul_div_assoc', add_div' _ _ _ hd1]
    congr 1; ring
  have h2a : 1 + (ν - 2) * ((1 + (ν - 1) * x) / (2 + (ν - 2) * x)) =
      (ν * (1 + (ν - 2) * x)) / (2 + (ν - 2) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hd2]
    congr 1; ring
  have h2b : ν + (1 - ν) * ((1 + (ν - 1) * x) / (2 + (ν - 2) * x)) =
      (1 + ν - x) / (2 + (ν - 2) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hd2]
    congr 1; ring
  have hdet1 : |2 * (-1 : ℝ) - (-1) * 1| = 1 := by norm_num
  have hdet2 : |2 * (ν - 1) - (ν - 2) * 1| = ν := by
    have : 2 * (ν - 1) - (ν - 2) * 1 = ν := by ring
    rw [this, abs_of_pos hν]
  have h2eq : 2 + (-1) * x = 2 - x := by ring
  rw [h1a, h1b, h2a, h2b, hdet1, hdet2, h2eq]
  have hsq1 : (2 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  have hsq2 : (2 + (ν - 2) * x) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
  have ht1 : 1 / ((ν + (1 - ν) * x) / (2 - x) * ((1 + ν - x) / (2 - x))) *
      (1 / (2 - x) ^ 2) =
      1 / ((ν + (1 - ν) * x) * (1 + ν - x)) := by
    field_simp [hb, hc, hd1]
  have ht2 : 1 / (ν * (1 + (ν - 2) * x) / (2 + (ν - 2) * x) *
      ((1 + ν - x) / (2 + (ν - 2) * x))) *
      (ν / (2 + (ν - 2) * x) ^ 2) =
      1 / ((1 + (ν - 2) * x) * (1 + ν - x)) := by
    field_simp [hν.ne', ha, hc, hd2]
  rw [ht1, ht2, div_add_div _ _ (mul_ne_zero hb hc) (mul_ne_zero ha hc)]
  refine (div_eq_div_iff (mul_ne_zero (mul_ne_zero hb hc) (mul_ne_zero ha hc))
    (mul_ne_zero ha hb)).mpr ?_
  ring

/-- Invariance of `mppTwoBranchDensity ν` on all of `(0, 1)` whenever `1 ≤ ν` (`line 223`). -/
theorem caseMPP_twoBranch_invariant_Ioo {ν : ℝ} (hν : 1 ≤ ν) :
    IsInvariantDensityTwoM mppTwoBranchM1 (mppTwoBranchM2 ν) (mppTwoBranchDensity ν)
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  refine caseMPP_twoBranch_invariant (by linarith) x ⟨hx, ?_⟩
  rcases hx with ⟨hx0, hx1⟩
  have : 1 + (ν - 2) * x = (1 - x) + (ν - 1) * x := by ring
  nlinarith

/-! ### Shifted Fibonacci Numbers, Iterates `V_α^n`, and Telescoping 1-Step Extension -/

/-- Auxiliary shifted Fibonacci sequence `G_m = F_{m - 4}` (`m : ℕ`) with
`G_0 = 2, G_1 = -1, G_2 = 1, G_3 = 0, G_4 = 1`, and `G_{n+4} = Nat.fib (n + 1)`. -/
def shiftedFibNat : ℕ → ℝ
  | 0 => 2
  | 1 => -1
  | 2 => 1
  | 3 => 0
  | n + 4 => (Nat.fib (n + 1) : ℝ)

private lemma shiftedFibNat_add_two (m : ℕ) :
    shiftedFibNat (m + 2) = shiftedFibNat (m + 1) + shiftedFibNat m := by
  rcases m with _ | _ | _ | _ | m
  · norm_num [shiftedFibNat]
  · norm_num [shiftedFibNat]
  · norm_num [shiftedFibNat]
  · norm_num [shiftedFibNat]
  · simp only [shiftedFibNat, Nat.fib_add_two]
    push_cast
    ring

/-- Shifted Fibonacci numbers `F_k` (`k : ℤ`) with `F_{-4} = 2`, `F_{-3} = -1`, `F_{-2} = 1`,
`F_{-1} = 0`, and `F_n = Nat.fib (n + 1)` for `n ≥ 0` (`line 224`). -/
def shiftedFib (k : ℤ) : ℝ :=
  if -4 ≤ k then shiftedFibNat (k + 4).toNat else 0

private lemma shiftedFib_of_ge {k : ℤ} (hk : -4 ≤ k) :
    shiftedFib k = shiftedFibNat (k + 4).toNat := by
  rw [shiftedFib, ite_eq_left_iff]
  intro hnot
  exact absurd hk hnot

/-- Unfolding lemma for `shiftedFib` on non-negative integers. -/
@[simp]
theorem shiftedFib_natCast (n : ℕ) : shiftedFib (n : ℤ) = (Nat.fib (n + 1) : ℝ) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  have h1 : ((n : ℤ) + 4).toNat = n + 4 := by omega
  rw [h1, shiftedFibNat]

@[simp]
theorem shiftedFib_neg_one : shiftedFib (-1) = 0 := by
  rw [shiftedFib_of_ge (by omega)]
  rfl

@[simp]
theorem shiftedFib_neg_two : shiftedFib (-2) = 1 := by
  rw [shiftedFib_of_ge (by omega)]
  rfl

@[simp]
theorem shiftedFib_neg_three : shiftedFib (-3) = -1 := by
  rw [shiftedFib_of_ge (by omega)]
  rfl

@[simp]
theorem shiftedFib_neg_four : shiftedFib (-4) = 2 := by
  rw [shiftedFib_of_ge (by omega)]
  rfl

/-- For every `n : ℕ`, `shiftedFib (n - 1) = Nat.fib n`. -/
@[simp]
theorem shiftedFib_sub_one (n : ℕ) : shiftedFib ((n : ℤ) - 1) = (Nat.fib n : ℝ) := by
  cases n with
  | zero =>
    rw [shiftedFib_of_ge (by omega)]
    have h0 : (((0 : ℕ) : ℤ) - 1 + 4).toNat = 3 := rfl
    rw [h0, shiftedFibNat, Nat.fib_zero]
    norm_num
  | succ n =>
    have h : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    rw [h, shiftedFib_natCast]

private lemma shiftedFib_nat_sub_four (n : ℕ) : shiftedFib ((n : ℤ) - 4) = shiftedFibNat n := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1; omega

private lemma shiftedFib_nat_sub_three (n : ℕ) :
    shiftedFib ((n : ℤ) - 3) = shiftedFibNat (n + 1) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1; omega

private lemma shiftedFib_nat_sub_two (n : ℕ) :
    shiftedFib ((n : ℤ) - 2) = shiftedFibNat (n + 2) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1; omega

private lemma shiftedFib_nat_sub_one (n : ℕ) :
    shiftedFib ((n : ℤ) - 1) = shiftedFibNat (n + 3) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1; omega

private lemma shiftedFib_nat_zero (n : ℕ) : shiftedFib (n : ℤ) = shiftedFibNat (n + 4) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1

private lemma shiftedFib_nat_add_one (n : ℕ) :
    shiftedFib ((n : ℤ) + 1) = shiftedFibNat (n + 5) := by
  have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  rw [shiftedFib_of_ge (by omega)]
  congr 1

/-- Fibonacci recurrence `F_{k+2} = F_{k+1} + F_k` for `k ≥ -4`. -/
theorem shiftedFib_add_two {k : ℤ} (hk : -4 ≤ k) :
    shiftedFib (k + 2) = shiftedFib (k + 1) + shiftedFib k := by
  rw [shiftedFib_of_ge (by omega), shiftedFib_of_ge (by omega), shiftedFib_of_ge hk]
  have e1 : (k + 2 + 4).toNat = (k + 4).toNat + 2 := by omega
  have e2 : (k + 1 + 4).toNat = (k + 4).toNat + 1 := by omega
  rw [e1, e2]
  exact shiftedFibNat_add_two _

/-- Matrix power `M_α^n = [[F_{n+1}, -F_{n-1}], [F_{n-1}, -F_{n-3}]]` (`line 224`). -/
def mppValphaPowMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix (shiftedFib ((n : ℤ) + 1)) (-shiftedFib ((n : ℤ) - 1))
    (shiftedFib ((n : ℤ) - 1)) (-shiftedFib ((n : ℤ) - 3))

/-- Unfolding lemma for `mppValphaPowMatrix`. -/
theorem mppValphaPowMatrix_def (n : ℕ) :
    mppValphaPowMatrix n =
      mobiusMatrix (shiftedFib ((n : ℤ) + 1)) (-shiftedFib ((n : ℤ) - 1))
        (shiftedFib ((n : ℤ) - 1)) (-shiftedFib ((n : ℤ) - 3)) := rfl

/-- Determinant identity `det (M_α^n) = (-1)^n`. -/
theorem mppValphaPowMatrix_det (n : ℕ) :
    (mppValphaPowMatrix n).det = (-1 : ℝ) ^ n := by
  simp only [mppValphaPowMatrix, mobiusMatrix_det,
    shiftedFib_nat_add_one, shiftedFib_nat_sub_one, shiftedFib_nat_sub_three]
  induction n with
  | zero => norm_num [shiftedFibNat]
  | succ n ih =>
    have h1 : shiftedFibNat (n + 3) = shiftedFibNat (n + 2) + shiftedFibNat (n + 1) :=
      shiftedFibNat_add_two (n + 1)
    have h2 : shiftedFibNat (n + 4) = shiftedFibNat (n + 3) + shiftedFibNat (n + 2) :=
      shiftedFibNat_add_two (n + 2)
    have h3 : shiftedFibNat (n + 5) = shiftedFibNat (n + 4) + shiftedFibNat (n + 3) :=
      shiftedFibNat_add_two (n + 3)
    have h4 : shiftedFibNat (n + 6) = shiftedFibNat (n + 5) + shiftedFibNat (n + 4) :=
      shiftedFibNat_add_two (n + 4)
    have e1 : n + 1 + 1 = n + 2 := by omega
    have e2 : n + 1 + 3 = n + 4 := by omega
    have e3 : n + 1 + 5 = n + 6 := by omega
    rw [e1, e2, e3]
    rw [h3, h2, h1] at ih
    rw [h4, h3, h2, h1, pow_succ]
    linear_combination -ih

/-- Positivity of the denominator `F_{n+1} - F_{n-1} * x` for `x < 1`. -/
private lemma mpp_fib_denom_pos (n : ℕ) {x : ℝ} (hx : x < 1) :
    0 < shiftedFib ((n : ℤ) + 1) - shiftedFib ((n : ℤ) - 1) * x := by
  cases n with
  | zero =>
    have h1 : shiftedFib 1 = 1 := by simpa using shiftedFib_natCast 1
    simp only [Nat.cast_zero, zero_add, zero_sub, shiftedFib_neg_one, h1]
    norm_num
  | succ n =>
    have h1 : (((n + 1 : ℕ) : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) := by omega
    rw [h1, shiftedFib_natCast, shiftedFib_sub_one]
    have hid : n + 2 + 1 = n + 3 := by omega
    rw [hid]
    have hpos1 : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hle : (Nat.fib (n + 1) : ℝ) ≤ (Nat.fib (n + 3) : ℝ) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have hmul : (Nat.fib (n + 1) : ℝ) * x < (Nat.fib (n + 1) : ℝ) :=
      mul_lt_of_lt_one_right hpos1 hx
    linarith

/-- Explicit iterate formula `V_α^n(x) = (F_{n-1} - F_{n-3}*x) / (F_{n+1} - F_{n-1}*x)` for
`x < 1` (`line 224`). -/
theorem caseMPP_Valpha_iterate (n : ℕ) {x : ℝ} (hx : x < 1) :
    (mobiusEval mppTwoBranchM1)^[n] x =
      (shiftedFib ((n : ℤ) - 1) - shiftedFib ((n : ℤ) - 3) * x) /
        (shiftedFib ((n : ℤ) + 1) - shiftedFib ((n : ℤ) - 1) * x) := by
  induction n with
  | zero =>
    have h1 : shiftedFib 1 = 1 := by simpa using shiftedFib_natCast 1
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_sub, zero_add,
      shiftedFib_neg_one, shiftedFib_neg_three, h1]
    norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hden : shiftedFib ((n : ℤ) + 1) - shiftedFib ((n : ℤ) - 1) * x ≠ 0 :=
      (mpp_fib_denom_pos n hx).ne'
    simp only [mppTwoBranchM1, mobiusEval_matrix]
    rw [mul_div_assoc', add_div' _ _ _ hden,
      add_div' _ _ _ hden, div_div_div_cancel_right₀ hden]
    simp only [shiftedFib_nat_add_one, shiftedFib_nat_sub_one, shiftedFib_nat_sub_three]
    have e2 : n + 1 + 1 = n + 2 := by omega
    have e4 : n + 1 + 3 = n + 4 := by omega
    have e6 : n + 1 + 5 = n + 6 := by omega
    rw [e2, e4, e6]
    have h1 : shiftedFibNat (n + 3) = shiftedFibNat (n + 2) + shiftedFibNat (n + 1) :=
      shiftedFibNat_add_two (n + 1)
    have h2 : shiftedFibNat (n + 4) = shiftedFibNat (n + 3) + shiftedFibNat (n + 2) :=
      shiftedFibNat_add_two (n + 2)
    have h3 : shiftedFibNat (n + 5) = shiftedFibNat (n + 4) + shiftedFibNat (n + 3) :=
      shiftedFibNat_add_two (n + 3)
    have h4 : shiftedFibNat (n + 6) = shiftedFibNat (n + 5) + shiftedFibNat (n + 4) :=
      shiftedFibNat_add_two (n + 4)
    rw [h4, h3, h2, h1]
    congr 1 <;> ring

/-- Linear denominator factor `D_k(x) = (F_{k-2} + ν F_{k-1}) - (F_{k-4} + ν F_{k-3}) * x`
appearing in the telescoping partial sum (`line 224`). -/
def mppFibDenom (ν : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (shiftedFib ((k : ℤ) - 2) + ν * shiftedFib ((k : ℤ) - 1)) -
    (shiftedFib ((k : ℤ) - 4) + ν * shiftedFib ((k : ℤ) - 3)) * x

/-- Unfolding lemma for `mppFibDenom`. -/
theorem mppFibDenom_def (ν : ℝ) (k : ℕ) (x : ℝ) :
    mppFibDenom ν k x =
      (shiftedFib ((k : ℤ) - 2) + ν * shiftedFib ((k : ℤ) - 1)) -
        (shiftedFib ((k : ℤ) - 4) + ν * shiftedFib ((k : ℤ) - 3)) * x := rfl

private lemma mppFibDenom_eq_nat (ν : ℝ) (k : ℕ) (x : ℝ) :
    mppFibDenom ν k x =
      (shiftedFibNat (k + 2) + ν * shiftedFibNat (k + 3)) -
        (shiftedFibNat k + ν * shiftedFibNat (k + 1)) * x := by
  simp only [mppFibDenom, shiftedFib_nat_sub_two, shiftedFib_nat_sub_one,
    shiftedFib_nat_sub_four, shiftedFib_nat_sub_three]

@[simp]
theorem mppFibDenom_zero (ν x : ℝ) : mppFibDenom ν 0 x = 1 + (ν - 2) * x := by
  rw [mppFibDenom_eq_nat]
  norm_num [shiftedFibNat]
  ring

private lemma mppFibDenom_pos_succ (k : ℕ) {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < mppFibDenom ν (k + 1) x := by
  rw [mppFibDenom_eq_nat]
  rcases k with _ | _ | _ | k
  · norm_num [shiftedFibNat]
    have : ν - (-1 + ν) * x = ν * (1 - x) + x := by ring
    nlinarith
  · norm_num [shiftedFibNat]
    nlinarith
  · norm_num [shiftedFibNat]
    nlinarith
  · have e1 : k + 1 + 1 + 1 + 1 + 2 = (k + 2) + 4 := by omega
    have e2 : k + 1 + 1 + 1 + 1 + 3 = (k + 3) + 4 := by omega
    have e3 : k + 1 + 1 + 1 + 1 = k + 4 := by omega
    have e4 : k + 1 + 1 + 1 + 1 + 1 = (k + 1) + 4 := by omega
    rw [e1, e2, e3, e4]
    simp only [shiftedFibNat]
    have f1 : k + 1 + 1 = k + 2 := by omega
    have f2 : k + 2 + 1 = k + 3 := by omega
    have f3 : k + 3 + 1 = k + 4 := by omega
    rw [f1, f2, f3]
    have hpos1 : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hle1 : (Nat.fib (k + 1) : ℝ) ≤ (Nat.fib (k + 3) : ℝ) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have hle2 : (Nat.fib (k + 2) : ℝ) ≤ (Nat.fib (k + 4) : ℝ) := by
      exact_mod_cast Nat.fib_mono (by omega)
    have hnonneg2 : (0 : ℝ) ≤ (Nat.fib (k + 2) : ℝ) := Nat.cast_nonneg _
    have hm1 : (Nat.fib (k + 1) : ℝ) * x < (Nat.fib (k + 1) : ℝ) :=
      mul_lt_of_lt_one_right hpos1 hx1
    have hm2 : (Nat.fib (k + 2) : ℝ) * x ≤ (Nat.fib (k + 2) : ℝ) := by nlinarith
    have hterm2 : ν * ((Nat.fib (k + 2) : ℝ) * x) ≤ ν * (Nat.fib (k + 4) : ℝ) := by nlinarith
    have hlin : ((Nat.fib (k + 1) : ℝ) + ν * (Nat.fib (k + 2) : ℝ)) * x =
        (Nat.fib (k + 1) : ℝ) * x + ν * ((Nat.fib (k + 2) : ℝ) * x) := by ring
    linarith

/-- Factorization of each term `h(V_α^k x) * ω_α^k(x) = 1 / (D_k(x) * D_{k+1}(x))` (`line 224`). -/
theorem caseMPP_oneStep_term (k : ℕ) {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x) (hx1 : x < 1)
    (hxν : 1 + (ν - 2) * x ≠ 0) :
    mppTwoBranchDensity ν (mobiusEval (mppValphaPowMatrix k) x) *
        mobiusJacobian (mppValphaPowMatrix k) x =
      1 / (mppFibDenom ν k x * mppFibDenom ν (k + 1) x) := by
  have hden : shiftedFib ((k : ℤ) + 1) - shiftedFib ((k : ℤ) - 1) * x ≠ 0 :=
    (mpp_fib_denom_pos k hx1).ne'
  have hdet := mppValphaPowMatrix_det k
  have habs : |(mppValphaPowMatrix k).det| = 1 := by
    rw [hdet, abs_pow, abs_neg, abs_one, one_pow]
  rw [mobiusJacobian_def, habs, mppTwoBranchDensity_def, mppFibDenom_eq_nat, mppFibDenom_eq_nat]
  simp only [mppValphaPowMatrix, mobiusEval_matrix,
    mobiusMatrix_zero_zero, mobiusMatrix_zero_one,
    shiftedFib_nat_add_one, shiftedFib_nat_sub_one, shiftedFib_nat_sub_three] at hden ⊢
  have hd_eq : shiftedFibNat (k + 5) + -shiftedFibNat (k + 3) * x =
      shiftedFibNat (k + 5) - shiftedFibNat (k + 3) * x := by ring
  have r0 := shiftedFibNat_add_two k
  have r1 := shiftedFibNat_add_two (k + 1)
  have r2 := shiftedFibNat_add_two (k + 2)
  have r3 := shiftedFibNat_add_two (k + 3)
  have h1 : 1 + (ν - 2) *
      ((shiftedFibNat (k + 3) + -shiftedFibNat (k + 1) * x) /
        (shiftedFibNat (k + 5) - shiftedFibNat (k + 3) * x)) =
      ((shiftedFibNat (k + 2) + ν * shiftedFibNat (k + 3)) -
        (shiftedFibNat k + ν * shiftedFibNat (k + 1)) * x) /
        (shiftedFibNat (k + 5) - shiftedFibNat (k + 3) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hden]
    congr 1
    linear_combination r3 + r2 - (r1 + r0) * x
  have h2 : ν + (1 - ν) *
      ((shiftedFibNat (k + 3) + -shiftedFibNat (k + 1) * x) /
        (shiftedFibNat (k + 5) - shiftedFibNat (k + 3) * x)) =
      ((shiftedFibNat (k + 3) + ν * shiftedFibNat (k + 4)) -
        (shiftedFibNat (k + 1) + ν * shiftedFibNat (k + 2)) * x) /
        (shiftedFibNat (k + 5) - shiftedFibNat (k + 3) * x) := by
    rw [mul_div_assoc', add_div' _ _ _ hden]
    congr 1
    linear_combination ν * r3 - ν * r1 * x
  rw [hd_eq, h1, h2]
  have hd_pos1 : 0 < mppFibDenom ν (k + 1) x := mppFibDenom_pos_succ k hν hx0 hx1
  rw [mppFibDenom_eq_nat] at hd_pos1
  have hd_ne0 : (shiftedFibNat (k + 2) + ν * shiftedFibNat (k + 3)) -
      (shiftedFibNat k + ν * shiftedFibNat (k + 1)) * x ≠ 0 := by
    cases k with
    | zero =>
      norm_num [shiftedFibNat]
      intro h0
      apply hxν
      linarith
    | succ k =>
      have hp := mppFibDenom_pos_succ k hν hx0 hx1
      rw [mppFibDenom_eq_nat] at hp
      exact hp.ne'
  field_simp [hden, hd_ne0, hd_pos1.ne']

/-- Cassini-type identity `G_N * G_{M+2} - G_{N+1} * G_{M+1} = (-1)^N * G_{M - N}` for
`N ≤ M : ℕ`. -/
private lemma shiftedFibNat_dOcagne (N : ℕ) :
    ∀ M : ℕ, N ≤ M →
      shiftedFibNat (N + 4) * shiftedFibNat (M + 2) -
          shiftedFibNat (N + 5) * shiftedFibNat (M + 1) =
        (-1 : ℝ) ^ N * shiftedFibNat (M - N) := by
  induction N with
  | zero =>
    intro M _
    have h4 : shiftedFibNat 4 = 1 := by norm_num [shiftedFibNat]
    have h5 : shiftedFibNat 5 = 1 := by norm_num [shiftedFibNat]
    rw [zero_add, h4, h5, Nat.sub_zero, shiftedFibNat_add_two M]
    ring
  | succ N ih =>
    intro M hM
    have hrecN : shiftedFibNat (N + 1 + 5) = shiftedFibNat (N + 5) + shiftedFibNat (N + 4) := by
      simpa using shiftedFibNat_add_two (N + 4)
    have hrecM : shiftedFibNat (M + 2) = shiftedFibNat (M + 1) + shiftedFibNat M :=
      shiftedFibNat_add_two M
    have hN1 : N + 1 + 4 = N + 5 := by omega
    rw [hN1, hrecN, hrecM]
    have hih := ih (M - 1) (by omega)
    have e1 : M - 1 + 2 = M + 1 := by omega
    have e2 : M - 1 + 1 = M := by omega
    have e3 : M - 1 - N = M - (N + 1) := by omega
    rw [e1, e2, e3] at hih
    rw [pow_succ]
    linear_combination -hih

/-- Telescoping identity for the partial sum of the 1-step extension series (`line 224`):
`∑_{k=0}^N (-1)^k * h(V_α^k x) * ω_α^k(x) = F_N / ((1 + (ν - 2)*x) * D_{N+1}(x))`. -/
theorem caseMPP_oneStep_partialSum (N : ℕ) {ν x : ℝ} (hν : 0 < ν) (hx0 : 0 < x) (hx1 : x < 1)
    (hxν : 1 + (ν - 2) * x ≠ 0) :
    ∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ k *
          (mppTwoBranchDensity ν (mobiusEval (mppValphaPowMatrix k) x) *
            mobiusJacobian (mppValphaPowMatrix k) x) =
      shiftedFib N / ((1 + (ν - 2) * x) * mppFibDenom ν (N + 1) x) := by
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, zero_add]
    rw [caseMPP_oneStep_term 0 hν hx0 hx1 hxν, mppFibDenom_zero]
    have h0 : shiftedFib (0 : ℕ) = 1 := by
      rw [shiftedFib_natCast]
      norm_num
    rw [h0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, caseMPP_oneStep_term (N + 1) hν hx0 hx1 hxν]
    have hDN1 : mppFibDenom ν (N + 1) x ≠ 0 := (mppFibDenom_pos_succ N hν hx0 hx1).ne'
    have hDN2 : mppFibDenom ν (N + 1 + 1) x ≠ 0 :=
      (mppFibDenom_pos_succ (N + 1) hν hx0 hx1).ne'
    have hident :
        shiftedFib N * mppFibDenom ν (N + 1 + 1) x + (-1 : ℝ) ^ (N + 1) * (1 + (ν - 2) * x) =
          shiftedFib ((N + 1 : ℕ) : ℤ) * mppFibDenom ν (N + 1) x := by
      have c1 := shiftedFibNat_dOcagne N N (le_rfl)
      have c2 := shiftedFibNat_dOcagne N (N + 1) (by omega)
      have c3 := shiftedFibNat_dOcagne N (N + 2) (by omega)
      have s1 : N - N = 0 := by omega
      have s2 : N + 1 - N = 1 := by omega
      have s3 : N + 2 - N = 2 := by omega
      rw [s1] at c1
      rw [s2] at c2
      rw [s3] at c3
      have g0 : shiftedFibNat 0 = 2 := rfl
      have g1 : shiftedFibNat 1 = -1 := rfl
      have g2 : shiftedFibNat 2 = 1 := rfl
      rw [g0] at c1
      rw [g1] at c2
      rw [g2, mul_one] at c3
      simp only [shiftedFib_nat_zero, mppFibDenom_eq_nat, Nat.add_assoc] at c1 c2 c3 ⊢
      rw [pow_succ]
      linear_combination c3 - x * c1 - ν * x * c2
    rw [mul_one_div, div_add_div _ _ (mul_ne_zero hxν hDN1) (mul_ne_zero hDN1 hDN2)]
    refine (div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hxν hDN1) (mul_ne_zero hDN1 hDN2))
      (mul_ne_zero hxν hDN2)).mpr ?_
    calc
      (shiftedFib N * (mppFibDenom ν (N + 1) x * mppFibDenom ν (N + 1 + 1) x) +
          (1 + (ν - 2) * x) * mppFibDenom ν (N + 1) x * (-1 : ℝ) ^ (N + 1)) *
          ((1 + (ν - 2) * x) * mppFibDenom ν (N + 1 + 1) x)
          = (shiftedFib N * mppFibDenom ν (N + 1 + 1) x + (-1 : ℝ) ^ (N + 1) * (1 + (ν - 2) * x)) *
              ((1 + (ν - 2) * x) * mppFibDenom ν (N + 1) x * mppFibDenom ν (N + 1 + 1) x) := by
            ring
      _ = shiftedFib ((N + 1 : ℕ) : ℤ) * mppFibDenom ν (N + 1) x *
            ((1 + (ν - 2) * x) * mppFibDenom ν (N + 1) x * mppFibDenom ν (N + 1 + 1) x) := by
          rw [hident]
      _ = shiftedFib ((N + 1 : ℕ) : ℤ) *
            ((1 + (ν - 2) * x) * mppFibDenom ν (N + 1) x *
              (mppFibDenom ν (N + 1) x * mppFibDenom ν (N + 1 + 1) x)) := by ring

/-- Ratio limit `lim_{n → ∞} F_n / F_{n-2} = φ + 1` where `φ = Real.goldenRatio = (1 + √5) / 2`
(`line 224`). -/
theorem caseMPP_fib_ratio_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / (Nat.fib (n - 1) : ℝ))
      Filter.atTop (nhds (Real.goldenRatio + 1)) := by
  have hr_norm : ‖Real.goldenConj / Real.goldenRatio‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_neg Real.goldenConj_neg,
      abs_of_pos Real.goldenRatio_pos, div_lt_one Real.goldenRatio_pos]
    linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ (n - 1))
      Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr_norm
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ Real.goldenRatio ^ 2 -
        (Real.goldenConj / Real.goldenRatio) ^ (n - 1) * Real.goldenConj ^ 2)
      Filter.atTop (nhds (Real.goldenRatio ^ 2 - 0 * Real.goldenConj ^ 2)) :=
    tendsto_const_nhds.sub (hpow0.mul tendsto_const_nhds)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) - (Real.goldenConj / Real.goldenRatio) ^ (n - 1))
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow0
  have hdiv := hnum.div hden (by norm_num)
  rw [zero_mul, sub_zero, sub_zero, div_one, Real.goldenRatio_sq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [← Real.goldenRatio_sq, Real.coe_fib_eq (n + 1), Real.coe_fib_eq (n - 1),
    div_div_div_cancel_right₀ h5]
  have he1 : n + 1 = (n - 1) + 2 := by omega
  rw [he1]
  generalize Real.goldenRatio = φ at hφ ⊢
  generalize Real.goldenConj = ψ
  have hφn : φ ^ (n - 1) ≠ 0 := pow_ne_zero _ hφ
  rw [pow_add, pow_add, div_pow]
  field_simp [hφn]

/-- The constant pole parameter `ξ₀ = (-3 + √5) / 2` of the 1-step extension (`line 226`). -/
noncomputable def mppOneStepXi : ℝ :=
  (-3 + Real.sqrt 5) / 2

/-- Unfolding lemma for `mppOneStepXi`. -/
theorem mppOneStepXi_def : mppOneStepXi = (-3 + Real.sqrt 5) / 2 := rfl

/-- Closed-form two-pole invariant density `g(x) = 1 / ((1 + (ν - 2)*x) * (1 + ξ₀ * x))` of the
1-step extension (`line 226`). -/
noncomputable def mppOneStepDensity (ν x : ℝ) : ℝ :=
  1 / ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x))

/-- Unfolding lemma for `mppOneStepDensity`. -/
theorem mppOneStepDensity_def (ν x : ℝ) :
    mppOneStepDensity ν x = 1 / ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x)) := rfl

/-- Algebraic equivalence between the partial-fraction expression
`(2 - ν) / (1 + (ν - 2)*x) - 1 / (φ + 1 - x)` and `(2 - ν + ξ₀) * mppOneStepDensity ν x`
(`lines 225-226`). -/
theorem caseMPP_oneStep_density_partial_fraction {ν x : ℝ}
    (hxν : 1 + (ν - 2) * x ≠ 0) (hxξ : 1 + mppOneStepXi * x ≠ 0) :
    (2 - ν) / (1 + (ν - 2) * x) - 1 / (Real.goldenRatio + 1 - x) =
      (2 - ν + mppOneStepXi) * mppOneStepDensity ν x := by
  have hprod : (Real.goldenRatio + 1) * (-mppOneStepXi) = 1 := by
    simp only [Real.goldenRatio, mppOneStepXi]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination -hsq / 4
  have hφ_ne : Real.goldenRatio + 1 ≠ 0 := by
    linarith [Real.goldenRatio_pos]
  have hden_eq : Real.goldenRatio + 1 - x = (Real.goldenRatio + 1) * (1 + mppOneStepXi * x) := by
    calc
      Real.goldenRatio + 1 - x = (Real.goldenRatio + 1) - 1 * x := by ring
      _ = (Real.goldenRatio + 1) - ((Real.goldenRatio + 1) * (-mppOneStepXi)) * x := by
            rw [hprod]
      _ = (Real.goldenRatio + 1) * (1 + mppOneStepXi * x) := by ring
  have hφx_ne : Real.goldenRatio + 1 - x ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero hφ_ne hxξ
  rw [div_sub_div _ _ hxν hφx_ne, mppOneStepDensity_def, hden_eq, mul_one_div]
  refine (div_eq_div_iff (mul_ne_zero hxν (mul_ne_zero hφ_ne hxξ))
    (mul_ne_zero hxν hxξ)).mpr ?_
  calc
    ((2 - ν) * ((Real.goldenRatio + 1) * (1 + mppOneStepXi * x)) - (1 + (ν - 2) * x) * 1) *
        ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x))
        = ((2 - ν) * (Real.goldenRatio + 1) +
            (2 - ν) * ((Real.goldenRatio + 1) * mppOneStepXi) * x - 1 - (ν - 2) * x) *
            ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x)) := by ring
    _ = ((2 - ν) * (Real.goldenRatio + 1) + (2 - ν) * (-1) * x - 1 - (ν - 2) * x) *
          ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x)) := by
          have : (Real.goldenRatio + 1) * mppOneStepXi = -1 := by linarith
          rw [this]
    _ = ((2 - ν) * (Real.goldenRatio + 1) - 1) *
          ((1 + (ν - 2) * x) * (1 + mppOneStepXi * x)) := by ring
    _ = (2 - ν + mppOneStepXi) *
          ((1 + (ν - 2) * x) * ((Real.goldenRatio + 1) * (1 + mppOneStepXi * x))) := by
          have : (2 - ν) * (Real.goldenRatio + 1) - 1 =
              (2 - ν + mppOneStepXi) * (Real.goldenRatio + 1) := by
            have : (Real.goldenRatio + 1) * mppOneStepXi = -1 := by linarith
            linarith
          rw [this]; ring

/-! ### Three-Branch Map `S` of Type `(-, +, +)` and Dual Fixed Points -/

/-- First (decreasing) branch matrix `M_l = [[3, l - 3], [1, -1]]` for
`V_l(x) = (1 - x) / (3 + (l - 3)*x)` (`line 230`). -/
def mppThreeM1 (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 3 (l - 3) 1 (-1)

/-- Unfolding lemma for `mppThreeM1`. -/
theorem mppThreeM1_def (l : ℝ) : mppThreeM1 l = mobiusMatrix 3 (l - 3) 1 (-1) := rfl

/-- Second (increasing) branch matrix `M_m = [[3, 2m - 3], [1, m - 1]]` for
`V_m(x) = (1 + (m - 1)*x) / (3 + (2m - 3)*x)` (`line 230`). -/
def mppThreeM2 (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 3 (2 * m - 3) 1 (m - 1)

/-- Unfolding lemma for `mppThreeM2`. -/
theorem mppThreeM2_def (m : ℝ) : mppThreeM2 m = mobiusMatrix 3 (2 * m - 3) 1 (m - 1) := rfl

/-- Third (increasing) branch matrix `M_v = [[2, v - 2], [1, v - 1]]` for
`V_v(x) = (1 + (v - 1)*x) / (2 + (v - 2)*x)` (`line 230`). -/
def mppThreeM3 (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mobiusMatrix 2 (v - 2) 1 (v - 1)

/-- Unfolding lemma for `mppThreeM3`. -/
theorem mppThreeM3_def (v : ℝ) : mppThreeM3 v = mobiusMatrix 2 (v - 2) 1 (v - 1) := rfl

/-- The three-branch map `(V_l, V_m, V_v)` has type `(-, +, +)` whenever `l, m, v > 0`
(`lines 220, 230`). -/
theorem caseMPP_hasSigns {l m v : ℝ} (hl : 0 < l) (hm : 0 < m) (hv : 0 < v) :
    HasThreeBranchSigns (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v) .neg .pos .pos := by
  refine ⟨?_, ?_, ?_⟩
  · change (mppThreeM1 l).det < 0
    simp only [mppThreeM1, mobiusMatrix_det]
    linarith
  · change 0 < (mppThreeM2 m).det
    simp only [mppThreeM2, mobiusMatrix_det]
    linarith
  · change 0 < (mppThreeM3 v).det
    simp only [mppThreeM3, mobiusMatrix_det]
    linarith

/-- Rightmost fixed point `ξ = (m - 4 + √(m^2 + 4)) / 2` of `V_m*` (`line 233`). -/
noncomputable def mppXi (m : ℝ) : ℝ :=
  (m - 4 + Real.sqrt (m ^ 2 + 4)) / 2

/-- Unfolding lemma for `mppXi`. -/
theorem mppXi_def (m : ℝ) : mppXi m = (m - 4 + Real.sqrt (m ^ 2 + 4)) / 2 := rfl

/-- Lower bound `-2 < mppXi m` for all `m : ℝ`. -/
private lemma neg_two_lt_mppXi (m : ℝ) : -2 < mppXi m := by
  have h1 : |m| < Real.sqrt (m ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg m) (by linarith)
  have h2 : -m < Real.sqrt (m ^ 2 + 4) := (neg_le_abs m).trans_lt h1
  rw [mppXi, lt_div_iff₀ (by norm_num)]
  norm_num
  linarith [h2]

/-- Lower bound `-1 < mppXi m` for `m > 0`. -/
private lemma neg_one_lt_mppXi {m : ℝ} (hm : 0 < m) : -1 < mppXi m := by
  have h1 : 2 < Real.sqrt (m ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  simp only [mppXi]
  linarith

/-- Quadratic fixed-point equation `ξ^2 + (4 - m)*ξ + (3 - 2*m) = 0` satisfied by `ξ = mppXi m`. -/
private lemma mppXi_quad (m : ℝ) :
    mppXi m ^ 2 + (4 - m) * mppXi m + (3 - 2 * m) = 0 := by
  simp only [mppXi]
  have hsq : Real.sqrt (m ^ 2 + 4) ^ 2 = m ^ 2 + 4 := Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

/-- Characterization of fixed points of `V_v*` and `V_m*` (`line 233`):
1. `V_v*(η) = η ↔ η = -1 ∨ η = v - 2` (for `2 + η ≠ 0`).
2. `V_m*(ξ) = ξ` for `ξ = (m - 4 + √(m^2 + 4)) / 2`, and every fixed point `y` of `V_m*`
   satisfies `y ≤ ξ`. -/
theorem caseMPP_dual_fixedPoints (m v : ℝ) :
    (∀ η : ℝ, 2 + η ≠ 0 → (dualEval (mppThreeM3 v) η = η ↔ η = -1 ∨ η = v - 2)) ∧
    dualEval (mppThreeM2 m) (mppXi m) = mppXi m ∧
    (∀ y : ℝ, 3 + y ≠ 0 → dualEval (mppThreeM2 m) y = y → y ≤ mppXi m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η hden
    simp only [mppThreeM3, dualEval_matrix, one_mul]
    rw [div_eq_iff hden]
    constructor
    · intro h
      have hfac : (η + 1) * (η - (v - 2)) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> ring
  · have hden : 3 + mppXi m ≠ 0 := by linarith [neg_two_lt_mppXi m]
    simp only [mppThreeM2, dualEval_matrix, one_mul]
    rw [div_eq_iff hden]
    linear_combination -(mppXi_quad m)
  · intro y hden hy
    simp only [mppThreeM2, dualEval_matrix, one_mul] at hy
    have hq : y ^ 2 + (4 - m) * y + (3 - 2 * m) = 0 := by
      have := (div_eq_iff hden).mp hy
      linear_combination -this
    have hsq_eq : (2 * y + (4 - m)) ^ 2 = Real.sqrt (m ^ 2 + 4) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linear_combination 4 * hq
    have habs : |2 * y + (4 - m)| = Real.sqrt (m ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs, hsq_eq, Real.sqrt_sq (Real.sqrt_nonneg _)]
    have hle : 2 * y + (4 - m) ≤ Real.sqrt (m ^ 2 + 4) := habs ▸ le_abs_self _
    simp only [mppXi]
    linarith

/-! ### Lemmas 9-12, Examples 1-2, and Theorem 3 -/

/-- **Lemma 9** (`arXiv:2311.14978`, Section 3, lines 234-245):
Suppose `V_l*(η) = V_m*(η)` with `v > 0`.
- If `η = -1`, then `l = m`.
- If `η = v - 2`, then `l = m * v` and the four endpoint equations of the exceptional dual hold;
  when `mppXi m ≠ v - 2`, the three-branch map has an exceptional dual with endpoints
  `(mppXi m, v - 2)`. -/
theorem caseMPP_lemma9_eta_cond {l m v η : ℝ} (hv : 0 < v)
    (hcond1 : dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η) :
    (η = -1 → l = m) ∧
    (η = v - 2 → l = m * v ∧
      (mppXi m ≠ v - 2 → IsExceptionalDualThree
        (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v) (mppXi m) (v - 2))) := by
  constructor
  · rintro rfl
    simp only [mppThreeM2, mppThreeM1, dualEval_matrix, one_mul] at hcond1
    have hd : 3 + (-1 : ℝ) ≠ 0 := by norm_num
    have hmul := (div_eq_div_iff hd hd).mp hcond1
    linarith
  · rintro rfl
    simp only [mppThreeM2, mppThreeM1, dualEval_matrix, one_mul] at hcond1
    have hd : 3 + (v - 2) ≠ 0 := by linarith
    have hmul := (div_eq_div_iff hd hd).mp hcond1
    have hcancel := mul_right_cancel₀ hd hmul
    have hlmv : l = m * v := by linear_combination -hcancel
    refine ⟨hlmv, fun hne ↦ ?_⟩
    refine ⟨hne, (caseMPP_dual_fixedPoints m v).2.1, ?_, ?_, ?_⟩
    · simp only [mppThreeM2, mppThreeM1, dualEval_matrix, one_mul]
      rw [hlmv]
      congr 1; ring
    · simp only [mppThreeM1, mppThreeM3, dualEval_matrix, one_mul]
      have hd1 : 3 + mppXi m ≠ 0 := by linarith [neg_two_lt_mppXi m]
      have hd3 : 2 + mppXi m ≠ 0 := by linarith [neg_two_lt_mppXi m]
      refine (div_eq_div_iff hd1 hd3).mpr ?_
      rw [hlmv]
      have hq := mppXi_quad m
      linear_combination -v * hq
    · exact ((caseMPP_dual_fixedPoints m v).1 (v - 2) (by linarith)).mpr (Or.inr rfl)

/-- **Lemma 10** (`arXiv:2311.14978`, Section 3, lines 247-261):
If `V_l*(ξ) = V_v*(ξ)` where `ξ = mppXi m`, then `l = m * v`. -/
theorem caseMPP_lemma10_xi_cond {l m v : ℝ}
    (hcond2 : dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m)) :
    l = m * v := by
  simp only [mppThreeM1, mppThreeM3, dualEval_matrix, one_mul] at hcond2
  have hd1 : 3 + mppXi m ≠ 0 := by linarith [neg_two_lt_mppXi m]
  have hd3 : 2 + mppXi m ≠ 0 := by linarith [neg_two_lt_mppXi m]
  have hmul := (div_eq_div_iff hd1 hd3).mp hcond2
  have hq := mppXi_quad m
  have hfac : (m * v - l) * (mppXi m + 2) = 0 := by
    linear_combination -hmul - v * hq
  have hpos : mppXi m + 2 ≠ 0 := by linarith [neg_two_lt_mppXi m]
  have hzero : m * v - l = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
  linarith

/-- **Lemma 11** (`arXiv:2311.14978`, Section 3, lines 262-265):
If `V_l*(ξ) = V_v*(ξ)` and `ξ = η` with `η ∈ {-1, v - 2}` (`m > 0`), then
`l = m * v` and `l = v^2 - 1`. -/
theorem caseMPP_lemma11_xi_eq_eta {l m v η : ℝ} (hm : 0 < m)
    (hη : η = -1 ∨ η = v - 2)
    (hcond2 : dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m))
    (hξ_eq : mppXi m = η) :
    l = m * v ∧ l = v ^ 2 - 1 := by
  have hlmv : l = m * v := caseMPP_lemma10_xi_cond hcond2
  refine ⟨hlmv, ?_⟩
  rcases hη with rfl | rfl
  · exfalso
    linarith [neg_one_lt_mppXi hm]
  · have hq := mppXi_quad m
    rw [hξ_eq] at hq
    linear_combination hlmv - hq

/-- **Example 1(a)** (`arXiv:2311.14978`, Section 3, line 266):
At `l = 3`, `m = 3/2`, `v = 2`, we have `ξ = η = 0` (`η = v - 2`) and `g(x) = 1` is an invariant
density on `(0, 1)`. -/
theorem caseMPP_example1a :
    let l : ℝ := 3
    let m : ℝ := 3 / 2
    let v : ℝ := 2
    let η : ℝ := v - 2
    mppXi m = 0 ∧
    η = 0 ∧
    dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η ∧
    dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m) ∧
    (∀ x : ℝ, 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x)) = 1) ∧
    IsInvariantDensityThreeM (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (fun _ ↦ 1) (Set.Ioo 0 1) := by
  dsimp only
  have hsqrt : Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
    rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hξ0 : mppXi (3 / 2) = 0 := by
    simp only [mppXi, hsqrt]; norm_num
  refine ⟨hξ0, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [mppThreeM2, mppThreeM1, dualEval_matrix]; norm_num
  · simp [mppThreeM1, mppThreeM3, dualEval_matrix, hξ0]
  · intro x
    rw [hξ0]
    norm_num
  · intro x _
    simp only [mppThreeM1, mppThreeM2, mppThreeM3, mobiusJacobian_matrix]
    norm_num

/-- **Example 1(b)** (`arXiv:2311.14978`, Section 3, line 267):
At `l = 8`, `m = 8/3`, `v = 3`, we have `ξ = η = 1` (`η = v - 2`) and `g(x) = 1 / (1 + x)^2` is an
invariant density on `(0, 1)`. -/
theorem caseMPP_example1b :
    let l : ℝ := 8
    let m : ℝ := 8 / 3
    let v : ℝ := 3
    let η : ℝ := v - 2
    mppXi m = 1 ∧
    η = 1 ∧
    dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η ∧
    dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m) ∧
    (∀ x : ℝ, 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x)) = 1 / (1 + x) ^ 2) ∧
    IsInvariantDensityThreeM (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (fun x ↦ 1 / (1 + x) ^ 2) (Set.Ioo 0 1) := by
  dsimp only
  have hsqrt : Real.sqrt ((8 / 3 : ℝ) ^ 2 + 4) = 10 / 3 := by
    rw [show (8 / 3 : ℝ) ^ 2 + 4 = (10 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hξ1 : mppXi (8 / 3) = 1 := by
    simp only [mppXi, hsqrt]; norm_num
  refine ⟨hξ1, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [mppThreeM2, mppThreeM1, dualEval_matrix]; norm_num
  · simp [mppThreeM1, mppThreeM3, dualEval_matrix, hξ1]; norm_num
  · intro x
    rw [hξ1]
    ring
  · have hinv := naturalDualThree_single_pole_invariant
      (mppThreeM1 8) (mppThreeM2 (8 / 3)) (mppThreeM3 3) (ξ := 1) (S := Set.Ioo 0 1)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [one_mul] using hinv
    · simp [mppThreeM1, dualEval_matrix]; norm_num
    · simp [mppThreeM2, dualEval_matrix]; norm_num
    · simp [mppThreeM3, dualEval_matrix]; norm_num
    · simp [mppThreeM1]; norm_num
    · simp [mppThreeM2]; norm_num
    · simp [mppThreeM3]; norm_num
    · simp [mppThreeM1, mppThreeM2, mppThreeM3]
      norm_num
    · intro x hx
      rcases hx with ⟨hx0, hx1⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]; nlinarith
      · linarith

/-- **Lemma 12** (`arXiv:2311.14978`, Section 3, lines 269-272):
If `V_l*(η) = V_m*(η)`, `V_l*(ξ) = V_v*(ξ)`, and `η = -1` (`m > 0, v > 0`), then
`ξ ≠ η`, `l = m`, and `v = 1`. -/
theorem caseMPP_lemma12_eta_neg_one {l m v η : ℝ} (hm : 0 < m) (hv : 0 < v)
    (hcond1 : dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η)
    (hcond2 : dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m))
    (hη_neg1 : η = -1) :
    mppXi m ≠ η ∧ l = m ∧ v = 1 := by
  have hlm : l = m := (caseMPP_lemma9_eta_cond hv hcond1).1 hη_neg1
  have hlmv : l = m * v := caseMPP_lemma10_xi_cond hcond2
  have hv1 : v = 1 := by
    have hmul : m * v = m * 1 := by linarith
    exact mul_left_cancel₀ hm.ne' hmul
  have hne : mppXi m ≠ η := by
    rw [hη_neg1]
    linarith [neg_one_lt_mppXi hm]
  exact ⟨hne, hlm, hv1⟩

/-- Helper establishing invariance of `g(x) = 1 / ((1 + (v - 2)*x) * (1 + ξ*x))` on
`{x ∈ (0, 1) | 1 + (v - 2)*x ≠ 0}` whenever `l, m, v > 0` and `l = m * v`. -/
private theorem caseMPP_threeBranch_density_invariant_aux {l m v : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hv : 0 < v) (hlmv : l = m * v) :
    IsInvariantDensityThreeM (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (fun x ↦ 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x)))
      {x ∈ Set.Ioo (0 : ℝ) 1 | 1 + (v - 2) * x ≠ 0} := by
  by_cases hne : mppXi m ≠ v - 2
  · have hexc : IsExceptionalDualThree (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
        (mppXi m) (v - 2) := by
      have hcond1 : dualEval (mppThreeM2 m) (v - 2) = dualEval (mppThreeM1 l) (v - 2) := by
        simp only [mppThreeM2, mppThreeM1, dualEval_matrix]
        rw [hlmv]
        congr 1; ring
      exact ((caseMPP_lemma9_eta_cond hv hcond1).2 rfl).2 hne
    refine exceptionalDualThree_invariant
      (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (caseMPP_hasSigns hl hm hv) hexc ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith [neg_two_lt_mppXi m]
      · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith
      · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith [neg_two_lt_mppXi m]
      · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith
      · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith [neg_two_lt_mppXi m]
      · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
        linarith
    · intro x hx
      rcases hx with ⟨⟨hx0, hx1⟩, hxv⟩
      have hξ_gt : -1 < mppXi m := neg_one_lt_mppXi hm
      have hξ2_pos : 0 < 2 + mppXi m := by linarith
      have hξ3_pos : 0 < 3 + mppXi m := by linarith
      have hv1_pos : 0 < v + 1 := by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 3 + (l - 3) * x = 3 * (1 - x) + l * x := by ring
        nlinarith
      · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 3 + (2 * m - 3) * x = 3 * (1 - x) + 2 * m * x := by ring
        nlinarith
      · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 2 + (v - 2) * x = 2 * (1 - x) + v * x := by ring
        nlinarith
      · simp only [mppThreeM1, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ hξ3_pos.ne']
        apply div_ne_zero _ hξ3_pos.ne'
        have hid : 1 * (3 + mppXi m) + (l - 3 + -1 * mppXi m) * x =
            (3 + mppXi m) * (1 - x) + l * x := by ring
        rw [hid]
        nlinarith
      · simp only [mppThreeM1, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ (by linarith : 3 + (v - 2) ≠ 0)]
        apply div_ne_zero _ (by linarith)
        have hid : 1 * (3 + (v - 2)) + (l - 3 + -1 * (v - 2)) * x =
            (v + 1) * (1 - x) + l * x := by ring
        rw [hid]
        nlinarith
      · simp only [mppThreeM2, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ hξ3_pos.ne']
        apply div_ne_zero _ hξ3_pos.ne'
        have hid : 1 * (3 + mppXi m) + (2 * m - 3 + (m - 1) * mppXi m) * x =
            (3 + mppXi m) * (1 - x) + (2 * m + m * mppXi m) * x := by ring
        rw [hid]
        have : 0 < 2 * m + m * mppXi m := by nlinarith
        nlinarith
      · simp only [mppThreeM2, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ (by linarith : 3 + (v - 2) ≠ 0)]
        apply div_ne_zero _ (by linarith)
        have hid : 1 * (3 + (v - 2)) + (2 * m - 3 + (m - 1) * (v - 2)) * x =
            (v + 1) * (1 - x) + m * v * x := by ring
        rw [hid]
        nlinarith
      · simp only [mppThreeM3, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ hξ2_pos.ne']
        apply div_ne_zero _ hξ2_pos.ne'
        have hid : 1 * (2 + mppXi m) + (v - 2 + (v - 1) * mppXi m) * x =
            (2 + mppXi m) * (1 - x) + v * (1 + mppXi m) * x := by ring
        rw [hid]
        have : 0 < v * (1 + mppXi m) := by nlinarith
        nlinarith
      · simp only [mppThreeM3, dualEval_matrix, one_mul]
        rw [div_mul_eq_mul_div, add_div' _ _ _ (by linarith : 2 + (v - 2) ≠ 0)]
        apply div_ne_zero _ (by linarith)
        have hid : 1 * (2 + (v - 2)) + (v - 2 + (v - 1) * (v - 2)) * x =
            v * (1 + (v - 2) * x) := by ring
        rw [hid]
        exact mul_ne_zero hv.ne' hxv
      · have : 1 + mppXi m * x = (1 - x) + (1 + mppXi m) * x := by ring
        nlinarith
      · exact hxv
  · push Not at hne
    have hl_sq : l = v ^ 2 - 1 := by
      have hq := mppXi_quad m
      rw [hne] at hq
      linear_combination hlmv - hq
    have hv_gt1 : 1 < v := by nlinarith
    have hfun : (fun x ↦ 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x))) =
        (fun x ↦ 1 / (1 + mppXi m * x) ^ 2) := by
      ext x
      rw [hne, sq]
    rw [hfun]
    refine naturalDualThree_single_pole_invariant
      (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v) (ξ := mppXi m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [mppThreeM1, dualEval_matrix, one_mul]
      rw [hne, div_eq_iff (by linarith : 3 + (v - 2) ≠ 0)]
      linear_combination hl_sq
    · exact (caseMPP_dual_fixedPoints m v).2.1
    · rw [hne]
      exact ((caseMPP_dual_fixedPoints m v).1 (v - 2) (by linarith)).mpr (Or.inr rfl)
    · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
      linarith [neg_two_lt_mppXi m]
    · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
      linarith [neg_two_lt_mppXi m]
    · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
      linarith [neg_two_lt_mppXi m]
    · simp only [mppThreeM1, mppThreeM2, mppThreeM3, mobiusMatrix_det,
        mobiusMatrix_zero_zero, mobiusMatrix_one_zero]
      rw [hne]
      have hd1 : 3 * (-1 : ℝ) - (l - 3) * 1 = -l := by ring
      have hd2 : 3 * (m - 1) - (2 * m - 3) * 1 = m := by ring
      have hd3 : 2 * (v - 1) - (v - 2) * 1 = v := by ring
      rw [hd1, hd2, hd3, abs_neg, abs_of_pos hl, abs_of_pos hm, abs_of_pos hv]
      have ha1 : 3 + 1 * (v - 2) = v + 1 := by ring
      have ha2 : 2 + 1 * (v - 2) = v := by ring
      rw [ha1, ha2]
      have hv1_ne : v + 1 ≠ 0 := by linarith
      have hv_ne : v ≠ 0 := hv.ne'
      have hm_sub : m = (v ^ 2 - 1) / v := by
        rw [← hl_sq, hlmv, mul_div_cancel_right₀ _ hv_ne]
      rw [hl_sq, hm_sub]
      field_simp [hv1_ne, hv_ne]
      ring
    · intro x hx
      rcases hx with ⟨⟨hx0, hx1⟩, hxv⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [mppThreeM1, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 3 + (l - 3) * x = 3 * (1 - x) + l * x := by ring
        nlinarith
      · simp only [mppThreeM2, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 3 + (2 * m - 3) * x = 3 * (1 - x) + 2 * m * x := by ring
        nlinarith
      · simp only [mppThreeM3, mobiusMatrix_zero_zero, mobiusMatrix_zero_one]
        have : 2 + (v - 2) * x = 2 * (1 - x) + v * x := by ring
        nlinarith
      · rw [hne]
        exact hxv

/-- **Theorem 3** (`arXiv:2311.14978`, Section 3, lines 273-281):
Suppose `l, m, v > 0`, `η ∈ {-1, v - 2}`, `V_l*(η) = V_m*(η)`, and `V_l*(ξ) = V_v*(ξ)` where
`ξ = mppXi m` is the rightmost fixed point of `V_m*`. Then:
1. If `η = -1`, then `l = m` and `v = 1`.
2. If `η = v - 2`, then `l = m * v`; in particular, at `m = 1`, `l = v` and the map is the
   1-step extension of `(V_α, V_v)`.
3. Whenever `ξ ≠ v - 2`, the three-branch map has an exceptional dual with endpoints `(ξ, v - 2)`.
4. `g(x) = 1 / ((1 + (v - 2)*x) * (1 + ξ * x))` is an invariant density of the three-branch map
   on `{x ∈ (0, 1) | 1 + (v - 2)*x ≠ 0}`. -/
theorem caseMPP_theorem3_exceptionalDual {l m v η : ℝ} (hl : 0 < l) (hm : 0 < m) (hv : 0 < v)
    (hcond1 : dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η)
    (hcond2 : dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m)) :
    (η = -1 → l = m ∧ v = 1) ∧
    (η = v - 2 → l = m * v) ∧
    (m = 1 → l = v ∧ mppXi 1 = mppOneStepXi) ∧
    (mppXi m ≠ v - 2 →
      IsExceptionalDualThree (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v) (mppXi m) (v - 2)) ∧
    IsInvariantDensityThreeM (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (fun x ↦ 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x)))
      {x ∈ Set.Ioo (0 : ℝ) 1 | 1 + (v - 2) * x ≠ 0} := by
  have hlmv : l = m * v := caseMPP_lemma10_xi_cond hcond2
  have hcond1_v2 : dualEval (mppThreeM2 m) (v - 2) = dualEval (mppThreeM1 l) (v - 2) := by
    simp only [mppThreeM2, mppThreeM1, dualEval_matrix]
    rw [hlmv]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hneg1
    have h12 := caseMPP_lemma12_eta_neg_one hm hv hcond1 hcond2 hneg1
    exact h12.2
  · intro _
    exact hlmv
  · rintro rfl
    refine ⟨by linarith, ?_⟩
    simp only [mppXi, mppOneStepXi]
    norm_num
  · intro hne
    exact ((caseMPP_lemma9_eta_cond hv hcond1_v2).2 rfl).2 hne
  · exact caseMPP_threeBranch_density_invariant_aux hl hm hv hlmv

/-- Invariance of `g(x) = 1 / ((1 + (v - 2)*x) * (1 + ξ*x))` on all of `(0, 1)` under the
hypotheses of Theorem 3 when `1 ≤ v` (`lines 273-277`). -/
theorem caseMPP_theorem3_exceptionalDual_Ioo {l m v η : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hv : 1 ≤ v)
    (hcond1 : dualEval (mppThreeM2 m) η = dualEval (mppThreeM1 l) η)
    (hcond2 : dualEval (mppThreeM1 l) (mppXi m) = dualEval (mppThreeM3 v) (mppXi m)) :
    IsInvariantDensityThreeM (mppThreeM1 l) (mppThreeM2 m) (mppThreeM3 v)
      (fun x ↦ 1 / ((1 + (v - 2) * x) * (1 + mppXi m * x))) (Set.Ioo (0 : ℝ) 1) := by
  have hinv := (caseMPP_theorem3_exceptionalDual hl hm (by linarith) hcond1 hcond2).2.2.2.2
  intro x hx
  refine hinv x ⟨hx, ?_⟩
  rcases hx with ⟨hx0, hx1⟩
  have : 1 + (v - 2) * x = (1 - x) + (v - 1) * x := by ring
  nlinarith

/-- Closed-form 1-step extension invariance (`lines 226-228`): for `ν > 0`,
`g(x) = 1 / ((1 + (ν - 2)*x) * (1 + ξ₀ * x))` (`ξ₀ = (-3 + √5) / 2`) is an invariant density
for `(V_ν, V_{αα}, V_{αν})` on `{x ∈ (0, 1) | 1 + (ν - 2)*x ≠ 0}`. -/
theorem caseMPP_oneStep_closedForm_invariant {ν : ℝ} (hν : 0 < ν) :
    IsInvariantDensityThreeM (mppThreeM1 ν) (mppThreeM2 1) (mppThreeM3 ν)
      (mppOneStepDensity ν) {x ∈ Set.Ioo (0 : ℝ) 1 | 1 + (ν - 2) * x ≠ 0} := by
  have hξ1 : mppXi 1 = mppOneStepXi := by
    simp only [mppXi, mppOneStepXi]
    norm_num
  have hinv := caseMPP_threeBranch_density_invariant_aux hν zero_lt_one hν (by ring : ν = 1 * ν)
  intro x hx
  have h := hinv x hx
  simp only [mppOneStepDensity_def, ← hξ1]
  exact h

/-- **Example 2** (`arXiv:2311.14978`, Section 3, lines 282-286):
When `V_l*(η) = V_m*(η)` and `η = -1`, `v ≠ 1` is possible if `V_l*(ξ) ≠ V_v*(ξ)`: at
`l = m = v = 2` and `η = -1`, we have `V_l*(-1) = V_m*(-1) = 0`, `ξ = √2 - 1`, and
`V_l*(ξ) ≠ V_v*(ξ)`. -/
theorem caseMPP_example2 :
    let l : ℝ := 2
    let m : ℝ := 2
    let v : ℝ := 2
    let η : ℝ := -1
    dualEval (mppThreeM3 v) η = η ∧
    dualEval (mppThreeM1 l) η = 0 ∧
    dualEval (mppThreeM2 m) η = 0 ∧
    mppXi m = Real.sqrt 2 - 1 ∧
    dualEval (mppThreeM1 l) (mppXi m) ≠ dualEval (mppThreeM3 v) (mppXi m) := by
  dsimp only
  have hsqrt8 : Real.sqrt ((2 : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hξ : mppXi 2 = Real.sqrt 2 - 1 := by
    simp only [mppXi, hsqrt8]; ring
  refine ⟨?_, ?_, ?_, hξ, ?_⟩
  · simp [mppThreeM3, dualEval_matrix]; norm_num
  · simp [mppThreeM1, dualEval_matrix]; norm_num
  · simp [mppThreeM2, dualEval_matrix]; norm_num
  · intro heq
    have h24 : (2 : ℝ) = 2 * 2 :=
      caseMPP_lemma10_xi_cond heq
    norm_num at h24

end Papers.arxiv_2311_14978
