module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v1), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Bound Helpers and Rate Series for ALCOR (arXiv:2311.04600)

This module defines the right-hand side `alcorConvRHS` / `alcorConvBound` of the convergence
estimate (`eq:conv`, Theorem `thm:conv`) together with the Scenario 2 diminishing stepsize and
increasing batch size schedules (`rem:rate`, `appendix/conv.tex:198-212`) and establishes the
finite-sum upper and lower estimates used in `ConvergenceRates.lean`.
-/

open scoped BigOperators

namespace Papers.arxiv_2311_04600

public section

/-! ### Convergence Bound Right-Hand Side (`eq:conv`) -/

/-- Right-hand side of the convergence bound (`eq:conv`, Theorem `thm:conv`) as a function of
horizon `K`, initial Lyapunov term `C0`, stepsizes `α`, and batch sizes `B`. -/
noncomputable def alcorConvRHS (C0 γ μBar αBar L_F A Q σ : ℝ)
    (α : ℕ → ℝ) (B : ℕ → ℝ) (K : ℕ) : ℝ :=
  (C0 + ∑ k ∈ Finset.range (K + 1),
    (α k ^ 2 * Q * (σ ^ 2 / B k) +
      2 * αBar * α k * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / B k))) /
    (γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), α l)

/-- Definitional equation for `alcorConvRHS`. -/
theorem alcorConvRHS_def (C0 γ μBar αBar L_F A Q σ : ℝ)
    (α : ℕ → ℝ) (B : ℕ → ℝ) (K : ℕ) :
    alcorConvRHS C0 γ μBar αBar L_F A Q σ α B K =
      (C0 + ∑ k ∈ Finset.range (K + 1),
        (α k ^ 2 * Q * (σ ^ 2 / B k) +
          2 * αBar * α k * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / B k))) /
        (γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), α l) := by rfl

/-- Convergence bound right-hand side (`eq:conv`) instantiated with the canonical constants
`alcorA`, `alcorMuBar`, and `alcorQ` from Theorem `thm:conv`. -/
noncomputable def alcorConvBound (C0 ρ γ αMax αBar L_F σ : ℝ)
    (α : ℕ → ℝ) (B : ℕ → ℝ) (K : ℕ) : ℝ :=
  alcorConvRHS C0 γ (alcorMuBar ρ γ αMax αBar L_F) αBar L_F
    (alcorA αMax γ L_F) (alcorQ αMax γ L_F) σ α B K

/-- Definitional equation for `alcorConvBound`. -/
theorem alcorConvBound_def (C0 ρ γ αMax αBar L_F σ : ℝ)
    (α : ℕ → ℝ) (B : ℕ → ℝ) (K : ℕ) :
    alcorConvBound C0 ρ γ αMax αBar L_F σ α B K =
      alcorConvRHS C0 γ (alcorMuBar ρ γ αMax αBar L_F) αBar L_F
        (alcorA αMax γ L_F) (alcorQ αMax γ L_F) σ α B K := by rfl

/-- Nonnegativity of `alcorA αMax γ L_F` for `0 < αMax ≤ 1`. -/
theorem alcorA_nonneg {αMax γ L_F : ℝ} (hαPos : 0 < αMax) (hαLe : αMax ≤ 1) :
    0 ≤ alcorA αMax γ L_F := by
  rw [alcorA_def]
  have hsqrtPos : 0 < Real.sqrt αMax := Real.sqrt_pos.mpr hαPos
  have hsqrtLe : Real.sqrt αMax ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hαLe
  have h1 : 0 ≤ 1 / (Real.sqrt αMax * (1 - γ * L_F) ^ 2) := by positivity
  have h2 : 0 ≤ (1 - Real.sqrt αMax) / Real.sqrt αMax :=
    div_nonneg (sub_nonneg.mpr hsqrtLe) hsqrtPos.le
  linarith

/-- Strict positivity of `alcorA αMax γ L_F` when `0 < αMax ≤ 1` and `γ * L_F ≠ 1`. -/
theorem alcorA_pos {αMax γ L_F : ℝ} (hαPos : 0 < αMax) (hαLe : αMax ≤ 1)
    (hγL : γ * L_F ≠ 1) : 0 < alcorA αMax γ L_F := by
  rw [alcorA_def]
  have hsqrtPos : 0 < Real.sqrt αMax := Real.sqrt_pos.mpr hαPos
  have hsqrtLe : Real.sqrt αMax ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hαLe
  have hne : 1 - γ * L_F ≠ 0 := sub_ne_zero.mpr (Ne.symm hγL)
  have h1 : 0 < 1 / (Real.sqrt αMax * (1 - γ * L_F) ^ 2) := by positivity
  have h2 : 0 ≤ (1 - Real.sqrt αMax) / Real.sqrt αMax :=
    div_nonneg (sub_nonneg.mpr hsqrtLe) hsqrtPos.le
  linarith

/-- Nonnegativity of `alcorQ αMax γ L_F` for `0 < αMax ≤ 1`. -/
theorem alcorQ_nonneg {αMax γ L_F : ℝ} (hαPos : 0 < αMax) (hαLe : αMax ≤ 1) :
    0 ≤ alcorQ αMax γ L_F := by
  rw [alcorQ_def]
  have hA : 0 ≤ alcorA αMax γ L_F := alcorA_nonneg hαPos hαLe
  positivity

/-- Nonnegativity of `alcorConvRHS` when all coefficients, stepsizes, and batch sizes are
nonnegative and `0 < γ`, `0 < μBar`. -/
theorem alcorConvRHS_nonneg {C0 γ μBar αBar L_F A Q σ : ℝ} {α B : ℕ → ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hα : ∀ k, 0 ≤ α k) (hB : ∀ k, 0 ≤ B k) (K : ℕ) :
    0 ≤ alcorConvRHS C0 γ μBar αBar L_F A Q σ α B K := by
  rw [alcorConvRHS_def]
  refine div_nonneg (add_nonneg hC0 (Finset.sum_nonneg fun k _ => ?_))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => hα l))
  have hαk := hα k
  have hBk := hB k
  positivity

/-- Monotonicity of `alcorConvRHS` in the batch size sequence: larger batch sizes `B₂ ≥ B₁ > 0`
yield a smaller convergence bound. -/
theorem alcorConvRHS_le_of_le_B {C0 γ μBar αBar L_F A Q σ : ℝ} {α B₁ B₂ : ℕ → ℝ}
    {K : ℕ} (hγ : 0 < γ) (hμ : 0 < μBar) (hαBar : 0 ≤ αBar) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hα : ∀ k ∈ Finset.range (K + 1), 0 ≤ α k)
    (hB₁ : ∀ k ∈ Finset.range (K + 1), 0 < B₁ k)
    (hB : ∀ k ∈ Finset.range (K + 1), B₁ k ≤ B₂ k) :
    alcorConvRHS C0 γ μBar αBar L_F A Q σ α B₂ K ≤
      alcorConvRHS C0 γ μBar αBar L_F A Q σ α B₁ K := by
  rw [alcorConvRHS_def, alcorConvRHS_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l hl => hα l hl))
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
  have hdiv : σ ^ 2 / B₂ k ≤ σ ^ 2 / B₁ k :=
    div_le_div_of_nonneg_left (sq_nonneg σ) (hB₁ k hk) (hB k hk)
  have hαk := hα k hk
  gcongr

/-- Splitting the numerator of `alcorConvRHS` into initial, quadratic-noise, and linear-noise
sums. -/
theorem alcorConvRHS_num_split (C0 γ αBar L_F A Q σ : ℝ)
    (α B : ℕ → ℝ) (K : ℕ) :
    C0 + ∑ k ∈ Finset.range (K + 1),
        (α k ^ 2 * Q * (σ ^ 2 / B k) + 2 * αBar * α k * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / B k)) =
      C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 / B k +
        (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) * ∑ k ∈ Finset.range (K + 1), α k / B k := by
  have h1 :
      ∑ k ∈ Finset.range (K + 1), α k ^ 2 * Q * (σ ^ 2 / B k) =
        (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1), α k ^ 2 / B k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have h2 :
      ∑ k ∈ Finset.range (K + 1), 2 * αBar * α k * γ ^ 4 * L_F ^ 2 * A * (σ ^ 2 / B k) =
        (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) * ∑ k ∈ Finset.range (K + 1), α k / B k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_add_distrib, h1, h2, ← add_assoc]

/-! ### Scenario 2 Stepsize and Batch Size Sequences (`rem:rate`) -/

/-- Diminishing stepsize sequence `α_k = α₀ / √(1 + α̃ k)` from Scenario 2 of Remark `rem:rate`. -/
noncomputable def diminishingStepsize (α₀ αTilde : ℝ) (k : ℕ) : ℝ :=
  α₀ / Real.sqrt (1 + αTilde * k)

/-- Definitional equation for `diminishingStepsize`. -/
theorem diminishingStepsize_def (α₀ αTilde : ℝ) (k : ℕ) :
    diminishingStepsize α₀ αTilde k = α₀ / Real.sqrt (1 + αTilde * k) := by rfl

/-- Increasing batch size sequence `B_k = 1 + √k` from Scenario 2 of Remark `rem:rate`. -/
noncomputable def sqrtBatch (k : ℕ) : ℝ :=
  1 + Real.sqrt k

/-- Definitional equation for `sqrtBatch`. -/
theorem sqrtBatch_def (k : ℕ) : sqrtBatch k = 1 + Real.sqrt k := by rfl

/-- Repaired increasing batch size `B_k = (1 + k)^((1 + δ) / 2)` (`δ > 0`) for Scenario 2 of
Remark `rem:rate`, recovering `O(1 / √(K + 1))` convergence for `L_F > 0` and `σ > 0`. -/
noncomputable def powerBatch (δ : ℝ) (k : ℕ) : ℝ :=
  (1 + (k : ℝ)) ^ ((1 + δ) / 2)

/-- Definitional equation for `powerBatch`. -/
theorem powerBatch_def (δ : ℝ) (k : ℕ) :
    powerBatch δ k = (1 + (k : ℝ)) ^ ((1 + δ) / 2) := by rfl

/-- Nonnegativity of `diminishingStepsize` for `0 ≤ α₀`. -/
theorem diminishingStepsize_nonneg {α₀ : ℝ} (αTilde : ℝ) (hα₀ : 0 ≤ α₀) (k : ℕ) :
    0 ≤ diminishingStepsize α₀ αTilde k := by
  rw [diminishingStepsize_def]; exact div_nonneg hα₀ (Real.sqrt_nonneg _)

/-- Positivity of `diminishingStepsize` for `0 < α₀` and `0 ≤ αTilde`. -/
theorem diminishingStepsize_pos {α₀ αTilde : ℝ} (hα₀ : 0 < α₀) (hαTilde : 0 ≤ αTilde)
    (k : ℕ) : 0 < diminishingStepsize α₀ αTilde k := by
  rw [diminishingStepsize_def]
  exact div_pos hα₀ (Real.sqrt_pos.mpr (by positivity))

/-- Upper bound `diminishingStepsize α₀ αTilde k ≤ α₀` for `0 ≤ α₀` and `0 ≤ αTilde`. -/
theorem diminishingStepsize_le_init {α₀ αTilde : ℝ}
    (hα₀ : 0 ≤ α₀) (hαTilde : 0 ≤ αTilde) (k : ℕ) :
    diminishingStepsize α₀ αTilde k ≤ α₀ := by
  rw [diminishingStepsize_def, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + αTilde * k) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + αTilde * k) :=
          Real.sqrt_le_sqrt (by linarith [mul_nonneg hαTilde (Nat.cast_nonneg (α := ℝ) k)])
  nlinarith

/-- Consecutive stepsize ratio bound `α_k / α_{k+1} ≤ √(1 + α̃)` for `diminishingStepsize`. -/
theorem diminishingStepsize_ratio_le {α₀ αTilde : ℝ} (hα₀ : 0 < α₀) (hαTilde : 0 ≤ αTilde)
    (k : ℕ) :
    diminishingStepsize α₀ αTilde k / diminishingStepsize α₀ αTilde (k + 1) ≤
      Real.sqrt (1 + αTilde) := by
  have hdenk : 0 < 1 + αTilde * (k : ℝ) := by positivity
  have hdenk1 : 0 < 1 + αTilde * ((k + 1 : ℕ) : ℝ) := by positivity
  have hsqk : Real.sqrt (1 + αTilde * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hdenk).ne'
  have hsqk1 : Real.sqrt (1 + αTilde * ((k + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hdenk1).ne'
  have hdiv :
      diminishingStepsize α₀ αTilde k / diminishingStepsize α₀ αTilde (k + 1) =
        Real.sqrt (1 + αTilde * ((k + 1 : ℕ) : ℝ)) / Real.sqrt (1 + αTilde * (k : ℝ)) := by
    rw [diminishingStepsize_def, diminishingStepsize_def]
    field_simp [hα₀.ne', hsqk, hsqk1]
  rw [hdiv, ← Real.sqrt_div hdenk1.le, Real.sqrt_le_sqrt_iff (by linarith), div_le_iff₀ hdenk]
  push_cast
  nlinarith [sq_nonneg αTilde, Nat.cast_nonneg (α := ℝ) k]

/-- Positivity of `sqrtBatch`. -/
theorem sqrtBatch_pos (k : ℕ) : 0 < sqrtBatch k := by
  rw [sqrtBatch_def]; linarith [Real.sqrt_nonneg (k : ℝ)]

/-- Positivity of `powerBatch`. -/
theorem powerBatch_pos (δ : ℝ) (k : ℕ) : 0 < powerBatch δ k := by
  rw [powerBatch_def]; exact Real.rpow_pos_of_pos (by positivity) _

/-! ### Finite Sum Estimates for Scenario 2 -/

private theorem min_mul_succ_le (αTilde : ℝ) (k : ℕ) :
    min 1 αTilde * ((k : ℝ) + 1) ≤ 1 + αTilde * k := by
  have hc1 : min 1 αTilde ≤ 1 := min_le_left 1 αTilde
  have hc2 : min 1 αTilde ≤ αTilde := min_le_right 1 αTilde
  have : min 1 αTilde * (k : ℝ) ≤ αTilde * k := mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg k)
  linarith

private theorem sqrt_min_mul_sqrt_succ_le {αTilde : ℝ} (hαTilde : 0 < αTilde) (k : ℕ) :
    Real.sqrt (min 1 αTilde) * Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt (1 + αTilde * k) := by
  rw [← Real.sqrt_mul (lt_min zero_lt_one hαTilde).le]
  exact Real.sqrt_le_sqrt (min_mul_succ_le αTilde k)

private theorem sqrt_succ_le_sqrtBatch (k : ℕ) : Real.sqrt (k + 1 : ℝ) ≤ sqrtBatch k := by
  rw [sqrtBatch_def]
  have hsq : ((k : ℝ) + 1) ≤ (1 + Real.sqrt k) ^ 2 := by
    have h1 : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
    have h2 : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg k
    nlinarith
  calc Real.sqrt (k + 1 : ℝ) ≤ Real.sqrt ((1 + Real.sqrt k) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + Real.sqrt k := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (k : ℝ)])

private theorem inv_sqrt_succ_le_two_sub_sqrt (k : ℕ) :
    (1 : ℝ) / Real.sqrt (k + 1 : ℝ) ≤ 2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ)) := by
  set a : ℝ := Real.sqrt (k + 1 : ℝ)
  set b : ℝ := Real.sqrt (k : ℝ)
  have haPos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hbLe : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (a - b) * (a + b) = 1 := by
    have ha2 : a ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith
  have hmul : 1 ≤ (a - b) * (2 * a) := by
    calc (1 : ℝ) = (a - b) * (a + b) := hdiff.symm
      _ ≤ (a - b) * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hbLe)
  rw [div_le_iff₀ haPos]; linarith

private theorem inv_mul_sqrt_succ_le_two_sub_inv_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) ≤
      2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt (k + 1 : ℝ)) := by
  set a : ℝ := Real.sqrt (k + 1 : ℝ)
  set b : ℝ := Real.sqrt (k : ℝ)
  have haPos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hbPos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbLe : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hdiff : (a - b) * (a + b) = 1 := by
    have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith
  have hid : 1 / b - 1 / a = 1 / (a * b * (a + b)) := by
    have haNe := haPos.ne'; have hbNe := hbPos.ne'; have habNe := (add_pos haPos hbPos).ne'
    field_simp; linarith
  have hprodPos : 0 < a * b * (a + b) := mul_pos (mul_pos haPos hbPos) (add_pos haPos hbPos)
  have hprodLe : a * b * (a + b) ≤ 2 * (a ^ 2 * a) := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hbLe haPos.le) (by linarith : a + b ≤ 2 * a)
      (add_pos haPos hbPos).le (mul_nonneg haPos.le haPos.le)
    nlinarith
  have hinv := div_le_div_of_nonneg_left zero_le_one hprodPos hprodLe
  rw [ha2, ← hid] at hinv
  have hhalf : 1 / (2 * (((k : ℝ) + 1) * a)) = (1 / (((k : ℝ) + 1) * a)) / 2 := by
    rw [div_div, mul_comm]
  linarith

private theorem inv_succ_le_log_succ_sub_log {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (n + 1 : ℝ) ≤ Real.log (n + 1 : ℝ) - Real.log (n : ℝ) := by
  have hnPos : (0 : ℝ) < n := by positivity
  have hn1Pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnPos hn1Pos)
  rw [Real.log_div hnPos.ne' hn1Pos.ne'] at hlog
  have hsub : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((1 : ℝ) / ((n : ℝ) + 1)) := by field_simp; ring
  linarith

private theorem log_add_two_sub_log_succ_le_inv_succ (k : ℕ) :
    Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ) ≤ (1 : ℝ) / (k + 1 : ℝ) := by
  have hk1Pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2Pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk2Pos hk1Pos)
  rw [Real.log_div hk2Pos.ne' hk1Pos.ne'] at hlog
  have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
  linarith

private theorem rpow_neg_one_add_le_sub {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (x + 1) ^ (-(1 + r)) ≤ (1 / r) * (x ^ (-r) - (x + 1) ^ (-r)) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-r)) (Set.Icc x (x + 1)) := fun t ht =>
    (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun t : ℝ => t ^ (-r)) ((-r) * t ^ (-r - 1)) t := fun t ht =>
    Real.hasDerivAt_rpow_const (Or.inl (lt_trans hx ht.1).ne')
  obtain ⟨c, hcMem, hcEq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-r))
    (fun t : ℝ => (-r) * t ^ (-r - 1)) (by linarith) hcont hderiv
  have hslope : x ^ (-r) - (x + 1) ^ (-r) = r * c ^ (-(1 + r)) := by
    have hden : (x + 1) - x = 1 := by ring
    rw [hden, div_one, show -r - 1 = -(1 + r) by ring] at hcEq; linarith
  have hrpowLe := Real.rpow_le_rpow_of_nonpos (lt_trans hx hcMem.1) hcMem.2.le
    (show -(1 + r) ≤ 0 by linarith)
  have hmul : r * (x + 1) ^ (-(1 + r)) ≤ x ^ (-r) - (x + 1) ^ (-r) := by
    rw [hslope]; exact mul_le_mul_of_nonneg_left hrpowLe hr.le
  have hdiv := (le_div_iff₀' hr).mpr hmul
  linarith [show (1 / r) * (x ^ (-r) - (x + 1) ^ (-r)) =
    (x ^ (-r) - (x + 1) ^ (-r)) / r by ring]

private theorem sum_rpow_neg_one_add_le {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(1 + r)) ≤ 1 + 1 / r := by
  rw [Finset.sum_range_succ']
  have hk0 : (1 + ((0 : ℕ) : ℝ)) ^ (-(1 + r)) = 1 := by simp
  rw [hk0]
  have hsum : ∑ k ∈ Finset.range K, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-(1 + r)) ≤ 1 / r := by
    calc ∑ k ∈ Finset.range K, (1 + ((k + 1 : ℕ) : ℝ)) ^ (-(1 + r))
        = ∑ k ∈ Finset.range K, (((k : ℝ) + 1) + 1) ^ (-(1 + r)) := by
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
      _ ≤ ∑ k ∈ Finset.range K,
            (1 / r) * (((k : ℝ) + 1) ^ (-r) - (((k : ℝ) + 1) + 1) ^ (-r)) :=
            Finset.sum_le_sum fun k _ => rpow_neg_one_add_le_sub hr (by positivity)
      _ = (1 / r) * ∑ k ∈ Finset.range K,
            (((k : ℝ) + 1) ^ (-r) - ((k + 1 : ℕ) + 1 : ℝ) ^ (-r)) := by
            rw [← Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
      _ = (1 / r) * (((0 : ℕ) + 1 : ℝ) ^ (-r) - ((K : ℕ) + 1 : ℝ) ^ (-r)) := by
            congr 1; exact Finset.sum_range_sub' (fun n : ℕ => ((n : ℝ) + 1) ^ (-r)) K
      _ ≤ 1 / r := by
            have h1 : ((0 : ℕ) + 1 : ℝ) ^ (-r) = 1 := by simp
            have h2 : 0 ≤ ((K : ℕ) + 1 : ℝ) ^ (-r) := Real.rpow_nonneg (by positivity) _
            rw [h1]
            have := mul_le_mul_of_nonneg_left (by linarith : 1 - ((K : ℕ) + 1 : ℝ) ^ (-r) ≤ 1)
              (div_nonneg zero_le_one hr.le)
            linarith
  linarith

/-- Lower bound on the stepsize sum in Scenario 2: `∑_{k=0}^K α_k ≥ (α₀ / √(1 + α̃)) √(K + 1)`. -/
theorem sum_diminishingStepsize_ge {α₀ αTilde : ℝ} (hα₀ : 0 ≤ α₀) (hαTilde : 0 ≤ αTilde)
    (K : ℕ) :
    (α₀ / Real.sqrt (1 + αTilde)) * Real.sqrt (K + 1 : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k := by
  have h1α : 0 < 1 + αTilde := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hterm : ∀ k ∈ Finset.range (K + 1),
      α₀ / (Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ)) ≤
        diminishingStepsize α₀ αTilde k := by
    intro k hk
    have hkLe : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinnerLe : 1 + αTilde * (k : ℝ) ≤ (1 + αTilde) * ((K : ℝ) + 1) := by
      have : 0 ≤ (K - k : ℝ) := sub_nonneg.mpr hkLe; nlinarith
    have hsqrtLe :
        Real.sqrt (1 + αTilde * k) ≤ Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ) := by
      rw [← Real.sqrt_mul h1α.le]; exact Real.sqrt_le_sqrt hinnerLe
    rw [diminishingStepsize_def]
    exact div_le_div_of_nonneg_left hα₀ (Real.sqrt_pos.mpr (by positivity)) hsqrtLe
  have hsum :
      ((K : ℝ) + 1) * (α₀ / (Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ))) ≤
        ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k := by
    calc ((K : ℝ) + 1) * (α₀ / (Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ)))
        = ∑ _k ∈ Finset.range (K + 1),
            α₀ / (Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k := Finset.sum_le_sum hterm
  have heq :
      (α₀ / Real.sqrt (1 + αTilde)) * Real.sqrt (K + 1 : ℝ) =
        ((K : ℝ) + 1) * (α₀ / (Real.sqrt (1 + αTilde) * Real.sqrt (K + 1 : ℝ))) := by
    have hne1 : Real.sqrt (1 + αTilde) ≠ 0 := (Real.sqrt_pos.mpr h1α).ne'
    have hne2 : Real.sqrt (K + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK1).ne'
    field_simp; rw [Real.sq_sqrt hK1.le]
  linarith [hsum, heq]

/-- Upper bound on the stepsize sum in Scenario 2:
`∑_{k=0}^K α_k ≤ (2 α₀ / √(min 1 α̃)) √(K + 1)`. -/
theorem sum_diminishingStepsize_le {α₀ αTilde : ℝ} (hα₀ : 0 ≤ α₀) (hαTilde : 0 < αTilde)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k ≤
      (2 * α₀ / Real.sqrt (min 1 αTilde)) * Real.sqrt (K + 1 : ℝ) := by
  set c : ℝ := min 1 αTilde
  have hsqrtcPos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (lt_min zero_lt_one hαTilde)
  have hterm : ∀ k : ℕ, diminishingStepsize α₀ αTilde k ≤
      (α₀ / Real.sqrt c) * (2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ))) := by
    intro k
    have h1 : diminishingStepsize α₀ αTilde k ≤
        (α₀ / Real.sqrt c) * (1 / Real.sqrt (k + 1 : ℝ)) := by
      rw [diminishingStepsize_def]
      calc α₀ / Real.sqrt (1 + αTilde * k)
          ≤ α₀ / (Real.sqrt c * Real.sqrt (k + 1 : ℝ)) :=
            div_le_div_of_nonneg_left hα₀ (mul_pos hsqrtcPos (Real.sqrt_pos.mpr (by positivity)))
              (sqrt_min_mul_sqrt_succ_le hαTilde k)
        _ = (α₀ / Real.sqrt c) * (1 / Real.sqrt (k + 1 : ℝ)) := by ring
    exact le_trans h1
      (mul_le_mul_of_nonneg_left (inv_sqrt_succ_le_two_sub_sqrt k) (div_nonneg hα₀ hsqrtcPos.le))
  calc ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k
      ≤ ∑ k ∈ Finset.range (K + 1),
          (α₀ / Real.sqrt c) * (2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (2 * α₀ / Real.sqrt c) *
          ∑ k ∈ Finset.range (K + 1), (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
    _ = (2 * α₀ / Real.sqrt c) * (Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt ((0 : ℕ) : ℝ)) := by
        congr 1; exact Finset.sum_range_sub (fun n : ℕ => Real.sqrt (n : ℝ)) (K + 1)
    _ = (2 * α₀ / Real.sqrt c) * Real.sqrt (K + 1 : ℝ) := by simp [Nat.cast_add, Nat.cast_one]

/-- Uniform upper bound on the quadratic noise sum in Scenario 2 (`p = 3/2` series):
`∑_{k=0}^K α_k^2 / B_k ≤ 3 α₀^2 / min 1 α̃`. -/
theorem sum_diminishingStepsize_sq_div_sqrtBatch_le (α₀ : ℝ) {αTilde : ℝ} (hαTilde : 0 < αTilde)
    (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k ≤
      3 * α₀ ^ 2 / min 1 αTilde := by
  set c : ℝ := min 1 αTilde
  have hcPos : 0 < c := lt_min zero_lt_one hαTilde
  have hterm : ∀ k : ℕ, (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k ≤
      (α₀ ^ 2 / c) * (1 / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) := by
    intro k
    have hinnerPos : 0 < 1 + αTilde * (k : ℝ) := by positivity
    have hsq : (diminishingStepsize α₀ αTilde k) ^ 2 = α₀ ^ 2 / (1 + αTilde * k) := by
      rw [diminishingStepsize_def, div_pow, Real.sq_sqrt hinnerPos.le]
    have hdenGe : c * ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) ≤ (1 + αTilde * k) * sqrtBatch k := by
      have hmul := mul_le_mul (min_mul_succ_le αTilde k) (sqrt_succ_le_sqrtBatch k)
        (Real.sqrt_nonneg _) hinnerPos.le
      linarith
    have hcNe := hcPos.ne'
    have hdenNe : (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) ≠ 0 := by positivity
    rw [hsq, div_div]
    calc α₀ ^ 2 / ((1 + αTilde * k) * sqrtBatch k)
        ≤ α₀ ^ 2 / (c * ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) :=
          div_le_div_of_nonneg_left (sq_nonneg α₀) (by positivity) hdenGe
      _ = (α₀ ^ 2 / c) * (1 / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) := by field_simp
  have hp32 :
      ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) ≤ 3 := by
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((((0 : ℕ) : ℝ) + 1) * Real.sqrt (((0 : ℕ) : ℝ) + 1)) = 1 := by simp
    have htail :
        ∑ k ∈ Finset.range K,
            (1 : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) ≤ 2 := by
      calc ∑ k ∈ Finset.range K,
            (1 : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1) * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1))
          ≤ ∑ k ∈ Finset.range K,
              2 * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) :=
              Finset.sum_le_sum fun k _ => inv_mul_sqrt_succ_le_two_sub_inv_sqrt (by omega)
        _ = 2 * ∑ k ∈ Finset.range K,
              (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt (((k + 1 : ℕ) + 1 : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
        _ = 2 * (1 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((K + 1 : ℕ) : ℝ)) := by
              congr 1; exact Finset.sum_range_sub' (fun n : ℕ => 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) K
        _ ≤ 2 := by
              have h1 : (1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ) = 1 := by simp
              have h2 : 0 ≤ (1 : ℝ) / Real.sqrt ((K + 1 : ℕ) : ℝ) := by positivity
              rw [h1]; linarith
    rw [h0]; linarith
  calc ∑ k ∈ Finset.range (K + 1), (diminishingStepsize α₀ αTilde k) ^ 2 / sqrtBatch k
      ≤ ∑ k ∈ Finset.range (K + 1),
          (α₀ ^ 2 / c) * (1 / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (α₀ ^ 2 / c) *
          ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (α₀ ^ 2 / c) * 3 := mul_le_mul_of_nonneg_left hp32 (div_nonneg (sq_nonneg α₀) hcPos.le)
    _ = 3 * α₀ ^ 2 / c := by ring

/-- Harmonic upper bound on the linear noise sum in Scenario 2:
`∑_{k=0}^K α_k / B_k ≤ (α₀ / √(min 1 α̃)) (1 + log (K + 1))`. -/
theorem sum_diminishingStepsize_div_sqrtBatch_le {α₀ αTilde : ℝ} (hα₀ : 0 ≤ α₀)
    (hαTilde : 0 < αTilde) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k ≤
      (α₀ / Real.sqrt (min 1 αTilde)) * (1 + Real.log (K + 1 : ℝ)) := by
  set c : ℝ := min 1 αTilde
  have hsqrtcPos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (lt_min zero_lt_one hαTilde)
  have hterm : ∀ k : ℕ, diminishingStepsize α₀ αTilde k / sqrtBatch k ≤
      (α₀ / Real.sqrt c) * (1 / (k + 1 : ℝ)) := by
    intro k
    have hdenGe : Real.sqrt c * ((k : ℝ) + 1) ≤ Real.sqrt (1 + αTilde * k) * sqrtBatch k := by
      have h1 := mul_le_mul (sqrt_min_mul_sqrt_succ_le hαTilde k) (sqrt_succ_le_sqrtBatch k)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      linarith [show (Real.sqrt c * Real.sqrt (k + 1 : ℝ)) * Real.sqrt (k + 1 : ℝ) =
        Real.sqrt c * ((k : ℝ) + 1) by rw [mul_assoc, hsq]]
    have hcNe := hsqrtcPos.ne'
    have hkNe : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [diminishingStepsize_def, div_div]
    calc α₀ / (Real.sqrt (1 + αTilde * k) * sqrtBatch k)
        ≤ α₀ / (Real.sqrt c * ((k : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hα₀ (mul_pos hsqrtcPos (by positivity)) hdenGe
      _ = (α₀ / Real.sqrt c) * (1 / (k + 1 : ℝ)) := by field_simp
  have hharm : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1 : ℝ) ≤ 1 + Real.log (K + 1 : ℝ) := by
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by simp
    have htail :
        ∑ k ∈ Finset.range K, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ Real.log (K + 1 : ℝ) := by
      calc ∑ k ∈ Finset.range K, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)
          ≤ ∑ k ∈ Finset.range K,
              (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k _ => inv_succ_le_log_succ_sub_log (by omega)
        _ = ∑ k ∈ Finset.range K,
              (Real.log (((k + 1) + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; rfl
        _ = Real.log ((K + 1 : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ) :=
            Finset.sum_range_sub (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) K
        _ = Real.log (K + 1 : ℝ) := by simp [Nat.cast_add, Nat.cast_one]
    rw [h0]; linarith
  calc ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k
      ≤ ∑ k ∈ Finset.range (K + 1), (α₀ / Real.sqrt c) * (1 / (k + 1 : ℝ)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (α₀ / Real.sqrt c) * ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (α₀ / Real.sqrt c) * (1 + Real.log (K + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm (div_nonneg hα₀ hsqrtcPos.le)

/-- Harmonic lower bound on the linear noise sum in Scenario 2:
`∑_{k=0}^K α_k / B_k ≥ (α₀ / (2 √(1 + α̃))) log (K + 2)`. -/
theorem sum_diminishingStepsize_div_sqrtBatch_ge {α₀ αTilde : ℝ} (hα₀ : 0 ≤ α₀)
    (hαTilde : 0 ≤ αTilde) (K : ℕ) :
    (α₀ / (2 * Real.sqrt (1 + αTilde))) * Real.log (K + 2 : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k := by
  have h1α : 0 < 1 + αTilde := by linarith
  have hsqrt1α : 0 < Real.sqrt (1 + αTilde) := Real.sqrt_pos.mpr h1α
  have hterm : ∀ k : ℕ, (α₀ / (2 * Real.sqrt (1 + αTilde))) * (1 / (k + 1 : ℝ)) ≤
      diminishingStepsize α₀ αTilde k / sqrtBatch k := by
    intro k
    have hinnerLe : 1 + αTilde * (k : ℝ) ≤ (1 + αTilde) * ((k : ℝ) + 1) := by
      have : 0 ≤ (k : ℝ) + αTilde := add_nonneg (Nat.cast_nonneg k) hαTilde; nlinarith
    have hsqrt1 : Real.sqrt (1 + αTilde * k) ≤ Real.sqrt (1 + αTilde) * Real.sqrt (k + 1 : ℝ) := by
      rw [← Real.sqrt_mul h1α.le]; exact Real.sqrt_le_sqrt hinnerLe
    have hsqrt2 : sqrtBatch k ≤ 2 * Real.sqrt (k + 1 : ℝ) := by
      rw [sqrtBatch_def]
      have h1 : (1 : ℝ) ≤ Real.sqrt (k + 1 : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (k + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (k : ℝ) ≤ Real.sqrt (k + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hdenPos : 0 < Real.sqrt (1 + αTilde * k) * sqrtBatch k :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (sqrtBatch_pos k)
    have hdenLe :
        Real.sqrt (1 + αTilde * k) * sqrtBatch k ≤ 2 * Real.sqrt (1 + αTilde) * ((k : ℝ) + 1) := by
      have hmul := mul_le_mul hsqrt1 hsqrt2 (sqrtBatch_pos k).le
        (mul_nonneg hsqrt1α.le (Real.sqrt_nonneg _))
      have hsq : Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hrew : (Real.sqrt (1 + αTilde) * Real.sqrt (k + 1 : ℝ)) * (2 * Real.sqrt (k + 1 : ℝ)) =
          2 * Real.sqrt (1 + αTilde) * ((k : ℝ) + 1) := by
        calc (Real.sqrt (1 + αTilde) * Real.sqrt (k + 1 : ℝ)) * (2 * Real.sqrt (k + 1 : ℝ))
            = 2 * Real.sqrt (1 + αTilde) *
                (Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ)) := by ring
          _ = 2 * Real.sqrt (1 + αTilde) * ((k : ℝ) + 1) := by rw [hsq]
      linarith
    have hne1 := hsqrt1α.ne'
    have hkNe : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [diminishingStepsize_def, div_div]
    calc (α₀ / (2 * Real.sqrt (1 + αTilde))) * (1 / (k + 1 : ℝ))
        = α₀ / (2 * Real.sqrt (1 + αTilde) * ((k : ℝ) + 1)) := by field_simp
      _ ≤ α₀ / (Real.sqrt (1 + αTilde * k) * sqrtBatch k) :=
          div_le_div_of_nonneg_left hα₀ hdenPos hdenLe
  have hharm : Real.log (K + 2 : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1 : ℝ) := by
    calc Real.log (K + 2 : ℝ)
        = Real.log (((K + 1 : ℕ) + 1 : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ) := by
            rw [show (((K + 1 : ℕ) + 1 : ℕ) : ℝ) = (K : ℝ) + 2 by push_cast; ring]; simp
      _ = ∑ k ∈ Finset.range (K + 1),
            (Real.log (((k + 1 : ℕ) + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) :=
            (Finset.sum_range_sub (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) (K + 1)).symm
      _ = ∑ k ∈ Finset.range (K + 1), (Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
      _ ≤ ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1 : ℝ) :=
            Finset.sum_le_sum fun k _ => log_add_two_sub_log_succ_le_inv_succ k
  calc (α₀ / (2 * Real.sqrt (1 + αTilde))) * Real.log (K + 2 : ℝ)
      ≤ (α₀ / (2 * Real.sqrt (1 + αTilde))) * ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ k ∈ Finset.range (K + 1), (α₀ / (2 * Real.sqrt (1 + αTilde))) * (1 / (k + 1 : ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / sqrtBatch k :=
        Finset.sum_le_sum fun k _ => hterm k

/-- Uniform upper bound on the linear noise sum for any batch size `B k ≥ powerBatch δ k`. -/
theorem sum_diminishingStepsize_div_powerBatch_le {α₀ αTilde δ : ℝ}
    (hα₀ : 0 ≤ α₀) (hαTilde : 0 < αTilde) (hδ : 0 < δ) {B : ℕ → ℝ}
    (hB : ∀ k, powerBatch δ k ≤ B k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k ≤
      (α₀ / Real.sqrt (min 1 αTilde)) * (1 + 2 / δ) := by
  set c : ℝ := min 1 αTilde
  have hsqrtcPos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (lt_min zero_lt_one hαTilde)
  have hterm : ∀ k : ℕ, diminishingStepsize α₀ αTilde k / B k ≤
      (α₀ / Real.sqrt c) * (1 + (k : ℝ)) ^ (-(1 + δ / 2)) := by
    intro k
    have hk1Pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
    have hrpowEq : Real.sqrt ((k : ℝ) + 1) * powerBatch δ k = (1 + (k : ℝ)) ^ (1 + δ / 2) := by
      rw [powerBatch_def, add_comm (k : ℝ) 1, Real.sqrt_eq_rpow, ← Real.rpow_add hk1Pos]
      congr 1; ring
    have hdenPos : 0 < Real.sqrt c * (1 + (k : ℝ)) ^ (1 + δ / 2) :=
      mul_pos hsqrtcPos (Real.rpow_pos_of_pos hk1Pos _)
    have hdenGe : Real.sqrt c * (1 + (k : ℝ)) ^ (1 + δ / 2) ≤ Real.sqrt (1 + αTilde * k) * B k := by
      have h1 : Real.sqrt c * (1 + (k : ℝ)) ^ (1 + δ / 2) ≤
          Real.sqrt (1 + αTilde * k) * powerBatch δ k := by
        rw [← hrpowEq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (sqrt_min_mul_sqrt_succ_le hαTilde k)
          (powerBatch_pos δ k).le
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hB k) (Real.sqrt_nonneg _))
    have hcNe := hsqrtcPos.ne'
    have hrNe : (1 + (k : ℝ)) ^ (1 + δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hk1Pos _).ne'
    rw [diminishingStepsize_def, div_div]
    calc α₀ / (Real.sqrt (1 + αTilde * k) * B k)
        ≤ α₀ / (Real.sqrt c * (1 + (k : ℝ)) ^ (1 + δ / 2)) :=
          div_le_div_of_nonneg_left hα₀ hdenPos hdenGe
      _ = (α₀ / Real.sqrt c) * (1 + (k : ℝ)) ^ (-(1 + δ / 2)) := by
          rw [Real.rpow_neg hk1Pos.le]; field_simp
  calc ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k
      ≤ ∑ k ∈ Finset.range (K + 1), (α₀ / Real.sqrt c) * (1 + (k : ℝ)) ^ (-(1 + δ / 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (α₀ / Real.sqrt c) * ∑ k ∈ Finset.range (K + 1), (1 + (k : ℝ)) ^ (-(1 + δ / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ (α₀ / Real.sqrt c) * (1 + 1 / (δ / 2)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_one_add_le (by linarith) K)
          (div_nonneg hα₀ hsqrtcPos.le)
    _ = (α₀ / Real.sqrt c) * (1 + 2 / δ) := by ring

/-- Generic `O(1 / √(K + 1))` upper bound on `alcorConvRHS` for `diminishingStepsize` once the
two noise sums are bounded above by `U₂` and `U₁`. -/
theorem alcorConvRHS_diminishing_bound
    {C0 γ μBar αBar L_F A Q σ α₀ αTilde U₁ U₂ : ℝ}
    (hC0 : 0 ≤ C0) (hγ : 0 < γ) (hμ : 0 < μBar) (hQ : 0 ≤ Q)
    (hα₀ : 0 < α₀) (hαTilde : 0 ≤ αTilde) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂)
    {B : ℕ → ℝ} {K : ℕ}
    (hS₂ : ∑ k ∈ Finset.range (K + 1), (diminishingStepsize α₀ αTilde k) ^ 2 / B k ≤ U₂)
    (hS₁ : (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
      ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k ≤ U₁) :
    alcorConvRHS C0 γ μBar αBar L_F A Q σ (diminishingStepsize α₀ αTilde) B K ≤
      ((C0 + Q * σ ^ 2 * U₂ + U₁) / (γ ^ 2 * μBar * (α₀ / Real.sqrt (1 + αTilde)))) /
        Real.sqrt (K + 1 : ℝ) := by
  let c₀ : ℝ := α₀ / Real.sqrt (1 + αTilde)
  have hc₀Pos : 0 < c₀ := div_pos hα₀ (Real.sqrt_pos.mpr (by linarith))
  have hdenLe : γ ^ 2 * μBar * (c₀ * Real.sqrt (K + 1 : ℝ)) ≤
      γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l :=
    mul_le_mul_of_nonneg_left (sum_diminishingStepsize_ge hα₀.le hαTilde K) (by positivity)
  have hdenPos : 0 < γ ^ 2 * μBar * (c₀ * Real.sqrt (K + 1 : ℝ)) :=
    mul_pos (mul_pos (sq_pos_of_pos hγ) hμ) (mul_pos hc₀Pos (Real.sqrt_pos.mpr (by positivity)))
  have hnum :
      C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
          (diminishingStepsize α₀ αTilde k) ^ 2 / B k +
        (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
          ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k ≤
        C0 + Q * σ ^ 2 * U₂ + U₁ := by
    have hb2 := mul_le_mul_of_nonneg_left hS₂ (by positivity : 0 ≤ Q * σ ^ 2)
    linarith
  have hnumNonneg : 0 ≤ C0 + Q * σ ^ 2 * U₂ + U₁ := by positivity
  rw [alcorConvRHS_def, alcorConvRHS_num_split]
  calc (C0 + (Q * σ ^ 2) * ∑ k ∈ Finset.range (K + 1),
            (diminishingStepsize α₀ αTilde k) ^ 2 / B k +
          (2 * αBar * γ ^ 4 * L_F ^ 2 * A * σ ^ 2) *
            ∑ k ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde k / B k) /
          (γ ^ 2 * μBar * ∑ l ∈ Finset.range (K + 1), diminishingStepsize α₀ αTilde l)
      ≤ (C0 + Q * σ ^ 2 * U₂ + U₁) / (γ ^ 2 * μBar * (c₀ * Real.sqrt (K + 1 : ℝ))) :=
        div_le_div₀ hnumNonneg hnum hdenPos hdenLe
    _ = ((C0 + Q * σ ^ 2 * U₂ + U₁) / (γ ^ 2 * μBar * c₀)) / Real.sqrt (K + 1 : ℝ) := by ring

end

end Papers.arxiv_2311_04600
