module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Grieshammer, Lukas Pflug, Michael
   Stingl, Andrian Uihlein, "The Continuous Stochastic Gradient Method: Part II -- Application
   and Numerics", arXiv:2303.12477 (v1), https://arxiv.org/abs/2303.12477v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convergence Rates for the Continuous Stochastic Gradient Method

Formalization of the convergence rate analysis and numerical verification benchmarks for the
Continuous Stochastic Gradient (CSG) method under constant step size `τ < 2 / L`.

## Main declarations

* `csgRateBound`, `ProposedConvergenceRateConjecture`: the proposed CSG step-size rate benchmark
  `n ↦ Real.log n * (n : ℝ) ^ (-1 / max 2 d_r)` and the asymptotic `O(·)` conjecture on
  `‖u (n + 1) - u n‖`.
* `one_step_projected_descent`, `one_step_projected_descent_completed`: one-step projected
  descent inequality for `L`-smooth objectives and its quadratic-completion bound for `τ < 2 / L`.
* `summable_norm_step_sq_of_summable_error_sq`, `tendsto_norm_step_zero_of_summable_error_sq`:
  unconditional square-summability of `‖u (n + 1) - u n‖ ^ 2` and convergence
  `‖u (n + 1) - u n‖ → 0` whenever `∑ ‖gradJ (u n) - G_hat n‖ ^ 2 < ∞`.
* `norm_gradStep_sub_le_of_strongConvexOn_of_lt_two_div`, `isBigO_csgRateBound_of_contraction_rec`,
  `step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn`: contraction of projected gradient
  iterations on strongly convex `L`-smooth objectives for all `0 < τ < 2 / L`, transferring the
  `O(csgRateBound d_r)` gradient-approximation error rate to the iterate increments.
* `csgRateBound_isBigO_rpow_add`, `quadBenchmarkFirst`, `quadBenchmarkSecond`,
  `quadBenchmarkFirstObj`, `quadBenchmarkSecondObj`: asymptotic dominance
  `csgRateBound d_r n = O(n ^ (-1 / max 2 d_r + ε))` and exact `1`-smoothness, `1`-strong
  convexity, and unique global minimizer `0 ∈ [-5, 5]^d` for the two quadratic test problems.

## Source correspondence

From `main.tex`, Section 4:

* Section 4.1 (, lines 573–654):
  `csgRateBound`, `ProposedConvergenceRateConjecture` (`Claim 4.1`, ),
  `one_step_projected_descent`, `one_step_projected_descent_completed`,
  `summable_norm_step_sq_of_summable_error_sq`, `tendsto_norm_step_zero_of_summable_error_sq`,
  and `step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn` (repaired Proposition 4.2,
  ).
* Section 4.2 (lines 655–705):
  `csgRateBound_isBigO_rpow_add`, `quadBenchmarkFirst`, `quadBenchmarkSecond`,
  `quadBenchmarkFirstObj`, `quadBenchmarkSecondObj`, and their smoothness, strong convexity,
  and unique global minimizer properties at `u^* = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2303_12477

/-! ### Proposed convergence rate benchmark (Section 4.1) -/

/-- Proposed CSG convergence rate benchmark function
`n ↦ log(n) * n ^ (-1 / max 2 d_r)` in integration dimension `d_r : ℕ`. -/
@[expose] def csgRateBound (d_r : ℕ) (n : ℕ) : ℝ :=
  Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ))

/-- Defining formula for `csgRateBound`. -/
theorem csgRateBound_def (d_r n : ℕ) :
    csgRateBound d_r n = Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ)) := rfl

/-- Evaluation of `csgRateBound` at `(d_r, n)`. -/
@[simp]
theorem csgRateBound_apply (d_r n : ℕ) :
    csgRateBound d_r n = Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ)) := rfl

/-- `csgRateBound d_r n` is nonnegative for every `n : ℕ`. -/
theorem csgRateBound_nonneg (d_r n : ℕ) : 0 ≤ csgRateBound d_r n := by
  rw [csgRateBound_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    exact mul_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- `csgRateBound d_r n` is strictly positive for every `n ≥ 2`. -/
theorem csgRateBound_pos {d_r n : ℕ} (hn : 2 ≤ n) : 0 < csgRateBound d_r n := by
  rw [csgRateBound_def]
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
  have h0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans h1
  exact mul_pos (Real.log_pos h1) (Real.rpow_pos_of_pos h0 _)

/-- Conjectured asymptotic step-increment rate `‖u (n + 1) - u n‖ = O(csgRateBound d_r)` for CSG
iterates with constant step size `τ < 2 / L` and integration dimension `d_r`. -/
@[expose] def ProposedConvergenceRateConjecture {E_u : Type*} [NormedAddCommGroup E_u]
    (d_r : ℕ) (u : ℕ → E_u) : Prop :=
  (fun n : ℕ ↦ ‖u (n + 1) - u n‖) =O[atTop] csgRateBound d_r

/-- Defining formula for `ProposedConvergenceRateConjecture`. -/
theorem proposedConvergenceRateConjecture_def {E_u : Type*} [NormedAddCommGroup E_u]
    (d_r : ℕ) (u : ℕ → E_u) :
    ProposedConvergenceRateConjecture d_r u =
      ((fun n : ℕ ↦ ‖u (n + 1) - u n‖) =O[atTop] csgRateBound d_r) := rfl

/-- Characterization of `ProposedConvergenceRateConjecture` as an `IsBigO` bound at `atTop`. -/
@[simp]
theorem proposedConvergenceRateConjecture_iff {E_u : Type*} [NormedAddCommGroup E_u]
    {d_r : ℕ} {u : ℕ → E_u} :
    ProposedConvergenceRateConjecture d_r u ↔
      (fun n : ℕ ↦ ‖u (n + 1) - u n‖) =O[atTop] csgRateBound d_r := Iff.rfl

/-! ### One-step projected descent and square-summability (Section 4.1) -/

section ProjectedDescent

variable {E_u : Type*} [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u]

/-- **One-step projected descent inequality:** for an `L`-smooth objective `J` with gradient
`gradJ`, step size `τ > 0`, and projected iterate `u (n + 1) = P_U(u n - τ • G_hat n)` from
`u n ∈ U`, `J (u (n + 1)) - J (u n)` is bounded above by
`(L / 2 - 1 / τ) * ‖u (n + 1) - u n‖ ^ 2 + ‖gradJ (u n) - G_hat n‖ * ‖u (n + 1) - u n‖`. -/
theorem one_step_projected_descent {U : Set E_u} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u}
    (hsmooth : TauCeti.HasLipschitzGrad L J gradJ) (hτ : 0 < τ) {u G_hat : ℕ → E_u} {n : ℕ}
    (hu_mem : u n ∈ U)
    (hstep : u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n)) :
    J (u (n + 1)) - J (u n) ≤
      (L / 2 - 1 / τ) * ‖u (n + 1) - u n‖ ^ 2 +
        ‖gradJ (u n) - G_hat n‖ * ‖u (n + 1) - u n‖ := by
  have hproj := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv
    (u n - τ • G_hat n) hu_mem
  rw [← hstep] at hproj
  have hvec : (u n - τ • G_hat n) - u (n + 1) = (u n - u (n + 1)) - τ • G_hat n := by abel
  rw [hvec, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sub_rev (u n) (u (n + 1))] at hproj
  have hinner_ghat : ⟪G_hat n, u (n + 1) - u n⟫ ≤ -(1 / τ) * ‖u (n + 1) - u n‖ ^ 2 := by
    have hneg : u n - u (n + 1) = -(u (n + 1) - u n) := by abel
    rw [hneg, inner_neg_right] at hproj
    have hle : ‖u (n + 1) - u n‖ ^ 2 + τ * ⟪G_hat n, u (n + 1) - u n⟫ ≤ 0 := by linarith
    have hmul : τ * ⟪G_hat n, u (n + 1) - u n⟫ ≤ -(‖u (n + 1) - u n‖ ^ 2) := by linarith
    have hdiv := (le_div_iff₀' hτ).2 hmul
    have hrhs : -(‖u (n + 1) - u n‖ ^ 2) / τ = -(1 / τ) * ‖u (n + 1) - u n‖ ^ 2 := by ring
    rwa [hrhs] at hdiv
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (u n) (u (n + 1))
  have hsplit : ⟪gradJ (u n), u (n + 1) - u n⟫ =
      ⟪G_hat n, u (n + 1) - u n⟫ + ⟪gradJ (u n) - G_hat n, u (n + 1) - u n⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  have hcs : ⟪gradJ (u n) - G_hat n, u (n + 1) - u n⟫ ≤
      ‖gradJ (u n) - G_hat n‖ * ‖u (n + 1) - u n‖ :=
    real_inner_le_norm _ _
  rw [hsplit] at hdesc
  linarith

/-- **Quadratic-completion descent bound:** when `0 < τ < 2 / L`, letting `γ = 1 / τ - L / 2 > 0`,
`J (u (n + 1)) - J (u n)` is bounded above by
`-(γ / 2) * ‖u (n + 1) - u n‖ ^ 2 + (1 / (2 * γ)) * ‖gradJ (u n) - G_hat n‖ ^ 2`. -/
theorem one_step_projected_descent_completed {U : Set E_u} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u}
    (hsmooth : TauCeti.HasLipschitzGrad L J gradJ) (hτ : 0 < τ) (hτ_lt : τ < 2 / L)
    {u G_hat : ℕ → E_u} {n : ℕ} (hu_mem : u n ∈ U)
    (hstep : u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n)) :
    J (u (n + 1)) - J (u n) ≤
      -((1 / τ - L / 2) / 2) * ‖u (n + 1) - u n‖ ^ 2 +
        (1 / (2 * (1 / τ - L / 2))) * ‖gradJ (u n) - G_hat n‖ ^ 2 := by
  have hL_pos : 0 < L := by
    rcases hsmooth.nonneg.eq_or_lt with rfl | hpos
    · simp at hτ_lt
      linarith
    · exact hpos
  set γ : ℝ := 1 / τ - L / 2
  have hγ : 0 < γ := by
    dsimp only [γ]
    have h1 : L / 2 < 1 / τ := by
      have hmul : τ * L < 2 := (lt_div_iff₀ hL_pos).1 hτ_lt
      rw [div_lt_div_iff₀ zero_lt_two hτ]
      linarith
    linarith
  have hbase := one_step_projected_descent hne hcomp hconv hsmooth hτ hu_mem hstep
  set a : ℝ := ‖u (n + 1) - u n‖
  set b : ℝ := ‖gradJ (u n) - G_hat n‖
  have hsq : 0 ≤ (γ * a - b) ^ 2 := sq_nonneg _
  have hamgm : b * a ≤ (γ / 2) * a ^ 2 + (1 / (2 * γ)) * b ^ 2 := by
    have h2γ : 0 < 2 * γ := by positivity
    have hmul : (2 * γ) * (b * a) ≤ (2 * γ) * ((γ / 2) * a ^ 2 + (1 / (2 * γ)) * b ^ 2) := by
      have hid : (2 * γ) * ((γ / 2) * a ^ 2 + (1 / (2 * γ)) * b ^ 2) =
          γ ^ 2 * a ^ 2 + b ^ 2 := by
        have hγ0 : γ ≠ 0 := hγ.ne'
        field_simp
      rw [hid]
      nlinarith
    exact le_of_mul_le_mul_left hmul h2γ
  have hcoeff : L / 2 - 1 / τ = -γ := by
    dsimp only [γ]
    ring
  rw [hcoeff] at hbase
  linarith

/-- **Unconditional square-summability of step increments:** whenever `0 < τ < 2 / L`, `J` is
bounded below on `U`, `u 0 ∈ U`, and `∑ ‖gradJ (u n) - G_hat n‖ ^ 2` converges, the squared
step norms `‖u (n + 1) - u n‖ ^ 2` are summable. -/
theorem summable_norm_step_sq_of_summable_error_sq {U : Set E_u} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u}
    (hsmooth : TauCeti.HasLipschitzGrad L J gradJ) (hτ : 0 < τ) (hτ_lt : τ < 2 / L)
    (hbdd : BddBelow (J '' U)) {u G_hat : ℕ → E_u} (hu0 : u 0 ∈ U)
    (hstep : ∀ n : ℕ,
      u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n))
    (herr : Summable (fun n : ℕ ↦ ‖gradJ (u n) - G_hat n‖ ^ 2)) :
    Summable (fun n : ℕ ↦ ‖u (n + 1) - u n‖ ^ 2) := by
  have hL_pos : 0 < L := by
    rcases hsmooth.nonneg.eq_or_lt with rfl | hpos
    · simp at hτ_lt
      linarith
    · exact hpos
  set γ : ℝ := 1 / τ - L / 2
  have hγ : 0 < γ := by
    dsimp only [γ]
    have hmul : τ * L < 2 := (lt_div_iff₀ hL_pos).1 hτ_lt
    have h1 : L / 2 < 1 / τ := by
      rw [div_lt_div_iff₀ zero_lt_two hτ]
      linarith
    linarith
  have hu_mem : ∀ n : ℕ, u n ∈ U := by
    intro n
    induction n with
    | zero => exact hu0
    | succ k _ =>
      rw [hstep k]
      exact GameTheory.hilbertProjection_mem U hne hcomp hconv _
  obtain ⟨M, hM⟩ := hbdd
  have hstep_le : ∀ n : ℕ,
      (γ / 2) * ‖u (n + 1) - u n‖ ^ 2 ≤
        (J (u n) - J (u (n + 1))) + (1 / (2 * γ)) * ‖gradJ (u n) - G_hat n‖ ^ 2 := by
    intro n
    have hd := one_step_projected_descent_completed hne hcomp hconv hsmooth hτ hτ_lt
      (hu_mem n) (hstep n)
    dsimp only [γ]
    linarith
  have hsum_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (γ / 2) * ‖u (n + 1) - u n‖ ^ 2 ≤
        (J (u 0) - M) + (1 / (2 * γ)) * ∑' n : ℕ, ‖gradJ (u n) - G_hat n‖ ^ 2 := by
    intro N
    calc
      ∑ n ∈ Finset.range N, (γ / 2) * ‖u (n + 1) - u n‖ ^ 2
        ≤ ∑ n ∈ Finset.range N,
            ((J (u n) - J (u (n + 1))) + (1 / (2 * γ)) * ‖gradJ (u n) - G_hat n‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hstep_le n
      _ = (∑ n ∈ Finset.range N, (J (u n) - J (u (n + 1)))) +
            (1 / (2 * γ)) * ∑ n ∈ Finset.range N, ‖gradJ (u n) - G_hat n‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (J (u 0) - J (u N)) +
            (1 / (2 * γ)) * ∑ n ∈ Finset.range N, ‖gradJ (u n) - G_hat n‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun n ↦ J (u n)) N]
      _ ≤ (J (u 0) - M) + (1 / (2 * γ)) * ∑' n : ℕ, ‖gradJ (u n) - G_hat n‖ ^ 2 := by
          have hJN : M ≤ J (u N) := hM ⟨u N, hu_mem N, rfl⟩
          have hpart : ∑ n ∈ Finset.range N, ‖gradJ (u n) - G_hat n‖ ^ 2 ≤
              ∑' n : ℕ, ‖gradJ (u n) - G_hat n‖ ^ 2 :=
            herr.sum_le_tsum (Finset.range N) (fun n _ ↦ sq_nonneg _)
          have hcoeff_nn : 0 ≤ 1 / (2 * γ) := by positivity
          nlinarith
  have hsumm_scaled : Summable (fun n : ℕ ↦ (γ / 2) * ‖u (n + 1) - u n‖ ^ 2) :=
    summable_of_sum_range_le (fun n ↦ mul_nonneg (half_pos hγ).le (sq_nonneg _)) hsum_le
  have hscale : (fun n : ℕ ↦ ‖u (n + 1) - u n‖ ^ 2) =
      fun n : ℕ ↦ (2 / γ) * ((γ / 2) * ‖u (n + 1) - u n‖ ^ 2) := by
    ext n
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
  rw [hscale]
  exact hsumm_scaled.const_smul (2 / γ)

/-- Under the hypotheses of `summable_norm_step_sq_of_summable_error_sq`, the step increments
vanish: `‖u (n + 1) - u n‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_step_zero_of_summable_error_sq {U : Set E_u} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u}
    (hsmooth : TauCeti.HasLipschitzGrad L J gradJ) (hτ : 0 < τ) (hτ_lt : τ < 2 / L)
    (hbdd : BddBelow (J '' U)) {u G_hat : ℕ → E_u} (hu0 : u 0 ∈ U)
    (hstep : ∀ n : ℕ,
      u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n))
    (herr : Summable (fun n : ℕ ↦ ‖gradJ (u n) - G_hat n‖ ^ 2)) :
    Tendsto (fun n : ℕ ↦ ‖u (n + 1) - u n‖) atTop (𝓝 0) := by
  have hsq := (summable_norm_step_sq_of_summable_error_sq hne hcomp hconv hsmooth hτ hτ_lt hbdd
    hu0 hstep herr).tendsto_atTop_zero
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖u (n + 1) - u n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

end ProjectedDescent

/-! ### Strong-convexity contraction and repaired Proposition 4.2 (Section 4.1) -/

section StrongConvexRate

variable {E_u : Type*} [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u]

/-- **Full-range gradient-step contraction under strong convexity:** if `0 < m`, `J` is
`m`-strongly convex on `Set.univ`, `J` has `L`-Lipschitz gradient `gradJ`, and `0 < τ < 2 / L`,
then `x ↦ x - τ • gradJ x` contracts distances by `Real.sqrt (1 - τ * (2 - τ * L) * m)`. -/
theorem norm_gradStep_sub_le_of_strongConvexOn_of_lt_two_div {m L τ : ℝ} {J : E_u → ℝ}
    {gradJ : E_u → E_u} (hm : 0 < m) (hf : StrongConvexOn univ m J)
    (hsmooth : TauCeti.HasLipschitzGrad L J gradJ) (hτ : 0 < τ) (hτ_lt : τ < 2 / L) (x y : E_u) :
    ‖(x - τ • gradJ x) - (y - τ • gradJ y)‖ ≤
      Real.sqrt (1 - τ * (2 - τ * L) * m) * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hnt : Nontrivial E_u := ⟨⟨x, y, hxy⟩⟩
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hL_pos : 0 < L := hm.trans_le hmL
    have h2mτL : 0 < 2 - τ * L := by
      have hmul : τ * L < 2 := (lt_div_iff₀ hL_pos).1 hτ_lt
      linarith
    have hrad_nonneg : 0 ≤ 1 - τ * (2 - τ * L) * m := by
      have h1 : τ * (2 - τ * L) * m ≤ τ * (2 - τ * L) * L :=
        mul_le_mul_of_nonneg_left hmL (mul_nonneg hτ.le h2mτL.le)
      have h2 : τ * (2 - τ * L) * L = 1 - (τ * L - 1) ^ 2 := by ring
      have h3 : 0 ≤ (τ * L - 1) ^ 2 := sq_nonneg _
      linarith
    have hconv : ConvexOn ℝ univ J := (hf.strictConvexOn hm).convexOn
    have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL_pos hconv
      hsmooth.hasFDerivAt (hsmooth.apply_le_add_inner_add_div_norm_sq) x y
    have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf
      hsmooth.hasFDerivAt x y
    have hstep_eq : (x - τ • gradJ x) - (y - τ • gradJ y) = (x - y) - τ • (gradJ x - gradJ y) := by
      rw [smul_sub]
      abel
    have hexp : ‖(x - τ • gradJ x) - (y - τ • gradJ y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * τ * ⟪gradJ x - gradJ y, x - y⟫ + τ ^ 2 * ‖gradJ x - gradJ y‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ.le,
        real_inner_smul_right, real_inner_comm, mul_pow]
      ring
    have hsq : ‖(x - τ • gradJ x) - (y - τ • gradJ y)‖ ^ 2 ≤
        (Real.sqrt (1 - τ * (2 - τ * L) * m) * ‖x - y‖) ^ 2 := by
      rw [hexp, mul_pow, Real.sq_sqrt hrad_nonneg]
      have h1 : τ ^ 2 * ‖gradJ x - gradJ y‖ ^ 2 ≤ τ ^ 2 * (L * ⟪gradJ x - gradJ y, x - y⟫) :=
        mul_le_mul_of_nonneg_left hbh (sq_nonneg τ)
      have h2 : τ * (2 - τ * L) * (m * ‖x - y‖ ^ 2) ≤
          τ * (2 - τ * L) * ⟪gradJ x - gradJ y, x - y⟫ :=
        mul_le_mul_of_nonneg_left hmono (mul_nonneg hτ.le h2mτL.le)
      nlinarith
    have hrhs_nn : 0 ≤ Real.sqrt (1 - τ * (2 - τ * L) * m) * ‖x - y‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 hsq

/-- **Projected step-increment recurrence under strong convexity:** with
`q = Real.sqrt (1 - τ * (2 - τ * L) * m)`, consecutive step norms satisfy
`‖u (n + 2) - u (n + 1)‖ ≤ q * ‖u (n + 1) - u n‖ +
  τ * (‖G_hat (n + 1) - gradJ (u (n + 1))‖ + ‖G_hat n - gradJ (u n)‖)`. -/
theorem step_norm_rec_of_strongConvexOn {U : Set E_u} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {m L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u}
    (hm : 0 < m) (hf : StrongConvexOn univ m J) (hsmooth : TauCeti.HasLipschitzGrad L J gradJ)
    (hτ : 0 < τ) (hτ_lt : τ < 2 / L) {u G_hat : ℕ → E_u}
    (hstep : ∀ n : ℕ,
      u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n))
    (n : ℕ) :
    ‖u (n + 2) - u (n + 1)‖ ≤
      Real.sqrt (1 - τ * (2 - τ * L) * m) * ‖u (n + 1) - u n‖ +
        τ * (‖G_hat (n + 1) - gradJ (u (n + 1))‖ + ‖G_hat n - gradJ (u n)‖) := by
  set P := GameTheory.hilbertProjection U hne hcomp hconv
  set T : E_u → E_u := fun x ↦ P (x - τ • gradJ x)
  have hP_lip : ∀ a b : E_u, ‖P a - P b‖ ≤ ‖a - b‖ := by
    intro a b
    have hlip := (GameTheory.lipschitzWith_one_hilbertProjection U hne hcomp hconv).dist_le_mul a b
    simpa [dist_eq_norm] using hlip
  have hT_lip : ‖T (u (n + 1)) - T (u n)‖ ≤
      Real.sqrt (1 - τ * (2 - τ * L) * m) * ‖u (n + 1) - u n‖ :=
    (hP_lip _ _).trans
      (norm_gradStep_sub_le_of_strongConvexOn_of_lt_two_div hm hf hsmooth hτ hτ_lt _ _)
  have herr_k : ∀ k : ℕ, ‖u (k + 1) - T (u k)‖ ≤ τ * ‖G_hat k - gradJ (u k)‖ := by
    intro k
    rw [hstep k]
    refine (hP_lip _ _).trans ?_
    have hdiff : (u k - τ • G_hat k) - (u k - τ • gradJ (u k)) =
        -(τ • (G_hat k - gradJ (u k))) := by
      rw [smul_sub]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le]
  have htri : ‖u (n + 2) - u (n + 1)‖ ≤
      ‖u (n + 2) - T (u (n + 1))‖ + ‖T (u (n + 1)) - T (u n)‖ + ‖T (u n) - u (n + 1)‖ := by
    calc
      ‖u (n + 2) - u (n + 1)‖
        = ‖(u (n + 2) - T (u (n + 1))) + (T (u (n + 1)) - u (n + 1))‖ := by
          congr 1; abel
      _ ≤ ‖u (n + 2) - T (u (n + 1))‖ + ‖T (u (n + 1)) - u (n + 1)‖ := norm_add_le _ _
      _ = ‖u (n + 2) - T (u (n + 1))‖ +
            ‖(T (u (n + 1)) - T (u n)) + (T (u n) - u (n + 1))‖ := by
          congr 2; abel
      _ ≤ ‖u (n + 2) - T (u (n + 1))‖ +
            (‖T (u (n + 1)) - T (u n)‖ + ‖T (u n) - u (n + 1)‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖u (n + 2) - T (u (n + 1))‖ + ‖T (u (n + 1)) - T (u n)‖ + ‖T (u n) - u (n + 1)‖ := by
          ring
  have h0 := herr_k n
  rw [norm_sub_rev (u (n + 1)) (T (u n))] at h0
  have h1 := herr_k (n + 1)
  linarith

private theorem tendsto_csgRateBound_div_succ (d_r : ℕ) :
    Tendsto (fun n : ℕ ↦ csgRateBound d_r n / csgRateBound d_r (n + 1)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / Real.log (n + 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ 1 - Real.log 2 / Real.log (n + 1)) (h := fun _ : ℕ ↦ (1 : ℝ)) ?_
      tendsto_const_nhds ?_ ?_
    · have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hdiv0 : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      simpa using tendsto_const_nhds.sub hdiv0
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
      have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
      have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hlog_np1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      have hle2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log (n : ℝ) := by
        rw [← Real.log_mul two_ne_zero hn0.ne']
        exact Real.log_le_log hnp1_pos hle2n
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlog_np1, one_mul]
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hn)
      have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
      have hlog_np1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      rw [div_le_one hlog_np1]
      exact Real.log_le_log hn0 (by linarith)
  set α : ℝ := -(1 : ℝ) / (max 2 d_r : ℝ)
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ α) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop 1] with n _
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      rw [sub_zero] at h0
      exact h0.congr' (hrew.mono fun _ h ↦ h.symm)
    simpa only [Real.one_rpow] using hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero)
  have hprod : Tendsto
      (fun n : ℕ ↦ (Real.log n / Real.log (n + 1)) * ((n : ℝ) / ((n : ℝ) + 1)) ^ α)
      atTop (𝓝 (1 * 1)) := hlog.mul hrat
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  simp only [csgRateBound_apply, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow hn0.le hnp1_pos.le]
  ring

private theorem csgRateBound_shift_isBigO (d_r : ℕ) :
    (fun n : ℕ ↦ csgRateBound d_r (n + 1)) =O[atTop] csgRateBound d_r := by
  have hlim := tendsto_csgRateBound_div_succ d_r
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ csgRateBound d_r n / csgRateBound d_r (n + 1) :=
    hlim.eventually (Ici_mem_nhds (by norm_num))
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with n hdiv hn
  have hpos1 : 0 < csgRateBound d_r (n + 1) := csgRateBound_pos (by omega)
  have hpos0 : 0 < csgRateBound d_r n := csgRateBound_pos hn
  rw [Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos0.le]
  have hmul : (1 / 2 : ℝ) * csgRateBound d_r (n + 1) ≤ csgRateBound d_r n :=
    (le_div_iff₀ hpos1).1 hdiv
  linarith

/-- **Recursive `IsBigO` transfer along `csgRateBound d_r`:** if `d n ≥ 0`, `0 ≤ q < 1`,
`d (n + 1) ≤ q * d n + s n`, and `s =O[atTop] csgRateBound d_r`, then
`d =O[atTop] csgRateBound d_r`. -/
theorem isBigO_csgRateBound_of_contraction_rec {d s : ℕ → ℝ} {q : ℝ} {d_r : ℕ}
    (hd : ∀ n : ℕ, 0 ≤ d n) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ n : ℕ, d (n + 1) ≤ q * d n + s n)
    (hs : s =O[atTop] csgRateBound d_r) :
    d =O[atTop] csgRateBound d_r := by
  set r : ℝ := (q + 1) / 2
  have hqr : q < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hlim_q : Tendsto (fun n : ℕ ↦ q * (csgRateBound d_r n / csgRateBound d_r (n + 1)))
      atTop (𝓝 (q * 1)) := tendsto_const_nhds.mul (tendsto_csgRateBound_div_succ d_r)
  rw [mul_one] at hlim_q
  have hev_q : ∀ᶠ n : ℕ in atTop,
      q * (csgRateBound d_r n / csgRateBound d_r (n + 1)) ≤ r :=
    hlim_q.eventually (Iic_mem_nhds hqr)
  have hev_2 : ∀ᶠ n : ℕ in atTop,
      csgRateBound d_r n / csgRateBound d_r (n + 1) ≤ 2 :=
    (tendsto_csgRateBound_div_succ d_r).eventually (Iic_mem_nhds one_lt_two)
  obtain ⟨Cs, hCs⟩ := hs.bound
  have hCs_nn : 0 ≤ Cs := by
    obtain ⟨n, hn2, h0⟩ := ((eventually_ge_atTop 2).and hCs).exists
    have hpos : 0 < csgRateBound d_r n := csgRateBound_pos hn2
    exact nonneg_of_mul_nonneg_left ((norm_nonneg (s n)).trans h0)
      (by simpa only [Real.norm_of_nonneg hpos.le] using hpos)
  have hev_all : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ‖s n‖ ≤ Cs * ‖csgRateBound d_r n‖ ∧
        q * (csgRateBound d_r n / csgRateBound d_r (n + 1)) ≤ r ∧
          csgRateBound d_r n / csgRateBound d_r (n + 1) ≤ 2 :=
    (eventually_ge_atTop 2).and (hCs.and (hev_q.and hev_2))
  rw [eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  have hN2 : 2 ≤ N := (hN N le_rfl).1
  have hposN : 0 < csgRateBound d_r N := csgRateBound_pos hN2
  set C : ℝ := max (d N / csgRateBound d_r N) (2 * Cs / (1 - r))
  have hC_nn : 0 ≤ C := le_trans (div_nonneg (hd N) hposN.le) (le_max_left _ _)
  have hind : ∀ k : ℕ, d (N + k) ≤ C * csgRateBound d_r (N + k) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero]
      have h1 : d N / csgRateBound d_r N ≤ C := le_max_left _ _
      exact (div_le_iff₀ hposN).1 h1
    | succ k ih =>
      have hNk : N ≤ N + k := Nat.le_add_right N k
      obtain ⟨h2k, hsk, hqk, h2div⟩ := hN (N + k) hNk
      have hpos0 : 0 < csgRateBound d_r (N + k) := csgRateBound_pos h2k
      have hpos1 : 0 < csgRateBound d_r (N + k + 1) := csgRateBound_pos (by omega)
      have hs_le : s (N + k) ≤ Cs * csgRateBound d_r (N + k) := by
        have hns : s (N + k) ≤ ‖s (N + k)‖ := le_abs_self _
        rw [Real.norm_of_nonneg hpos0.le] at hsk
        linarith
      have hq_step : q * csgRateBound d_r (N + k) ≤ r * csgRateBound d_r (N + k + 1) := by
        have hmul : q * csgRateBound d_r (N + k) / csgRateBound d_r (N + k + 1) ≤ r := by
          simpa only [mul_div_assoc] using hqk
        exact (div_le_iff₀ hpos1).1 hmul
      have h2_step : csgRateBound d_r (N + k) ≤ 2 * csgRateBound d_r (N + k + 1) :=
        (div_le_iff₀ hpos1).1 h2div
      have hC_tail : 2 * Cs ≤ C * (1 - r) :=
        (div_le_iff₀ (sub_pos.2 hr1)).1 (le_max_right _ _)
      have hrec_k : d (N + k + 1) ≤ q * d (N + k) + s (N + k) := hrec (N + k)
      have hq_ih : q * d (N + k) ≤ q * (C * csgRateBound d_r (N + k)) :=
        mul_le_mul_of_nonneg_left ih hq0
      have hC_q : C * (q * csgRateBound d_r (N + k)) ≤ C * (r * csgRateBound d_r (N + k + 1)) :=
        mul_le_mul_of_nonneg_left hq_step hC_nn
      have hCs_step : Cs * csgRateBound d_r (N + k) ≤
          Cs * (2 * csgRateBound d_r (N + k + 1)) :=
        mul_le_mul_of_nonneg_left h2_step hCs_nn
      have hC_sum : (C * r + 2 * Cs) * csgRateBound d_r (N + k + 1) ≤
          C * csgRateBound d_r (N + k + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos1.le
      rw [← Nat.add_assoc]
      linarith
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpos : 0 < csgRateBound d_r (N + k) := csgRateBound_pos (by omega)
  rw [Real.norm_of_nonneg (hd _), Real.norm_of_nonneg hpos.le]
  exact hind k

/-- **Repaired Proposition 4.2 under strong convexity:** if `J` is `m`-strongly convex (`0 < m`)
with `L`-Lipschitz gradient `gradJ`, `0 < τ < 2 / L`, and the gradient approximation error satisfies
`‖G_hat n - gradJ (u n)‖ = O(csgRateBound d_r)`, then the projected CSG step increments satisfy
`‖u (n + 1) - u n‖ = O(csgRateBound d_r)`. -/
theorem step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn
    {U : Set E_u} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    {m L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u} (hm : 0 < m)
    (hf : StrongConvexOn univ m J) (hsmooth : TauCeti.HasLipschitzGrad L J gradJ)
    (hτ : 0 < τ) (hτ_lt : τ < 2 / L) {u G_hat : ℕ → E_u} {d_r : ℕ}
    (hstep : ∀ n : ℕ,
      u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n))
    (herr : (fun n : ℕ ↦ ‖G_hat n - gradJ (u n)‖) =O[atTop] csgRateBound d_r) :
    (fun n : ℕ ↦ ‖u (n + 1) - u n‖) =O[atTop] csgRateBound d_r := by
  by_cases hsub : Subsingleton E_u
  · have hzero : (fun n : ℕ ↦ ‖u (n + 1) - u n‖) = fun _ : ℕ ↦ (0 : ℝ) := by
      ext n
      rw [Subsingleton.elim (u (n + 1)) (u n), sub_self, norm_zero]
    rw [hzero]
    exact isBigO_zero _ _
  · have hnt : Nontrivial E_u := not_subsingleton_iff_nontrivial.1 hsub
    have hmL : m ≤ L := hf.le_of_hasLipschitzGrad hsmooth
    have hL_pos : 0 < L := hm.trans_le hmL
    have h2mτL : 0 < 2 - τ * L := by
      have hmul : τ * L < 2 := (lt_div_iff₀ hL_pos).1 hτ_lt
      linarith
    have hprod_pos : 0 < τ * (2 - τ * L) * m := by positivity
    have hrad_nonneg : 0 ≤ 1 - τ * (2 - τ * L) * m := by
      have h1 : τ * (2 - τ * L) * m ≤ τ * (2 - τ * L) * L :=
        mul_le_mul_of_nonneg_left hmL (mul_nonneg hτ.le h2mτL.le)
      have h2 : τ * (2 - τ * L) * L = 1 - (τ * L - 1) ^ 2 := by ring
      have h3 : 0 ≤ (τ * L - 1) ^ 2 := sq_nonneg _
      linarith
    set q : ℝ := Real.sqrt (1 - τ * (2 - τ * L) * m)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq1 : q < 1 := Real.sqrt_lt' zero_lt_one |>.2 (by linarith)
    set s : ℕ → ℝ := fun n : ℕ ↦
      τ * (‖G_hat (n + 1) - gradJ (u (n + 1))‖ + ‖G_hat n - gradJ (u n)‖)
    have herr_shift : (fun n : ℕ ↦ ‖G_hat (n + 1) - gradJ (u (n + 1))‖) =O[atTop]
        csgRateBound d_r :=
      (herr.comp_tendsto (tendsto_add_atTop_nat 1)).trans (csgRateBound_shift_isBigO d_r)
    have hs : s =O[atTop] csgRateBound d_r :=
      (herr_shift.add herr).const_mul_left τ
    exact isBigO_csgRateBound_of_contraction_rec (fun n ↦ norm_nonneg _) hq0 hq1
      (fun n ↦ step_norm_rec_of_strongConvexOn hne hcomp hconv hm hf hsmooth hτ hτ_lt hstep n) hs

/-- Corollary of `step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn`: under strong convexity,
`‖G_hat n - gradJ (u n)‖ = O(csgRateBound d_r)` implies
`ProposedConvergenceRateConjecture d_r u`. -/
theorem proposedConvergenceRateConjecture_of_grad_error_isBigO_of_strongConvexOn
    {U : Set E_u} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {m L τ : ℝ} {J : E_u → ℝ} {gradJ : E_u → E_u} (hm : 0 < m)
    (hf : StrongConvexOn univ m J) (hsmooth : TauCeti.HasLipschitzGrad L J gradJ)
    (hτ : 0 < τ) (hτ_lt : τ < 2 / L) {u G_hat : ℕ → E_u} {d_r : ℕ}
    (hstep : ∀ n : ℕ,
      u (n + 1) = GameTheory.hilbertProjection U hne hcomp hconv (u n - τ • G_hat n))
    (herr : (fun n : ℕ ↦ ‖G_hat n - gradJ (u n)‖) =O[atTop] csgRateBound d_r) :
    ProposedConvergenceRateConjecture d_r u :=
  step_norm_isBigO_of_grad_error_isBigO_of_strongConvexOn hne hcomp hconv hm hf hsmooth hτ hτ_lt
    hstep herr

end StrongConvexRate

/-! ### Asymptotic log-power bound and quadratic benchmarks (Section 4.2) -/

/-- **Log-power asymptotic dominance (Section 4.2):** for every `ε > 0`,
`csgRateBound d_r n = O(n ^ (-1 / max 2 d_r + ε))` as `n → ∞`. -/
theorem csgRateBound_isBigO_rpow_add {d_r : ℕ} {ε : ℝ} (hε : 0 < ε) :
    csgRateBound d_r =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ) + ε)) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) :=
    ((_root_.isLittleO_log_rpow_atTop hε).comp_tendsto tendsto_natCast_atTop_atTop).isBigO
  have hpow : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (max 2 d_r : ℝ))) := isBigO_refl _ _
  have hprod := hlog.mul hpow
  refine hprod.trans ?_
  refine Eventually.isBigO ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [← Real.rpow_add hn0, add_comm, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]

/-- Open integration domain `(-1/2, 1/2)^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def symmUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)}

/-- Defining predicate for `symmUnitCube`. -/
theorem symmUnitCube_def (d : ℕ) :
    symmUnitCube d = {x | ∀ i : Fin d, x i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)} := rfl

/-- Membership characterization for `symmUnitCube`. -/
@[simp]
theorem mem_symmUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmUnitCube d ↔ ∀ i : Fin d, x i ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl

/-- Compact design box `[-5, 5]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def benchmarkDesignBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, u i ∈ Icc (-5 : ℝ) 5}

/-- Defining predicate for `benchmarkDesignBox`. -/
theorem benchmarkDesignBox_def (d : ℕ) :
    benchmarkDesignBox d = {u | ∀ i : Fin d, u i ∈ Icc (-5 : ℝ) 5} := rfl

/-- Membership characterization for `benchmarkDesignBox`. -/
@[simp]
theorem mem_benchmarkDesignBox_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ benchmarkDesignBox d ↔ ∀ i : Fin d, u i ∈ Icc (-5 : ℝ) 5 := Iff.rfl

/-- The origin `0` belongs to `benchmarkDesignBox d`. -/
theorem zero_mem_benchmarkDesignBox (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ benchmarkDesignBox d := by
  intro i
  simp only [PiLp.zero_apply, mem_Icc]
  norm_num

/-- Integrand `(1 / 2) * ‖u - x‖ ^ 2` for the equidimensional quadratic benchmark problem. -/
@[expose] def quadBenchmarkFirst {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖u - x‖ ^ 2

/-- Defining formula for `quadBenchmarkFirst`. -/
theorem quadBenchmarkFirst_def {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkFirst u x = (1 / 2 : ℝ) * ‖u - x‖ ^ 2 := rfl

/-- Evaluation of `quadBenchmarkFirst`. -/
@[simp]
theorem quadBenchmarkFirst_apply {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkFirst u x = (1 / 2 : ℝ) * ‖u - x‖ ^ 2 := rfl

/-- Integrand `(1 / 2) * ‖u - x • 1_d‖ ^ 2` for the rank-1 parameter quadratic benchmark. -/
@[expose] def quadBenchmarkSecond {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖u - x • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2

/-- Defining formula for `quadBenchmarkSecond`. -/
theorem quadBenchmarkSecond_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    quadBenchmarkSecond u x =
      (1 / 2 : ℝ) * ‖u - x • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2 := rfl

/-- Evaluation of `quadBenchmarkSecond`. -/
@[simp]
theorem quadBenchmarkSecond_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    quadBenchmarkSecond u x =
      (1 / 2 : ℝ) * ‖u - x • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ ^ 2 := rfl

/-- Integrated objective `∫ x in (-1/2, 1/2)^d, (1 / 2) * ‖u - x‖ ^ 2` for the equidimensional
quadratic benchmark problem. -/
@[expose] def quadBenchmarkFirstObj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in symmUnitCube d, quadBenchmarkFirst u x

/-- Defining formula for `quadBenchmarkFirstObj`. -/
theorem quadBenchmarkFirstObj_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkFirstObj u = ∫ x in symmUnitCube d, quadBenchmarkFirst u x := rfl

/-- Evaluation of `quadBenchmarkFirstObj`. -/
@[simp]
theorem quadBenchmarkFirstObj_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkFirstObj u = ∫ x in symmUnitCube d, quadBenchmarkFirst u x := rfl

/-- Integrated objective `∫ x in (-1/2, 1/2), (1 / 2) * ‖u - x • 1_d‖ ^ 2` for the 1D-parameter
quadratic benchmark problem. -/
@[expose] def quadBenchmarkSecondObj {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), quadBenchmarkSecond u x

/-- Defining formula for `quadBenchmarkSecondObj`. -/
theorem quadBenchmarkSecondObj_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkSecondObj u = ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), quadBenchmarkSecond u x := rfl

/-- Evaluation of `quadBenchmarkSecondObj`. -/
@[simp]
theorem quadBenchmarkSecondObj_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkSecondObj u = ∫ x in Ioo (-(1 / 2 : ℝ)) (1 / 2), quadBenchmarkSecond u x := rfl

private theorem hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun u : E ↦ (1 / 2 : ℝ) * ‖u - c‖ ^ 2) (fun u : E ↦ u - c) := by
  refine ⟨zero_le_one, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hd0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (u - c)
    have hshift : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) u :=
      (hasFDerivAt_id u).sub_const c
    have hcomp := hd0.comp u hshift
    have hfun : ((fun z : E ↦ ‖z‖ ^ 2 / 2) ∘ fun z : E ↦ z - c) =
        fun z : E ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2 := by
      ext z; simp; ring
    rw [hfun] at hcomp
    simpa using hcomp
  · rw [one_mul, sub_sub_sub_cancel_right]

private theorem strongConvexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn univ (1 : ℝ) (fun u : E ↦ (1 / 2 : ℝ) * ‖u - c‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := E) 1).2
    (mem_univ (u - c)) (mem_univ (v - c)) ha hb hab
  have hlin : (a • u + b • v) - c = a • (u - c) + b • (v - c) := by
    calc
      (a • u + b • v) - c = (a • u + b • v) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (u - c) + b • (v - c) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hdiff : (u - c) - (v - c) = u - v := sub_sub_sub_cancel_right u v c
  dsimp only
  rw [hlin]
  rwa [hdiff] at hbase

/-- For every `x`, `u ↦ quadBenchmarkFirst u x` has `1`-Lipschitz gradient `u ↦ u - x`. -/
theorem hasLipschitzGrad_quadBenchmarkFirst {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1 (fun u ↦ quadBenchmarkFirst u x) (fun u ↦ u - x) :=
  hasLipschitzGrad_half_norm_sub_sq x

/-- For every `x`, `u ↦ quadBenchmarkFirst u x` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quadBenchmarkFirst {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn univ (1 : ℝ) (fun u ↦ quadBenchmarkFirst u x) :=
  strongConvexOn_half_norm_sub_sq x

/-- For every `x : ℝ`, `u ↦ quadBenchmarkSecond u x` has `1`-Lipschitz gradient
`u ↦ u - x • WithLp.toLp 2 (fun _ ↦ 1)`. -/
theorem hasLipschitzGrad_quadBenchmarkSecond {d : ℕ} (x : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun u ↦ quadBenchmarkSecond u x)
      (fun u ↦ u - x • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))) :=
  hasLipschitzGrad_half_norm_sub_sq _

/-- For every `x : ℝ`, `u ↦ quadBenchmarkSecond u x` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quadBenchmarkSecond {d : ℕ} (x : ℝ) :
    StrongConvexOn univ (1 : ℝ) (fun u : EuclideanSpace ℝ (Fin d) ↦ quadBenchmarkSecond u x) :=
  strongConvexOn_half_norm_sub_sq _

private theorem volume_symmUnitCube (d : ℕ) :
    volume (symmUnitCube d) = 1 := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' symmUnitCube d =
      univ.pi fun _ : Fin d ↦ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    ext x
    simp [symmUnitCube_def]
  have hmeas : NullMeasurableSet (symmUnitCube d) volume := by
    have heq : symmUnitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      ext x; simp [symmUnitCube_def]
    have hopen : IsOpen (symmUnitCube d) := by
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    exact hopen.measurableSet.nullMeasurableSet
  rw [← hmp.measure_preimage hmeas, hpre, volume_pi_pi]
  simp only [Real.volume_Ioo]
  norm_num

private theorem integral_inner_symmUnitCube {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x in symmUnitCube d, ⟪u, x⟫ = 0 := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      symmUnitCube d = symmUnitCube d := by
    ext x
    simp only [mem_preimage, mem_symmUnitCube_iff, PiLp.neg_apply, mem_Ioo]
    refine ⟨fun h i ↦ ⟨?_, ?_⟩, fun h i ↦ ⟨?_, ?_⟩⟩
    · linarith [(h i).2]
    · linarith [(h i).1]
    · linarith [(h i).2]
    · linarith [(h i).1]
  have hemb : MeasurableEmbedding (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hint_neg : ∫ x in symmUnitCube d, ⟪u, -x⟫ = ∫ x in symmUnitCube d, ⟪u, x⟫ := by
    calc
      ∫ x in symmUnitCube d, ⟪u, -x⟫
        = ∫ x in (Neg.neg ⁻¹' symmUnitCube d), ⟪u, -x⟫ := by rw [hpre]
      _ = ∫ x in symmUnitCube d, ⟪u, x⟫ :=
          hmp.setIntegral_preimage_emb hemb (fun x ↦ ⟪u, x⟫) (symmUnitCube d)
  have hlin : ∫ x in symmUnitCube d, ⟪u, -x⟫ = -(∫ x in symmUnitCube d, ⟪u, x⟫) := by
    simp only [inner_neg_right, integral_neg]
  linarith

/-- Exact decomposition
`quadBenchmarkFirstObj u = (1 / 2) * ‖u‖ ^ 2 + quadBenchmarkFirstObj 0`. -/
theorem quadBenchmarkFirstObj_eq_half_norm_sq_add {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkFirstObj u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + quadBenchmarkFirstObj (0 : EuclideanSpace ℝ (Fin d)) := by
  have hvol : volume (symmUnitCube d) = 1 := volume_symmUnitCube d
  have hfin : volume (symmUnitCube d) < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hsub_ball : symmUnitCube d ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) d := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ 1 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hi := hx i
      nlinarith [hi.1, hi.2]
    have hsq : ‖x‖ ^ 2 ≤ ((d : ℝ) ^ 2) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      calc
        ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) := by simp
        _ ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp
          · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
            nlinarith
    exact (sq_le_sq₀ (norm_nonneg x) (Nat.cast_nonneg d)).1 hsq
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) d) := isCompact_closedBall 0 d
  have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (symmUnitCube d) := integrableOn_const (hs := hfin.ne)
  have hint2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) (symmUnitCube d) :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫).continuousOn
      |>.integrableOn_compact hK).mono_set hsub_ball
  have hint3 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (symmUnitCube d) :=
    ((by fun_prop :
        Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2).continuousOn
      |>.integrableOn_compact hK).mono_set hsub_ball
  have hexp : ∀ x : EuclideanSpace ℝ (Fin d),
      quadBenchmarkFirst u x = ((1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪u, x⟫) + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    simp only [quadBenchmarkFirst_apply, norm_sub_sq_real]
    ring
  have hint12 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪u, x⟫)
      (volume.restrict (symmUnitCube d)) := hint1.integrable.sub hint2.integrable
  simp_rw [quadBenchmarkFirstObj_def, hexp]
  rw [integral_add hint12 hint3.integrable,
    integral_sub hint1.integrable hint2.integrable,
    setIntegral_const, Measure.real, hvol,
    ENNReal.toReal_one, one_smul, integral_inner_symmUnitCube u, sub_zero]
  simp [quadBenchmarkFirst_apply]

/-- Exact decomposition
`quadBenchmarkSecondObj u = (1 / 2) * ‖u‖ ^ 2 + quadBenchmarkSecondObj 0`. -/
theorem quadBenchmarkSecondObj_eq_half_norm_sq_add {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    quadBenchmarkSecondObj u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + quadBenchmarkSecondObj (0 : EuclideanSpace ℝ (Fin d)) := by
  set I : Set ℝ := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  set e₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hvol : volume I = 1 := by
    simp only [I, Real.volume_Ioo]
    norm_num
  have hfin : volume I < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  have hK : IsCompact (Icc (-(1 / 2 : ℝ)) (1 / 2)) := isCompact_Icc
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) I :=
    integrableOn_const (hs := hfin.ne)
  have hint2 : IntegrableOn (fun x : ℝ ↦ x * ⟪u, e₁⟫) I :=
    ((by fun_prop : Continuous fun x : ℝ ↦ x * ⟪u, e₁⟫).continuousOn
      |>.integrableOn_compact hK).mono_set Ioo_subset_Icc_self
  have hint3 : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x • e₁‖ ^ 2) I :=
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x • e₁‖ ^ 2).continuousOn
      |>.integrableOn_compact hK).mono_set Ioo_subset_Icc_self
  have hint_x : ∫ x in I, x = 0 := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      (LinearIsometryEquiv.neg ℝ).measurePreserving
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' I = I := by
      ext x
      simp only [I, mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hint_neg : ∫ x in I, -x = ∫ x in I, x := by
      calc
        ∫ x in I, -x = ∫ x in (Neg.neg ⁻¹' I), -x := by rw [hpre]
        _ = ∫ x in I, x := hmp.setIntegral_preimage_emb hemb (fun x : ℝ ↦ x) I
    rw [integral_neg] at hint_neg
    linarith
  have hexp : ∀ x : ℝ,
      quadBenchmarkSecond u x =
        ((1 / 2 : ℝ) * ‖u‖ ^ 2 - x * ⟪u, e₁⟫) + (1 / 2 : ℝ) * ‖x • e₁‖ ^ 2 := by
    intro x
    simp only [quadBenchmarkSecond_apply, norm_sub_sq_real, real_inner_smul_right]
    dsimp only [e₁]
    ring
  have hint12 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 - x * ⟪u, e₁⟫)
      (volume.restrict I) := hint1.integrable.sub hint2.integrable
  simp_rw [quadBenchmarkSecondObj_def, hexp]
  rw [integral_add hint12 hint3.integrable,
    integral_sub hint1.integrable hint2.integrable,
    setIntegral_const, Measure.real, hvol,
    ENNReal.toReal_one, one_smul, integral_mul_const, hint_x, zero_mul, sub_zero]
  simp [quadBenchmarkSecond_apply, I, e₁]

private theorem hasLipschitzGrad_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) (c : ℝ) :
    TauCeti.HasLipschitzGrad L (fun u ↦ f u + c) g :=
  ⟨h.nonneg, fun u ↦ (h.hasFDerivAt u).add_const c, h.lipschitz⟩

private theorem strongConvexOn_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℝ} {f : E → ℝ} (h : StrongConvexOn univ m f) (c : ℝ) :
    StrongConvexOn univ m (fun u ↦ f u + c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy := h.2 (mem_univ x) (mem_univ y) ha hb hab
  have h1 : a • (f x + c) + b • (f y + c) = (a • f x + b • f y) + c := by
    simp only [smul_eq_mul]
    calc
      a * (f x + c) + b * (f y + c) = (a * f x + b * f y) + (a + b) * c := by ring
      _ = (a * f x + b * f y) + c := by rw [hab, one_mul]
  dsimp only
  rw [h1]
  linarith

/-- The integrated objective `quadBenchmarkFirstObj` has `1`-Lipschitz gradient `id`. -/
theorem hasLipschitzGrad_quadBenchmarkFirstObj (d : ℕ) :
    TauCeti.HasLipschitzGrad 1 (quadBenchmarkFirstObj (d := d)) id := by
  have hfun : (quadBenchmarkFirstObj (d := d)) =
      fun u ↦ ‖u‖ ^ 2 / 2 + quadBenchmarkFirstObj (0 : EuclideanSpace ℝ (Fin d)) := by
    ext u
    rw [quadBenchmarkFirstObj_eq_half_norm_sq_add]
    ring
  rw [hfun]
  exact hasLipschitzGrad_add_const TauCeti.hasLipschitzGrad_half_norm_sq _

/-- The integrated objective `quadBenchmarkFirstObj` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quadBenchmarkFirstObj (d : ℕ) :
    StrongConvexOn univ (1 : ℝ) (quadBenchmarkFirstObj (d := d)) := by
  have hfun : (quadBenchmarkFirstObj (d := d)) =
      fun u ↦ 1 / 2 * ‖u‖ ^ 2 + quadBenchmarkFirstObj (0 : EuclideanSpace ℝ (Fin d)) := by
    ext u
    exact quadBenchmarkFirstObj_eq_half_norm_sq_add u
  rw [hfun]
  exact strongConvexOn_add_const (TauCeti.strongConvexOn_half_mul_norm_sq 1) _

/-- The integrated objective `quadBenchmarkSecondObj` has `1`-Lipschitz gradient `id`. -/
theorem hasLipschitzGrad_quadBenchmarkSecondObj (d : ℕ) :
    TauCeti.HasLipschitzGrad 1 (quadBenchmarkSecondObj (d := d)) id := by
  have hfun : (quadBenchmarkSecondObj (d := d)) =
      fun u ↦ ‖u‖ ^ 2 / 2 + quadBenchmarkSecondObj (0 : EuclideanSpace ℝ (Fin d)) := by
    ext u
    rw [quadBenchmarkSecondObj_eq_half_norm_sq_add]
    ring
  rw [hfun]
  exact hasLipschitzGrad_add_const TauCeti.hasLipschitzGrad_half_norm_sq _

/-- The integrated objective `quadBenchmarkSecondObj` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_quadBenchmarkSecondObj (d : ℕ) :
    StrongConvexOn univ (1 : ℝ) (quadBenchmarkSecondObj (d := d)) := by
  have hfun : (quadBenchmarkSecondObj (d := d)) =
      fun u ↦ 1 / 2 * ‖u‖ ^ 2 + quadBenchmarkSecondObj (0 : EuclideanSpace ℝ (Fin d)) := by
    ext u
    exact quadBenchmarkSecondObj_eq_half_norm_sq_add u
  rw [hfun]
  exact strongConvexOn_add_const (TauCeti.strongConvexOn_half_mul_norm_sq 1) _

/-- `0` is a global minimizer of `quadBenchmarkFirstObj` on `benchmarkDesignBox d`
(`[-5, 5]^d`). -/
theorem isMinOn_quadBenchmarkFirstObj_zero (d : ℕ) :
    IsMinOn (quadBenchmarkFirstObj (d := d)) (benchmarkDesignBox d) 0 := by
  rw [isMinOn_iff]
  intro u _
  rw [quadBenchmarkFirstObj_eq_half_norm_sq_add u]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer `0` of `quadBenchmarkFirstObj` on `benchmarkDesignBox d`. -/
theorem eq_zero_of_isMinOn_quadBenchmarkFirstObj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hle : quadBenchmarkFirstObj u ≤ quadBenchmarkFirstObj (0 : EuclideanSpace ℝ (Fin d))) :
    u = 0 := by
  rw [quadBenchmarkFirstObj_eq_half_norm_sq_add] at hle
  have hsq : ‖u‖ ^ 2 ≤ 0 := by linarith
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg u])

/-- `0` is a global minimizer of `quadBenchmarkSecondObj` on `benchmarkDesignBox d`
(`[-5, 5]^d`). -/
theorem isMinOn_quadBenchmarkSecondObj_zero (d : ℕ) :
    IsMinOn (quadBenchmarkSecondObj (d := d)) (benchmarkDesignBox d) 0 := by
  rw [isMinOn_iff]
  intro u _
  rw [quadBenchmarkSecondObj_eq_half_norm_sq_add u]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer `0` of `quadBenchmarkSecondObj` on `benchmarkDesignBox d`. -/
theorem eq_zero_of_isMinOn_quadBenchmarkSecondObj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hle : quadBenchmarkSecondObj u ≤ quadBenchmarkSecondObj (0 : EuclideanSpace ℝ (Fin d))) :
    u = 0 := by
  rw [quadBenchmarkSecondObj_eq_half_norm_sq_add] at hle
  have hsq : ‖u‖ ^ 2 ≤ 0 := by linarith
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg u])

end Papers.arxiv_2303_12477
