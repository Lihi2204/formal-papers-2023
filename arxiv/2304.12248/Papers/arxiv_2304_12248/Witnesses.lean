module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import Papers.arxiv_2304_12248.MainTheorem
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi

/-!
# Benchmark Hyperparameter Schedules and Two-Dimensional Joint Witness for MAC

This module formalizes the concrete benchmark hyperparameter schedules and constructs an explicit,
non-degenerate two-dimensional (`d = 2`) optimization instance and probability space jointly
inhabiting all hypotheses of the Mean And Covariance (MAC) convergence theory (`arXiv:2304.12248v1`)
under standard Lean axioms.

## Main declarations

- `benchmarkAlpha`, `benchmarkAlpha_zero`, `benchmarkAlpha_succ`, `two_mul_benchmarkAlpha`,
  `benchmarkAlpha_closed_form`, `strictMono_benchmarkAlpha`, `tendsto_benchmarkAlpha_atTop`,
  `benchmarkAlpha_zero_ne_zero`: quadratic cumulative sample-size schedule `α₀ = 1`,
  `αₙ = α_{n-1} + n * N` and its closed-form and asymptotic properties.
- `benchmarkGamma`, `benchmarkGamma_zero`, `benchmarkGamma_succ`, `benchmarkGamma_eq_pow`,
  `benchmarkGamma_pos`, `strictMono_benchmarkGamma`, `tendsto_benchmarkGamma_atTop`,
  `benchmarkAlpha_four_le_mul_pow`, `benchmark_alpha_le_exp_gamma`: geometric inverse-temperature
  schedule `γₙ = 2.8 ^ n * γ₀` and sub-exponential dominance bounds for `(N, γ₀) = (4, 1 / 1000)`.
- `isMACSchedule_add`, `exists_rate_isMACSchedule_add`: canonical additive `IsMACSchedule`
  instantiation `(m, M) ↦ m + M` and its sub-exponential rate bound.
- `witnessDomain`, `witnessU0Vec`, `witnessU0Mat`, `witnessMeasure`, `witnessXBar`, `witnessXStar`,
  `witnessObjective`, `witnessSampleMeasure`, `witnessCoord`, `witnessFreshCoord`,
  `witness_joint_hypotheses`: non-centered (`u₀ ≠ 0`, `xBar ≠ 0`), anisotropic (`U₀` diagonal with
  distinct eigenvalues `1` and `1 / 2`), quartic-plus-quadratic two-dimensional witness verifying
  every geometric, analytic, schedule, and probabilistic hypothesis simultaneously.

## Source correspondence

- Section 2.1, Section 2.2 (Theorem `\ref{thm:convbounded}`,
  Eq. `\ref{eq:finsupprt}`), and Section 3.1 (`\label{subsec:setup}`, benchmark hyperparameter
  update rules) of `arXiv:2304.12248v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

/-! ### Benchmark hyperparameter schedules -/

section BenchmarkSchedules

/-- Recursive benchmark sample-size schedule initialized at `1` and incremented at step `n + 1`
by `(n + 1) * N`. -/
def benchmarkAlpha (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => benchmarkAlpha N n + (n + 1) * N

/-- Initial value of `benchmarkAlpha`. -/
@[simp, grind =]
lemma benchmarkAlpha_zero (N : ℕ) : benchmarkAlpha N 0 = 1 := by rfl

/-- One-step recurrence of `benchmarkAlpha`. -/
@[simp, grind =]
lemma benchmarkAlpha_succ (N n : ℕ) :
    benchmarkAlpha N (n + 1) = benchmarkAlpha N n + (n + 1) * N := by rfl

/-- The benchmark initialization `benchmarkAlpha N 0 = 1` is nonzero, contrasting with the zero
initial sample-count condition `α 0 0 = 0` of `IsMACSchedule`. -/
theorem benchmarkAlpha_zero_ne_zero (N : ℕ) : benchmarkAlpha N 0 ≠ 0 := by simp

private lemma two_mul_nat_choose_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hstep : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [hstep, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.mul_add, ih]; ring

/-- Exact doubled closed-form identity `2 * benchmarkAlpha N n = 2 + N * n * (n + 1)`. -/
theorem two_mul_benchmarkAlpha (N n : ℕ) :
    2 * benchmarkAlpha N n = 2 + N * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      calc
        2 * benchmarkAlpha N (k + 1)
          = 2 * benchmarkAlpha N k + 2 * ((k + 1) * N) := by rw [benchmarkAlpha_succ, Nat.mul_add]
        _ = (2 + N * k * (k + 1)) + 2 * ((k + 1) * N) := by rw [ih]
        _ = 2 + N * (k + 1) * (k + 1 + 1) := by ring

/-- Exact closed-form expression `benchmarkAlpha N n = 1 + N * (n * (n + 1) / 2)`. -/
theorem benchmarkAlpha_closed_form (N n : ℕ) :
    benchmarkAlpha N n = 1 + N * (n * (n + 1) / 2) := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  calc
    2 * benchmarkAlpha N n = 2 + N * n * (n + 1) := two_mul_benchmarkAlpha N n
    _ = 2 + N * (2 * (n * (n + 1) / 2)) := by rw [two_mul_nat_choose_two, Nat.mul_assoc]
    _ = 2 * (1 + N * (n * (n + 1) / 2)) := by ring

/-- Every iterate of `benchmarkAlpha N` is strictly positive. -/
theorem benchmarkAlpha_pos (N n : ℕ) : 0 < benchmarkAlpha N n := by
  have h := two_mul_benchmarkAlpha N n; omega

/-- `benchmarkAlpha N` is non-decreasing for every `N : ℕ`. -/
theorem monotone_benchmarkAlpha (N : ℕ) : Monotone (benchmarkAlpha N) :=
  monotone_nat_of_le_succ fun n ↦ by simp

/-- For `0 < N`, `benchmarkAlpha N` is strictly increasing. -/
theorem strictMono_benchmarkAlpha {N : ℕ} (hN : 0 < N) : StrictMono (benchmarkAlpha N) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [benchmarkAlpha_succ]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos n) hN)

/-- For `0 < N`, `benchmarkAlpha N` diverges to `+∞`. -/
theorem tendsto_benchmarkAlpha_atTop {N : ℕ} (hN : 0 < N) :
    Tendsto (benchmarkAlpha N) atTop atTop :=
  (strictMono_benchmarkAlpha hN).tendsto_atTop

/-- Recursive benchmark inverse-temperature schedule initialized at `γ₀` and multiplied by
`28 / 10` (`2.8`) at each step. -/
noncomputable def benchmarkGamma (γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | n + 1 => (28 / 10 : ℝ) * benchmarkGamma γ₀ n

/-- Initial value of `benchmarkGamma`. -/
@[simp, grind =]
lemma benchmarkGamma_zero (γ₀ : ℝ) : benchmarkGamma γ₀ 0 = γ₀ := by rfl

/-- One-step recurrence of `benchmarkGamma`. -/
@[simp, grind =]
lemma benchmarkGamma_succ (γ₀ : ℝ) (n : ℕ) :
    benchmarkGamma γ₀ (n + 1) = (28 / 10 : ℝ) * benchmarkGamma γ₀ n := by rfl

/-- Closed-form geometric formula `benchmarkGamma γ₀ n = γ₀ * (28 / 10) ^ n`. -/
theorem benchmarkGamma_eq_pow (γ₀ : ℝ) (n : ℕ) :
    benchmarkGamma γ₀ n = γ₀ * (28 / 10 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [benchmarkGamma_succ, ih]; ring

/-- For `0 < γ₀`, every iterate `benchmarkGamma γ₀ n` is strictly positive. -/
theorem benchmarkGamma_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (n : ℕ) : 0 < benchmarkGamma γ₀ n := by
  rw [benchmarkGamma_eq_pow]; positivity

/-- For `0 < γ₀`, `benchmarkGamma γ₀` is strictly increasing. -/
theorem strictMono_benchmarkGamma {γ₀ : ℝ} (hγ₀ : 0 < γ₀) : StrictMono (benchmarkGamma γ₀) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [benchmarkGamma_succ]; linarith [benchmarkGamma_pos hγ₀ n]

/-- For `0 < γ₀`, `benchmarkGamma γ₀` diverges to `+∞`. -/
theorem tendsto_benchmarkGamma_atTop {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    Tendsto (benchmarkGamma γ₀) atTop atTop := by
  rw [funext (benchmarkGamma_eq_pow γ₀)]
  exact Tendsto.const_mul_atTop hγ₀ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private lemma benchmarkAlpha_four_linear_aux (n : ℕ) :
    (benchmarkAlpha 4 n : ℝ) + 4 * (n : ℝ) + 4 ≤ 5 * (28 / 10 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      have hpos : (1 : ℝ) ≤ (benchmarkAlpha 4 k : ℝ) := by exact_mod_cast benchmarkAlpha_pos 4 k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [benchmarkAlpha_succ]; push_cast
      calc
        (benchmarkAlpha 4 k : ℝ) + ((k : ℝ) + 1) * 4 + 4 * ((k : ℝ) + 1) + 4
          ≤ (28 / 10 : ℝ) * ((benchmarkAlpha 4 k : ℝ) + 4 * (k : ℝ) + 4) := by linarith
        _ ≤ (28 / 10 : ℝ) * (5 * (28 / 10 : ℝ) ^ k) := by linarith
        _ = 5 * (28 / 10 : ℝ) ^ (k + 1) := by ring

/-- Quadratic benchmark sample size `benchmarkAlpha 4 n` is bounded above by `5 * (28 / 10) ^ n`
for all `n : ℕ`. -/
theorem benchmarkAlpha_four_le_mul_pow (n : ℕ) :
    (benchmarkAlpha 4 n : ℝ) ≤ 5 * (28 / 10 : ℝ) ^ n := by
  linarith [benchmarkAlpha_four_linear_aux n, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

/-- Explicit sub-exponential growth bound comparing `benchmarkAlpha 4` and
`Real.exp ∘ benchmarkGamma (1 / 1000)`: `(benchmarkAlpha 4 n : ℝ) ≤ 5000 * exp (γₙ)`. -/
theorem benchmarkAlpha_four_le_mul_exp_gamma (n : ℕ) :
    (benchmarkAlpha 4 n : ℝ) ≤ 5000 * Real.exp (benchmarkGamma (1 / 1000) n) := by
  have hpow := benchmarkAlpha_four_le_mul_pow n
  have hexp := Real.add_one_le_exp (benchmarkGamma (1 / 1000) n)
  rw [benchmarkGamma_eq_pow] at hexp ⊢; linarith

/-- Polynomial-vs-exponential dominance for the benchmark parameters `N = 4` and `γ₀ = 1 / 1000`. -/
theorem benchmark_alpha_le_exp_gamma :
    ∃ C > 0, ∀ n : ℕ, (benchmarkAlpha 4 n : ℝ) ≤
      C * Real.exp (benchmarkGamma (1 / 1000) n) :=
  ⟨5000, by norm_num, benchmarkAlpha_four_le_mul_exp_gamma⟩

end BenchmarkSchedules

/-! ### Canonical additive MAC schedule and sub-exponential rate -/

section AdditiveSchedule

/-- The additive double sequence `(m, M) ↦ m + M` paired with `β = id` forms a valid
`IsMACSchedule`. -/
theorem isMACSchedule_add :
    IsMACSchedule (fun m M : ℕ ↦ m + M) (fun m M : ℕ ↦ m + M) id :=
  ⟨isMACDoubleSeq_add, isMACDoubleSeq_add, rfl, monotone_id, rfl⟩

/-- The canonical additive schedule `(m, M) ↦ m + M` with `β = id` satisfies `IsMACSchedule`,
strictly positive step-1 values, and the sub-exponential rate bound with `C = 1`, `M = 1`. -/
theorem exists_rate_isMACSchedule_add :
    IsMACSchedule (fun m M : ℕ ↦ m + M) (fun m M : ℕ ↦ m + M) id ∧
      0 < (fun m M : ℕ ↦ m + M) 1 (id 1) ∧
      ∀ n : ℕ, ((n + n : ℕ) : ℝ) ≤ 1 * Real.exp (1 * ((n + n : ℕ) : ℝ)) := by
  refine ⟨isMACSchedule_add, by decide, fun n ↦ ?_⟩
  rw [one_mul, one_mul]; linarith [Real.add_one_le_exp ((n + n : ℕ) : ℝ)]

private lemma exists_subexp_rate_add :
    ∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
      (((fun m K : ℕ ↦ m + K) n (id n) : ℕ) : ℝ) ≤
        C * Real.exp (M * (((fun m K : ℕ ↦ m + K) n (id n) : ℕ) : ℝ)) :=
  ⟨1, zero_lt_one, 1, zero_le_one, exists_rate_isMACSchedule_add.2.2⟩

end AdditiveSchedule

/-! ### Non-degenerate two-dimensional intended-domain joint witness -/

section TwoDimWitness

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_le_of_norm_sq_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) (hsq : ‖x‖ ^ 2 ≤ r ^ 2) : ‖x‖ ≤ r := by nlinarith [norm_nonneg x]

/-- Compact convex two-dimensional witness optimization domain `Metric.closedBall 0 2`. -/
noncomputable def witnessDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2

/-- Definitional expansion of `witnessDomain`. -/
lemma witnessDomain_def :
    witnessDomain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by rfl

/-- Membership characterization of `witnessDomain`. -/
@[simp, grind =]
lemma mem_witnessDomain_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ witnessDomain ↔ ‖x‖ ≤ 2 := by
  rw [witnessDomain_def, Metric.mem_closedBall, dist_zero_right]

/-- `witnessDomain` is compact. -/
theorem isCompact_witnessDomain : IsCompact witnessDomain := by
  rw [witnessDomain_def]; exact isCompact_closedBall 0 2

/-- `witnessDomain` is convex. -/
theorem convex_witnessDomain : Convex ℝ witnessDomain := by
  rw [witnessDomain_def]; exact convex_closedBall 0 2

/-- The topological interior of `witnessDomain` is the open ball `Metric.ball 0 2`. -/
theorem interior_witnessDomain :
    interior witnessDomain = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [witnessDomain_def]; exact interior_closedBall 0 (by norm_num)

/-- Non-centered initial iterate `u₀ = (1 / 5, -1 / 5)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessU0Vec : EuclideanSpace ℝ (Fin 2) :=
  (1 / 5 : ℝ) • PiLp.single 2 (0 : Fin 2) (1 : ℝ) -
    (1 / 5 : ℝ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `witnessU0Vec`. -/
lemma witnessU0Vec_def :
    witnessU0Vec = (1 / 5 : ℝ) • PiLp.single 2 (0 : Fin 2) (1 : ℝ) -
      (1 / 5 : ℝ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ) := by rfl

private lemma witnessU0Vec_apply_zero : witnessU0Vec 0 = 1 / 5 := by rw [witnessU0Vec_def]; simp
private lemma witnessU0Vec_apply_one : witnessU0Vec 1 = -(1 / 5) := by rw [witnessU0Vec_def]; simp
private lemma norm_sq_witnessU0Vec : ‖witnessU0Vec‖ ^ 2 = 2 / 25 := by
  rw [norm_sq_fin_two, witnessU0Vec_apply_zero, witnessU0Vec_apply_one]; norm_num

/-- `witnessU0Vec` is nonzero. -/
theorem witnessU0Vec_ne_zero : witnessU0Vec ≠ 0 := by
  intro h; have h0 : witnessU0Vec 0 = 0 := by simp [h]
  rw [witnessU0Vec_apply_zero] at h0; norm_num at h0

/-- `witnessU0Vec` belongs to `witnessDomain`. -/
theorem witnessU0Vec_mem_witnessDomain : witnessU0Vec ∈ witnessDomain := by
  rw [mem_witnessDomain_iff]; refine norm_le_of_norm_sq_le (by norm_num) ?_
  rw [norm_sq_witnessU0Vec]; norm_num

/-- Anisotropic diagonal positive-definite initial scaling matrix `diag(1, 1 / 2)`. -/
noncomputable def witnessU0Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]

/-- Definitional expansion of `witnessU0Mat`. -/
lemma witnessU0Mat_def : witnessU0Mat = Matrix.diagonal ![1, 1 / 2] := by rfl

/-- `witnessU0Mat` is positive definite. -/
theorem posDef_witnessU0Mat : witnessU0Mat.PosDef := by
  rw [witnessU0Mat_def, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- `witnessU0Mat` is genuinely anisotropic (not a scalar multiple of the identity matrix). -/
theorem witnessU0Mat_ne_smul_one (c : ℝ) :
    witnessU0Mat ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have h11 := congr_fun (congr_fun h 1) 1
  rw [witnessU0Mat_def] at h00 h11
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    at h00 h11
  linarith

private lemma toEuclideanCLM_witnessU0Mat_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x 0 = x 0 := by
  rw [witnessU0Mat_def, Matrix.toEuclideanCLM_apply_apply]; simp [Matrix.diagonal]

private lemma toEuclideanCLM_witnessU0Mat_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x 1 = (1 / 2) * x 1 := by
  rw [witnessU0Mat_def, Matrix.toEuclideanCLM_apply_apply]; simp [Matrix.diagonal]

/-- Linear map `Matrix.toEuclideanCLM witnessU0Mat` is injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem toEuclideanCLM_witnessU0Mat_injective :
    Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat) := by
  intro x y hxy
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxy
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxy
  simp only [toEuclideanCLM_witnessU0Mat_apply_zero, toEuclideanCLM_witnessU0Mat_apply_one]
    at h0 h1
  ext i; fin_cases i
  · exact h0
  · dsimp; linarith

private lemma norm_toEuclideanCLM_witnessU0Mat_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x‖ ≤ ‖x‖ := by
  refine norm_le_of_norm_sq_le (norm_nonneg x) ?_
  rw [norm_sq_fin_two, norm_sq_fin_two, toEuclideanCLM_witnessU0Mat_apply_zero,
    toEuclideanCLM_witnessU0Mat_apply_one]
  nlinarith [sq_nonneg (x 1)]

/-- Canonical two-dimensional ambient uniform measure on `Metric.ball 0 (1 / 3)`. -/
noncomputable def witnessMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  uniformOnBallMeasure 2 (1 / 3)

/-- Definitional expansion of `witnessMeasure`. -/
lemma witnessMeasure_def : witnessMeasure = uniformOnBallMeasure 2 (1 / 3) := by rfl

/-- `witnessMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]; exact isProbabilityMeasure_uniformOnBallMeasure 2 (by norm_num)

local instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure :=
  isProbabilityMeasure_witnessMeasure

/-- `witnessMeasure` satisfies `IsMACAmbientMeasure witnessMeasure (1 / 9)`, with
`0 < (1 / 9 : ℝ)` and `(1 / 9 : ℝ) < 1 / 4`. -/
theorem isMACAmbientMeasure_witnessMeasure : IsMACAmbientMeasure witnessMeasure (1 / 9) := by
  rw [witnessMeasure_def, show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num]
  exact isMACAmbientMeasure_uniformOnBallMeasure 2 (by norm_num)

/-- Topological support of `witnessMeasure` equals `Metric.closedBall 0 (1 / 3)`. -/
theorem support_witnessMeasure :
    witnessMeasure.support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 3) := by
  rw [witnessMeasure_def]; exact support_uniformOnBallMeasure 2 (by norm_num)

/-- Non-centered reference point `xBar = (1 / 6, 1 / 6)` in the support of `witnessMeasure`. -/
noncomputable def witnessXBar : EuclideanSpace ℝ (Fin 2) :=
  (1 / 6 : ℝ) • PiLp.single 2 (0 : Fin 2) (1 : ℝ) +
    (1 / 6 : ℝ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `witnessXBar`. -/
lemma witnessXBar_def :
    witnessXBar = (1 / 6 : ℝ) • PiLp.single 2 (0 : Fin 2) (1 : ℝ) +
      (1 / 6 : ℝ) • PiLp.single 2 (1 : Fin 2) (1 : ℝ) := by rfl

private lemma witnessXBar_apply_zero : witnessXBar 0 = 1 / 6 := by rw [witnessXBar_def]; simp
private lemma witnessXBar_apply_one : witnessXBar 1 = 1 / 6 := by rw [witnessXBar_def]; simp
private lemma norm_sq_witnessXBar : ‖witnessXBar‖ ^ 2 = 1 / 18 := by
  rw [norm_sq_fin_two, witnessXBar_apply_zero, witnessXBar_apply_one]; norm_num

/-- `witnessXBar` is nonzero. -/
theorem witnessXBar_ne_zero : witnessXBar ≠ 0 := by
  intro h; have h0 : witnessXBar 0 = 0 := by simp [h]
  rw [witnessXBar_apply_zero] at h0; norm_num at h0

/-- `witnessXBar` belongs to `macBall 2 (1 / 9)`. -/
theorem witnessXBar_mem_macBall : witnessXBar ∈ macBall 2 (1 / 9) := by
  rw [mem_macBall_iff, norm_sq_witnessXBar]; norm_num

/-- `witnessXBar` belongs to the topological support of `witnessMeasure`. -/
theorem witnessXBar_mem_support : witnessXBar ∈ witnessMeasure.support := by
  rw [support_witnessMeasure, Metric.mem_closedBall, dist_zero_right]
  refine norm_le_of_norm_sq_le (by norm_num) ?_; rw [norm_sq_witnessXBar]; norm_num

/-- Target global minimizer `x* = witnessU0Vec + witnessU0Mat witnessXBar = (11 / 30, -7 / 60)`. -/
noncomputable def witnessXStar : EuclideanSpace ℝ (Fin 2) :=
  witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat witnessXBar

/-- Definitional expansion of `witnessXStar`. -/
lemma witnessXStar_def :
    witnessXStar = witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat witnessXBar := by
  rfl

private lemma norm_affine_witness_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ macBall 2 (1 / 9)) :
    ‖witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x‖ ≤ 5 / 6 := by
  have hx_norm : ‖x‖ ≤ 1 / 3 :=
    norm_le_of_norm_sq_le (by norm_num) (by linarith [mem_macBall_iff.mp hx])
  have hu_norm : ‖witnessU0Vec‖ ≤ 1 / 2 :=
    norm_le_of_norm_sq_le (by norm_num) (by rw [norm_sq_witnessU0Vec]; norm_num)
  have hU_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x‖ ≤ 1 / 3 :=
    (norm_toEuclideanCLM_witnessU0Mat_le x).trans hx_norm
  linarith [norm_add_le witnessU0Vec (Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x)]

/-- The affine image of `macBall 2 (1 / 9)` under `x ↦ witnessU0Vec + witnessU0Mat x` is
contained in `witnessDomain`. -/
theorem witnessImage_subset_witnessDomain :
    (fun x ↦ witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x) ''
      macBall 2 (1 / 9) ⊆ witnessDomain := by
  rintro y ⟨x, hx, rfl⟩; rw [mem_witnessDomain_iff]; linarith [norm_affine_witness_le hx]

/-- `witnessXStar` lies strictly inside `interior witnessDomain`. -/
theorem witnessXStar_mem_interior_witnessDomain : witnessXStar ∈ interior witnessDomain := by
  rw [interior_witnessDomain, Metric.mem_ball, dist_zero_right, witnessXStar_def]
  linarith [norm_affine_witness_le witnessXBar_mem_macBall]

/-- `witnessXStar` belongs to `witnessDomain`. -/
theorem witnessXStar_mem_witnessDomain : witnessXStar ∈ witnessDomain :=
  interior_subset witnessXStar_mem_interior_witnessDomain

/-- For the witness parameters, `macRestrictedSet` coincides with `macBall 2 (1 / 9)`. -/
theorem macRestrictedSet_witness :
    macRestrictedSet witnessDomain witnessU0Vec witnessU0Mat (1 / 9) = macBall 2 (1 / 9) := by
  ext x; rw [mem_macRestrictedSet_iff, mem_macBall_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, witnessImage_subset_witnessDomain ⟨x, hx, rfl⟩⟩⟩

/-- Smooth non-quadratic quartic-plus-quadratic coercive objective function minimized uniquely at
`witnessXStar`. -/
noncomputable def witnessObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - witnessXStar‖ ^ 2 + (1 / 10 : ℝ) * ‖x - witnessXStar‖ ^ 4

/-- Definitional expansion of `witnessObjective`. -/
lemma witnessObjective_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessObjective x = ‖x - witnessXStar‖ ^ 2 + (1 / 10 : ℝ) * ‖x - witnessXStar‖ ^ 4 := by
  rfl

/-- `witnessObjective` vanishes at `witnessXStar`. -/
@[simp, grind =]
lemma witnessObjective_self : witnessObjective witnessXStar = 0 := by
  rw [witnessObjective_def]; simp

/-- `witnessObjective` is everywhere nonnegative. -/
theorem witnessObjective_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ witnessObjective x := by
  rw [witnessObjective_def]; positivity

/-- `witnessObjective x = 0` holds if and only if `x = witnessXStar`. -/
theorem witnessObjective_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    witnessObjective x = 0 ↔ x = witnessXStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ witnessObjective_self⟩
  rw [witnessObjective_def] at h
  have hsq : ‖x - witnessXStar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖x - witnessXStar‖, pow_nonneg (norm_nonneg (x - witnessXStar)) 4]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- `witnessObjective` is continuous on the entire space `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_witnessObjective : Continuous witnessObjective := by
  rw [funext witnessObjective_def]; fun_prop

/-- `witnessObjective` is continuous on `witnessDomain`. -/
theorem continuousOn_witnessObjective : ContinuousOn witnessObjective witnessDomain :=
  continuous_witnessObjective.continuousOn

/-- The global minimizer set of `witnessObjective` on `witnessDomain` is `{witnessXStar}`. -/
theorem macGlobalMins_witnessDomain :
    macGlobalMins witnessDomain witnessObjective = {witnessXStar} := by
  ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle : witnessObjective x ≤ 0 := by
      simpa only [witnessObjective_self] using hmin witnessXStar witnessXStar_mem_witnessDomain
    exact witnessObjective_eq_zero_iff.mp (le_antisymm hle (witnessObjective_nonneg x))
  · subst h; refine ⟨witnessXStar_mem_witnessDomain, fun y _ ↦ ?_⟩
    rw [witnessObjective_self]; exact witnessObjective_nonneg y

/-- The global minimizer set of `x ↦ witnessObjective (witnessU0Vec + witnessU0Mat x)` over
`macRestrictedSet witnessDomain witnessU0Vec witnessU0Mat (1 / 9)` is `{witnessXBar}`. -/
theorem macGlobalMins_witnessRestrictedSet :
    macGlobalMins (macRestrictedSet witnessDomain witnessU0Vec witnessU0Mat (1 / 9))
      (fun x ↦ witnessObjective (witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x)) =
      {witnessXBar} := by
  have hxBar_mem :
      witnessXBar ∈ macRestrictedSet witnessDomain witnessU0Vec witnessU0Mat (1 / 9) := by
    rw [macRestrictedSet_witness]; exact witnessXBar_mem_macBall
  ext x; rw [mem_macGlobalMins_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle :
        witnessObjective (witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x) ≤ 0 := by
      simpa only [← witnessXStar_def, witnessObjective_self] using hmin witnessXBar hxBar_mem
    have hstar := witnessObjective_eq_zero_iff.mp (le_antisymm hle (witnessObjective_nonneg _))
    rw [witnessXStar_def] at hstar
    exact toEuclideanCLM_witnessU0Mat_injective (add_left_cancel hstar)
  · subst h; refine ⟨hxBar_mem, fun y _ ↦ ?_⟩
    rw [← witnessXStar_def, witnessObjective_self]; exact witnessObjective_nonneg _

/-- Countable infinite-product probability measure `Measure.infinitePi (fun _ : ℕ ↦ witnessMeasure)`
on `ℕ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessSampleMeasure : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
  Measure.infinitePi (fun _ : ℕ ↦ witnessMeasure)

/-- Definitional expansion of `witnessSampleMeasure`. -/
lemma witnessSampleMeasure_def :
    witnessSampleMeasure = Measure.infinitePi (fun _ : ℕ ↦ witnessMeasure) := by rfl

/-- Coordinate projection `ξ i ω = ω i` on the canonical witness sample space. -/
def witnessCoord (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ω i

/-- Definitional evaluation of `witnessCoord`. -/
@[simp, grind =]
lemma witnessCoord_apply (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) :
    witnessCoord i ω = ω i := by rfl

/-- Fresh-batch doubly indexed coordinate variables `ξ n i ω = ω (Nat.pair n i)` on the witness
sample space. -/
def witnessFreshCoord (n i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ω (Nat.pair n i)

/-- Definitional evaluation of `witnessFreshCoord`. -/
@[simp, grind =]
lemma witnessFreshCoord_apply (n i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 2)) :
    witnessFreshCoord n i ω = ω (Nat.pair n i) := by rfl

/-- `witnessSampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessSampleMeasure :
    IsProbabilityMeasure witnessSampleMeasure := by
  rw [witnessSampleMeasure_def]; infer_instance

/-- The coordinate variables `witnessCoord` are mutually independent under
`witnessSampleMeasure`. -/
theorem iIndepFun_witnessCoord : iIndepFun witnessCoord witnessSampleMeasure := by
  rw [witnessSampleMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessMeasure) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- Every coordinate `witnessCoord i` has law `witnessMeasure` under `witnessSampleMeasure`. -/
theorem hasLaw_witnessCoord (i : ℕ) :
    HasLaw (witnessCoord i) witnessMeasure witnessSampleMeasure := by
  rw [witnessSampleMeasure_def]
  exact ⟨(measurable_pi_apply i).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ witnessMeasure) i⟩

/-- The doubly indexed variables `witnessFreshCoord` are jointly mutually independent across all
`(n, i) : ℕ × ℕ` under `witnessSampleMeasure`. -/
theorem iIndepFun_witnessFreshCoord :
    iIndepFun (fun q : ℕ × ℕ ↦ witnessFreshCoord q.1 q.2) witnessSampleMeasure := by
  refine iIndepFun_witnessCoord.precomp fun ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h ↦ ?_
  simpa only [Nat.unpair_pair] using congr_arg Nat.unpair h

/-- Every fresh-batch variable `witnessFreshCoord n i` has law `witnessMeasure` under
`witnessSampleMeasure`. -/
theorem hasLaw_witnessFreshCoord (n i : ℕ) :
    HasLaw (witnessFreshCoord n i) witnessMeasure witnessSampleMeasure :=
  hasLaw_witnessCoord (Nat.pair n i)

/-- Joint intended-domain non-vacuity theorem: the concrete non-centered, anisotropic,
non-quadratic two-dimensional tuple `(witnessDomain, witnessObjective, witnessU0Vec, witnessU0Mat,
witnessMeasure, 1 / 9, witnessXBar, witnessSampleMeasure, witnessCoord)` simultaneously satisfies
all geometric, analytic, schedule, and probabilistic hypotheses of the cumulative and fresh-batch
MAC convergence theorems. -/
theorem witness_joint_hypotheses :
    witnessU0Vec ≠ 0 ∧ witnessXBar ≠ 0 ∧
      (∀ c : ℝ, witnessU0Mat ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsCompact witnessDomain ∧ Convex ℝ witnessDomain ∧
      ContinuousOn witnessObjective witnessDomain ∧ witnessU0Vec ∈ witnessDomain ∧
      witnessU0Mat.PosDef ∧ (0 : ℝ) < 1 / 9 ∧ (1 / 9 : ℝ) < 1 / 4 ∧
      IsMACAmbientMeasure witnessMeasure (1 / 9) ∧
      ((fun x ↦ witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x) ''
        macBall 2 (1 / 9) ⊆ witnessDomain) ∧
      witnessXBar ∈ witnessMeasure.support ∧
      witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat witnessXBar ∈
        interior witnessDomain ∧
      macGlobalMins witnessDomain witnessObjective =
        {witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat witnessXBar} ∧
      macGlobalMins (macRestrictedSet witnessDomain witnessU0Vec witnessU0Mat (1 / 9))
        (fun x ↦
          witnessObjective (witnessU0Vec + Matrix.toEuclideanCLM (𝕜 := ℝ) witnessU0Mat x)) =
        {witnessXBar} ∧
      IsMACSchedule (fun m M : ℕ ↦ m + M) (fun m M : ℕ ↦ m + M) id ∧
      0 < (fun m M : ℕ ↦ m + M) 1 (id 1) ∧
      (∃ C > 0, ∃ M ≥ 0, ∀ n : ℕ,
        (((fun m K : ℕ ↦ m + K) n (id n) : ℕ) : ℝ) ≤
          C * Real.exp (M * (((fun m K : ℕ ↦ m + K) n (id n) : ℕ) : ℝ))) ∧
      IsProbabilityMeasure witnessSampleMeasure ∧
      iIndepFun witnessCoord witnessSampleMeasure ∧
      (∀ i : ℕ, HasLaw (witnessCoord i) witnessMeasure witnessSampleMeasure) :=
  ⟨witnessU0Vec_ne_zero, witnessXBar_ne_zero, witnessU0Mat_ne_smul_one, isCompact_witnessDomain,
    convex_witnessDomain, continuousOn_witnessObjective, witnessU0Vec_mem_witnessDomain,
    posDef_witnessU0Mat, by norm_num, by norm_num, isMACAmbientMeasure_witnessMeasure,
    witnessImage_subset_witnessDomain, witnessXBar_mem_support,
    by simpa only [← witnessXStar_def] using witnessXStar_mem_interior_witnessDomain,
    by simpa only [← witnessXStar_def] using macGlobalMins_witnessDomain,
    macGlobalMins_witnessRestrictedSet, isMACSchedule_add, by decide, exists_subexp_rate_add,
    isProbabilityMeasure_witnessSampleMeasure, iIndepFun_witnessCoord, hasLaw_witnessCoord⟩

/-- Direct instantiation of `ae_tendsto_mac_cumulative` on the two-dimensional non-degenerate
witness `(witnessDomain, witnessObjective, witnessU0Vec, witnessU0Mat, witnessMeasure, witnessXBar,
witnessSampleMeasure, witnessCoord)` with additive schedule `(m, M) ↦ m + M`. -/
theorem ae_tendsto_witness_cumulative :
    ∀ᵐ ω ∂witnessSampleMeasure,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMean witnessObjective
            (macAlpha (fun m M ↦ m + M) id p.2.1)
            (macGamma (fun m M ↦ m + M) id p.2.2)
            witnessU0Vec witnessU0Mat (fun i ↦ witnessCoord i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 witnessXStar) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrt witnessObjective
            (macAlpha (fun m M ↦ m + M) id p.2.1)
            (macGamma (fun m M ↦ m + M) id p.2.2)
            witnessU0Vec witnessU0Mat (fun i ↦ witnessCoord i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  have : IsProbabilityMeasure witnessSampleMeasure := isProbabilityMeasure_witnessSampleMeasure
  have h := ae_tendsto_mac_cumulative isCompact_witnessDomain convex_witnessDomain
    continuousOn_witnessObjective isMACAmbientMeasure_witnessMeasure
    witnessImage_subset_witnessDomain witnessXBar_mem_support
    (by simpa only [← witnessXStar_def] using witnessXStar_mem_interior_witnessDomain)
    (by simpa only [← witnessXStar_def] using macGlobalMins_witnessDomain)
    isMACSchedule_add (by decide) (by decide) exists_subexp_rate_add
    witnessCoord iIndepFun_witnessCoord hasLaw_witnessCoord
  filter_upwards [h] with ω hω
  simpa only [← witnessXStar_def] using ⟨hω.1, hω.2.1⟩

/-- Direct instantiation of `ae_tendsto_macFresh` on the two-dimensional non-degenerate witness with
additive schedule `(m, M) ↦ m + M`. -/
theorem ae_tendsto_witness_fresh :
    ∀ᵐ ω ∂witnessSampleMeasure,
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macMeanFresh witnessObjective
            (macAlpha (fun m M ↦ m + M) id p.2.1)
            (macGamma (fun m M ↦ m + M) id p.2.2)
            witnessU0Vec witnessU0Mat (fun n i ↦ witnessFreshCoord n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ))
        (𝓝 witnessXStar) ∧
      Tendsto
        (fun p : ℕ × ℕ × ℝ ↦
          macCovSqrtFresh witnessObjective
            (macAlpha (fun m M ↦ m + M) id p.2.1)
            (macGamma (fun m M ↦ m + M) id p.2.2)
            witnessU0Vec witnessU0Mat (fun n i ↦ witnessFreshCoord n i ω) p.1)
        ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  have : IsProbabilityMeasure witnessSampleMeasure := isProbabilityMeasure_witnessSampleMeasure
  have h := ae_tendsto_macFresh continuousOn_witnessObjective posDef_witnessU0Mat
    (by norm_num : (1 / 9 : ℝ) < 1 / 4) isMACAmbientMeasure_witnessMeasure
    witnessImage_subset_witnessDomain witnessXBar_mem_support
    (by simpa only [← witnessXStar_def] using macGlobalMins_witnessDomain)
    isMACSchedule_add (by decide) (by decide)
    witnessFreshCoord iIndepFun_witnessFreshCoord hasLaw_witnessFreshCoord
  filter_upwards [h] with ω hω
  simpa only [← witnessXStar_def] using ⟨hω.1, hω.2.1⟩

end TwoDimWitness

end Papers.arxiv_2304_12248
