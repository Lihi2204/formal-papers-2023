module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jongrae Kim, "Dynamic System Stability Verification Using Numerical Simulator", arXiv:2311.11372
(v1), https://arxiv.org/abs/2311.11372. Original paper copyright (c) 2023 Jongrae Kim, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_11372.Integrators

/-!
# Multi-Step Simulator Propagation and Geometric Growth Bounds

Formalization of Section 2 (multi-step simulator trajectories and long-horizon norm bounds) of
Jongrae Kim, *"Dynamic System Stability Verification Using Numerical Simulator"*
(`arXiv:2311.11372v1`).

## Main declarations

- **Simulator trajectories and solution concepts (`Definition 1`, `Assumption 1`, `Assumption 2`)**:
  - `Papers.arxiv_2311_11372.simIterate`, `Papers.arxiv_2311_11372.simTransition`
  - `Papers.arxiv_2311_11372.IsIntegralCurveSolution`,
    `Papers.arxiv_2311_11372.HasUniqueIntegralSolutionOn`,
    `Papers.arxiv_2311_11372.IsSimulatorApproximation`
- **Multi-step amplification factors and long-horizon bound (`Theorem 3`)**:
  - `Papers.arxiv_2311_11372.multiStepAmpA`, `Papers.arxiv_2311_11372.multiStepAmpB`
  - `Papers.arxiv_2311_11372.multiStepAmpB_eq_div`
  - `Papers.arxiv_2311_11372.norm_simIterate_sub_le_along`,
    `Papers.arxiv_2311_11372.norm_simIterate_sub_le`,
    `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le_along`,
    `Papers.arxiv_2311_11372.norm_simIterate_rk4Step_sub_le`,
    `Papers.arxiv_2311_11372.norm_simIterate_eulerStep_sub_le`,
    `Papers.arxiv_2311_11372.norm_simTransition_rk4Step_sub_le`
- **Long-horizon discontinuous cubic benchmark (`Example 3`)**:
  - `Papers.arxiv_2311_11372.multiStepAmpA_sgnCubic_2000_bounds`,
    `Papers.arxiv_2311_11372.multiStepAmpB_sgnCubic_2000_bounds`

## Source correspondence

Anchored to `conv_Lyp_archiev.tex` (`arXiv:2311.11372v1`):
- Definition 1 (`eq:main_dsc_sys`, lines 339–348): `simIterate`, `simTransition`
- Assumption 1 (lines 351–356): `IsIntegralCurveSolution`, `HasUniqueIntegralSolutionOn`
- Assumption 2 (lines 359–370): `IsSimulatorApproximation`
- Theorem 3 (`eq:phi_bound_for_long_time_T`, lines 374–438):
  `multiStepAmpA`, `multiStepAmpB`, `norm_simIterate_sub_le_along`,
  `norm_simIterate_rk4Step_sub_le`
- `\label{example:sgn_cubic_a_b_bounds}` (Example 3, lines 447–463):
  `multiStepAmpA_sgnCubic_2000_bounds`, `multiStepAmpB_sgnCubic_2000_bounds`

## Formalization Notes

None in the results formalized in this module. (In Example 3, line 449 rounds `1 + L * α` to
`1.0075` and `α * M` to `0.040`, and line 457 prints `0.010` in the summand while evaluating the
unrounded geometric series to `3.27 × 10^6` and `1.74 × 10^7`; we prove tight rational enclosures
around the exact expressions.)
-/

@[expose] public section

namespace Papers.arxiv_2311_11372

/-! ### Simulator Trajectories and Continuous-Time Reference Solutions -/

section Trajectories

variable {E : Type*}

/-- `N`-step discrete simulator state `φ_N(N * Δt, x) = (Φ Δt)^[N] x` (`Definition 1`). -/
def simIterate (Φ : ℝ → E → E) (N : ℕ) (Δt : ℝ) (x : E) : E := (Φ Δt)^[N] x

/-- Definitional unfolding of `simIterate`. -/
lemma simIterate_def (Φ : ℝ → E → E) (N : ℕ) (Δt : ℝ) :
    simIterate Φ N Δt = (Φ Δt)^[N] := rfl

/-- Zero-step simulator state equals the initial condition. -/
@[simp, grind =] lemma simIterate_zero (Φ : ℝ → E → E) (Δt : ℝ) (x : E) :
    simIterate Φ 0 Δt x = x := rfl

/-- One-step recursion `φ_N((N + 1) * Δt, x) = Φ(Δt, φ_N(N * Δt, x))`. -/
@[simp, grind =] lemma simIterate_succ (Φ : ℝ → E → E) (N : ℕ) (Δt : ℝ) (x : E) :
    simIterate Φ (N + 1) Δt x = Φ Δt (simIterate Φ N Δt x) :=
  Function.iterate_succ_apply' (Φ Δt) N x

/-- Semigroup composition `φ_N((M + N) * Δt, x) = φ_N(M * Δt, φ_N(N * Δt, x))`. -/
theorem simIterate_add (Φ : ℝ → E → E) (M N : ℕ) (Δt : ℝ) (x : E) :
    simIterate Φ (M + N) Δt x = simIterate Φ M Δt (simIterate Φ N Δt x) :=
  Function.iterate_add_apply (Φ Δt) M N x

/-- Time-indexed `N`-step simulator transition `φ_N(t₁, t₀, x)` over `[t₀, t₁]` with uniform
step size `(t₁ - t₀) / N`. -/
noncomputable def simTransition (Φ : ℝ → E → E) (N : ℕ) (t₁ t₀ : ℝ) (x : E) : E :=
  if N = 0 then x else simIterate Φ N ((t₁ - t₀) / (N : ℝ)) x

/-- Definitional unfolding of `simTransition`. -/
lemma simTransition_def (Φ : ℝ → E → E) (N : ℕ) (t₁ t₀ : ℝ) (x : E) :
    simTransition Φ N t₁ t₀ x = if N = 0 then x else simIterate Φ N ((t₁ - t₀) / (N : ℝ)) x := rfl

/-- Zero-step `simTransition` returns the initial state `x`. -/
@[simp, grind =] lemma simTransition_zero (Φ : ℝ → E → E) (t₁ t₀ : ℝ) (x : E) :
    simTransition Φ 0 t₁ t₀ x = x := by
  simp [simTransition]

/-- Over `[t, t + N * Δt]`, `simTransition Φ N (t + N * Δt) t x` equals `simIterate Φ N Δt x`. -/
@[simp, grind =] lemma simTransition_add_nsmul (Φ : ℝ → E → E) (N : ℕ) (t Δt : ℝ) (x : E) :
    simTransition Φ N (t + (N : ℝ) * Δt) t x = simIterate Φ N Δt x := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hcast : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    simp [simTransition, hN, mul_div_cancel_left₀ Δt hcast]

end Trajectories

section IntegralSolutions

variable {E : Type*} [NormedAddCommGroup E]

/-- Quantitative simulator approximation bound `‖φ_N(N * Δt, x₀) - φ(t₀ + N * Δt, t₀, x₀)‖ ≤ ε`
on `D` (`Assumption 2`). -/
def IsSimulatorApproximation (Φ : ℝ → E → E) (φ : ℝ → ℝ → E → E) (D : Set E)
    (Δt ε : ℝ) (N : ℕ) : Prop :=
  ∀ x₀ ∈ D, ∀ t₀ : ℝ, ‖simIterate Φ N Δt x₀ - φ (t₀ + (N : ℝ) * Δt) t₀ x₀‖ ≤ ε

/-- Definitional unfolding of `IsSimulatorApproximation`. -/
lemma isSimulatorApproximation_def (Φ : ℝ → E → E) (φ : ℝ → ℝ → E → E) (D : Set E)
    (Δt ε : ℝ) (N : ℕ) :
    IsSimulatorApproximation Φ φ D Δt ε N =
      ∀ x₀ ∈ D, ∀ t₀ : ℝ, ‖simIterate Φ N Δt x₀ - φ (t₀ + (N : ℝ) * Δt) t₀ x₀‖ ≤ ε := rfl

/-- Characterization of `IsSimulatorApproximation`. -/
@[simp, grind =] lemma isSimulatorApproximation_iff {Φ : ℝ → E → E} {φ : ℝ → ℝ → E → E}
    {D : Set E} {Δt ε : ℝ} {N : ℕ} :
    IsSimulatorApproximation Φ φ D Δt ε N ↔
      ∀ x₀ ∈ D, ∀ t₀ : ℝ, ‖simIterate Φ N Δt x₀ - φ (t₀ + (N : ℝ) * Δt) t₀ x₀‖ ≤ ε := Iff.rfl

section NormedSpace

variable [NormedSpace ℝ E]

/-- Carathéodory integral-curve solution predicate `φ(t, t₀, x₀) = x₀ + ∫_{t₀}^t f(φ(τ, t₀, x₀)) dτ`
(`eq:x_t_x0_int_f_no_time_dep`). -/
def IsIntegralCurveSolution (f : E → E) (φ : ℝ → ℝ → E → E) : Prop :=
  ∀ t₀ t : ℝ, ∀ x₀ : E, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀)

/-- Definitional unfolding of `IsIntegralCurveSolution`. -/
lemma isIntegralCurveSolution_def (f : E → E) (φ : ℝ → ℝ → E → E) :
    IsIntegralCurveSolution f φ =
      ∀ t₀ t : ℝ, ∀ x₀ : E, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀) := rfl

/-- Characterization of `IsIntegralCurveSolution`. -/
@[simp, grind =] lemma isIntegralCurveSolution_iff {f : E → E} {φ : ℝ → ℝ → E → E} :
    IsIntegralCurveSolution f φ ↔
      ∀ t₀ t : ℝ, ∀ x₀ : E, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀) := Iff.rfl

/-- Existence and uniqueness of integral solutions on `D` (`Assumption 1`). -/
def HasUniqueIntegralSolutionOn (f : E → E) (D : Set E) (φ : ℝ → ℝ → E → E) : Prop :=
  (∀ x₀ ∈ D, ∀ t₀ t : ℝ, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀)) ∧
    ∀ x₀ ∈ D, ∀ ψ : ℝ → ℝ → E → E,
      (∀ t₀ t : ℝ, ψ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (ψ τ t₀ x₀)) →
        ∀ t₀ t : ℝ, ψ t t₀ x₀ = φ t t₀ x₀

/-- Definitional unfolding of `HasUniqueIntegralSolutionOn`. -/
lemma hasUniqueIntegralSolutionOn_def (f : E → E) (D : Set E) (φ : ℝ → ℝ → E → E) :
    HasUniqueIntegralSolutionOn f D φ =
      ((∀ x₀ ∈ D, ∀ t₀ t : ℝ, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀)) ∧
        ∀ x₀ ∈ D, ∀ ψ : ℝ → ℝ → E → E,
          (∀ t₀ t : ℝ, ψ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (ψ τ t₀ x₀)) →
            ∀ t₀ t : ℝ, ψ t t₀ x₀ = φ t t₀ x₀) := rfl

/-- Characterization of `HasUniqueIntegralSolutionOn`. -/
@[simp, grind =] lemma hasUniqueIntegralSolutionOn_iff {f : E → E} {D : Set E}
    {φ : ℝ → ℝ → E → E} :
    HasUniqueIntegralSolutionOn f D φ ↔
      ((∀ x₀ ∈ D, ∀ t₀ t : ℝ, φ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (φ τ t₀ x₀)) ∧
        ∀ x₀ ∈ D, ∀ ψ : ℝ → ℝ → E → E,
          (∀ t₀ t : ℝ, ψ t t₀ x₀ = x₀ + ∫ τ in t₀..t, f (ψ τ t₀ x₀)) →
            ∀ t₀ t : ℝ, ψ t t₀ x₀ = φ t t₀ x₀) := Iff.rfl

end NormedSpace

end IntegralSolutions

/-! ### Theorem 3: Multi-Step Amplification Factors and Propagation Bound -/

section MultiStepGrowth

/-- Linear sensitivity amplification factor `a = (1 + L * α)^N` (`Theorem 3`). -/
def multiStepAmpA (L α : ℝ) (N : ℕ) : ℝ := (1 + L * α) ^ N

/-- Definitional unfolding of `multiStepAmpA`. -/
lemma multiStepAmpA_def (L α : ℝ) (N : ℕ) : multiStepAmpA L α N = (1 + L * α) ^ N := rfl

/-- At `N = 0`, `multiStepAmpA L α 0 = 1`. -/
@[simp, grind =] lemma multiStepAmpA_zero (L α : ℝ) : multiStepAmpA L α 0 = 1 := by
  simp [multiStepAmpA]

/-- Step recursion `multiStepAmpA L α (N + 1) = (1 + L * α) * multiStepAmpA L α N`. -/
@[simp, grind =] lemma multiStepAmpA_succ (L α : ℝ) (N : ℕ) :
    multiStepAmpA L α (N + 1) = (1 + L * α) * multiStepAmpA L α N := by
  simp [multiStepAmpA, pow_succ']

/-- Non-negativity of `multiStepAmpA` when `0 ≤ 1 + L * α`. -/
theorem multiStepAmpA_nonneg {L α : ℝ} (h : 0 ≤ 1 + L * α) (N : ℕ) :
    0 ≤ multiStepAmpA L α N :=
  pow_nonneg h N

/-- Lower bound `1 ≤ multiStepAmpA L α N` when `0 ≤ L` and `0 ≤ α`. -/
theorem one_le_multiStepAmpA {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) (N : ℕ) :
    1 ≤ multiStepAmpA L α N :=
  one_le_pow₀ (by linarith [mul_nonneg hL hα])

/-- Monotonicity of `multiStepAmpA` in the step count `N` when `0 ≤ L` and `0 ≤ α`. -/
theorem multiStepAmpA_mono_nat {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α) {m n : ℕ} (hmn : m ≤ n) :
    multiStepAmpA L α m ≤ multiStepAmpA L α n :=
  pow_le_pow_right₀ (by linarith [mul_nonneg hL hα]) hmn

/-- Discontinuity accumulation factor `b = ∑_{r=0}^{N-1} (1 + L * α)^r * (α * M)` (`Theorem 3`). -/
def multiStepAmpB (L α M : ℝ) (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.range N, (1 + L * α) ^ r * (α * M)

/-- Definitional unfolding of `multiStepAmpB`. -/
lemma multiStepAmpB_def (L α M : ℝ) (N : ℕ) :
    multiStepAmpB L α M N = ∑ r ∈ Finset.range N, (1 + L * α) ^ r * (α * M) := rfl

/-- At `N = 0`, `multiStepAmpB L α M 0 = 0`. -/
@[simp, grind =] lemma multiStepAmpB_zero (L α M : ℝ) : multiStepAmpB L α M 0 = 0 := by
  simp [multiStepAmpB]

/-- Step recursion `multiStepAmpB L α M (N + 1) = (1 + L * α) * multiStepAmpB L α M N + α * M`. -/
theorem multiStepAmpB_succ (L α M : ℝ) (N : ℕ) :
    multiStepAmpB L α M (N + 1) = (1 + L * α) * multiStepAmpB L α M N + α * M := by
  rw [multiStepAmpB_def, Finset.sum_range_succ', pow_zero, one_mul, multiStepAmpB_def,
    Finset.mul_sum]
  refine congrArg (· + α * M) (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [pow_succ']
  ring

/-- Non-negativity of `multiStepAmpB` when `0 ≤ 1 + L * α`, `0 ≤ α`, and `0 ≤ M`. -/
theorem multiStepAmpB_nonneg {L α M : ℝ} (h1 : 0 ≤ 1 + L * α) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (N : ℕ) : 0 ≤ multiStepAmpB L α M N :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg h1 r) (mul_nonneg hα hM)

/-- Monotonicity of `multiStepAmpB` in the step count `N` when `0 ≤ 1 + L * α`, `0 ≤ α`,
and `0 ≤ M`. -/
theorem multiStepAmpB_mono_nat {L α M : ℝ} (h1 : 0 ≤ 1 + L * α) (hα : 0 ≤ α) (hM : 0 ≤ M)
    {m n : ℕ} (hmn : m ≤ n) :
    multiStepAmpB L α M m ≤ multiStepAmpB L α M n := by
  rw [multiStepAmpB_def, multiStepAmpB_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun r _ _ ↦
    mul_nonneg (pow_nonneg h1 r) (mul_nonneg hα hM)

/-- Closed-form geometric-series formula for `multiStepAmpB` when `L * α ≠ 0`. -/
theorem multiStepAmpB_eq_div {L α M : ℝ} (hLα : L * α ≠ 0) (N : ℕ) :
    multiStepAmpB L α M N = ((1 + L * α) ^ N - 1) / (L * α) * (α * M) := by
  have hne1 : 1 + L * α ≠ 1 := fun h ↦ hLα (by linarith)
  rw [multiStepAmpB_def, ← Finset.sum_mul, geom_sum_eq hne1]
  have hsub : 1 + L * α - 1 = L * α := by ring
  rw [hsub]

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- **Theorem 3 (Trajectory-wise multi-step bound)**: if `0 ≤ 1 + L * α` and the one-step map `Φ Δt`
satisfies `‖Φ Δt u - Φ Δt v‖ ≤ (1 + L * α) * ‖u - v‖ + α * M` along the first `N` iterates
from `x` and `y`, then `‖φ_N(N * Δt, x) - φ_N(N * Δt, y)‖ ≤ a * ‖x - y‖ + b`. -/
theorem norm_simIterate_sub_le_along {Φ : ℝ → E → E} {L α M Δt : ℝ} {N : ℕ} {x y : E}
    (h1 : 0 ≤ 1 + L * α)
    (hstep : ∀ m < N,
      ‖Φ Δt (simIterate Φ m Δt x) - Φ Δt (simIterate Φ m Δt y)‖ ≤
        (1 + L * α) * ‖simIterate Φ m Δt x - simIterate Φ m Δt y‖ + α * M) :
    ‖simIterate Φ N Δt x - simIterate Φ N Δt y‖ ≤
      multiStepAmpA L α N * ‖x - y‖ + multiStepAmpB L α M N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hn_ih := ih fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
    rw [simIterate_succ, simIterate_succ]
    calc
      ‖Φ Δt (simIterate Φ n Δt x) - Φ Δt (simIterate Φ n Δt y)‖
          ≤ (1 + L * α) * ‖simIterate Φ n Δt x - simIterate Φ n Δt y‖ + α * M :=
        hstep n (Nat.lt_succ_self n)
      _ ≤ (1 + L * α) * (multiStepAmpA L α n * ‖x - y‖ + multiStepAmpB L α M n) + α * M := by
        gcongr
      _ = multiStepAmpA L α (n + 1) * ‖x - y‖ + multiStepAmpB L α M (n + 1) := by
        rw [multiStepAmpA_succ, multiStepAmpB_succ]
        ring

/-- **Theorem 3 (Global multi-step bound)**: if `0 ≤ 1 + L * α` and `Φ Δt` satisfies the affine
one-step bound globally on `E`, then `‖φ_N(N * Δt, x) - φ_N(N * Δt, y)‖ ≤ a * ‖x - y‖ + b`. -/
theorem norm_simIterate_sub_le {Φ : ℝ → E → E} {L α M Δt : ℝ}
    (h1 : 0 ≤ 1 + L * α)
    (hstep : ∀ u v : E, ‖Φ Δt u - Φ Δt v‖ ≤ (1 + L * α) * ‖u - v‖ + α * M)
    (N : ℕ) (x y : E) :
    ‖simIterate Φ N Δt x - simIterate Φ N Δt y‖ ≤
      multiStepAmpA L α N * ‖x - y‖ + multiStepAmpB L α M N :=
  norm_simIterate_sub_le_along h1 fun _ _ ↦ hstep _ _

section RK4AndEuler

variable [NormedSpace ℝ E]

/-- **Theorem 3 (RK4 trajectory-wise bound)**: multi-step bound for `rk4Step f` on a domain `D`
containing all intermediate RK4 stages along the trajectories from `x` and `y`. -/
theorem norm_simIterate_rk4Step_sub_le_along {f : E → E} {D : Set E} {L M Δt : ℝ} {N : ℕ}
    {x y : E} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBoundedOn f D L M)
    (hx : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt x))
    (hy : ∀ m < N, RK4StagesIn f Δt D (simIterate (rk4Step f) m Δt y)) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        multiStepAmpB L (rk4Amplification L Δt) M N :=
  norm_simIterate_sub_le_along
    (by linarith [mul_nonneg hL (rk4Amplification_nonneg hL hΔt)])
    fun m hm ↦ norm_rk4Step_sub_le_on hL hΔt hf (hx m hm) (hy m hm)

/-- **Theorem 3 (Global RK4 bound, `eq:phi_bound_for_long_time_T`)**: multi-step bound for
`rk4Step f` under a global affine discontinuity condition `IsAffinelyBounded f L M`. -/
theorem norm_simIterate_rk4Step_sub_le {f : E → E} {L M Δt : ℝ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M) (N : ℕ) (x y : E) :
    ‖simIterate (rk4Step f) N Δt x - simIterate (rk4Step f) N Δt y‖ ≤
      multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        multiStepAmpB L (rk4Amplification L Δt) M N :=
  norm_simIterate_sub_le
    (by linarith [mul_nonneg hL (rk4Amplification_nonneg hL hΔt)])
    (norm_rk4Step_sub_le hL hΔt hf) N x y

/-- **Theorem 3 (Global Euler bound)**: multi-step bound for `eulerStep f` with `α = Δt`. -/
theorem norm_simIterate_eulerStep_sub_le {f : E → E} {L M Δt : ℝ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M) (N : ℕ) (x y : E) :
    ‖simIterate (eulerStep f) N Δt x - simIterate (eulerStep f) N Δt y‖ ≤
      multiStepAmpA L Δt N * ‖x - y‖ + multiStepAmpB L Δt M N :=
  norm_simIterate_sub_le (by linarith [mul_nonneg hL hΔt])
    (norm_eulerStep_sub_le hΔt hf) N x y

/-- **Theorem 3 (`simTransition` form)**: time-indexed RK4 multi-step bound over
`[t, t + N * Δt]`. -/
theorem norm_simTransition_rk4Step_sub_le {f : E → E} {L M Δt : ℝ}
    (hL : 0 ≤ L) (hΔt : 0 ≤ Δt) (hf : IsAffinelyBounded f L M) (N : ℕ) (t : ℝ)
    (x y : E) :
    ‖simTransition (rk4Step f) N (t + (N : ℝ) * Δt) t x -
        simTransition (rk4Step f) N (t + (N : ℝ) * Δt) t y‖ ≤
      multiStepAmpA L (rk4Amplification L Δt) N * ‖x - y‖ +
        multiStepAmpB L (rk4Amplification L Δt) M N := by
  simpa only [simTransition_add_nsmul] using norm_simIterate_rk4Step_sub_le hL hΔt hf N x y

end RK4AndEuler

end Normed

end MultiStepGrowth

/-! ### Example 3: Long-Horizon Bounds for `dx/dt = -2 sgn(x) + x^3 / 3` -/

section Example3

private lemma sgnCubic_step_factor_eq_taylor :
    1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) =
      ∑ m ∈ Finset.range 5, ((3 / 400 : ℝ) ^ m / m.factorial) := by
  rw [rk4Amplification_def]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

private lemma sgnCubic_step_factor_le_exp :
    1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≤ Real.exp (3 / 400) := by
  rw [sgnCubic_step_factor_eq_taylor]
  exact Real.sum_le_exp_of_nonneg (by positivity) 5

private lemma exp_le_sgnCubic_step_factor_add_err :
    Real.exp (3 / 400) ≤
      (1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100)) + 1 / 10 ^ 12 := by
  have hb := Real.exp_bound' (x := (3 / 400 : ℝ)) (by positivity) (by norm_num) (n := 5) (by omega)
  rw [← sgnCubic_step_factor_eq_taylor] at hb
  have hrem : (3 / 400 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℝ) * (5 : ℕ)) ≤
      1 / 10 ^ 12 := by
    norm_num [Nat.factorial]
  linarith

private lemma one_add_tiny_pow_le {n : ℕ} (hn : (n : ℝ) ≤ 2000) :
    (1 + 1 / (10 : ℝ) ^ 12) ^ n ≤ 1000001 / 1000000 := by
  have hbase : 1 + 1 / (10 : ℝ) ^ 12 ≤ Real.exp (1 / 10 ^ 12) := by
    linarith [Real.add_one_le_exp (1 / (10 : ℝ) ^ 12)]
  have h1 : (1 + 1 / (10 : ℝ) ^ 12) ^ n ≤ Real.exp ((n : ℝ) * (1 / 10 ^ 12)) := by
    calc
      (1 + 1 / (10 : ℝ) ^ 12) ^ n ≤ Real.exp (1 / 10 ^ 12) ^ n :=
        pow_le_pow_left₀ (by norm_num) hbase n
      _ = Real.exp ((n : ℝ) * (1 / 10 ^ 12)) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp ((n : ℝ) * (1 / 10 ^ 12)) ≤ Real.exp (2000 * (1 / 10 ^ 12)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 := Real.exp_bound' (x := (2000 * (1 / (10 : ℝ) ^ 12))) (by positivity) (by norm_num)
    (n := 2) (by omega)
  refine h1.trans (h2.trans (h3.trans ?_))
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma multiStepAmpA_sgnCubic_2000_tight :
    3262900 < multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 2000 ∧
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 2000 < 3270000 := by
  have hq_bounds := one_add_mul_rk4Amplification_sgnCubic_bounds
  have hq_le_exp := sgnCubic_step_factor_le_exp
  have hexp_le := exp_le_sgnCubic_step_factor_add_err
  rw [multiStepAmpA_def]
  generalize hq : 1 + (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) = q
  rw [hq] at hq_bounds hq_le_exp hexp_le
  have hq_ge1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 10075 / 10000).trans hq_bounds.1.le
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  have hcast : ((2000 : ℕ) : ℝ) * (3 / 400) = ((15 : ℕ) : ℝ) * 1 := by norm_num
  have hexp15_eq : Real.exp (3 / 400) ^ 2000 = Real.exp 1 ^ 15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hcast]
  have hupper : q ^ 2000 < 3270000 := by
    calc
      q ^ 2000 ≤ Real.exp (3 / 400) ^ 2000 := pow_le_pow_left₀ hq_pos.le hq_le_exp 2000
      _ = Real.exp 1 ^ 15 := hexp15_eq
      _ < (27183 / 10000 : ℝ) ^ 15 := by
        gcongr
        exact Real.exp_one_lt_d9.trans (by norm_num)
      _ < 3270000 := by norm_num
  have hlower : 3262900 < q ^ 2000 := by
    have hq_ge : Real.exp (3 / 400) / (1 + 1 / 10 ^ 12) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / (10 : ℝ) ^ 12 ≤ q * (1 / 10 ^ 12) := by nlinarith
      linarith
    have hden_le : (1 + 1 / (10 : ℝ) ^ 12) ^ 2000 ≤ 1000001 / 1000000 :=
      one_add_tiny_pow_le (by norm_num)
    have hnum_gt : 3263000 < Real.exp 1 ^ 15 := by
      calc
        (3263000 : ℝ) < (2718 / 1000 : ℝ) ^ 15 := by norm_num
        _ < Real.exp 1 ^ 15 := by
          gcongr
          exact (by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
    calc
      (3262900 : ℝ) < 3263000 / (1000001 / 1000000) := by norm_num
      _ < Real.exp 1 ^ 15 / (1000001 / 1000000) :=
        div_lt_div_of_pos_right hnum_gt (by positivity)
      _ ≤ Real.exp (3 / 400) ^ 2000 / (1 + 1 / 10 ^ 12) ^ 2000 := by
        rw [← hexp15_eq]
        exact div_le_div_of_nonneg_left (pow_nonneg (Real.exp_nonneg _) _) (by positivity) hden_le
      _ = (Real.exp (3 / 400) / (1 + 1 / 10 ^ 12)) ^ 2000 := by rw [div_pow]
      _ ≤ q ^ 2000 := pow_le_pow_left₀ (by positivity) hq_ge 2000
  exact ⟨hlower, hupper⟩

/-- **Example 3 (`\label{example:sgn_cubic_a_b_bounds}`, linear sensitivity `a`)**:
for `L = 3 / 4`, `Δt = 0.01`, and `N = 2000` (`T = 20`), `a = (1 + L * α)^2000` satisfies
`3.26 × 10^6 < a < 3.27 × 10^6` (`a ≈ 3.269 × 10^6`). -/
theorem multiStepAmpA_sgnCubic_2000_bounds :
    3260000 < multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 2000 ∧
      multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 2000 < 3270000 :=
  ⟨(by norm_num : (3260000 : ℝ) < 3262900).trans multiStepAmpA_sgnCubic_2000_tight.1,
    multiStepAmpA_sgnCubic_2000_tight.2⟩

/-- **Example 3 (`\label{example:sgn_cubic_a_b_bounds}`, discontinuity accumulation `b`)**:
for `L = 3 / 4`, `M = 4`, `Δt = 0.01`, and `N = 2000` (`T = 20`),
`b = ∑_{r=0}^{1999} (1 + L * α)^r * (α * M)` satisfies `1.74 × 10^7 < b < 1.75 × 10^7`. -/
theorem multiStepAmpB_sgnCubic_2000_bounds :
    17400000 < multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 2000 ∧
      multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 2000 < 17500000 := by
  have hα_pos : 0 < rk4Amplification (3 / 4) (1 / 100) := by
    rw [rk4Amplification_sgnCubic_dt001]
    norm_num
  have hLα : (3 / 4 : ℝ) * rk4Amplification (3 / 4) (1 / 100) ≠ 0 :=
    mul_ne_zero (by norm_num) hα_pos.ne'
  have hdiv : ∀ x : ℝ,
      (x - 1) / ((3 / 4) * rk4Amplification (3 / 4) (1 / 100)) *
          (rk4Amplification (3 / 4) (1 / 100) * 4) =
        (16 / 3) * (x - 1) := by
    intro x
    have hα0 : rk4Amplification (3 / 4) (1 / 100) ≠ 0 := hα_pos.ne'
    field_simp
    ring
  have hb_eq : multiStepAmpB (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 4 2000 =
      (16 / 3 : ℝ) *
        (multiStepAmpA (3 / 4) (rk4Amplification (3 / 4) (1 / 100)) 2000 - 1) := by
    rw [multiStepAmpB_eq_div hLα 2000, multiStepAmpA_def]
    exact hdiv _
  rw [hb_eq]
  obtain ⟨hlow, hhigh⟩ := multiStepAmpA_sgnCubic_2000_tight
  constructor <;> linarith

end Example3

end Papers.arxiv_2311_11372
