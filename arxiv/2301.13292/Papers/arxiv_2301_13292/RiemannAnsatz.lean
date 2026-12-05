module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2301_13292.PiecewiseGaussian
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Self-Similar Riemann Ansatz for a Degenerate Nonlinear Parabolic Equation

This module formalizes the self-similar Riemann ansatz of Section 2 for the degenerate nonlinear
parabolic equation `u_t + v(u) u_x - t (a^2(u) u_x)_x = 0` with piecewise-constant velocity
`vVal` and diffusion `aVal` on strictly increasing nodal values `uNode`, together with its analytic
regularity, classical and conservative ODE identities, and initial trace in `L^1_{loc}`.

## Main declarations

- `pwConstV`, `pwConstA`: piecewise-constant velocity and diffusion coefficients supported on
  half-open nodal intervals `[u_k, u_{k+1})`, with boundedness (`MemLp ... ⊤`), single-piece,
  multi-piece, and affine interval-integral formulas.
- `riemannDim`, `riemannBreak`, `extGaussCDF`, `IsAdmissibleRiemannVec`: effective breakpoint
  dimension `d` (`n - 1` when `0 < a_{n-1}`, else `n`, handling `d = 0`), extended breakpoint
  sequence `⊥ = ξ_0 < ξ_1 ≤ ⋯ ≤ ξ_d < ξ_{d+1} = ⊤`, extended standard Gaussian CDF, and
  admissibility (`Monotone ξ` with strict gap `ξ_k < ξ_{k+1}` whenever `0 < a_k`).
- `riemannAnsatz`: self-similar profile `u(x)` with monotonicity, `L^∞` bounds, asymptotic limits,
  right continuity, smoothness on `(ξ_k, ξ_{k+1})`, classical and conservative ODEs, and `L^1_{loc}`
  initial trace.

## Source correspondence

`NonltDiff.tex` (Section 2):
- Piecewise-constant coefficients and `d`: `pwConstV`, `pwConstA`, `riemannDim`.
- Extended Gaussian CDF and admissibility: `extGaussCDF`, `riemannBreak`, `IsAdmissibleRiemannVec`.
- Ansatz `u(x)`, regularity, ODEs, and initial trace: `riemannAnsatz`,
  `riemannAnsatz_ode_of_mem_Ioo`, `riemannAnsatz_conservative_ode_of_mem_Ioo`,
  `tendsto_integral_abs_riemannAnsatz_sub_initial`.
(Unilateral limits and jump equivalences live in `Papers.arxiv_2301_13292.RiemannJump`.)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff

/-! ### 1. Piecewise-constant velocity and diffusion coefficients -/

section PiecewiseConstant

/-- Piecewise-constant velocity function `v(u)` equal to `vVal k` on `[u_k, u_{k+1})` and `0`
outside `[u_0, u_n)`. -/
def pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin n, Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ vVal k) u

/-- Piecewise-constant diffusion function `a(u)` equal to `aVal k` on `[u_k, u_{k+1})` and `0`
outside `[u_0, u_n)`. -/
def pwConstA {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin n, Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ aVal k) u

/-- Defining formula for `pwConstV`. -/
theorem pwConstV_def {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) (u : ℝ) :
    pwConstV uNode vVal u =
      ∑ k : Fin n,
        Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ vVal k) u := by
  rfl

/-- Defining formula for `pwConstA`. -/
theorem pwConstA_def {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ) (u : ℝ) :
    pwConstA uNode aVal u =
      ∑ k : Fin n,
        Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ aVal k) u := by
  rfl

private lemma pwConstV_eq_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    pwConstV uNode vVal = pwConst uNode vVal := by
  ext u; rw [pwConstV_def, pwConst_def]

private lemma pwConstA_eq_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ) :
    pwConstA uNode aVal = pwConst uNode aVal := by
  ext u; rw [pwConstA_def, pwConst_def]

/-- On `[u_k, u_{k+1})`, `pwConstV` evaluates to `vVal k`. -/
theorem pwConstV_eq_of_mem_Ico {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {k : Fin n} {u : ℝ} (hu : u ∈ Set.Ico (uNode k.castSucc) (uNode k.succ)) :
    pwConstV uNode vVal u = vVal k := by
  rw [pwConstV_eq_pwConst]; exact pwConst_eq_of_mem_Ico hu_mono vVal hu

/-- On `(u_k, u_{k+1})`, `pwConstV` evaluates to `vVal k`. -/
theorem pwConstV_eq_of_mem_Ioo {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {k : Fin n} {u : ℝ} (hu : u ∈ Set.Ioo (uNode k.castSucc) (uNode k.succ)) :
    pwConstV uNode vVal u = vVal k :=
  pwConstV_eq_of_mem_Ico hu_mono vVal (Set.Ioo_subset_Ico_self hu)

/-- Outside `[u_0, u_n)`, `pwConstV` vanishes. -/
theorem pwConstV_eq_zero_of_notMem {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal : Fin n → ℝ) {u : ℝ} (hu : u ∉ Set.Ico (uNode 0) (uNode (Fin.last n))) :
    pwConstV uNode vVal u = 0 := by
  rw [pwConstV_eq_pwConst]; exact pwConst_eq_zero_of_notMem hu_mono vVal hu

/-- On `[u_k, u_{k+1})`, `pwConstA` evaluates to `aVal k`. -/
theorem pwConstA_eq_of_mem_Ico {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (aVal : Fin n → ℝ) {k : Fin n} {u : ℝ} (hu : u ∈ Set.Ico (uNode k.castSucc) (uNode k.succ)) :
    pwConstA uNode aVal u = aVal k := by
  rw [pwConstA_eq_pwConst]; exact pwConst_eq_of_mem_Ico hu_mono aVal hu

/-- On `(u_k, u_{k+1})`, `pwConstA` evaluates to `aVal k`. -/
theorem pwConstA_eq_of_mem_Ioo {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (aVal : Fin n → ℝ) {k : Fin n} {u : ℝ} (hu : u ∈ Set.Ioo (uNode k.castSucc) (uNode k.succ)) :
    pwConstA uNode aVal u = aVal k :=
  pwConstA_eq_of_mem_Ico hu_mono aVal (Set.Ioo_subset_Ico_self hu)

/-- Outside `[u_0, u_n)`, `pwConstA` vanishes. -/
theorem pwConstA_eq_zero_of_notMem {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (aVal : Fin n → ℝ) {u : ℝ} (hu : u ∉ Set.Ico (uNode 0) (uNode (Fin.last n))) :
    pwConstA uNode aVal u = 0 := by
  rw [pwConstA_eq_pwConst]; exact pwConst_eq_zero_of_notMem hu_mono aVal hu

/-- If all `aVal k` are nonnegative, then `pwConstA` is nonnegative everywhere. -/
theorem pwConstA_nonneg {n : ℕ} (uNode : Fin (n + 1) → ℝ) {aVal : Fin n → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ aVal k) (u : ℝ) : 0 ≤ pwConstA uNode aVal u :=
  Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha_nonneg k) u

/-- The squared diffusion `pwConstA ^ 2` equals the piecewise-constant function with values
`aVal k ^ 2`. -/
theorem pwConstA_sq_eq {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (aVal : Fin n → ℝ) (u : ℝ) :
    pwConstA uNode aVal u ^ 2 =
      ∑ k : Fin n, Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ))
        (fun _ ↦ aVal k ^ 2) u := by
  rw [pwConstA_eq_pwConst, pwConst_sq_eq hu_mono aVal u, pwConst_def]

/-- `pwConstV` is Borel measurable. -/
theorem measurable_pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    Measurable (pwConstV uNode vVal) := by
  rw [pwConstV_eq_pwConst]; exact measurable_pwConst uNode vVal

/-- `pwConstA` is Borel measurable. -/
theorem measurable_pwConstA {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ) :
    Measurable (pwConstA uNode aVal) := by
  rw [pwConstA_eq_pwConst]; exact measurable_pwConst uNode aVal

/-- `pwConstV` belongs to `L^∞(ℝ)`. -/
theorem memLp_top_pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    MemLp (pwConstV uNode vVal) ⊤ volume := by
  rw [pwConstV_eq_pwConst]; exact memLp_top_pwConst uNode vVal

/-- `pwConstA` belongs to `L^∞(ℝ)`. -/
theorem memLp_top_pwConstA {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ) :
    MemLp (pwConstA uNode aVal) ⊤ volume := by
  rw [pwConstA_eq_pwConst]; exact memLp_top_pwConst uNode aVal

/-- `pwConstV` is interval-integrable on every real interval. -/
theorem intervalIntegrable_pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ)
    (a b : ℝ) : IntervalIntegrable (pwConstV uNode vVal) volume a b := by
  rw [pwConstV_eq_pwConst]; exact intervalIntegrable_pwConst uNode vVal a b

/-- `pwConstA ^ 2` is interval-integrable on every real interval. -/
theorem intervalIntegrable_pwConstA_sq {n : ℕ} (uNode : Fin (n + 1) → ℝ) (aVal : Fin n → ℝ)
    (a b : ℝ) : IntervalIntegrable (fun u ↦ pwConstA uNode aVal u ^ 2) volume a b := by
  rw [show (fun u ↦ pwConstA uNode aVal u ^ 2) = fun u ↦ pwConst uNode aVal u ^ 2 from
    funext fun u ↦ by rw [pwConstA_eq_pwConst]]
  exact intervalIntegrable_pwConst_sq uNode aVal a b

/-- Exact integral of `pwConstV` between any two points in `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_pwConstV_of_mem_Icc {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {k : Fin n} {u₁ u₂ : ℝ}
    (h1 : u₁ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ))
    (h2 : u₂ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    ∫ s in u₁..u₂, pwConstV uNode vVal s = vVal k * (u₂ - u₁) := by
  rw [pwConstV_eq_pwConst]; exact intervalIntegral_pwConst_of_mem_Icc hu_mono vVal h1 h2

/-- Exact integral of `pwConstA ^ 2` between any two points in `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_pwConstA_sq_of_mem_Icc {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (aVal : Fin n → ℝ) {k : Fin n} {u₁ u₂ : ℝ}
    (h1 : u₁ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ))
    (h2 : u₂ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    ∫ s in u₁..u₂, pwConstA uNode aVal s ^ 2 = aVal k ^ 2 * (u₂ - u₁) := by
  rw [show (fun s ↦ pwConstA uNode aVal s ^ 2) = pwConst uNode (fun j ↦ aVal j ^ 2) from
    funext fun s ↦ by rw [pwConstA_eq_pwConst, pwConst_sq_eq hu_mono aVal s]]
  exact intervalIntegral_pwConst_of_mem_Icc hu_mono (fun j ↦ aVal j ^ 2) h1 h2

/-- Single-piece integral of `pwConstV` over `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_pwConstV_piece {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) (k : Fin n) :
    ∫ s in uNode k.castSucc..uNode k.succ, pwConstV uNode vVal s =
      vVal k * (uNode k.succ - uNode k.castSucc) :=
  intervalIntegral_pwConstV_of_mem_Icc hu_mono vVal
    ⟨le_rfl, hu_mono.monotone k.castSucc_le_succ⟩ ⟨hu_mono.monotone k.castSucc_le_succ, le_rfl⟩

/-- Single-piece integral of `pwConstA ^ 2` over `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_pwConstA_sq_piece {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (aVal : Fin n → ℝ) (k : Fin n) :
    ∫ s in uNode k.castSucc..uNode k.succ, pwConstA uNode aVal s ^ 2 =
      aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) :=
  intervalIntegral_pwConstA_sq_of_mem_Icc hu_mono aVal
    ⟨le_rfl, hu_mono.monotone k.castSucc_le_succ⟩ ⟨hu_mono.monotone k.castSucc_le_succ, le_rfl⟩

/-- Multi-piece integral of `pwConstV` over `[u_i, u_j]` for `i ≤ j`. -/
theorem intervalIntegral_pwConstV_span {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ∫ s in uNode i..uNode j, pwConstV uNode vVal s =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val),
        vVal k * (uNode k.succ - uNode k.castSucc) := by
  rw [pwConstV_eq_pwConst]; exact intervalIntegral_pwConst_span hu_mono vVal hij

/-- Multi-piece integral of `pwConstA ^ 2` over `[u_i, u_j]` for `i ≤ j`. -/
theorem intervalIntegral_pwConstA_sq_span {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (aVal : Fin n → ℝ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ∫ s in uNode i..uNode j, pwConstA uNode aVal s ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val),
        aVal k ^ 2 * (uNode k.succ - uNode k.castSucc) := by
  rw [show (fun s ↦ pwConstA uNode aVal s ^ 2) = pwConst uNode (fun k ↦ aVal k ^ 2) from
    funext fun s ↦ by rw [pwConstA_eq_pwConst, pwConst_sq_eq hu_mono aVal s]]
  exact intervalIntegral_pwConst_span hu_mono (fun k ↦ aVal k ^ 2) hij

/-- Affine formula for `∫ s in 0..u, pwConstV uNode vVal s` on `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_zero_pwConstV_of_mem_Icc {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {k : Fin n} {u : ℝ}
    (hu : u ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    ∫ s in (0 : ℝ)..u, pwConstV uNode vVal s =
      (∫ s in (0 : ℝ)..uNode k.castSucc, pwConstV uNode vVal s) +
        vVal k * (u - uNode k.castSucc) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pwConstV uNode vVal 0 (uNode k.castSucc))
      (intervalIntegrable_pwConstV uNode vVal (uNode k.castSucc) u),
    intervalIntegral_pwConstV_of_mem_Icc hu_mono vVal
      ⟨le_rfl, hu_mono.monotone k.castSucc_le_succ⟩ hu]

/-- Affine formula for `∫ s in 0..u, pwConstA uNode aVal s ^ 2` on `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_zero_pwConstA_sq_of_mem_Icc {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (aVal : Fin n → ℝ) {k : Fin n} {u : ℝ}
    (hu : u ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    ∫ s in (0 : ℝ)..u, pwConstA uNode aVal s ^ 2 =
      (∫ s in (0 : ℝ)..uNode k.castSucc, pwConstA uNode aVal s ^ 2) +
        aVal k ^ 2 * (u - uNode k.castSucc) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pwConstA_sq uNode aVal 0 (uNode k.castSucc))
      (intervalIntegrable_pwConstA_sq uNode aVal (uNode k.castSucc) u),
    intervalIntegral_pwConstA_sq_of_mem_Icc hu_mono aVal
      ⟨le_rfl, hu_mono.monotone k.castSucc_le_succ⟩ hu]

/-- The antiderivative `u ↦ ∫ s in 0..u, pwConstV uNode vVal s` is continuous on `ℝ`. -/
theorem continuous_intervalIntegral_pwConstV {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) :
    Continuous fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, pwConstV uNode vVal s :=
  intervalIntegral.continuous_primitive (intervalIntegrable_pwConstV uNode vVal) 0

/-- The diffusion potential `u ↦ ∫ s in 0..u, pwConstA uNode aVal s ^ 2` is continuous on `ℝ`. -/
theorem continuous_intervalIntegral_pwConstA_sq {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (aVal : Fin n → ℝ) :
    Continuous fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, pwConstA uNode aVal s ^ 2 :=
  intervalIntegral.continuous_primitive (intervalIntegrable_pwConstA_sq uNode aVal) 0

end PiecewiseConstant

/-! ### 2. Breakpoint dimension, extended breakpoints, and Gaussian CDF -/

section Breakpoints

/-- Effective number of finite breakpoints `d`: `n - 1` when `0 < a_{n-1}` and `n` otherwise.
When `n = 1` and `0 < a_0`, `riemannDim = 0`. -/
def riemannDim {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) : ℕ :=
  if 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then n - 1 else n

/-- Defining formula for `riemannDim`. -/
theorem riemannDim_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) :
    riemannDim hn aVal =
      if 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then n - 1 else n := by
  rfl

/-- Evaluation of `riemannDim` when `0 < a_{n-1}`. -/
@[simp]
theorem riemannDim_of_pos {n : ℕ} (hn : 0 < n) {aVal : Fin n → ℝ}
    (ha : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) : riemannDim hn aVal = n - 1 := by
  rw [riemannDim_def, ite_eq_left_iff]; exact fun h ↦ (h ha).elim

/-- Evaluation of `riemannDim` when `a_{n-1} ≤ 0` (in particular `a_{n-1} = 0`). -/
@[simp]
theorem riemannDim_of_nonpos {n : ℕ} (hn : 0 < n) {aVal : Fin n → ℝ}
    (ha : aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ 0) : riemannDim hn aVal = n := by
  rw [riemannDim_def, ite_eq_right_iff]; exact fun h ↦ (not_lt_of_ge ha h).elim

/-- `riemannDim hn aVal` never exceeds `n`. -/
theorem riemannDim_le {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ) : riemannDim hn aVal ≤ n := by
  by_cases ha : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ <;> simp [ha, not_lt.mp]

/-- Extended breakpoint sequence `⊥ = ξ_0 < ξ_1 ≤ ⋯ ≤ ξ_d < ξ_{d+1} = ⊤` for a vector
`ξ : Fin (riemannDim hn aVal) → ℝ` (0-based `Fin d` indexing `ξ_1, ..., ξ_d`). -/
def riemannBreak {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℕ) : EReal :=
  if hk0 : k = 0 then ⊥
  else if hk : k ≤ riemannDim hn aVal then
    (ξ ⟨k - 1, (Nat.sub_lt_of_pos_le zero_lt_one (Nat.pos_of_ne_zero hk0)).trans_le hk⟩ : EReal)
  else ⊤

/-- Defining formula for `riemannBreak`. -/
theorem riemannBreak_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℕ) :
    riemannBreak hn aVal ξ k =
      if hk0 : k = 0 then ⊥
      else if hk : k ≤ riemannDim hn aVal then
        (ξ ⟨k - 1, (Nat.sub_lt_of_pos_le zero_lt_one (Nat.pos_of_ne_zero hk0)).trans_le hk⟩ :
          EReal)
      else ⊤ := by
  rfl

/-- At `k = 0`, `riemannBreak` equals `⊥`. -/
@[simp]
theorem riemannBreak_zero {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : riemannBreak hn aVal ξ 0 = ⊥ := by
  rw [riemannBreak_def, dite_eq_left_iff]; exact fun h ↦ (h rfl).elim

/-- For `i < riemannDim hn aVal`, `riemannBreak` at `i + 1` equals `(ξ ⟨i, hi⟩ : EReal)`. -/
@[simp]
theorem riemannBreak_succ {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {i : ℕ} (hi : i < riemannDim hn aVal) :
    riemannBreak hn aVal ξ (i + 1) = (ξ ⟨i, hi⟩ : EReal) := by
  rw [riemannBreak_def]; split_ifs <;> simp_all

/-- Above `riemannDim hn aVal`, `riemannBreak` equals `⊤`. -/
theorem riemannBreak_of_gt {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk : riemannDim hn aVal < k) :
    riemannBreak hn aVal ξ k = ⊤ := by
  rw [riemannBreak_def]; split_ifs <;> [omega; omega; rfl]

/-- At `riemannDim hn aVal + 1`, `riemannBreak` equals `⊤`. -/
@[simp]
theorem riemannBreak_succ_dim {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannBreak hn aVal ξ (riemannDim hn aVal + 1) = ⊤ :=
  riemannBreak_of_gt hn aVal ξ (Nat.lt_succ_self _)

/-- If `ξ` is monotone, then `riemannBreak` is monotone on `ℕ`. -/
theorem monotone_riemannBreak {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) :
    Monotone (riemannBreak hn aVal ξ) := by
  intro i j hij; rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · by_cases hj : j ≤ riemannDim hn aVal
    · rw [riemannBreak_def, riemannBreak_def]; split_ifs <;> try omega
      exact EReal.coe_le_coe_iff.mpr (hξ (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij 1)))
    · rw [riemannBreak_of_gt hn aVal ξ (lt_of_not_ge hj)]; exact le_top

/-- For `k ≤ riemannDim hn aVal`, `riemannBreak` is strictly less than `⊤`. -/
theorem riemannBreak_lt_top {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk : k ≤ riemannDim hn aVal) :
    riemannBreak hn aVal ξ k < ⊤ := by
  rw [riemannBreak_def]; split_ifs <;> [exact bot_lt_top; exact EReal.coe_lt_top _]

/-- For `1 ≤ k`, `riemannBreak` is strictly greater than `⊥`. -/
theorem bot_lt_riemannBreak {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ⊥ < riemannBreak hn aVal ξ k := by
  rw [riemannBreak_def]; split_ifs <;> [omega; exact EReal.bot_lt_coe _; exact bot_lt_top]

/-- Extended standard Gaussian cumulative distribution function `F : EReal → ℝ`, sending
`⊥ ↦ 0`, `(x : ℝ) ↦ cdf (gaussianReal 0 1) x`, and `⊤ ↦ 1`. -/
def extGaussCDF : EReal → ℝ := EReal.rec 0 (cdf (gaussianReal 0 1)) 1

/-- Defining formula for `extGaussCDF`. -/
theorem extGaussCDF_def (e : EReal) :
    extGaussCDF e = EReal.rec 0 (cdf (gaussianReal 0 1)) 1 e := by rfl

/-- At `⊥`, `extGaussCDF` vanishes. -/
@[simp] theorem extGaussCDF_bot : extGaussCDF ⊥ = 0 := by rfl

/-- At a real point, `extGaussCDF` is `cdf (gaussianReal 0 1)`. -/
@[simp] theorem extGaussCDF_coe (x : ℝ) : extGaussCDF (x : EReal) = cdf (gaussianReal 0 1) x := by
  rfl

/-- At `⊤`, `extGaussCDF` equals `1`. -/
@[simp] theorem extGaussCDF_top : extGaussCDF ⊤ = 1 := by rfl

/-- `extGaussCDF` is strictly increasing on `EReal`. -/
theorem strictMono_extGaussCDF : StrictMono extGaussCDF := by
  simpa [funext extGaussCDF_def] using strictMono_ereal_gaussCDF

/-- `extGaussCDF` takes values in `[0, 1]`. -/
theorem extGaussCDF_mem_Icc (e : EReal) : extGaussCDF e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e with
  | bot => simp
  | coe x => exact ⟨cdf_nonneg _ x, cdf_le_one _ x⟩
  | top => simp

/-- `extGaussCDF` is nonnegative everywhere. -/
theorem extGaussCDF_nonneg (e : EReal) : 0 ≤ extGaussCDF e := (extGaussCDF_mem_Icc e).1

/-- `extGaussCDF` is bounded above by `1`. -/
theorem extGaussCDF_le_one (e : EReal) : extGaussCDF e ≤ 1 := (extGaussCDF_mem_Icc e).2

/-- As `x → -∞`, `extGaussCDF x → 0`. -/
theorem tendsto_extGaussCDF_atBot : Tendsto (fun x : ℝ ↦ extGaussCDF (x : EReal)) atBot (𝓝 0) :=
  tendsto_cdf_atBot (μ := gaussianReal 0 1)

/-- As `x → +∞`, `extGaussCDF x → 1`. -/
theorem tendsto_extGaussCDF_atTop : Tendsto (fun x : ℝ ↦ extGaussCDF (x : EReal)) atTop (𝓝 1) :=
  tendsto_cdf_atTop (μ := gaussianReal 0 1)

/-- Admissibility of a finite breakpoint vector `ξ : Fin (riemannDim hn aVal) → ℝ`:
`ξ` is monotone (`ξ_1 ≤ ⋯ ≤ ξ_d`) and satisfies `ξ_k < ξ_{k+1}` whenever `0 < a_k`
(with `k + 1 ≤ riemannDim hn aVal`). -/
def IsAdmissibleRiemannVec {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : Prop :=
  Monotone ξ ∧
    ∀ (k : ℕ), k + 1 ≤ riemannDim hn aVal → ∀ (hkn : k < n),
      0 < aVal ⟨k, hkn⟩ → riemannBreak hn aVal ξ k < riemannBreak hn aVal ξ (k + 1)

/-- Defining formula for `IsAdmissibleRiemannVec`. -/
theorem isAdmissibleRiemannVec_def {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    IsAdmissibleRiemannVec hn aVal ξ ↔
      Monotone ξ ∧
        ∀ (k : ℕ), k + 1 ≤ riemannDim hn aVal → ∀ (hkn : k < n),
          0 < aVal ⟨k, hkn⟩ → riemannBreak hn aVal ξ k < riemannBreak hn aVal ξ (k + 1) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleRiemannVec` in terms of consecutive `Fin d` breakpoints. -/
@[simp, grind =]
theorem isAdmissibleRiemannVec_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    IsAdmissibleRiemannVec hn aVal ξ ↔
      Monotone ξ ∧
        ∀ (i : ℕ) (hi : i + 1 < riemannDim hn aVal),
          0 < aVal ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ →
            ξ ⟨i, Nat.lt_of_succ_lt hi⟩ < ξ ⟨i + 1, hi⟩ := by
  constructor
  · rintro ⟨hmono, hgap⟩; refine ⟨hmono, fun i hi ha ↦ ?_⟩
    simpa [riemannBreak_succ hn aVal ξ (Nat.lt_of_succ_lt hi), riemannBreak_succ hn aVal ξ hi]
      using hgap (i + 1) hi (Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)) ha
  · rintro ⟨hmono, hgap⟩; refine ⟨hmono, fun k hk hkn ha ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [riemannBreak_zero, riemannBreak_succ hn aVal ξ hk]; exact EReal.bot_lt_coe _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [riemannBreak_succ hn aVal ξ (Nat.lt_of_succ_lt hk), riemannBreak_succ hn aVal ξ hk,
        EReal.coe_lt_coe_iff]
      exact hgap i hk ha

/-- Consecutive-gap `Fin` formulation of `IsAdmissibleRiemannVec`. -/
theorem isAdmissibleRiemannVec_iff_fin {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    IsAdmissibleRiemannVec hn aVal ξ ↔
      Monotone ξ ∧
        ∀ (i : Fin (riemannDim hn aVal)) (hi : i.val + 1 < riemannDim hn aVal),
          0 < aVal ⟨i.val + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩ →
            ξ i < ξ ⟨i.val + 1, hi⟩ := by
  rw [isAdmissibleRiemannVec_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ha ↦ by simpa using h2 i.val hi ha⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ha ↦ h2 ⟨i, Nat.lt_of_succ_lt hi⟩ hi ha⟩⟩

/-- An admissible vector `ξ` is monotone. -/
theorem IsAdmissibleRiemannVec.monotone {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ) :
    Monotone ξ := hξ.1

/-- For an admissible vector `ξ` and any `k ≤ riemannDim hn aVal` with `k < n` and `0 < a_k`,
`riemannBreak k < riemannBreak (k + 1)`. -/
theorem riemannBreak_lt_succ_of_admissible {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : IsAdmissibleRiemannVec hn aVal ξ)
    {k : ℕ} (hkd : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) :
    riemannBreak hn aVal ξ k < riemannBreak hn aVal ξ (k + 1) := by
  rcases eq_or_lt_of_le hkd with rfl | hk_lt
  · rw [riemannBreak_succ_dim]; exact riemannBreak_lt_top hn aVal ξ le_rfl
  · exact hξ.2 k hk_lt hkn ha

end Breakpoints

/-! ### 3. Self-similar Riemann ansatz -/

section Ansatz

private lemma ereal_sub_div_bot {v a : ℝ} (ha : 0 < a) :
    ((⊥ : EReal) - (v : EReal)) / (a : EReal) = ⊥ := by
  rw [EReal.bot_sub, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]

private lemma ereal_sub_div_top {v a : ℝ} (ha : 0 < a) :
    ((⊤ : EReal) - (v : EReal)) / (a : EReal) = ⊤ := by
  rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]

private lemma ereal_sub_div_coe (x v a : ℝ) :
    ((x : EReal) - (v : EReal)) / (a : EReal) = (((x - v) / a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_div]

/-- Strict positivity of `F((r - v) / a) - F((l - v) / a)` when `0 < a` and `l < r`. -/
theorem cdf_sub_div_pos_of_lt {v a : ℝ} (ha : 0 < a) {l r : EReal} (hlr : l < r) :
    0 < extGaussCDF ((r - (v : EReal)) / (a : EReal)) -
      extGaussCDF ((l - (v : EReal)) / (a : EReal)) :=
  sub_pos.mpr (strictMono_extGaussCDF (strictMono_ereal_sub_div ha hlr))

private def riemannPieceIdx {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) : ℕ :=
  breakPieceIdx (riemannDim hn aVal) (riemannBreak hn aVal ξ) x

private lemma riemannPieceIdx_le {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) :
    riemannPieceIdx hn aVal ξ x ≤ riemannDim hn aVal :=
  breakPieceIdx_le _ _ x

private lemma riemannBreak_pieceIdx_le {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) :
    riemannBreak hn aVal ξ (riemannPieceIdx hn aVal ξ x) ≤ (x : EReal) :=
  break_pieceIdx_le _ (riemannBreak_zero hn aVal ξ) x

private lemma lt_riemannBreak_pieceIdx_succ {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) :
    (x : EReal) < riemannBreak hn aVal ξ (riemannPieceIdx hn aVal ξ x + 1) :=
  lt_break_pieceIdx_succ _ (fun _ hk ↦ riemannBreak_of_gt hn aVal ξ hk) x

private lemma riemannPieceIdx_eq_iff {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (x : ℝ) :
    riemannPieceIdx hn aVal ξ x = k ↔
      riemannBreak hn aVal ξ k ≤ (x : EReal) ∧ (x : EReal) < riemannBreak hn aVal ξ (k + 1) :=
  breakPieceIdx_eq_iff _ (riemannBreak_zero hn aVal ξ) (fun _ h ↦ riemannBreak_of_gt hn aVal ξ h)
    (monotone_riemannBreak hn aVal hξ) hk x

private lemma monotone_riemannPieceIdx {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) : Monotone (riemannPieceIdx hn aVal ξ) :=
  monotone_breakPieceIdx _ _

private def riemannPieceAt {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then
    if 0 < aVal ⟨k, hk⟩ then
      uNode ⟨k, Nat.lt_succ_of_lt hk⟩ +
        (uNode ⟨k + 1, Nat.succ_lt_succ hk⟩ - uNode ⟨k, Nat.lt_succ_of_lt hk⟩) *
          ((extGaussCDF (((x : EReal) - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)) /
           (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)))
    else uNode ⟨k, Nat.lt_succ_of_lt hk⟩
  else uNode (Fin.last n)

/-- Self-similar Riemann ansatz `u(x)` interpolating between `u_k` and `u_{k+1}` via the
standard Gaussian CDF on intervals `(ξ_k, ξ_{k+1})` where `a_k > 0`, and constant `u_k` where
`a_k = 0` or `k = n`. -/
def riemannAnsatz {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) : ℝ :=
  riemannPieceAt hn uNode vVal aVal ξ x (riemannPieceIdx hn aVal ξ x)

/-- Defining formula for `riemannAnsatz`. -/
theorem riemannAnsatz_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      let k := (Finset.range (riemannDim hn aVal + 1)).sup
        (fun j ↦ if riemannBreak hn aVal ξ j ≤ (x : EReal) then j else 0)
      if hk : k < n then
        if 0 < aVal ⟨k, hk⟩ then
          uNode ⟨k, Nat.lt_succ_of_lt hk⟩ +
            (uNode ⟨k + 1, Nat.succ_lt_succ hk⟩ - uNode ⟨k, Nat.lt_succ_of_lt hk⟩) *
              ((extGaussCDF (((x : EReal) - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)) /
               (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)))
        else uNode ⟨k, Nat.lt_succ_of_lt hk⟩
      else uNode (Fin.last n) := by
  simp only [riemannAnsatz, riemannPieceAt, riemannPieceIdx, breakPieceIdx_def]

private lemma riemannAnsatz_eq_of_pieceIdx {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) {k : ℕ}
    (hk_eq : riemannPieceIdx hn aVal ξ x = k) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      if hk : k < n then
        if 0 < aVal ⟨k, hk⟩ then
          uNode ⟨k, Nat.lt_succ_of_lt hk⟩ +
            (uNode ⟨k + 1, Nat.succ_lt_succ hk⟩ - uNode ⟨k, Nat.lt_succ_of_lt hk⟩) *
              ((cdf (gaussianReal 0 1) ((x - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)) /
               (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hk⟩) / aVal ⟨k, hk⟩)))
        else uNode ⟨k, Nat.lt_succ_of_lt hk⟩
      else uNode (Fin.last n) := by
  unfold riemannAnsatz riemannPieceAt; rw [hk_eq]; simp [ereal_sub_div_coe, extGaussCDF_coe]

/-- Evaluation of `riemannAnsatz` on `[ξ_k, ξ_{k+1})` when `k < n` and `0 < a_k`. -/
theorem riemannAnsatz_eq_of_mem_Ico_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k ≤ (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ +
        (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) *
          ((cdf (gaussianReal 0 1) ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)) /
           (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) := by
  rw [riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x
    ((riemannPieceIdx_eq_iff hn aVal hξ hk x).mpr ⟨hx1, hx2⟩)]
  simp [hkn, ha]

/-- Evaluation of `riemannAnsatz` on `[ξ_k, ξ_{k+1})` when `a_k ≤ 0` or `k = n`. -/
theorem riemannAnsatz_eq_of_mem_Ico_zero {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (ha : ∀ (hkn : k < n), aVal ⟨k, hkn⟩ ≤ 0) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k ≤ (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩ := by
  rw [riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x
    ((riemannPieceIdx_eq_iff hn aVal hξ hk x).mpr ⟨hx1, hx2⟩)]
  split_ifs with hkn hpos
  · exact (not_lt_of_ge (ha hkn) hpos).elim
  · rfl
  · exact congrArg uNode (Fin.ext (by
      have := le_antisymm (hk.trans (riemannDim_le hn aVal)) (le_of_not_gt hkn); simp [this]))

/-- Evaluation of `riemannAnsatz` on `(ξ_k, ξ_{k+1})` in the positive-diffusion case. -/
theorem riemannAnsatz_eq_of_mem_Ioo_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ +
        (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) *
          ((cdf (gaussianReal 0 1) ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)) /
           (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
            extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) :=
  riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ hk hkn ha hx1.le hx2

/-- Evaluation of `riemannAnsatz` on `(ξ_k, ξ_{k+1})` in the zero-diffusion or terminal case. -/
theorem riemannAnsatz_eq_of_mem_Ioo_zero {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (ha : ∀ (hkn : k < n), aVal ⟨k, hkn⟩ ≤ 0) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩ :=
  riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hk ha hx1.le hx2

/-- Exact piece formula on `(ξ_k, ξ_{k+1})` uniting the diffusive and degenerate branches. -/
theorem riemannAnsatz_eq_of_mem_Ioo {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      if hkn : k < n then
        if 0 < aVal ⟨k, hkn⟩ then
          uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ +
            (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) *
              ((cdf (gaussianReal 0 1) ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)) /
               (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
                extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)))
        else uNode ⟨k, Nat.lt_succ_of_lt hkn⟩
      else uNode (Fin.last n) :=
  riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x
    ((riemannPieceIdx_eq_iff hn aVal hξ hk x).mpr ⟨hx1.le, hx2⟩)

/-- On `(ξ_k, ξ_{k+1})` with `0 < a_k`, `riemannAnsatz` lies strictly inside `(u_k, u_{k+1})`. -/
theorem riemannAnsatz_mem_Ioo_of_mem_Ioo_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x ∈
      Set.Ioo (uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩) := by
  rw [riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hk hkn ha hx1 hx2]
  have hr := gaussCDF_ratio_mem_Ioo (v := vVal ⟨k, hkn⟩) ha hx1 hx2
  simp only [← funext extGaussCDF_def] at hr
  have hdu : 0 < uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ :=
    sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  exact ⟨by linarith [mul_pos hdu hr.1], by linarith [mul_lt_of_lt_one_right hdu hr.2]⟩

private lemma riemannAnsatz_mem_Icc_of_pieceIdx {n : ℕ} (hn : 0 < n) {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) {k : ℕ}
    (hk_eq : riemannPieceIdx hn aVal ξ x = k) :
    uNode ⟨k, Nat.lt_succ_of_le (hk_eq ▸ riemannPieceIdx_le hn aVal ξ x |>.trans
        (riemannDim_le hn aVal))⟩ ≤
      riemannAnsatz hn uNode vVal aVal ξ x ∧
    (∀ hkn : k < n, riemannAnsatz hn uNode vVal aVal ξ x ≤
      uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩) := by
  have hk_le : k ≤ riemannDim hn aVal := hk_eq ▸ riemannPieceIdx_le hn aVal ξ x
  have hbr1 : riemannBreak hn aVal ξ k ≤ (x : EReal) :=
    hk_eq ▸ riemannBreak_pieceIdx_le hn aVal ξ x
  have hbr2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1) :=
    hk_eq ▸ lt_riemannBreak_pieceIdx_succ hn aVal ξ x
  rw [riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x hk_eq]
  split_ifs with hkn ha
  · have hr := gaussCDF_ratio_mem_Icc (v := vVal ⟨k, hkn⟩) ha hbr1 hbr2.le (hbr1.trans_lt hbr2)
    simp only [← funext extGaussCDF_def] at hr
    have hdu : 0 ≤ uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ :=
      sub_nonneg.mpr (hu_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)))
    exact ⟨by linarith [mul_nonneg hdu hr.1], fun _ ↦ by linarith [mul_le_of_le_one_right hdu hr.2]⟩
  · exact ⟨le_rfl, fun _ ↦ hu_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))⟩
  · have hkn_eq : k = n := le_antisymm (hk_le.trans (riemannDim_le hn aVal)) (le_of_not_gt hkn)
    exact ⟨by rw [show (⟨k, _⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hkn_eq],
      fun hk_absurd ↦ (hkn hk_absurd).elim⟩

/-- `riemannAnsatz` is monotone on `ℝ`. -/
theorem monotone_riemannAnsatz {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    Monotone (riemannAnsatz hn uNode vVal aVal ξ) := by
  intro x y hxy
  set kx := riemannPieceIdx hn aVal ξ x
  rcases eq_or_lt_of_le (monotone_riemannPieceIdx hn aVal ξ hxy) with hkeq | hklt
  · rw [riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x rfl,
      riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ y hkeq.symm]
    split_ifs with hkn ha
    · have hbr1 := riemannBreak_pieceIdx_le hn aVal ξ x
      have hbr2 : (y : EReal) < riemannBreak hn aVal ξ (kx + 1) := by
        dsimp only [kx]; rw [hkeq]; exact lt_riemannBreak_pieceIdx_succ hn aVal ξ y
      have hden := cdf_sub_div_pos_of_lt (v := vVal ⟨kx, hkn⟩) ha
        (hbr1.trans_lt ((EReal.coe_le_coe_iff.mpr hxy).trans_lt hbr2))
      have hdu : 0 ≤ uNode ⟨kx + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨kx, Nat.lt_succ_of_lt hkn⟩ :=
        sub_nonneg.mpr (hu_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ kx)))
      have hcdf := monotone_cdf (gaussianReal 0 1)
        (div_le_div_of_nonneg_right (sub_le_sub_right hxy (vVal ⟨kx, hkn⟩)) ha.le)
      gcongr
    · exact le_rfl
    · exact le_rfl
  · have hkx_n : kx < n := lt_of_lt_of_le hklt
      ((riemannPieceIdx_le hn aVal ξ y).trans (riemannDim_le hn aVal))
    exact ((riemannAnsatz_mem_Icc_of_pieceIdx hn hu_mono vVal ξ x rfl).2 hkx_n).trans
      ((hu_mono.monotone (Fin.mk_le_mk.mpr hklt)).trans
        (riemannAnsatz_mem_Icc_of_pieceIdx hn hu_mono vVal ξ y rfl).1)

/-- Global range bound: `u_0 ≤ riemannAnsatz ... x ≤ u_n` for all `x : ℝ`. -/
theorem riemannAnsatz_mem_Icc {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) (x : ℝ) :
    riemannAnsatz hn uNode vVal aVal ξ x ∈ Set.Icc (uNode 0) (uNode (Fin.last n)) := by
  have hk_le : riemannPieceIdx hn aVal ξ x ≤ n :=
    (riemannPieceIdx_le hn aVal ξ x).trans (riemannDim_le hn aVal)
  have hpair := riemannAnsatz_mem_Icc_of_pieceIdx hn hu_mono vVal ξ x rfl
  refine ⟨(hu_mono.monotone (Fin.zero_le _)).trans hpair.1, ?_⟩
  by_cases hkn : riemannPieceIdx hn aVal ξ x < n
  · exact (hpair.2 hkn).trans (hu_mono.monotone (Fin.mk_le_mk.mpr hkn))
  · have heq : riemannPieceIdx hn aVal ξ x = n := le_antisymm hk_le (le_of_not_gt hkn)
    rw [riemannAnsatz_eq_of_pieceIdx hn uNode vVal aVal ξ x heq, dite_eq_right_iff.mpr (by omega)]

/-- `riemannAnsatz` is Borel measurable. -/
theorem measurable_riemannAnsatz {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) : Measurable (riemannAnsatz hn uNode vVal aVal ξ) :=
  (monotone_riemannAnsatz hu_mono vVal ξ).measurable

/-- `riemannAnsatz` belongs to `L^∞(ℝ)`. -/
theorem memLp_top_riemannAnsatz {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    (ξ : Fin (riemannDim hn aVal) → ℝ) : MemLp (riemannAnsatz hn uNode vVal aVal ξ) ⊤ volume := by
  refine memLp_top_of_bound (measurable_riemannAnsatz hu_mono vVal ξ).aestronglyMeasurable
    (max |uNode 0| |uNode (Fin.last n)|) (ae_of_all _ fun x ↦ ?_)
  have hx := riemannAnsatz_mem_Icc hu_mono vVal ξ x
  rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hx.1 hx.2

/-- As `x → -∞`, `riemannAnsatz` converges to `u_0`. -/
theorem tendsto_riemannAnsatz_atBot {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) :
    Tendsto (riemannAnsatz hn uNode vVal aVal ξ) atBot (𝓝 (uNode 0)) := by
  have hev : ∀ᶠ x : ℝ in atBot, (x : EReal) < riemannBreak hn aVal ξ 1 := by
    obtain ⟨b, _, hb⟩ := EReal.lt_iff_exists_real_btwn.mp (bot_lt_riemannBreak hn aVal ξ le_rfl)
    exact (eventually_lt_atBot b).mono fun x hx ↦ (EReal.coe_lt_coe_iff.mpr hx).trans hb
  by_cases ha : 0 < aVal ⟨0, hn⟩
  · have hbot0 : extGaussCDF ((riemannBreak hn aVal ξ 0 - vVal ⟨0, hn⟩) / aVal ⟨0, hn⟩) = 0 := by
      rw [riemannBreak_zero, ereal_sub_div_bot ha, extGaussCDF_bot]
    have hlim := tendsto_pieceGauss_atBot (uNode ⟨0, Nat.lt_succ_of_lt hn⟩)
      (uNode ⟨1, Nat.succ_lt_succ hn⟩) (vVal ⟨0, hn⟩) (aVal ⟨0, hn⟩)
      (extGaussCDF ((riemannBreak hn aVal ξ 1 - vVal ⟨0, hn⟩) / aVal ⟨0, hn⟩)) ha
    simp only [sub_zero] at hlim
    refine hlim.congr' (hev.mono fun x hx ↦ ?_)
    have heq := riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ (Nat.zero_le _) hn ha (by simp) hx
    rw [hbot0, sub_zero, sub_zero] at heq; exact heq.symm
  · exact tendsto_const_nhds.congr' (hev.mono fun x hx ↦
      (riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ (Nat.zero_le _)
        (fun _ ↦ not_lt.mp ha) (by simp) hx).symm)

/-- As `x → +∞`, `riemannAnsatz` converges to `u_n`. -/
theorem tendsto_riemannAnsatz_atTop {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) :
    Tendsto (riemannAnsatz hn uNode vVal aVal ξ) atTop (𝓝 (uNode (Fin.last n))) := by
  let d := riemannDim hn aVal
  have hev : ∀ᶠ x : ℝ in atTop, riemannBreak hn aVal ξ d ≤ (x : EReal) := by
    obtain ⟨b, hb, _⟩ := EReal.lt_iff_exists_real_btwn.mp (riemannBreak_lt_top hn aVal ξ le_rfl)
    exact (eventually_ge_atTop b).mono fun x hx ↦ hb.le.trans (EReal.coe_le_coe_iff.mpr hx)
  by_cases ha : 0 < aVal ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · have hd_eq : d = n - 1 := riemannDim_of_pos hn ha
    have hdn : d < n := hd_eq ▸ Nat.sub_lt hn zero_lt_one
    have had : 0 < aVal ⟨d, hdn⟩ := by
      simpa [show (⟨d, hdn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from Fin.ext hd_eq]
        using ha
    have htop1 : extGaussCDF ((riemannBreak hn aVal ξ (d + 1) - vVal ⟨d, hdn⟩) / aVal ⟨d, hdn⟩) =
        1 := by
      rw [show riemannBreak hn aVal ξ (d + 1) = ⊤ from riemannBreak_succ_dim hn aVal ξ,
        ereal_sub_div_top had, extGaussCDF_top]
    have hden := (cdf_sub_div_pos_of_lt (v := vVal ⟨d, hdn⟩) had
      (l := riemannBreak hn aVal ξ d) (r := riemannBreak hn aVal ξ (d + 1)) (by
        rw [show riemannBreak hn aVal ξ (d + 1) = ⊤ from riemannBreak_succ_dim hn aVal ξ]
        exact riemannBreak_lt_top hn aVal ξ le_rfl)).ne'
    have hlast : (⟨d + 1, Nat.succ_lt_succ hdn⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp [hd_eq, Nat.sub_add_cancel hn])
    have hlim := tendsto_pieceGauss_atTop (uNode ⟨d, Nat.lt_succ_of_lt hdn⟩)
      (uNode ⟨d + 1, Nat.succ_lt_succ hdn⟩) (vVal ⟨d, hdn⟩) (aVal ⟨d, hdn⟩)
      (extGaussCDF ((riemannBreak hn aVal ξ d - vVal ⟨d, hdn⟩) / aVal ⟨d, hdn⟩)) had
      (by simpa [htop1] using hden)
    rw [hlast] at hlim
    refine hlim.congr' (hev.mono fun x hx ↦ ?_)
    have heq := riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ le_rfl hdn had hx
      (by rw [show riemannBreak hn aVal ξ (d + 1) = ⊤ from riemannBreak_succ_dim hn aVal ξ]
          exact EReal.coe_lt_top x)
    rw [htop1, hlast] at heq; exact heq.symm
  · have hd_eq : d = n := riemannDim_of_nonpos hn (not_lt.mp ha)
    refine tendsto_const_nhds.congr' (hev.mono fun x hx ↦ ?_)
    have heq := riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ le_rfl
      (fun hkn ↦ (not_lt_of_ge (by omega : n ≤ d) hkn).elim) hx
      (by rw [show riemannBreak hn aVal ξ (d + 1) = ⊤ from riemannBreak_succ_dim hn aVal ξ]
          exact EReal.coe_lt_top x)
    rw [show (⟨d, Nat.lt_succ_of_le (riemannDim_le hn aVal)⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext hd_eq] at heq
    exact heq.symm

/-- `riemannAnsatz` is right-continuous (`𝓝[≥] x`) at every `x : ℝ`. -/
theorem continuousWithinAt_riemannAnsatz_Ici {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    (x : ℝ) : ContinuousWithinAt (riemannAnsatz hn uNode vVal aVal ξ) (Set.Ici x) x := by
  set k := riemannPieceIdx hn aVal ξ x
  have hk_le : k ≤ riemannDim hn aVal := breakPieceIdx_le _ _ x
  have h1 : riemannBreak hn aVal ξ k ≤ (x : EReal) :=
    break_pieceIdx_le _ (riemannBreak_zero hn aVal ξ) x
  have h2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1) :=
    lt_break_pieceIdx_succ _ (fun _ h ↦ riemannBreak_of_gt hn aVal ξ h) x
  obtain ⟨b, hxb, hb2⟩ := EReal.lt_iff_exists_real_btwn.mp h2
  have hev : ∀ᶠ (y : ℝ) in 𝓝[Set.Ici x] x,
      riemannBreak hn aVal ξ k ≤ (y : EReal) ∧ (y : EReal) < riemannBreak hn aVal ξ (k + 1) :=
    eventually_of_mem (Ico_mem_nhdsGE (EReal.coe_lt_coe_iff.mp hxb)) fun y hy ↦
      ⟨h1.trans (EReal.coe_le_coe_iff.mpr hy.1), (EReal.coe_lt_coe_iff.mpr hy.2).trans hb2⟩
  by_cases hkn : k < n
  · by_cases ha : 0 < aVal ⟨k, hkn⟩
    · exact (continuous_pieceGauss _ _ _ _ _ _).continuousWithinAt.congr_of_eventuallyEq
        (hev.mono fun y hy ↦ riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ hk_le hkn ha hy.1 hy.2)
        (riemannAnsatz_eq_of_mem_Ico_pos uNode vVal hξ hk_le hkn ha h1 h2)
    · exact continuousWithinAt_const.congr_of_eventuallyEq (hev.mono fun y hy ↦
          riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hk_le (fun _ ↦ not_lt.mp ha) hy.1 hy.2)
        (riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hk_le (fun _ ↦ not_lt.mp ha) h1 h2)
  · exact continuousWithinAt_const.congr_of_eventuallyEq (hev.mono fun y hy ↦
        riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hk_le (fun h ↦ (hkn h).elim) hy.1 hy.2)
      (riemannAnsatz_eq_of_mem_Ico_zero uNode vVal hξ hk_le (fun h ↦ (hkn h).elim) h1 h2)

/-- `riemannAnsatz` is continuous from the right (`𝓝[>] x`) at every `x : ℝ`. -/
theorem continuousWithinAt_riemannAnsatz_Ioi {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    (x : ℝ) : ContinuousWithinAt (riemannAnsatz hn uNode vVal aVal ξ) (Set.Ioi x) x :=
  (continuousWithinAt_riemannAnsatz_Ici uNode vVal hξ x).mono Set.Ioi_subset_Ici_self

private lemma isOpen_preimage_Ioo_riemannBreak {n : ℕ} (hn : 0 < n) (aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℕ) :
    IsOpen (Real.toEReal ⁻¹' Set.Ioo (riemannBreak hn aVal ξ k) (riemannBreak hn aVal ξ (k + 1))) :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

/-- `riemannAnsatz` is `C^∞` on every open interval `(ξ_k, ξ_{k+1})`. -/
theorem contDiffOn_riemannAnsatz_Ioo {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (m : ℕ∞) :
    ContDiffOn ℝ m (riemannAnsatz hn uNode vVal aVal ξ)
      (Real.toEReal ⁻¹' Set.Ioo (riemannBreak hn aVal ξ k) (riemannBreak hn aVal ξ (k + 1))) := by
  by_cases hkn : k < n
  · by_cases ha : 0 < aVal ⟨k, hkn⟩
    · exact (contDiff_pieceGauss m _ _ _ _ _ _).contDiffOn.congr fun x hx ↦
        riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hk hkn ha hx.1 hx.2
    · exact (contDiffOn_const (c := uNode ⟨k, Nat.lt_succ_of_lt hkn⟩)).congr fun x hx ↦
        riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk (fun _ ↦ not_lt.mp ha) hx.1 hx.2
  · exact (contDiffOn_const
        (c := uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩)).congr
      fun x hx ↦ riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk (fun h ↦ (hkn h).elim) hx.1 hx.2

/-- First derivative of `riemannAnsatz` on `(ξ_k, ξ_{k+1})` when `0 < a_k`. -/
theorem hasDerivAt_riemannAnsatz_Ioo_pos {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    HasDerivAt (riemannAnsatz hn uNode vVal aVal ξ)
      ((uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
        (aVal ⟨k, hkn⟩ *
          (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
           extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
        gaussianPDFReal 0 1 ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)) x := by
  let D := extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
    extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)
  let L := extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)
  have hden := (cdf_sub_div_pos_of_lt (v := vVal ⟨k, hkn⟩) ha (hx1.trans hx2)).ne'
  refine (hasDerivAt_pieceGauss (uNode ⟨k, Nat.lt_succ_of_lt hkn⟩)
      (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩) (vVal ⟨k, hkn⟩) (aVal ⟨k, hkn⟩) L D x ha.ne'
      hden).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun y hy ↦ riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hk hkn ha hy.1 hy.2)

/-- First derivative of `riemannAnsatz` on `(ξ_k, ξ_{k+1})` when `a_k ≤ 0` or `k = n`. -/
theorem hasDerivAt_riemannAnsatz_Ioo_zero {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (ha : ∀ (hkn : k < n), aVal ⟨k, hkn⟩ ≤ 0) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    HasDerivAt (riemannAnsatz hn uNode vVal aVal ξ) 0 x :=
  (hasDerivAt_const x
      (uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩)).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun _ hy ↦ riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk ha hy.1 hy.2)

/-- Strict positivity of `deriv u x` on `(ξ_k, ξ_{k+1})` when `0 < a_k`. -/
theorem deriv_riemannAnsatz_pos_of_mem_Ioo {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    0 < deriv (riemannAnsatz hn uNode vVal aVal ξ) x := by
  rw [(hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ hk hkn ha hx1 hx2).deriv]
  have hdu : 0 < uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ :=
    sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
  have hden := cdf_sub_div_pos_of_lt (v := vVal ⟨k, hkn⟩) ha (hx1.trans hx2)
  have hpdf := gaussianPDFReal_pos 0 1 ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) one_ne_zero
  positivity

/-- Classical self-similar parabolic ODE `(v_k - x) u'(x) - a_k^2 u''(x) = 0` on `(ξ_k, ξ_{k+1})`
when `0 < a_k`. -/
theorem riemannAnsatz_ode_of_mem_Ioo {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    (vVal ⟨k, hkn⟩ - x) * deriv (riemannAnsatz hn uNode vVal aVal ξ) x -
      aVal ⟨k, hkn⟩ ^ 2 * deriv^[2] (riemannAnsatz hn uNode vVal aVal ξ) x = 0 := by
  let L := extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩)
  let D := extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) - L
  have hden := (cdf_sub_div_pos_of_lt (v := vVal ⟨k, hkn⟩) ha (hx1.trans hx2)).ne'
  let f : ℝ → ℝ := fun y ↦ uNode ⟨k, Nat.lt_succ_of_lt hkn⟩ +
    (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) *
      ((cdf (gaussianReal 0 1) ((y - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) - L) / D)
  have hev : ∀ᶠ y in 𝓝 x, riemannAnsatz hn uNode vVal aVal ξ y = f y :=
    eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun y hy ↦ riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hk hkn ha hy.1 hy.2
  have hd1 : deriv (riemannAnsatz hn uNode vVal aVal ξ) =ᶠ[𝓝 x] deriv f :=
    Filter.EventuallyEq.deriv hev
  rw [hd1.eq_of_nhds]; change _ * _ - _ * deriv (deriv (riemannAnsatz hn uNode vVal aVal ξ)) x = 0
  rw [hd1.deriv_eq]; exact pieceGauss_ode _ _ _ _ L D x ha.ne' hden

/-- Local derivative of the advective flux `φ ∘ u` on `(ξ_k, ξ_{k+1})` when `0 < a_k`. -/
theorem hasDerivAt_flux_riemannAnsatz_Ioo_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y, pwConstV uNode vVal s)
      (vVal ⟨k, hkn⟩ * deriv (riemannAnsatz hn uNode vVal aVal ξ) x) x := by
  rw [pwConstV_eq_pwConst]
  have hu := hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ hk hkn ha hx1 hx2; rw [hu.deriv]
  exact hasDerivAt_pwConst_comp_piece hu_mono vVal (k := ⟨k, hkn⟩) hu
    (eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun y hy ↦ Set.Ioo_subset_Icc_self
        (riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hξ hk hkn ha hy.1 hy.2))

/-- Local derivative of the diffusion potential `A ∘ u` on `(ξ_k, ξ_{k+1})` when `0 < a_k`. -/
theorem hasDerivAt_diffFlux_riemannAnsatz_Ioo_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    HasDerivAt
      (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y, pwConstA uNode aVal s ^ 2)
      (aVal ⟨k, hkn⟩ ^ 2 * deriv (riemannAnsatz hn uNode vVal aVal ξ) x) x := by
  have heq : (fun s ↦ pwConstA uNode aVal s ^ 2) = pwConst uNode (fun j ↦ aVal j ^ 2) :=
    funext fun s ↦ by rw [pwConstA_eq_pwConst, pwConst_sq_eq hu_mono aVal s]
  simp only [heq]
  have hu := hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ hk hkn ha hx1 hx2; rw [hu.deriv]
  exact hasDerivAt_pwConst_comp_piece hu_mono (fun j ↦ aVal j ^ 2) (k := ⟨k, hkn⟩) hu
    (eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun y hy ↦ Set.Ioo_subset_Icc_self
        (riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hξ hk hkn ha hy.1 hy.2))

/-- Closed-form derivative `A(u)'(x)` on `(ξ_k, ξ_{k+1})` when `0 < a_k`. -/
theorem deriv_diffFlux_riemannAnsatz_Ioo_pos {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) (hkn : k < n) (ha : 0 < aVal ⟨k, hkn⟩) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    deriv (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y,
        pwConstA uNode aVal s ^ 2) x =
      (aVal ⟨k, hkn⟩ * (uNode ⟨k + 1, Nat.succ_lt_succ hkn⟩ - uNode ⟨k, Nat.lt_succ_of_lt hkn⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (k + 1) - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) -
         extGaussCDF ((riemannBreak hn aVal ξ k - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩))) *
        gaussianPDFReal 0 1 ((x - vVal ⟨k, hkn⟩) / aVal ⟨k, hkn⟩) := by
  rw [(hasDerivAt_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hk hkn ha hx1 hx2).deriv,
    (hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ hk hkn ha hx1 hx2).deriv]
  field_simp [ha.ne']

/-- Vanishing derivative of `A ∘ u` on `(ξ_k, ξ_{k+1})` when `a_k ≤ 0` or `k = n`. -/
theorem hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) (ha : ∀ (hkn : k < n), aVal ⟨k, hkn⟩ ≤ 0) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y,
      pwConstA uNode aVal s ^ 2) 0 x :=
  (hasDerivAt_const x (∫ s in (0 : ℝ)..uNode
      ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩,
      pwConstA uNode aVal s ^ 2)).congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩)
      fun _ hy ↦ by dsimp only; rw [riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk ha hy.1 hy.2])

/-- Conservative self-similar ODE `deriv (φ ∘ u) x - x * deriv u x - deriv^[2] (A ∘ u) x = 0`
on EVERY open interval `(ξ_k, ξ_{k+1})`. -/
theorem riemannAnsatz_conservative_ode_of_mem_Ioo {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) {k : ℕ}
    (hk : k ≤ riemannDim hn aVal) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    deriv (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y, pwConstV uNode vVal s) x -
      x * deriv (riemannAnsatz hn uNode vVal aVal ξ) x -
      deriv^[2] (fun y ↦ ∫ s in (0 : ℝ)..riemannAnsatz hn uNode vVal aVal ξ y,
        pwConstA uNode aVal s ^ 2) x = 0 := by
  have hmem := (isOpen_preimage_Ioo_riemannBreak hn aVal ξ k).mem_nhds ⟨hx1, hx2⟩
  have heqA : (fun s ↦ pwConstA uNode aVal s ^ 2) = pwConst uNode (fun j ↦ aVal j ^ 2) :=
    funext fun s ↦ by rw [pwConstA_eq_pwConst, pwConst_sq_eq hu_mono aVal s]
  rw [pwConstV_eq_pwConst]; simp only [heqA]
  by_cases hpos : ∃ hkn : k < n, 0 < aVal ⟨k, hkn⟩
  · obtain ⟨hkn, ha⟩ := hpos
    have hden := (cdf_sub_div_pos_of_lt (v := vVal ⟨k, hkn⟩) ha (hx1.trans hx2)).ne'
    exact pieceGauss_conservative_ode hu_mono vVal aVal (k := ⟨k, hkn⟩) _ _ x ha.ne' hden
      (eventually_of_mem hmem fun _ hy ↦ Set.Ioo_subset_Icc_self
        (riemannAnsatz_mem_Ioo_of_mem_Ioo_pos hu_mono vVal hξ hk hkn ha hy.1 hy.2))
      (eventually_of_mem hmem fun _ hy ↦
        riemannAnsatz_eq_of_mem_Ioo_pos uNode vVal hξ hk hkn ha hy.1 hy.2)
  · have ha0 : ∀ hkn : k < n, aVal ⟨k, hkn⟩ ≤ 0 := fun hkn ↦ not_lt.mp fun hp ↦ hpos ⟨hkn, hp⟩
    exact const_conservative_ode uNode vVal aVal _ x (eventually_of_mem hmem fun _ hy ↦
      riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk ha0 hy.1 hy.2)

/-- Initial trace in `L^1_{loc}(ℝ)` as `t → 0+`: `u(x / t)` converges on every compact
interval `[c₁, c₂]` to the Riemann datum `if x < 0 then u_0 else u_n`. -/
theorem tendsto_integral_abs_riemannAnsatz_sub_initial {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {aVal : Fin n → ℝ} {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) (c₁ c₂ : ℝ) :
    Tendsto
      (fun t : ℝ ↦ ∫ x in Set.Icc c₁ c₂,
        |riemannAnsatz hn uNode vVal aVal ξ (x / t) -
          (if x < 0 then uNode 0 else uNode (Fin.last n))|)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_abs_monotone_initial (measurable_riemannAnsatz hu_mono vVal ξ)
    (riemannAnsatz_mem_Icc hu_mono vVal ξ) (hu_mono.monotone (Fin.zero_le _))
    (tendsto_riemannAnsatz_atBot uNode vVal hξ) (tendsto_riemannAnsatz_atTop uNode vVal hξ) c₁ c₂

end Ansatz

end Papers.arxiv_2301_13292
