module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18929.Basic

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multi-Node `Clip21-GD`: Iterates, Lyapunov Function, and Auxiliary Claims

Formalization, under standard Lean axioms, of the multi-node `Clip21-GD` state recursion, worker
control variates, Lyapunov potential, per-worker residual and average-velocity bounds, and the
counterexample to the literal implicit stepsize inequality in `arXiv:2305.18929v1`.

## Main declarations

* `Papers.arxiv_2305_18929.multiNodeState`, `Papers.arxiv_2305_18929.multiNodeIter`,
  `Papers.arxiv_2305_18929.multiNodeVel`, `Papers.arxiv_2305_18929.multiNodePrevVel`,
  `Papers.arxiv_2305_18929.multiNodeAvgVel`, `Papers.arxiv_2305_18929.multiNodeMaxGradNorm`,
  `Papers.arxiv_2305_18929.multiNodeEta`, `Papers.arxiv_2305_18929.multiNodeLyapunovCoeff`,
  `Papers.arxiv_2305_18929.two_mul_eta_le_denom`,
  `Papers.arxiv_2305_18929.multiNodeLyapunov`: coupled multi-node `Clip21-GD` state, iterates
  `x_k`, worker control variates `v_k^i`, average velocity `v_k`, guarded clipping factor `η`,
  Lyapunov denominator bound, and Lyapunov function `φ_k`.
* `Papers.arxiv_2305_18929.multiNode_norm_grad_sub_vel_le`,
  `Papers.arxiv_2305_18929.multiNode_norm_avgVel_zero_le_of_le`,
  `Papers.arxiv_2305_18929.multiNode_norm_avgVel_zero_le`,
  `Papers.arxiv_2305_18929.multiNode_norm_avgVel_succ_le`,
  `Papers.arxiv_2305_18929.multiNode_norm_avgVel_le_of_pos`,
  `Papers.arxiv_2305_18929.multiNode_four_mul_LMax_mul_sqrt_le`: per-worker residual recursion,
  initial and inductive average-velocity bounds, and radical-linear stepsize inequality.
* `Papers.arxiv_2305_18929.not_exists_pos_stepsize_multiNode_literal`: counterexample to the
  literal implicit stepsize bound `γ ≤ φ_0(γ) / (B - τ)^2`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5 (Algorithm 2, lines 383–399) and Section 5.2 (Lemma 5.4 Lyapunov potential, lines
  492–507): `multiNodeState`, `multiNodeIter`, `multiNodeVel`, `multiNodePrevVel`,
  `multiNodeAvgVel`, `multiNodeMaxGradNorm`, `multiNodeEta`, `multiNodeLyapunovCoeff`,
  `multiNodeLyapunov`.
* Appendix I.1 (Claim I.1, lines 1357–1363): `multiNode_norm_grad_sub_vel_le`.
* Appendix I.1 (Claim I.2, lines 1379–1384): `multiNode_norm_avgVel_zero_le_of_le`,
  `multiNode_norm_avgVel_zero_le`.
* Appendix I.1 (Claim I.3, lines 1403–1409): `multiNode_norm_avgVel_succ_le`,
  `multiNode_norm_avgVel_le_of_pos`.
* Appendix I.1 (Claim I.4, lines 1445–1455): `multiNode_four_mul_LMax_mul_sqrt_le`.

## Formalization Notes

* In Lemma 5.4, Equation (13) (lines 499–506 of `Clip21-neurIPS.tex`), the first stepsize bound
  `γ ≤ φ_0 / (B - τ)^2` is implicit in `γ` because `φ_0 = F_0 + A * D_0^2` with
  `A = γ / (2 * (1 - (1 - η) * (1 - η / 2)))`. When `F_0 = 0` and `(B - τ)^2 > c_η * D_0^2`
  (e.g. `n = 2`, `τ = 1`, `f_0(x) = (x - 2)^2 / 2`, `f_1(x) = (x + 2)^2 / 2`, `x_0 = 0`,
  `f_inf = 2`, where `B = 2 > τ` and `φ_0(γ) = (4 / 5) * γ`), no `γ > 0` satisfies the literal
  bound (`not_exists_pos_stepsize_multiNode_literal`), and `B = τ` makes `(B - τ)^2 = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

private lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [show (Real.sqrt a + Real.sqrt b) ^ 2 =
      Real.sqrt a ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) + Real.sqrt b ^ 2 by ring,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-! ### Multi-node `Clip21-GD` state, iterates, velocities, and Lyapunov function -/

section MultiNodeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coupled multi-node `Clip21-GD` state `(x_k, v_k)` at iteration `k : ℕ` (0-indexed:
`x_0` is the initial iterate and `v_0^i = vInit i + clip τ (gradient (f i) x_0 - vInit i)`). -/
def multiNodeState {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) :
    ℕ → E × (Fin n → E)
  | 0 => (x₀, fun i ↦ vInit i + clip τ (gradient (f i) x₀ - vInit i))
  | k + 1 =>
      let st := multiNodeState f γ τ x₀ vInit k
      (st.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, st.2 i),
        fun i ↦ st.2 i + clip τ (gradient (f i)
          (st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, st.2 j)) - st.2 i))

/-- Unfolding formula for `multiNodeState` at `0`. -/
@[simp, grind =] theorem multiNodeState_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) : multiNodeState f γ τ x₀ vInit 0 =
      (x₀, fun i ↦ vInit i + clip τ (gradient (f i) x₀ - vInit i)) := by rfl

/-- Unfolding formula for `multiNodeState` at `k + 1`. -/
@[simp, grind =] theorem multiNodeState_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) : multiNodeState f γ τ x₀ vInit (k + 1) =
      let st := multiNodeState f γ τ x₀ vInit k
      (st.1 - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, st.2 i),
        fun i ↦ st.2 i + clip τ (gradient (f i)
          (st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, st.2 j)) - st.2 i)) := by rfl

/-- Multi-node `Clip21-GD` iterate `x_k`. -/
def multiNodeIter {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    E := (multiNodeState f γ τ x₀ vInit k).1

/-- Unfolding formula for `multiNodeIter`. -/
theorem multiNodeIter_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : multiNodeIter f γ τ x₀ vInit k = (multiNodeState f γ τ x₀ vInit k).1 := by rfl

/-- Per-worker multi-node `Clip21-GD` gradient shift `v_k^i`. -/
def multiNodeVel {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    Fin n → E := (multiNodeState f γ τ x₀ vInit k).2

/-- Unfolding formula for `multiNodeVel`. -/
theorem multiNodeVel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : multiNodeVel f γ τ x₀ vInit k = (multiNodeState f γ τ x₀ vInit k).2 := by rfl

/-- Average multi-node `Clip21-GD` gradient estimator `v_k = (n : ℝ)⁻¹ • ∑ i, v_k^i`. -/
def multiNodeAvgVel {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    E := (n : ℝ)⁻¹ • ∑ i : Fin n, multiNodeVel f γ τ x₀ vInit k i

/-- Unfolding formula for `multiNodeAvgVel`. -/
theorem multiNodeAvgVel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : multiNodeAvgVel f γ τ x₀ vInit k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, multiNodeVel f γ τ x₀ vInit k i := by rfl

/-- Initial iterate `multiNodeIter ... 0 = x₀`. -/
@[simp, grind =] theorem multiNodeIter_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) : multiNodeIter f γ τ x₀ vInit 0 = x₀ := by rfl

/-- Iterate recursion `x_{k+1} = x_k - γ • v_k`. -/
@[simp, grind =] theorem multiNodeIter_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) : multiNodeIter f γ τ x₀ vInit (k + 1) =
      multiNodeIter f γ τ x₀ vInit k - γ • multiNodeAvgVel f γ τ x₀ vInit k := by rfl

/-- Initial per-worker shift `v_0^i = vInit i + clip τ (gradient (f i) x₀ - vInit i)`. -/
@[simp, grind =] theorem multiNodeVel_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (i : Fin n) : multiNodeVel f γ τ x₀ vInit 0 i =
      vInit i + clip τ (gradient (f i) x₀ - vInit i) := by rfl

/-- Per-worker shift recursion at `k + 1`. -/
@[simp, grind =] theorem multiNodeVel_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) : multiNodeVel f γ τ x₀ vInit (k + 1) i =
      multiNodeVel f γ τ x₀ vInit k i + clip τ (gradient (f i) (multiNodeIter f γ τ x₀ vInit k -
        γ • multiNodeAvgVel f γ τ x₀ vInit k) - multiNodeVel f γ τ x₀ vInit k i) := by rfl

/-- Per-worker shift recursion written in terms of `multiNodeIter ... (k + 1)`. -/
theorem multiNodeVel_succ_apply {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) : multiNodeVel f γ τ x₀ vInit (k + 1) i =
      multiNodeVel f γ τ x₀ vInit k i + clip τ (gradient (f i)
        (multiNodeIter f γ τ x₀ vInit (k + 1)) - multiNodeVel f γ τ x₀ vInit k i) := by rfl

/-- Initial average velocity `v_0`. -/
@[simp, grind =] theorem multiNodeAvgVel_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) : multiNodeAvgVel f γ τ x₀ vInit 0 =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (vInit i + clip τ (gradient (f i) x₀ - vInit i)) := by rfl

/-- Average velocity recursion `v_{k+1}`. -/
@[simp, grind =] theorem multiNodeAvgVel_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) : multiNodeAvgVel f γ τ x₀ vInit (k + 1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (multiNodeVel f γ τ x₀ vInit k i + clip τ (gradient (f i)
        (multiNodeIter f γ τ x₀ vInit k - γ • multiNodeAvgVel f γ τ x₀ vInit k) -
        multiNodeVel f γ τ x₀ vInit k i)) := by rfl

/-- Previous worker velocity `v_{k-1}^i` (returning `vInit` at `k = 0` and `multiNodeVel ... k`
at `k + 1`). -/
def multiNodePrevVel {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) :
    ℕ → Fin n → E
  | 0 => vInit
  | k + 1 => multiNodeVel f γ τ x₀ vInit k

/-- Unfolding formula for `multiNodePrevVel`. -/
theorem multiNodePrevVel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E) (vInit : Fin n → E)
    (k : ℕ) : multiNodePrevVel f γ τ x₀ vInit k =
      Nat.rec vInit (fun m _ ↦ multiNodeVel f γ τ x₀ vInit m) k := by induction k <;> rfl

/-- Previous worker velocity at `0` equals `vInit`. -/
@[simp, grind =] theorem multiNodePrevVel_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) : multiNodePrevVel f γ τ x₀ vInit 0 = vInit := by rfl

/-- Previous worker velocity at `k + 1` equals `multiNodeVel ... k`. -/
@[simp, grind =] theorem multiNodePrevVel_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) :
    multiNodePrevVel f γ τ x₀ vInit (k + 1) = multiNodeVel f γ τ x₀ vInit k := by rfl

/-- Unified worker update identity `v_k^i = v_{k-1}^i + clip τ (∇ f_i(x_k) - v_{k-1}^i)` for
all `k : ℕ`. -/
theorem multiNodeVel_eq_prevVel_add_clip {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    multiNodeVel f γ τ x₀ vInit k i = multiNodePrevVel f γ τ x₀ vInit k i +
      clip τ (gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
        multiNodePrevVel f γ τ x₀ vInit k i) := by cases k <;> rfl

/-- Maximum initial local gradient norm `B = max_i ‖gradient (f i) x₀‖` for `n > 0`. -/
def multiNodeMaxGradNorm {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖gradient (f i) x₀‖

/-- Unfolding formula for `multiNodeMaxGradNorm`. -/
theorem multiNodeMaxGradNorm_def {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) :
    multiNodeMaxGradNorm hn f x₀ =
      Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖gradient (f i) x₀‖ := by rfl

/-- Every initial local gradient norm is bounded by `multiNodeMaxGradNorm`. -/
theorem norm_grad_le_multiNodeMaxGradNorm {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E)
    (i : Fin n) : ‖gradient (f i) x₀‖ ≤ multiNodeMaxGradNorm hn f x₀ :=
  Finset.le_sup' (fun j : Fin n ↦ ‖gradient (f j) x₀‖) (Finset.mem_univ i)

/-- `multiNodeMaxGradNorm` is nonnegative. -/
theorem multiNodeMaxGradNorm_nonneg {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) :
    0 ≤ multiNodeMaxGradNorm hn f x₀ :=
  (norm_nonneg _).trans (norm_grad_le_multiNodeMaxGradNorm hn f x₀ ⟨0, hn⟩)

/-- Guarded effective clipping factor `η = min {1, τ / B}` (evaluating to `1` when `B ≤ τ`,
including `B = 0`). -/
def multiNodeEta {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (τ : ℝ) (x₀ : E) : ℝ :=
  let B := multiNodeMaxGradNorm hn f x₀; if B ≤ τ then 1 else τ / B

/-- Unfolding formula for `multiNodeEta`. -/
theorem multiNodeEta_def {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (τ : ℝ) (x₀ : E) :
    multiNodeEta hn f τ x₀ =
      let B := multiNodeMaxGradNorm hn f x₀; if B ≤ τ then 1 else τ / B := by rfl

/-- When `τ < B`, `multiNodeEta` equals `τ / B`. -/
theorem multiNodeEta_of_lt {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : τ < multiNodeMaxGradNorm hn f x₀) :
    multiNodeEta hn f τ x₀ = τ / multiNodeMaxGradNorm hn f x₀ :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hB)

/-- When `B ≤ τ`, `multiNodeEta` equals `1`. -/
theorem multiNodeEta_of_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : multiNodeMaxGradNorm hn f x₀ ≤ τ) : multiNodeEta hn f τ x₀ = 1 :=
  ite_eq_left_iff.2 fun h ↦ absurd hB h

/-- Whenever `0 < B`, `multiNodeEta` equals `min 1 (τ / B)`. -/
theorem multiNodeEta_eq_min {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : 0 < multiNodeMaxGradNorm hn f x₀) :
    multiNodeEta hn f τ x₀ = min 1 (τ / multiNodeMaxGradNorm hn f x₀) := by
  rw [multiNodeEta_def]; dsimp only; split_ifs with h
  · exact (min_eq_left ((one_le_div hB).2 h)).symm
  · exact (min_eq_right ((div_lt_one hB).2 (not_le.1 h)).le).symm

/-- For `τ > 0`, `0 < multiNodeEta`. -/
theorem multiNodeEta_pos {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : E) : 0 < multiNodeEta hn f τ x₀ := by
  rw [multiNodeEta_def]; dsimp only; split_ifs with h
  · exact zero_lt_one
  · exact div_pos hτ (hτ.trans (not_le.1 h))

/-- For `τ ≥ 0`, `multiNodeEta ≤ 1`. -/
theorem multiNodeEta_le_one {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : E) : multiNodeEta hn f τ x₀ ≤ 1 := by
  rw [multiNodeEta_def]; dsimp only; split_ifs with h
  · exact le_rfl
  · exact (div_le_one (hτ.trans_lt (not_le.1 h))).2 (not_le.1 h).le

/-- Lyapunov error-term multiplier `A = γ / (2 * (1 - (1 - η) * (1 - η / 2)))`. -/
def multiNodeLyapunovCoeff (η γ : ℝ) : ℝ := γ / (2 * (1 - (1 - η) * (1 - η / 2)))

/-- Unfolding formula for `multiNodeLyapunovCoeff`. -/
theorem multiNodeLyapunovCoeff_def (η γ : ℝ) :
    multiNodeLyapunovCoeff η γ = γ / (2 * (1 - (1 - η) * (1 - η / 2))) := by rfl

/-- For `0 < η ≤ 1`, the Lyapunov denominator `2 * (1 - (1 - η) * (1 - η / 2))` is at least
`2 * η > 0`. -/
theorem two_mul_eta_le_denom {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    2 * η ≤ 2 * (1 - (1 - η) * (1 - η / 2)) := by
  rw [show 2 * (1 - (1 - η) * (1 - η / 2)) = η * (3 - η) by ring]; nlinarith

/-- For `0 < η ≤ 1` and `0 ≤ γ`, `0 ≤ multiNodeLyapunovCoeff η γ`. -/
theorem multiNodeLyapunovCoeff_nonneg {η γ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) (hγ : 0 ≤ γ) :
    0 ≤ multiNodeLyapunovCoeff η γ :=
  div_nonneg hγ ((mul_pos two_pos hη_pos).le.trans (two_mul_eta_le_denom hη_pos hη_le))

/-- For `0 < η ≤ 1` and `0 < γ`, `0 < multiNodeLyapunovCoeff η γ`. -/
theorem multiNodeLyapunovCoeff_pos {η γ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) (hγ : 0 < γ) :
    0 < multiNodeLyapunovCoeff η γ :=
  div_pos hγ ((mul_pos two_pos hη_pos).trans_le (two_mul_eta_le_denom hη_pos hη_le))

/-- For `0 < η ≤ 1` and `0 ≤ γ`, `multiNodeLyapunovCoeff η γ ≤ γ / (2 * η)`. -/
theorem multiNodeLyapunovCoeff_le {η γ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) (hγ : 0 ≤ γ) :
    multiNodeLyapunovCoeff η γ ≤ γ / (2 * η) :=
  div_le_div_of_nonneg_left hγ (mul_pos two_pos hη_pos) (two_mul_eta_le_denom hη_pos hη_le)

/-- Multi-node `Clip21-GD` Lyapunov function
`φ_k = f(x_k) - fInf + A * (n : ℝ)⁻¹ * ∑ i, ‖gradient (f i) x_k - v_k^i‖^2`. -/
def multiNodeLyapunov {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (fInf γ τ : ℝ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) : ℝ :=
  let x := multiNodeIter f γ τ x₀ vInit k
  let v := multiNodeVel f γ τ x₀ vInit k
  let A := multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ
  ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) - fInf +
    A * (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - v i‖ ^ 2

/-- Unfolding formula for `multiNodeLyapunov`. -/
theorem multiNodeLyapunov_def {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (fInf γ τ : ℝ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) : multiNodeLyapunov hn f fInf γ τ x₀ vInit k =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f i (multiNodeIter f γ τ x₀ vInit k)) - fInf +
        multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
            multiNodeVel f γ τ x₀ vInit k i‖ ^ 2 := by rfl

/-- Initial Lyapunov value `φ_0`. -/
@[simp, grind =] theorem multiNodeLyapunov_zero {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ)
    (fInf γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) : multiNodeLyapunov hn f fInf γ τ x₀ vInit 0 =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf +
        multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖gradient (f i) x₀ -
            (vInit i + clip τ (gradient (f i) x₀ - vInit i))‖ ^ 2 := by rfl

/-- Lyapunov value `φ_{k+1}` at `k + 1`. -/
@[simp, grind =] theorem multiNodeLyapunov_succ {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ)
    (fInf γ τ : ℝ) (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    multiNodeLyapunov hn f fInf γ τ x₀ vInit (k + 1) =
      let xNext := multiNodeIter f γ τ x₀ vInit k - γ • multiNodeAvgVel f γ τ x₀ vInit k
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f i xNext) - fInf +
        multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
          ∑ i : Fin n, ‖gradient (f i) xNext - (multiNodeVel f γ τ x₀ vInit k i +
            clip τ (gradient (f i) xNext - multiNodeVel f γ τ x₀ vInit k i))‖ ^ 2 := by rfl

/-- Nonnegativity of `multiNodeLyapunov` when `0 ≤ γ`, `0 < τ`, and `fInf` lower-bounds the
average objective. -/
theorem multiNodeLyapunov_nonneg {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {fInf γ τ : ℝ}
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (hγ : 0 ≤ γ) (hτ : 0 < τ)
    (x₀ : E) (vInit : Fin n → E) (k : ℕ) :
    0 ≤ multiNodeLyapunov hn f fInf γ τ x₀ vInit k := by
  rw [multiNodeLyapunov_def]
  have hA := multiNodeLyapunovCoeff_nonneg (multiNodeEta_pos hn f hτ x₀)
    (multiNodeEta_le_one hn f hτ.le x₀) hγ
  linarith [sub_nonneg.2 (hlow (multiNodeIter f γ τ x₀ vInit k)),
    show 0 ≤ multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
      ∑ i : Fin n, ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
        multiNodeVel f γ τ x₀ vInit k i‖ ^ 2 by positivity]

end MultiNodeDefs

/-! ### Per-worker residual, average-velocity, and radical-linear stepsize bounds -/

section AuxiliaryClaims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma two_mul_le_four_div {L γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L) :
    2 * L ≤ 4 / γ := by
  have hL_pos : 0 < L := by
    by_contra hL_le; linarith [div_nonpos_of_nonneg_of_nonpos zero_le_two (not_lt.1 hL_le)]
  rw [le_div_iff₀ hγ_pos]; linarith [(le_div_iff₀' hL_pos).1 hγ_le]

/-- Average-gradient norm bound along iterates bounded in Lyapunov value by `φ_0`: if
`2 * L ≤ c / γ` and `φ_k ≤ φ_0`, then `‖∇F(x_k)‖ ≤ √(c / γ * φ_0)`. -/
theorem multiNode_norm_grad_avg_le_sqrt {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L fInf γ τ c : ℝ} (hτ : 0 < τ) (hγ_pos : 0 < γ) (hLc : 2 * L ≤ c / γ)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {x₀ : E} {vInit : Fin n → E} {k : ℕ}
    (hφk : multiNodeLyapunov hn f fInf γ τ x₀ vInit k ≤
      multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) :
    ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ vInit k)‖ ≤
      Real.sqrt (c / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set x := multiNodeIter f γ τ x₀ vInit k
  have hA := multiNodeLyapunovCoeff_nonneg (multiNodeEta_pos hn f hτ x₀)
    (multiNodeEta_le_one hn f hτ.le x₀) hγ_pos.le
  have hF_le : F x - fInf ≤ multiNodeLyapunov hn f fInf γ τ x₀ vInit k := by
    rw [multiNodeLyapunov_def]
    linarith [show 0 ≤ multiNodeLyapunovCoeff (multiNodeEta hn f τ x₀) γ * (n : ℝ)⁻¹ *
      ∑ i : Fin n, ‖gradient (f i) x - multiNodeVel f γ τ x₀ vInit k i‖ ^ 2 by positivity]
  have hc_nn : 0 ≤ c / γ := (mul_nonneg zero_le_two hf.1).trans hLc
  exact Real.le_sqrt_of_sq_le <| (norm_grad_sq_le_two_mul_sub hf hlow x).trans <|
    (mul_le_mul_of_nonneg_right hLc (sub_nonneg.2 (hlow x))).trans <|
      mul_le_mul_of_nonneg_left (hF_le.trans hφk) hc_nn

/-- **Per-worker gradient-shift residual recursion:** for all `k : ℕ` and `i : Fin n`,
`‖gradient (f i) x_{k+1} - v_k^i‖ ≤ max 0 (‖gradient (f i) x_k - v_{k-1}^i‖ - τ) +`
`LMax * γ * ‖v_k‖`. -/
theorem multiNode_norm_grad_sub_vel_le {n : ℕ} {f : Fin n → E → ℝ} {L : Fin n → ℝ}
    {LMax γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ)
    (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (gradient (f i)))
    (hLMax : ∀ i : Fin n, L i ≤ LMax) (x₀ : E) (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit (k + 1)) -
        multiNodeVel f γ τ x₀ vInit k i‖ ≤
      max 0 (‖gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
        multiNodePrevVel f γ τ x₀ vInit k i‖ - τ) +
        LMax * γ * ‖multiNodeAvgVel f γ τ x₀ vInit k‖ := by
  set x := multiNodeIter f γ τ x₀ vInit k
  set xNext := multiNodeIter f γ τ x₀ vInit (k + 1)
  set v := multiNodeVel f γ τ x₀ vInit k i
  set vPrev := multiNodePrevVel f γ τ x₀ vInit k i
  set vAvg := multiNodeAvgVel f γ τ x₀ vInit k
  have h1 : ‖gradient (f i) x - v‖ = max 0 (‖gradient (f i) x - vPrev‖ - τ) := by
    rw [show gradient (f i) x - v =
      -(clip τ (gradient (f i) x - vPrev) - (gradient (f i) x - vPrev)) by
      dsimp only [v, vPrev, x]; rw [multiNodeVel_eq_prevVel_add_clip]; module,
      norm_neg, norm_clip_sub_eq_max hτ]
  have h2 : ‖gradient (f i) xNext - gradient (f i) x‖ ≤ LMax * γ * ‖vAvg‖ := by
    have hdx : xNext - x = -(γ • vAvg) := by
      dsimp only [xNext, x, vAvg]; rw [multiNodeIter_succ]; module
    exact (((hf i).lipschitz xNext x).trans_eq
      (by rw [hdx, norm_neg, norm_smul, Real.norm_of_nonneg hγ])).trans
      ((mul_le_mul_of_nonneg_right (hLMax i) (by positivity)).trans_eq (by ring))
  have htri : ‖gradient (f i) xNext - v‖ ≤
      ‖gradient (f i) x - v‖ + ‖gradient (f i) xNext - gradient (f i) x‖ := by
    rw [show gradient (f i) xNext - v =
      (gradient (f i) x - v) + (gradient (f i) xNext - gradient (f i) x) by abel]
    exact norm_add_le (gradient (f i) x - v) (gradient (f i) xNext - gradient (f i) x)
  linarith

/-- **Initial average velocity bound when `B ≤ τ`:** if `vInit = 0`, `B ≤ τ`, and
`0 < γ ≤ 2 / L`, then `‖v_0‖ ≤ √(4 / γ * φ_0)`. -/
theorem multiNode_norm_avgVel_zero_le_of_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L fInf γ τ : ℝ} (hτ : 0 < τ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {x₀ : E} (hB : multiNodeMaxGradNorm hn f x₀ ≤ τ) :
    ‖multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) 0‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  have hgradF : gradient F x₀ = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x₀ :=
    PaperLib.Optimization.gradient_avg f
      (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i) x₀)
  have hv0 : multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) 0 = gradient F x₀ := by
    rw [multiNodeAvgVel_zero, hgradF]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [sub_zero, zero_add]
    exact clip_of_norm_le ((norm_grad_le_multiNodeMaxGradNorm hn f x₀ i).trans hB)
  rw [hv0]
  exact multiNode_norm_grad_avg_le_sqrt hn hτ hγ_pos (two_mul_le_four_div hγ_pos hγ_le) hf
    hlow le_rfl

/-- **Initial average velocity bound when `τ < B`:** if `vInit = 0`,
`τ < multiNodeMaxGradNorm hn f x₀`, and `0 < γ ≤ 2 / L`, then
`‖v_0‖ ≤ √(4 / γ * φ_0) + 2 * (B - τ)`. -/
theorem multiNode_norm_avgVel_zero_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L fInf γ τ : ℝ} (hτ : 0 < τ) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 2 / L)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
    {x₀ : E} (hB : τ < multiNodeMaxGradNorm hn f x₀) :
    ‖multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) 0‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) +
        2 * (multiNodeMaxGradNorm hn f x₀ - τ) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set B : ℝ := multiNodeMaxGradNorm hn f x₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hgradF : gradient F x₀ = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x₀ :=
    PaperLib.Optimization.gradient_avg f
      (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i) x₀)
  have hv0_split : multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) 0 = gradient F x₀ +
      (n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀) := by
    rw [multiNodeAvgVel_zero, hgradF, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [sub_zero, zero_add]; abel
  have herr_le : ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ ≤
      B - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ ≤
        ∑ _ : Fin n, (B - τ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_clip_sub_eq_max hτ.le]
      exact max_le (sub_nonneg.2 hB.le)
        (sub_le_sub_right (norm_grad_le_multiNodeMaxGradNorm hn f x₀ i) τ)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  have hgrad_le : ‖gradient F x₀‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) :=
    multiNode_norm_grad_avg_le_sqrt hn hτ hγ_pos (two_mul_le_four_div hγ_pos hγ_le) hf hlow le_rfl
  have htri : ‖multiNodeAvgVel f γ τ x₀ (fun _ ↦ 0) 0‖ ≤ ‖gradient F x₀‖ +
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ := by
    rw [hv0_split]
    exact norm_add_le (gradient F x₀)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (clip τ (gradient (f i) x₀) - gradient (f i) x₀))
  linarith

/-- **Inductive average velocity bound:** for `k : ℕ`, if
`‖gradient (f i) x_{k+1} - v_k^i‖ ≤ B` for active clients `i`,
`‖v_k‖ ≤ √(4 / γ * φ_0) + 2 * (B - τ)`, `‖gradient F x_k‖ ≤ √(2 / γ * φ_0)`, and
`0 < γ ≤ (1 - 1 / √2) / L`, then `‖v_{k+1}‖ ≤ √(4 / γ * φ_0) + 2 * (B - τ)`. -/
theorem multiNode_norm_avgVel_succ_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    {x₀ : E} (vInit : Fin n → E) (k : ℕ)
    (hB : τ < multiNodeMaxGradNorm hn f x₀)
    (hact : ∀ i : Fin n,
      τ < ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit (k + 1)) -
        multiNodeVel f γ τ x₀ vInit k i‖ →
      ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit (k + 1)) -
        multiNodeVel f γ τ x₀ vInit k i‖ ≤ multiNodeMaxGradNorm hn f x₀)
    (hv_prev : ‖multiNodeAvgVel f γ τ x₀ vInit k‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) +
        2 * (multiNodeMaxGradNorm hn f x₀ - τ))
    (hg_prev : ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ vInit k)‖ ≤
      Real.sqrt (2 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0)) :
    ‖multiNodeAvgVel f γ τ x₀ vInit (k + 1)‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) +
        2 * (multiNodeMaxGradNorm hn f x₀ - τ) := by
  set F : E → ℝ := fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
  set B : ℝ := multiNodeMaxGradNorm hn f x₀
  set φ₀ : ℝ := multiNodeLyapunov hn f fInf γ τ x₀ vInit 0
  set x := multiNodeIter f γ τ x₀ vInit k
  set xNext := multiNodeIter f γ τ x₀ vInit (k + 1)
  set v := multiNodeVel f γ τ x₀ vInit k
  set vAvg := multiNodeAvgVel f γ τ x₀ vInit k
  set vAvgNext := multiNodeAvgVel f γ τ x₀ vInit (k + 1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hgradF : gradient F xNext = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) xNext :=
    PaperLib.Optimization.gradient_avg f
      (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i) xNext)
  have hv_split : vAvgNext = gradient F xNext +
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (clip τ (gradient (f i) xNext - v i) - (gradient (f i) xNext - v i)) := by
    dsimp only [vAvgNext]
    rw [multiNodeAvgVel_def, hgradF, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [multiNodeVel_succ_apply]; abel
  have herr_le : ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      (clip τ (gradient (f i) xNext - v i) - (gradient (f i) xNext - v i))‖ ≤ B - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum : ‖∑ i : Fin n,
        (clip τ (gradient (f i) xNext - v i) - (gradient (f i) xNext - v i))‖ ≤
        ∑ _ : Fin n, (B - τ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_clip_sub_eq_max hτ.le]
      refine max_le (sub_nonneg.2 hB.le) ?_
      by_cases hi : τ < ‖gradient (f i) xNext - v i‖
      · exact sub_le_sub_right (hact i hi) τ
      · exact (sub_nonpos.2 (not_lt.1 hi)).trans (sub_nonneg.2 hB.le)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
  have hgrad_step : ‖gradient F xNext‖ ≤ ‖gradient F x‖ + L * γ * ‖vAvg‖ := by
    have hdx : xNext - x = -(γ • vAvg) := by
      dsimp only [xNext, x, vAvg]; rw [multiNodeIter_succ]; module
    have hlip : ‖gradient F xNext - gradient F x‖ ≤ L * γ * ‖vAvg‖ :=
      (hf.lipschitz xNext x).trans_eq (by rw [hdx, norm_neg, norm_smul,
        Real.norm_of_nonneg hγ_pos.le, mul_assoc])
    have htri : ‖gradient F xNext‖ ≤ ‖gradient F x‖ + ‖gradient F xNext - gradient F x‖ := by
      calc ‖gradient F xNext‖
          = ‖gradient F x + (gradient F xNext - gradient F x)‖ := by congr 1; abel
        _ ≤ ‖gradient F x‖ + ‖gradient F xNext - gradient F x‖ := norm_add_le _ _
    linarith
  have hLγ_le : L * γ ≤ 1 - 1 / Real.sqrt 2 := (le_div_iff₀' hL).1 hγ_le
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hLγ_half : L * γ ≤ 1 / 2 := by
    linarith [one_div_le_one_div_of_le (Real.sqrt_pos.2 two_pos) hsqrt2_lt.le]
  have hsqrt_eq : Real.sqrt (2 / γ * φ₀) = (1 / Real.sqrt 2) * Real.sqrt (4 / γ * φ₀) := by
    rw [show 2 / γ * φ₀ = (1 / 2) * (4 / γ * φ₀) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hmul := mul_le_mul_of_nonneg_left hv_prev (mul_nonneg hL.le hγ_pos.le)
  have ht1 := mul_le_mul_of_nonneg_right (by linarith : L * γ + 1 / Real.sqrt 2 ≤ 1)
    (Real.sqrt_nonneg (4 / γ * φ₀))
  have ht2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (L * γ) + 1 ≤ 2) (sub_pos.2 hB).le
  have htri : ‖vAvgNext‖ ≤ ‖gradient F xNext‖ + ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      (clip τ (gradient (f i) xNext - v i) - (gradient (f i) xNext - v i))‖ := by
    rw [hv_split]
    exact norm_add_le (gradient F xNext)
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (clip τ (gradient (f i) xNext - v i) - (gradient (f i) xNext - v i)))
  linarith

/-- **Inductive average velocity bound for `k ≥ 1`:** indexed form of
`multiNode_norm_avgVel_succ_le`. -/
theorem multiNode_norm_avgVel_le_of_pos {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L fInf γ τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ (1 - 1 / Real.sqrt 2) / L)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    {x₀ : E} (vInit : Fin n → E) {k : ℕ} (hk : 1 ≤ k)
    (hB : τ < multiNodeMaxGradNorm hn f x₀)
    (hact : ∀ i : Fin n,
      τ < ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
        multiNodeVel f γ τ x₀ vInit (k - 1) i‖ →
      ‖gradient (f i) (multiNodeIter f γ τ x₀ vInit k) -
        multiNodeVel f γ τ x₀ vInit (k - 1) i‖ ≤ multiNodeMaxGradNorm hn f x₀)
    (hv_prev : ‖multiNodeAvgVel f γ τ x₀ vInit (k - 1)‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) +
        2 * (multiNodeMaxGradNorm hn f x₀ - τ))
    (hg_prev : ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
        (multiNodeIter f γ τ x₀ vInit (k - 1))‖ ≤
      Real.sqrt (2 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0)) :
    ‖multiNodeAvgVel f γ τ x₀ vInit k‖ ≤
      Real.sqrt (4 / γ * multiNodeLyapunov hn f fInf γ τ x₀ vInit 0) +
        2 * (multiNodeMaxGradNorm hn f x₀ - τ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using multiNode_norm_avgVel_succ_le hn hτ hL hγ_pos hγ_le hf_i hf vInit m hB
    hact hv_prev hg_prev

/-- **Radical-linear multi-node stepsize bound:** under `0 < F₀ + G₀` and the radical-linear
stepsize bound, `4 * LMax * √(γ * φ₀) ≤ τ / 2`. -/
theorem multiNode_four_mul_LMax_mul_sqrt_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {fInf LMax γ τ : ℝ} (hτ : 0 < τ) (hLMax : 0 < LMax) (hγ_pos : 0 < γ)
    {x₀ : E} (hF₀ : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf)
    (hpos : 0 < (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2))
    (hγ_le : γ ≤ τ ^ 2 / (16 * LMax ^ 2 *
      (Real.sqrt (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
        Real.sqrt ((((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf) +
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2) * τ /
            (2 * Real.sqrt (2 * multiNodeEta hn f τ x₀) * LMax))) ^ 2)) :
    4 * LMax * Real.sqrt (γ * multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0) ≤ τ / 2 := by
  set F₀ : ℝ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
  set G₀ : ℝ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2)
  set η : ℝ := multiNodeEta hn f τ x₀
  set φ₀ : ℝ := multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hη_pos : 0 < η := multiNodeEta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := multiNodeEta_le_one hn f hτ.le x₀
  have herr_sum : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) x₀ - multiNodeVel f γ τ x₀ (fun _ ↦ 0) 0 i‖ ^ 2 ≤ G₀ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.2 hn_pos.le)
    simp only [multiNodeVel_zero, sub_zero, zero_add]
    rw [show gradient (f i) x₀ - clip τ (gradient (f i) x₀) =
      -(clip τ (gradient (f i) x₀) - gradient (f i) x₀) by module,
      norm_neg, norm_clip_sub_eq_max hτ.le]
    exact (pow_le_pow_left₀ (le_max_left _ _)
      (max_le (abs_nonneg _) (le_abs_self _)) 2).trans_eq (sq_abs _)
  have hφ₀_le : φ₀ ≤ F₀ + γ / (2 * η) * G₀ ^ 2 := by
    dsimp only [φ₀]; rw [multiNodeLyapunov_def, multiNodeIter_zero]
    linarith [mul_le_mul (multiNodeLyapunovCoeff_le hη_pos hη_le hγ_pos.le) herr_sum
      (by positivity) (by positivity)]
  have hγφ_le : γ * φ₀ ≤ γ * F₀ + (γ * G₀ / Real.sqrt (2 * η)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hφ₀_le hγ_pos.le
    have hsq : (γ * G₀ / Real.sqrt (2 * η)) ^ 2 = γ * (γ / (2 * η) * G₀ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hη_pos.le)]
      ring
    linarith
  have hsqrt_le : Real.sqrt (γ * φ₀) ≤ Real.sqrt (γ * F₀) + γ * G₀ / Real.sqrt (2 * η) := by
    calc Real.sqrt (γ * φ₀)
        ≤ Real.sqrt (γ * F₀ + (γ * G₀ / Real.sqrt (2 * η)) ^ 2) := Real.sqrt_le_sqrt hγφ_le
      _ ≤ Real.sqrt (γ * F₀) + Real.sqrt ((γ * G₀ / Real.sqrt (2 * η)) ^ 2) :=
          sqrt_add_le _ _ (by positivity) (by positivity)
      _ = Real.sqrt (γ * F₀) + γ * G₀ / Real.sqrt (2 * η) := by
          rw [Real.sqrt_sq (by positivity)]
  have hlin : 4 * LMax * Real.sqrt (γ * φ₀) ≤
      4 * LMax * Real.sqrt (γ * F₀) + (4 / Real.sqrt (2 * η)) * LMax * G₀ * γ := by
    linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 4 * LMax),
      show 4 * LMax * (Real.sqrt (γ * F₀) + γ * G₀ / Real.sqrt (2 * η)) =
        4 * LMax * Real.sqrt (γ * F₀) + (4 / Real.sqrt (2 * η)) * LMax * G₀ * γ by ring]
  have hC_mul : 4 * (4 / Real.sqrt (2 * η)) * (1 / 2 : ℝ) * τ / ((4 : ℝ) ^ 2 * LMax) * G₀ =
      G₀ * τ / (2 * Real.sqrt (2 * η) * LMax) := by ring
  have hpos' : 0 < F₀ + 4 * (4 / Real.sqrt (2 * η)) * (1 / 2 : ℝ) * τ /
      ((4 : ℝ) ^ 2 * LMax) * G₀ := by
    rw [hC_mul]
    rcases lt_or_eq_of_le hF₀ with hF | hF
    · exact add_pos_of_pos_of_nonneg hF (by positivity)
    · have hG_pos : 0 < G₀ := by linarith
      linarith [show 0 < G₀ * τ / (2 * Real.sqrt (2 * η) * LMax) by positivity]
  have hγ_le' : γ ≤ 4 * (1 / 2 : ℝ) ^ 2 * τ ^ 2 /
      ((4 : ℝ) ^ 2 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt (F₀ +
        4 * (4 / Real.sqrt (2 * η)) * (1 / 2 : ℝ) * τ / ((4 : ℝ) ^ 2 * LMax) * G₀)) ^ 2) := by
    rw [hC_mul, show 4 * (1 / 2 : ℝ) ^ 2 * τ ^ 2 = τ ^ 2 by ring,
      show (4 : ℝ) ^ 2 * LMax ^ 2 = 16 * LMax ^ 2 by ring]
    exact hγ_le
  linarith [stepsize_sqrt_linear_bound (by norm_num : (0 : ℝ) < 4) (by positivity)
    (by norm_num : (0 : ℝ) < 1 / 2) hF₀ (Real.sqrt_nonneg _) hτ hLMax hpos' hγ_pos.le hγ_le']

end AuxiliaryClaims

/-! ### Counterexample to the literal implicit stepsize bound -/

section StepsizeCounterexample

private lemma hasLipschitzGrad_half_sub_sq (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - a) ^ 2 / 2) (fun x : ℝ ↦ x - a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (x - a) x := by
      simpa using (((hasDerivAt_id x).sub_const a).pow 2).div_const 2
    refine hd.hasFDerivAt.congr_fderiv ?_; ext; simp
  · rw [show (x - a) - (y - a) = x - y by ring, one_mul]

/-- **Counterexample to the literal implicit stepsize bound `γ ≤ φ₀(γ) / (B - τ)^2`:**
on `ℝ` with `n = 2`, `τ = 1`, `f₀(x) = (x - 2)^2 / 2`, `f₁(x) = (x + 2)^2 / 2`, `x₀ = 0`, and
`fInf = 2`, each `f_i` and `fAvg = (f₀ + f₁) / 2` have `1`-Lipschitz gradient, `fAvg(x) ≥ 2`
everywhere, `F₀ = fAvg(0) - 2 = 0`, `B = max_i |∇ f_i(0)| = 2 > 1`, `η = 1 / 2`, and
`φ₀(γ) = (4 / 5) * γ`, so `φ₀(γ) / (B - τ)^2 = (4 / 5) * γ < γ` for every `γ > 0`. Consequently,
no `γ > 0` satisfies `γ ≤ φ₀(γ) / (B - τ)^2`. -/
theorem not_exists_pos_stepsize_multiNode_literal :
    let f₀ : ℝ → ℝ := fun x ↦ (x - 2) ^ 2 / 2
    let f₁ : ℝ → ℝ := fun x ↦ (x + 2) ^ 2 / 2
    let f : Fin 2 → ℝ → ℝ := ![f₀, f₁]
    let fAvg : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x
    TauCeti.HasLipschitzGrad 1 f₀ (gradient f₀) ∧
      TauCeti.HasLipschitzGrad 1 f₁ (gradient f₁) ∧
      TauCeti.HasLipschitzGrad 1 fAvg (gradient fAvg) ∧
      (∀ x : ℝ, (2 : ℝ) ≤ fAvg x) ∧
      multiNodeMaxGradNorm two_pos f 0 = 2 ∧
      multiNodeEta two_pos f 1 0 = 1 / 2 ∧
      (∀ γ : ℝ, multiNodeLyapunov two_pos f 2 γ 1 0 (fun _ ↦ 0) 0 = 4 / 5 * γ) ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧
        γ ≤ multiNodeLyapunov two_pos f 2 γ 1 0 (fun _ ↦ 0) 0 /
          (multiNodeMaxGradNorm two_pos f 0 - 1) ^ 2 := by
  intro f₀ f₁ f fAvg
  have hf₀_raw := hasLipschitzGrad_half_sub_sq 2
  have hf₁_raw : TauCeti.HasLipschitzGrad 1 f₁ (fun x : ℝ ↦ x + 2) := by
    simpa [f₁, sub_neg_eq_add] using hasLipschitzGrad_half_sub_sq (-2)
  have hf₀ : TauCeti.HasLipschitzGrad 1 f₀ (gradient f₀) := by
    rw [show gradient f₀ = fun x : ℝ ↦ x - 2 from
      funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₀_raw)]
    exact hf₀_raw
  have hf₁ : TauCeti.HasLipschitzGrad 1 f₁ (gradient f₁) := by
    rw [show gradient f₁ = fun x : ℝ ↦ x + 2 from
      funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₁_raw)]
    exact hf₁_raw
  have hf_all : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i)) := fun i ↦ by
    fin_cases i <;> [exact hf₀; exact hf₁]
  have hfAvg := PaperLib.Optimization.hasLipschitzGrad_avg zero_le_one hf_all
  have hlow : ∀ x : ℝ, (2 : ℝ) ≤ fAvg x := fun x ↦ by
    have heq : fAvg x = x ^ 2 / 2 + 2 := by
      dsimp only [fAvg, f, f₀, f₁]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [heq]; linarith [sq_nonneg x]
  have hg0 : gradient f₀ 0 = -2 := by
    rw [PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₀_raw 0]; norm_num
  have hg1 : gradient f₁ 0 = 2 := by
    rw [PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₁_raw 0]; norm_num
  have hB : multiNodeMaxGradNorm two_pos f 0 = 2 := by
    rw [multiNodeMaxGradNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      ((by simp [f, hg0] : (2 : ℝ) = ‖gradient (f 0) 0‖).trans_le
        (norm_grad_le_multiNodeMaxGradNorm two_pos f 0 0))
    fin_cases i <;> simp [f, hg0, hg1]
  have hη : multiNodeEta two_pos f 1 0 = 1 / 2 := by
    rw [multiNodeEta_of_lt two_pos (by rw [hB]; norm_num), hB]
  have hφ : ∀ γ : ℝ, multiNodeLyapunov two_pos f 2 γ 1 0 (fun _ ↦ 0) 0 = 4 / 5 * γ := by
    intro γ; rw [multiNodeLyapunov_zero, hη, multiNodeLyapunovCoeff_def]
    have hsum_f : ((2 : ℝ)⁻¹ * ∑ i : Fin 2, f i 0) - 2 = 0 := by
      rw [Fin.sum_univ_two]; simp [f, f₀, f₁]; norm_num
    have hc0 : clip 1 (gradient (f 0) 0) = -1 := by
      rw [clip_of_lt_norm (by simp [f, hg0])]; simp [f, hg0]
    have hc1 : clip 1 (gradient (f 1) 0) = 1 := by
      rw [clip_of_lt_norm (by simp [f, hg1])]; simp [f, hg1]
    have hsum_err : ∑ i : Fin 2,
        ‖gradient (f i) 0 - ((0 : ℝ) + clip 1 (gradient (f i) 0 - 0))‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_two]; simp only [sub_zero, zero_add]; rw [hc0, hc1]; simp [f, hg0, hg1]
      norm_num
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hsum_f, hsum_err, zero_add]; ring
  refine ⟨hf₀, hf₁, hfAvg, hlow, hB, hη, hφ, ?_⟩
  rintro ⟨γ, hγ_pos, hγ_le⟩; rw [hφ γ, hB] at hγ_le; norm_num at hγ_le; linarith

end StepsizeCounterexample

end Papers.arxiv_2305_18929

end
