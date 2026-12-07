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

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2305_18929.Basic

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# DP-Clip21-GD Iterate Dynamics, Control Variates, and Lyapunov Potential

Deterministic iterate recursion, worker control variates, aggregate velocity, guarded effective
clipping factor, initial shift-residual bound, and Lyapunov sequence for differentially private
error-feedback gradient clipping (`DP-Clip21-GD`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.clip_zero_radius`: clipping at radius `0` maps every vector to `0`.
* `Papers.arxiv_2305_18929.dpClip21State`, `Papers.arxiv_2305_18929.dpClip21Iter`,
  `Papers.arxiv_2305_18929.dpClip21Vel`, `Papers.arxiv_2305_18929.dpClip21PrevVel`,
  `Papers.arxiv_2305_18929.dpClip21AvgVel`: coupled `DP-Clip21-GD` state, iterates, worker
  control variates, and average velocity with clipped additive noise `clip ν (ζ k i)`.
* `Papers.arxiv_2305_18929.dpClip21State_zero_noise`,
  `Papers.arxiv_2305_18929.dpClip21State_zero_radius`: exact reduction to noiseless `Clip21-GD`
  when `ζ = 0` or `ν = 0`.
* `Papers.arxiv_2305_18929.dpClip21MaxGradNorm`, `Papers.arxiv_2305_18929.dpClip21Eta`,
  `Papers.arxiv_2305_18929.dpClip21ResidualBound`,
  `Papers.arxiv_2305_18929.dpClip21Lyapunov`,
  `Papers.arxiv_2305_18929.dpClip21NoiseConst`,
  `Papers.arxiv_2305_18929.dpClip21SigmaMinSq`: initial gradient bound `B`, guarded clipping
  factor `η`, initial residual bound `G₀`, Lyapunov sequence `φ_k`, noise constant `A₃`, and
  minimum privacy variance threshold `σ_min^2(K)`.
* `Papers.arxiv_2305_18929.gradient_avg_eq`: gradient of the empirical objective average.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5.3 and Appendix L (Algorithm 3, Equation (65), Equation (70), lines 1741–1783, 1836):
  `dpClip21State`, `dpClip21Iter`, `dpClip21Vel`, `dpClip21PrevVel`,
  `dpClip21AvgVel`, `dpClip21State_zero_noise`, `dpClip21State_zero_radius`,
  `dpClip21Vel_eq_convex_comb`, `dpClip21MaxGradNorm`, `dpClip21Eta`, `dpClip21ResidualBound`,
  `dpClip21Lyapunov`, `dpClip21NoiseConst`, `dpClip21SigmaMinSq`. (In `G₀` on lines 1791, 1819,
  and 1950, `|∇ f_i(x_0) - τ|` denotes `|‖∇ f_i(x_0)‖ - τ|`, as used on lines 1966–1967.)

## Formalization Notes

None in the algorithm definitions of this module; stepsize, Lyapunov Case (2), and differential
privacy discrepancies are documented in `DPClipClaims`, `DPClipLyapunov`, and `DPClipPrivacy`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Zero-radius clipping helper -/

section ZeroRadiusClip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clipping at radius `0` maps every vector to `0`. -/
@[simp, grind =]
theorem clip_zero_radius (x : E) : clip 0 x = 0 := by
  rw [clip_def]
  split_ifs with h
  · exact norm_le_zero_iff.1 h
  · simp

end ZeroRadiusClip

/-! ### `DP-Clip21-GD` state, iterates, velocities, and Lyapunov function -/

section DPClipDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coupled `DP-Clip21-GD` state `(x_k, v_k)` at iteration `k : ℕ`, parameterized by raw noise
sequence `ζ : ℕ → Fin n → E` and noise clipping radius `ν : ℝ` (`ζ 0 i` is the initial noise
before `v_0^i`, and `ζ (k + 1) i` is the noise before `v_{k+1}^i`). -/
def dpClip21State {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) : ℕ → E × (Fin n → E)
  | 0 => (x₀, fun i ↦ vInit i + clip τ (gradient (f i) x₀ - vInit i) + clip ν (ζ 0 i))
  | k + 1 =>
      let st := dpClip21State f γ τ ν x₀ vInit ζ k
      let xNext := st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, st.2 j)
      (xNext, fun i ↦ st.2 i + clip τ (gradient (f i) xNext - st.2 i) + clip ν (ζ (k + 1) i))

/-- Unfolding formula for `dpClip21State` at `0`. -/
@[simp, grind =]
theorem dpClip21State_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) :
    dpClip21State f γ τ ν x₀ vInit ζ 0 =
      (x₀, fun i ↦ vInit i + clip τ (gradient (f i) x₀ - vInit i) + clip ν (ζ 0 i)) := by rfl

/-- Unfolding formula for `dpClip21State` at `k + 1`. -/
@[simp, grind =]
theorem dpClip21State_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21State f γ τ ν x₀ vInit ζ (k + 1) =
      let st := dpClip21State f γ τ ν x₀ vInit ζ k
      let xNext := st.1 - γ • ((n : ℝ)⁻¹ • ∑ j : Fin n, st.2 j)
      (xNext, fun i ↦ st.2 i + clip τ (gradient (f i) xNext - st.2 i) +
        clip ν (ζ (k + 1) i)) := by rfl

/-- Model iterate `x_k` of `DP-Clip21-GD`. -/
def dpClip21Iter {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) : E :=
  (dpClip21State f γ τ ν x₀ vInit ζ k).1

/-- Unfolding formula for `dpClip21Iter`. -/
theorem dpClip21Iter_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21Iter f γ τ ν x₀ vInit ζ k = (dpClip21State f γ τ ν x₀ vInit ζ k).1 := by rfl

/-- Per-worker control variate `v_k^i` of `DP-Clip21-GD`. -/
def dpClip21Vel {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) : Fin n → E :=
  (dpClip21State f γ τ ν x₀ vInit ζ k).2

/-- Unfolding formula for `dpClip21Vel`. -/
theorem dpClip21Vel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21Vel f γ τ ν x₀ vInit ζ k = (dpClip21State f γ τ ν x₀ vInit ζ k).2 := by rfl

/-- Average gradient estimator `v_k = (n : ℝ)⁻¹ • ∑ i, v_k^i` of `DP-Clip21-GD`. -/
def dpClip21AvgVel {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) (k : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, dpClip21Vel f γ τ ν x₀ vInit ζ k i

/-- Unfolding formula for `dpClip21AvgVel`. -/
theorem dpClip21AvgVel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21AvgVel f γ τ ν x₀ vInit ζ k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, dpClip21Vel f γ τ ν x₀ vInit ζ k i := by rfl

/-- Initial iterate `dpClip21Iter ... 0 = x₀`. -/
@[simp, grind =]
theorem dpClip21Iter_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) :
    dpClip21Iter f γ τ ν x₀ vInit ζ 0 = x₀ := by rfl

/-- Iterate recursion `x_{k+1} = x_k - γ • v_k`. -/
@[simp, grind =]
theorem dpClip21Iter_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1) =
      dpClip21Iter f γ τ ν x₀ vInit ζ k - γ • dpClip21AvgVel f γ τ ν x₀ vInit ζ k := by rfl

/-- Initial per-worker control variate `v_0^i`. -/
@[simp, grind =]
theorem dpClip21Vel_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (i : Fin n) :
    dpClip21Vel f γ τ ν x₀ vInit ζ 0 i =
      vInit i + clip τ (gradient (f i) x₀ - vInit i) + clip ν (ζ 0 i) := by rfl

/-- Per-worker shift recursion at `k + 1`. -/
@[simp, grind =]
theorem dpClip21Vel_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i =
      dpClip21Vel f γ τ ν x₀ vInit ζ k i +
        clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k -
          γ • dpClip21AvgVel f γ τ ν x₀ vInit ζ k) - dpClip21Vel f γ τ ν x₀ vInit ζ k i) +
        clip ν (ζ (k + 1) i) := by rfl

/-- Per-worker shift recursion written in terms of `dpClip21Iter ... (k + 1)`. -/
theorem dpClip21Vel_succ_apply {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    dpClip21Vel f γ τ ν x₀ vInit ζ (k + 1) i =
      dpClip21Vel f γ τ ν x₀ vInit ζ k i +
        clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ (k + 1)) -
          dpClip21Vel f γ τ ν x₀ vInit ζ k i) +
        clip ν (ζ (k + 1) i) := by rfl

/-- Previous worker velocity `v_{k-1}^i` (`vInit` at `k = 0` and `dpClip21Vel ... k` at
`k + 1`). -/
def dpClip21PrevVel {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E) (vInit : Fin n → E)
    (ζ : ℕ → Fin n → E) : ℕ → Fin n → E
  | 0 => vInit
  | k + 1 => dpClip21Vel f γ τ ν x₀ vInit ζ k

/-- Unfolding formula for `dpClip21PrevVel`. -/
theorem dpClip21PrevVel_def {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21PrevVel f γ τ ν x₀ vInit ζ k =
      Nat.rec vInit (fun m _ ↦ dpClip21Vel f γ τ ν x₀ vInit ζ m) k := by
  induction k <;> rfl

/-- Previous worker velocity at `0` equals `vInit`. -/
@[simp, grind =]
theorem dpClip21PrevVel_zero {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) :
    dpClip21PrevVel f γ τ ν x₀ vInit ζ 0 = vInit := by rfl

/-- Previous worker velocity at `k + 1` equals `dpClip21Vel ... k`. -/
@[simp, grind =]
theorem dpClip21PrevVel_succ {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21PrevVel f γ τ ν x₀ vInit ζ (k + 1) = dpClip21Vel f γ τ ν x₀ vInit ζ k := by rfl

/-- Unified worker update identity `v_k^i = v_{k-1}^i + clip τ (∇ f_i(x_k) - v_{k-1}^i) +
clip ν (ζ k i)` for all `k : ℕ`. -/
theorem dpClip21Vel_eq_prevVel_add_clip {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    dpClip21Vel f γ τ ν x₀ vInit ζ k i =
      dpClip21PrevVel f γ τ ν x₀ vInit ζ k i +
        clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
          dpClip21PrevVel f γ τ ν x₀ vInit ζ k i) +
        clip ν (ζ k i) := by
  cases k <;> rfl

/-- Convex-combination form of the worker control variate update:
`v_k^i = (1 - η_k^i) • v_{k-1}^i + η_k^i • ∇ f_i(x_k) + clip ν (ζ k i)`. -/
theorem dpClip21Vel_eq_convex_comb {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    let vPrev := dpClip21PrevVel f γ τ ν x₀ vInit ζ k i
    let g := gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k)
    let ηk := clipFactor τ (g - vPrev)
    dpClip21Vel f γ τ ν x₀ vInit ζ k i =
      (1 - ηk) • vPrev + ηk • g + clip ν (ζ k i) := by
  intro vPrev g ηk
  rw [dpClip21Vel_eq_prevVel_add_clip]
  change vPrev + clip τ (g - vPrev) + clip ν (ζ k i) =
    (1 - ηk) • vPrev + ηk • g + clip ν (ζ k i)
  rw [clip_eq_clipFactor_smul]
  change vPrev + ηk • (g - vPrev) + clip ν (ζ k i) =
    (1 - ηk) • vPrev + ηk • g + clip ν (ζ k i)
  module

/-- Aggregate velocity recursion `v_k = v_{k-1} + (n : ℝ)⁻¹ • ∑ i, g_k^i`. -/
theorem dpClip21AvgVel_eq_prev_add_avg_msg {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21AvgVel f γ τ ν x₀ vInit ζ k =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, dpClip21PrevVel f γ τ ν x₀ vInit ζ k i) +
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
              dpClip21PrevVel f γ τ ν x₀ vInit ζ k i) +
            clip ν (ζ k i)) := by
  rw [dpClip21AvgVel_def, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dpClip21Vel_eq_prevVel_add_clip, add_assoc]

/-- Zero-radius noise clipping reduces `DP-Clip21-GD` identically to zero raw noise. -/
theorem dpClip21State_zero_radius {n : ℕ} (f : Fin n → E → ℝ) (γ τ : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21State f γ τ 0 x₀ vInit ζ k = dpClip21State f γ τ 0 x₀ vInit 0 k := by
  induction k with
  | zero => simp
  | succ k ih => simp [dpClip21State_succ, ih]

/-- Zero raw noise makes `DP-Clip21-GD` independent of the noise clipping radius `ν`. -/
theorem dpClip21State_zero_noise {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) :
    dpClip21State f γ τ ν x₀ vInit 0 k = dpClip21State f γ τ 0 x₀ vInit 0 k := by
  induction k with
  | zero => simp
  | succ k ih => simp [dpClip21State_succ, ih]

/-- Under zero raw noise, the worker shift satisfies the exact noiseless `Clip21-GD` recursion
`v_k^i = v_{k-1}^i + clip τ (∇ f_i(x_k) - v_{k-1}^i)`. -/
theorem dpClip21Vel_zero_noise_eq_add_clip {n : ℕ} (f : Fin n → E → ℝ) (γ τ ν : ℝ) (x₀ : E)
    (vInit : Fin n → E) (k : ℕ) (i : Fin n) :
    dpClip21Vel f γ τ ν x₀ vInit 0 k i =
      dpClip21PrevVel f γ τ ν x₀ vInit 0 k i +
        clip τ (gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit 0 k) -
          dpClip21PrevVel f γ τ ν x₀ vInit 0 k i) := by
  simp [dpClip21Vel_eq_prevVel_add_clip]

/-- Maximum initial local gradient norm `B = max_i ‖gradient (f i) x₀‖` for `n > 0`. -/
def dpClip21MaxGradNorm {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖gradient (f i) x₀‖

/-- Unfolding formula for `dpClip21MaxGradNorm`. -/
theorem dpClip21MaxGradNorm_def {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) :
    dpClip21MaxGradNorm hn f x₀ =
      Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖gradient (f i) x₀‖ := by rfl

/-- Every initial local gradient norm is bounded by `dpClip21MaxGradNorm`. -/
theorem norm_grad_le_dpClip21MaxGradNorm {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E)
    (i : Fin n) : ‖gradient (f i) x₀‖ ≤ dpClip21MaxGradNorm hn f x₀ :=
  Finset.le_sup' (fun j : Fin n ↦ ‖gradient (f j) x₀‖) (Finset.mem_univ i)

/-- `dpClip21MaxGradNorm` is nonnegative. -/
theorem dpClip21MaxGradNorm_nonneg {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (x₀ : E) :
    0 ≤ dpClip21MaxGradNorm hn f x₀ :=
  (norm_nonneg _).trans (norm_grad_le_dpClip21MaxGradNorm hn f x₀ ⟨0, hn⟩)

/-- Guarded effective clipping factor `η = min {1, τ / B}`, evaluating to `1` when `B ≤ τ`
(including `B = 0`). -/
def dpClip21Eta {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (τ : ℝ) (x₀ : E) : ℝ :=
  let B := dpClip21MaxGradNorm hn f x₀
  if B ≤ τ then 1 else τ / B

/-- Unfolding formula for `dpClip21Eta`. -/
theorem dpClip21Eta_def {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (τ : ℝ) (x₀ : E) :
    dpClip21Eta hn f τ x₀ =
      let B := dpClip21MaxGradNorm hn f x₀
      if B ≤ τ then 1 else τ / B := by rfl

/-- When `B ≤ τ`, `dpClip21Eta` equals `1`. -/
theorem dpClip21Eta_of_le {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : dpClip21MaxGradNorm hn f x₀ ≤ τ) : dpClip21Eta hn f τ x₀ = 1 :=
  ite_eq_left_iff.2 fun h ↦ absurd hB h

/-- When `τ < B`, `dpClip21Eta` equals `τ / B`. -/
theorem dpClip21Eta_of_lt {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : τ < dpClip21MaxGradNorm hn f x₀) :
    dpClip21Eta hn f τ x₀ = τ / dpClip21MaxGradNorm hn f x₀ :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hB)

/-- Whenever `0 < B`, `dpClip21Eta` equals `min 1 (τ / B)`. -/
theorem dpClip21Eta_eq_min {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ} {τ : ℝ} {x₀ : E}
    (hB : 0 < dpClip21MaxGradNorm hn f x₀) :
    dpClip21Eta hn f τ x₀ = min 1 (τ / dpClip21MaxGradNorm hn f x₀) := by
  rw [dpClip21Eta_def]
  dsimp only
  split_ifs with h
  · exact (min_eq_left ((one_le_div hB).2 h)).symm
  · exact (min_eq_right ((div_lt_one hB).2 (not_le.1 h)).le).symm

/-- For `τ > 0`, `0 < dpClip21Eta`. -/
theorem dpClip21Eta_pos {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x₀ : E) : 0 < dpClip21Eta hn f τ x₀ := by
  rw [dpClip21Eta_def]
  dsimp only
  split_ifs with h
  · exact zero_lt_one
  · exact div_pos hτ (hτ.trans (not_le.1 h))

/-- For `0 ≤ τ`, `dpClip21Eta ≤ 1`. -/
theorem dpClip21Eta_le_one {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : E) : dpClip21Eta hn f τ x₀ ≤ 1 := by
  rw [dpClip21Eta_def]
  dsimp only
  split_ifs with h
  · exact le_rfl
  · have hlt : τ < dpClip21MaxGradNorm hn f x₀ := not_le.1 h
    exact (div_le_one (hτ.trans_lt hlt)).2 hlt.le

/-- If `‖u‖ ≤ max B τ`, then `dpClip21Eta ≤ clipFactor τ u` for `0 ≤ τ`. -/
theorem dpClip21Eta_le_clipFactor_of_le_max {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (x₀ : E) {u : E} (hu : ‖u‖ ≤ max (dpClip21MaxGradNorm hn f x₀) τ) :
    dpClip21Eta hn f τ x₀ ≤ clipFactor τ u := by
  have hle := clipFactor_le_clipFactor hτ hu
  have heq : (if max (dpClip21MaxGradNorm hn f x₀) τ ≤ τ then 1 else
      τ / max (dpClip21MaxGradNorm hn f x₀) τ) = dpClip21Eta hn f τ x₀ := by
    rw [dpClip21Eta_def]
    dsimp only
    rcases le_or_gt (dpClip21MaxGradNorm hn f x₀) τ with hB | hB
    · rw [max_eq_right hB, ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h),
        ite_eq_left_iff.2 (fun h ↦ absurd hB h)]
    · rw [max_eq_left hB.le, ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 hB))]
  rwa [heq] at hle

/-- Initial shift-residual bound
`G₀ = √((n : ℝ)⁻¹ * ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2)`. -/
def dpClip21ResidualBound {n : ℕ} (f : Fin n → E → ℝ) (τ ν : ℝ) (x₀ : E) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2)

/-- Unfolding formula for `dpClip21ResidualBound`. -/
theorem dpClip21ResidualBound_def {n : ℕ} (f : Fin n → E → ℝ) (τ ν : ℝ) (x₀ : E) :
    dpClip21ResidualBound f τ ν x₀ =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2) := by rfl

/-- `dpClip21ResidualBound` is nonnegative. -/
theorem dpClip21ResidualBound_nonneg {n : ℕ} (f : Fin n → E → ℝ) (τ ν : ℝ) (x₀ : E) :
    0 ≤ dpClip21ResidualBound f τ ν x₀ :=
  Real.sqrt_nonneg _

/-- For `n > 0` and `0 ≤ ν`, `ν ≤ dpClip21ResidualBound f τ ν x₀` (so `G₀ > 0` whenever
`ν > 0`). -/
theorem nu_le_dpClip21ResidualBound {n : ℕ} (hn : 0 < n) (f : Fin n → E → ℝ) (τ : ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) (x₀ : E) : ν ≤ dpClip21ResidualBound f τ ν x₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [dpClip21ResidualBound_def]
  conv_lhs => rw [← Real.sqrt_sq hν]
  refine Real.sqrt_le_sqrt ?_
  have hsum : (n : ℝ) * ν ^ 2 ≤ ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2 := by
    calc (n : ℝ) * ν ^ 2
        = ∑ _i : Fin n, ν ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_pow_left₀ hν (by linarith [abs_nonneg (‖gradient (f i) x₀‖ - τ)]) 2
  calc ν ^ 2 = (n : ℝ)⁻¹ * ((n : ℝ) * ν ^ 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)

/-- Lyapunov sequence for `DP-Clip21-GD`:
`φ_k = fAvg(x_k) - fStar + (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i, ‖∇ f_i(x_k) - v_k^i‖ ^ 2)`. -/
def dpClip21Lyapunov {n : ℕ} (f : Fin n → E → ℝ) (fStar γ τ ν η : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) : ℝ :=
  let x := dpClip21Iter f γ τ ν x₀ vInit ζ k
  let v := dpClip21Vel f γ τ ν x₀ vInit ζ k
  ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) - fStar +
    (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - v i‖ ^ 2)

/-- Unfolding formula for `dpClip21Lyapunov`. -/
theorem dpClip21Lyapunov_def {n : ℕ} (f : Fin n → E → ℝ) (fStar γ τ ν η : ℝ) (x₀ : E)
    (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    dpClip21Lyapunov f fStar γ τ ν η x₀ vInit ζ k =
      let x := dpClip21Iter f γ τ ν x₀ vInit ζ k
      let v := dpClip21Vel f γ τ ν x₀ vInit ζ k
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x) - fStar +
        (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) x - v i‖ ^ 2) := by rfl

/-- Noise amplification constant `A₃ = 2 * (1 + 2 / η) / (η * μ)`. -/
def dpClip21NoiseConst (η μ : ℝ) : ℝ :=
  2 * (1 + 2 / η) / (η * μ)

/-- Unfolding formula for `dpClip21NoiseConst`. -/
theorem dpClip21NoiseConst_def (η μ : ℝ) :
    dpClip21NoiseConst η μ = 2 * (1 + 2 / η) / (η * μ) := by rfl

/-- Positivity of `dpClip21NoiseConst` for `η > 0` and `μ > 0`. -/
theorem dpClip21NoiseConst_pos {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) :
    0 < dpClip21NoiseConst η μ := by
  rw [dpClip21NoiseConst_def]
  positivity

/-- Minimum privacy noise variance threshold
`σ_min^2(K) = 12 * τ ^ 2 * √(2 * K * log (1 / δ)) / ((1 - α) * ε)`. -/
def dpClip21SigmaMinSq (τ α ε δ : ℝ) (K : ℕ) : ℝ :=
  12 * τ ^ 2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) / ((1 - α) * ε)

/-- Unfolding formula for `dpClip21SigmaMinSq`. -/
theorem dpClip21SigmaMinSq_def (τ α ε δ : ℝ) (K : ℕ) :
    dpClip21SigmaMinSq τ α ε δ K =
      12 * τ ^ 2 * Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) / ((1 - α) * ε) := by rfl

/-- Nonnegativity of `dpClip21SigmaMinSq` for `α < 1` and `0 < ε` (or `0 ≤ ε`). -/
theorem dpClip21SigmaMinSq_nonneg (τ : ℝ) {α ε : ℝ} (hα : α < 1) (hε : 0 ≤ ε) (δ : ℝ) (K : ℕ) :
    0 ≤ dpClip21SigmaMinSq τ α ε δ K := by
  rw [dpClip21SigmaMinSq_def]
  have h1 : 0 < 1 - α := sub_pos.2 hα
  positivity

/-- Strict positivity of `dpClip21SigmaMinSq` for `τ ≠ 0`, `α < 1`, `0 < ε`, `0 < δ < 1`, and
`0 < K`. -/
theorem dpClip21SigmaMinSq_pos {τ α ε δ : ℝ} {K : ℕ} (hτ : τ ≠ 0) (hα : α < 1) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) :
    0 < dpClip21SigmaMinSq τ α ε δ K := by
  rw [dpClip21SigmaMinSq_def]
  have h1 : 0 < 1 - α := sub_pos.2 hα
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_div hδ0 |>.2 hδ1)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hsqrt : 0 < Real.sqrt (2 * (K : ℝ) * Real.log (1 / δ)) := Real.sqrt_pos.2 (by positivity)
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
  positivity

/-- Nonnegativity of `dpClip21Lyapunov` when `fStar` lower-bounds the average objective,
`0 ≤ γ`, and `0 < η`. -/
theorem dpClip21Lyapunov_nonneg {n : ℕ} {f : Fin n → E → ℝ} {fStar γ τ ν η : ℝ}
    (hlow : ∀ x : E, fStar ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x) (hγ : 0 ≤ γ) (hη : 0 < η)
    (x₀ : E) (vInit : Fin n → E) (ζ : ℕ → Fin n → E) (k : ℕ) :
    0 ≤ dpClip21Lyapunov f fStar γ τ ν η x₀ vInit ζ k := by
  rw [dpClip21Lyapunov_def]
  dsimp only
  have h1 : 0 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, f i (dpClip21Iter f γ τ ν x₀ vInit ζ k)) - fStar :=
    sub_nonneg.2 (hlow _)
  have h2 : 0 ≤ (2 * γ / η) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) (dpClip21Iter f γ τ ν x₀ vInit ζ k) -
        dpClip21Vel f γ τ ν x₀ vInit ζ k i‖ ^ 2) :=
    mul_nonneg (by positivity)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

/-- Deterministic upper bound on `φ₀` at `vInit = 0`:
`φ₀ ≤ F₀ + (2 * γ / η) * G₀ ^ 2` for every raw noise sequence `ζ`. -/
theorem dpClip21Lyapunov_zero_le {n : ℕ} (f : Fin n → E → ℝ) {fStar γ τ ν η : ℝ}
    (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (hη : 0 < η) (x₀ : E) (ζ : ℕ → Fin n → E) :
    dpClip21Lyapunov f fStar γ τ ν η x₀ 0 ζ 0 ≤
      (((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fStar) +
        (2 * γ / η) * (dpClip21ResidualBound f τ ν x₀) ^ 2 := by
  rw [dpClip21Lyapunov_def, dpClip21ResidualBound_def]
  dsimp only
  rw [dpClip21Iter_zero, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  have herr : (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖gradient (f i) x₀ - dpClip21Vel f γ τ ν x₀ 0 ζ 0 i‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (|‖gradient (f i) x₀‖ - τ| + ν) ^ 2 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rw [dpClip21Vel_zero]
    simp only [Pi.zero_apply, sub_zero, zero_add]
    have hsplit : gradient (f i) x₀ - (clip τ (gradient (f i) x₀) + clip ν (ζ 0 i)) =
        -(clip τ (gradient (f i) x₀) - gradient (f i) x₀) - clip ν (ζ 0 i) := by module
    have hnorm : ‖gradient (f i) x₀ - (clip τ (gradient (f i) x₀) + clip ν (ζ 0 i))‖ ≤
        |‖gradient (f i) x₀‖ - τ| + ν := by
      calc ‖gradient (f i) x₀ - (clip τ (gradient (f i) x₀) + clip ν (ζ 0 i))‖
          = ‖-(clip τ (gradient (f i) x₀) - gradient (f i) x₀) - clip ν (ζ 0 i)‖ := by
            rw [hsplit]
        _ ≤ ‖-(clip τ (gradient (f i) x₀) - gradient (f i) x₀)‖ + ‖clip ν (ζ 0 i)‖ :=
            norm_sub_le _ _
        _ = max 0 (‖gradient (f i) x₀‖ - τ) + ‖clip ν (ζ 0 i)‖ := by
            rw [norm_neg, norm_clip_sub_eq_max hτ]
        _ ≤ |‖gradient (f i) x₀‖ - τ| + ν :=
            add_le_add (max_le (abs_nonneg _) (le_abs_self _)) (norm_clip_le hν _)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith [mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * γ / η)]

/-- Gradient of the empirical average `(n : ℝ)⁻¹ * ∑ i, f i x` equals the average of the
component gradients when each `f i` has Lipschitz gradient. -/
theorem gradient_avg_eq {n : ℕ} {f : Fin n → E → ℝ} {L_i : Fin n → ℝ}
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i))) (x : E) :
    gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x :=
  PaperLib.Optimization.gradient_avg f
    (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_i i) x)

end DPClipDefs

end Papers.arxiv_2305_18929

end
