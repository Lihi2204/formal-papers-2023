module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K Mishra, Pushpak Jagtap,
   "Approximation-free control for unknown systems with performance and input constraints",
   arXiv:2304.11198, https://arxiv.org/abs/2304.11198. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11198.Stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Simulation Examples and Source Discrepancy Counterexamples

This module formalizes the two numerical examples from Section V of `arXiv:2304.11198` (the
inverted pendulum `\eqref{exam1}` and the second-order strict-feedback benchmark system),
verifies Assumptions 1–4, initial performance bounds `\eqref{trivcond}`, and recursive
feasibility `\eqref{cond}`/`\eqref{condex}`, and instantiates `theorem1_pic_tracking`. It also
provides compiling counterexamples for the minor source discrepancies documented in
`Papers/arxiv_2304_11198/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2304_11198.exFeasibleCond1`, `exFeasibleCond2`,
  `mem_feasibleInitialStateSet_fin2_iff`: 2D initial-state feasibility conditions `(C1)`–`(C2)`
  (`\eqref{condex}`).
- `Papers.arxiv_2304_11198.ex1Delta`, `ex1X0`, `ex1_parametrizedP_eq`,
  `ex1_mem_feasibleInitialStateSet`, `ex1_theorem1_applied`: complete verification of Example 1
  (`\eqref{exam1}`).
- `Papers.arxiv_2304_11198.ex2Delta`, `ex2X0`, `ex2_parametrizedP_eq`,
  `ex2_mem_feasibleInitialStateSet`, `ex2_isFeasibleDesign_stated`, `ex2_isFeasibleDesign_sharp`,
  `ex2_theorem1_applied`: complete verification of Example 2.
- `Papers.arxiv_2304_11198.theorem1_nonvacuity_witness`, `theorem1_nonvacuity_applied`:
  unconditional non-degenerate $n = 2$ joint-hypothesis witness for `theorem1_pic_tracking`.
- `Papers.arxiv_2304_11198.counterexample_eq_vidrange_left_endpoint`,
  `counterexample_eq_vidrange_degenerate`, `counterexample_strict_zdot_bound`,
  `counterexample_ex2_prose_p2`, `counterexample_ex2_stated_k2`,
  `counterexample_prfl1_missing_dBar`, `counterexample_ex1_prose_p2`: counterexamples backing
  `## Formalization Notes` in `Papers/arxiv_2304_11198/README.md`.

## Source correspondence

- `main.tex` (`arXiv:2304.11198`, Section V `\eqref{exam1}`–
  `\eqref{condex}`, plus Section III `\eqref{vidrange}` and Section IV `\eqref{z1bbbb}`,
  `\eqref{z1bbbbn}`, `\eqref{prfl1}`).
-/

public section

namespace Papers.arxiv_2304_11198

noncomputable section

/-! ### Helper inequalities for Euclidean norms and $c = \pi / 2$ controller evaluation -/

private lemma abs_add_abs_le_sqrt_two_mul_norm (v : EuclideanSpace ℝ (Fin 2)) :
    |v 0| + |v 1| ≤ Real.sqrt 2 * ‖v‖ := by
  have hsq_norm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hsq : (|v 0| + |v 1|) ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
    calc
      (|v 0| + |v 1|) ^ 2 = |v 0| ^ 2 + 2 * |v 0| * |v 1| + |v 1| ^ 2 := by ring
      _ ≤ |v 0| ^ 2 + (|v 0| ^ 2 + |v 1| ^ 2) + |v 1| ^ 2 := by
        nlinarith [sq_nonneg (|v 0| - |v 1|)]
      _ = 2 * (v 0 ^ 2 + v 1 ^ 2) := by rw [sq_abs, sq_abs]; ring
      _ = (Real.sqrt 2) ^ 2 * ‖v‖ ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq_norm]
      _ = (Real.sqrt 2 * ‖v‖) ^ 2 := by ring
  have h1 : 0 ≤ |v 0| + |v 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2 : 0 ≤ Real.sqrt 2 * ‖v‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v)
  nlinarith

private lemma approxFreeCtrl_pi_div_two {vBar θ : ℝ} (hθ1 : -1 < θ) (hθ2 : θ < 1) :
    approxFreeCtrl vBar (Real.pi / 2) θ = -vBar * θ := by
  rw [approxFreeCtrl_def]
  have hdiv : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_ne_zero]
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hlt1 : -(Real.pi / 2) < (Real.pi / 2) * θ := by nlinarith
  have hlt2 : (Real.pi / 2) * θ < Real.pi / 2 := by nlinarith
  rw [hdiv, one_mul, Real.arctan_tan hlt1 hlt2]
  field_simp [Real.pi_ne_zero]

/-! ### Section V, Example 1: Inverted pendulum -/

/-- Drift vector field $f$ of the inverted pendulum `\eqref{exam1}` with $m = 0.01$, $l = 1$,
$k_{\mathrm{fric}} = 0.01$, $g_{\mathrm{grav}} = 9.8$:
$f_1(\xi_1) = 0$, $f_2(\xi_1, \xi_2) = -9.8 \sin(\xi_1) - \xi_2 + \sin(\xi_2)$. -/
def ex1F : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, v => -(98 / 10 : ℝ) * Real.sin (v 0) - v 1 + Real.sin (v 1)

/-- Input gain functions $g_1(\xi_1) = 1$ and $g_2(\xi_1, \xi_2) = \frac{1}{ml^2} = 100$ of
`\eqref{exam1}`. -/
def ex1G : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, _ => 100

/-- External disturbances $d_1(t) = 0$ and $d_2(t) = 0.5 \sin(t)$ of `\eqref{exam1}`. -/
def ex1D : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, t => (1 / 2 : ℝ) * Real.sin t

/-- Desired trajectory $y_d(t) = \sin(0.5 t)$ for Example 1. -/
def ex1Yd (t : ℝ) : ℝ := Real.sin ((1 / 2 : ℝ) * t)

/-- Time derivative $\dot{y}_d(t) = 0.5 \cos(0.5 t)$ for Example 1. -/
def ex1Yd' (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * t)

/-- Linear growth constants $k_1 = 0$, $k_2 = 9.8\sqrt{2}$ for Example 1. -/
def ex1K : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (98 / 10 : ℝ) * Real.sqrt 2

/-- Gain bounds $\underline{g} = \bar{g} = (1, 100)$ for Example 1. -/
def ex1GBound : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 100

/-- Disturbance bounds $\bar{d} = (0, 0.5)$ for Example 1. -/
def ex1DBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / 2

/-- Performance upper bounds $p = (1, 1.4)$ for Example 1. -/
def ex1P : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 14 / 10

/-- Performance steady-state bounds $q = (0.05, 0.05)$ for Example 1. -/
def ex1Q : Fin 2 → ℝ := fun _ ↦ 5 / 100

/-- Performance decay rates $\mu = (0.9, 1)$ for Example 1. -/
def ex1Mu : Fin 2 → ℝ
  | ⟨0, _⟩ => 9 / 10
  | ⟨1, _⟩ => 1

/-- Virtual and actual control bounds $\bar{v} = (4.5, 8)$ for Example 1. -/
def ex1VBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 45 / 10
  | ⟨1, _⟩ => 8

/-- Controller shape parameters $c = (\pi / 2, \pi / 2)$ for Example 1. -/
def ex1C : Fin 2 → ℝ := fun _ ↦ Real.pi / 2

/-- Verification of Assumption 1 for Example 1. -/
theorem ex1_hasLinearGrowthBound : HasLinearGrowthBound ex1F ex1K := by
  rw [hasLinearGrowthBound_iff]
  intro i v
  fin_cases i
  · simp [ex1F, ex1K]
  · simp only [ex1F, ex1K]
    have hsin0 : |Real.sin (v 0)| ≤ |v 0| := Real.abs_sin_le_abs
    have hsin1 : |Real.sin (v 1)| ≤ |v 1| := Real.abs_sin_le_abs
    have htri : |-(98 / 10 : ℝ) * Real.sin (v 0) - v 1 + Real.sin (v 1)| ≤
        (98 / 10 : ℝ) * (|v 0| + |v 1|) := by
      calc
        |-(98 / 10 : ℝ) * Real.sin (v 0) - v 1 + Real.sin (v 1)| ≤
            |-(98 / 10 : ℝ) * Real.sin (v 0) - v 1| + |Real.sin (v 1)| := abs_add_le _ _
        _ ≤ |-(98 / 10 : ℝ) * Real.sin (v 0)| + |v 1| + |Real.sin (v 1)| := by
          linarith [abs_sub (-(98 / 10 : ℝ) * Real.sin (v 0)) (v 1)]
        _ = (98 / 10 : ℝ) * |Real.sin (v 0)| + |v 1| + |Real.sin (v 1)| := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 98 / 10)]
        _ ≤ (98 / 10 : ℝ) * |v 0| + |v 1| + |v 1| := by nlinarith
        _ ≤ (98 / 10 : ℝ) * (|v 0| + |v 1|) := by nlinarith [abs_nonneg (v 1)]
    have hnorm := abs_add_abs_le_sqrt_two_mul_norm v
    calc
      |-(98 / 10 : ℝ) * Real.sin (v 0) - v 1 + Real.sin (v 1)| ≤
          (98 / 10 : ℝ) * (|v 0| + |v 1|) := htri
      _ ≤ (98 / 10 : ℝ) * (Real.sqrt 2 * ‖v‖) := by nlinarith
      _ = (98 / 10 : ℝ) * Real.sqrt 2 * ‖v‖ := by ring

/-- Verification of Assumption 2 for Example 1. -/
theorem ex1_hasGainBounds : HasGainBounds ex1G ex1GBound ex1GBound := by
  rw [hasGainBounds_iff]
  intro i _
  fin_cases i <;> simp [ex1G, ex1GBound]

/-- Verification of Assumption 3 for Example 1 with $\bar{v}_0 = 1$, $r_0 = 0.5$. -/
theorem ex1_hasTrajectoryBounds : HasTrajectoryBounds ex1Yd ex1Yd' 1 (1 / 2) := by
  refine hasTrajectoryBounds_of_hasDerivAt ?_ ?_ ?_ ?_ ?_
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  · exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  · intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) ((1 / 2 : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
    exact ((Real.hasDerivAt_sin ((1 / 2 : ℝ) * t)).comp t hlin).congr_deriv
      (by simp [ex1Yd']; ring)
  · intro t _
    simp only [ex1Yd]
    exact le_trans (Real.abs_sin_le_one _) (by norm_num)
  · intro t _
    simp only [ex1Yd', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_cos_le_one ((1 / 2 : ℝ) * t)]

/-- Verification of Assumption 4 for Example 1. -/
theorem ex1_hasDisturbanceBounds : HasDisturbanceBounds ex1D ex1DBar := by
  rw [hasDisturbanceBounds_iff]
  intro i t _
  fin_cases i
  · simp [ex1D, ex1DBar]
  · simp only [ex1D, ex1DBar, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_sin_le_one t]

/-- Verification of initial condition `\eqref{trivcond}` for Example 1 at
$\xi(0) = (-0.5, 1)$. -/
theorem ex1_isInitiallyWithinBounds {ξ : ℝ → Fin 2 → ℝ}
    (h0 : ξ 0 0 = -(1 / 2 : ℝ)) (h1 : ξ 0 1 = 1) :
    IsInitiallyWithinBounds ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ := by
  rw [isInitiallyWithinBounds_iff]
  intro i
  fin_cases i
  · rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0, perfFun_zero]
    simp [ex1Yd, ex1P, h0]
    norm_num
  · rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, perfFun_zero, virtualInput_eq]
    have hz0 :
        backstepError ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ ⟨0, by omega⟩ 0 = -(1 / 2 : ℝ) := by
      rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0]
      simp [ex1Yd, h0]
    have hψ0 : perfFun (ex1P ⟨0, by omega⟩) (ex1Q ⟨0, by omega⟩) (ex1Mu ⟨0, by omega⟩) 0 = 1 := by
      rw [perfFun_zero]; simp [ex1P]
    have hθ0 : auxError (backstepError ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ ⟨0, by omega⟩ 0)
        (perfFun (ex1P ⟨0, by omega⟩) (ex1Q ⟨0, by omega⟩) (ex1Mu ⟨0, by omega⟩) 0) =
        -(1 / 2 : ℝ) := by
      rw [auxError_def, hz0, hψ0]; norm_num
    rw [hθ0]
    have hu0 : approxFreeCtrl (ex1VBar ⟨0, by omega⟩) (ex1C ⟨0, by omega⟩) (-(1 / 2 : ℝ)) =
        (9 / 4 : ℝ) := by
      rw [approxFreeCtrl_def]
      simp only [ex1VBar, ex1C]
      have harg1 : (Real.pi / 2) * -(1 / 2 : ℝ) = -(Real.pi / 4) := by ring
      have harg2 : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_ne_zero]
      rw [harg1, harg2, Real.tan_neg, Real.tan_pi_div_four, one_mul, Real.arctan_neg,
        Real.arctan_one]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hu0]
    simp only [ex1P]
    change |ξ 0 1 - 9 / 4| < 14 / 10
    rw [h1]
    norm_num

/-- Verification of the recursive feasibility condition `\eqref{cond}`/`\eqref{condex}` for
Example 1. -/
theorem ex1_isFeasibleDesign :
    IsFeasibleDesign ex1K ex1DBar ex1GBound ex1GBound ex1P ex1Q ex1Mu ex1VBar ex1C 1 (1 / 2) := by
  have hδ0 : ‖feasibilityDelta ex1P 1 ex1VBar ⟨0, by omega⟩‖ = 2 := by
    have h00 : feasibilityDelta ex1P 1 ex1VBar ⟨0, by omega⟩ 0 = 1 + 1 := by
      simp [ex1P]
    have hsq : ‖feasibilityDelta ex1P 1 ex1VBar ⟨0, by omega⟩‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, h00]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta ex1P 1 ex1VBar ⟨0, by omega⟩)]
  have hφ0 : feasibilityPhi ex1K ex1DBar ex1GBound ex1P ex1Q ex1Mu ex1VBar ex1C 1 (1 / 2)
      ⟨0, by omega⟩ = (64 / 10 : ℝ) := by
    rw [feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2), hδ0]
    simp [ex1K, ex1DBar, ex1GBound, ex1P, ex1VBar]
    norm_num
  have hr0 : feasibilityRate ex1K ex1DBar ex1GBound ex1P ex1Q ex1Mu ex1VBar ex1C 1 (1 / 2)
      ⟨0, by omega⟩ = (5798475 / 10000 : ℝ) := by
    rw [feasibilityRate_eq, hφ0]
    simp only [ex1Q, ex1Mu, ex1P, ex1VBar, ex1C]
    rw [phiLower_pi_div_two]
    simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 45 / 10)]
    norm_num
  have hδ1 : ‖feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩‖ < 7 := by
    have h10 : feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩ 0 = 1 + 1 := by
      simp [ex1P]
    have h11 : feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩ 1 = 14 / 10 + 45 / 10 := by
      simpa [ex1P, ex1VBar] using
        feasibilityDelta_succ ex1P 1 ex1VBar ⟨1, by omega⟩ 0
          (hj := Nat.succ_lt_succ (Nat.zero_lt_succ 0))
    have hsq : ‖feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩‖ ^ 2 < 7 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, h10, h11]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩)]
  have hk1_lt : ex1K ⟨1, by omega⟩ * ‖feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩‖ <
      (98 : ℝ) := by
    have hsqrt2 : Real.sqrt 2 < (142 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    simp only [ex1K]
    nlinarith [norm_nonneg (feasibilityDelta ex1P 1 ex1VBar ⟨1, by omega⟩)]
  rw [isFeasibleDesign_iff]
  intro i
  fin_cases i
  · rw [hφ0]
    simp [ex1GBound, ex1VBar, ex1Mu, ex1Q, ex1P]
    norm_num
  · rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega), hr0]
    simp only [ex1DBar, ex1GBound, ex1VBar, ex1Mu, ex1Q, ex1P]
    linarith

/-- Instantiation of Theorem 1 for Example 1 (`\eqref{exam1}`): any closed-loop
trajectory starting at $\xi(0) = (-0.5, 1)$ satisfies $|z_1(t)| < \psi_1(t)$, $|\upsilon(t)| < 8$,
and uniform boundedness of all closed-loop signals for all $t \ge 0$. -/
theorem ex1_theorem1_applied {ξ : ℝ → Fin 2 → ℝ}
    (h0 : ξ 0 0 = -(1 / 2 : ℝ)) (h1 : ξ 0 1 = 1)
    (hsol : IsPureFeedbackSolution ex1F ex1G ex1D
      (virtualInput ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ ⟨1, by omega⟩) ξ) :
    (∀ t : ℝ, 0 ≤ t →
      |backstepError ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ ⟨0, by omega⟩ t| <
        perfFun (ex1P ⟨0, by omega⟩) (ex1Q ⟨0, by omega⟩) (ex1Mu ⟨0, by omega⟩) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      |virtualInput ex1P ex1Q ex1Mu ex1VBar ex1C ex1Yd ξ ⟨1, by omega⟩ t| < 8) := by
  have hthm := theorem1_pic_tracking (by omega : 0 < 2)
    ex1_hasLinearGrowthBound ex1_hasGainBounds ex1_hasTrajectoryBounds ex1_hasDisturbanceBounds
    (fun i ↦ by fin_cases i <;> simp [ex1Q])
    (fun i ↦ by fin_cases i <;> simp [ex1Q, ex1P] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [ex1Mu])
    (fun i ↦ by fin_cases i <;> simp [ex1VBar])
    (fun _ ↦ Real.pi_div_two_pos)
    ex1_isFeasibleDesign (ex1_isInitiallyWithinBounds h0 h1) hsol
  exact ⟨hthm.1, hthm.2.1⟩

/-! ### Initial-state feasibility conditions `(C1)`–`(C2)` (`\eqref{condex}`) -/

/-- Initial-state feasibility condition `(C1)` in `\eqref{condex}` (`main.tex:613`) for $n = 2$
at initial state $(x', y') = (\xi_1(0), \xi_2(0))$. -/
def exFeasibleCond1 (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) : Prop :=
  let p := parametrizedP vBar c yd0 ![x', y'] Δ
  feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨0, by omega⟩ <
    (gUpper ⟨0, by omega⟩ + gLower ⟨0, by omega⟩) * vBar ⟨0, by omega⟩ +
      μ ⟨0, by omega⟩ * (q ⟨0, by omega⟩ - p ⟨0, by omega⟩)

/-- Initial-state feasibility condition `(C2)` in `\eqref{condex}` (`main.tex:614`) for $n = 2$
at initial state $(x', y') = (\xi_1(0), \xi_2(0))$. -/
def exFeasibleCond2 (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) : Prop :=
  let p := parametrizedP vBar c yd0 ![x', y'] Δ
  feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨1, by omega⟩ <
    (gUpper ⟨1, by omega⟩ + gLower ⟨1, by omega⟩) * vBar ⟨1, by omega⟩ +
      μ ⟨1, by omega⟩ * (q ⟨1, by omega⟩ - p ⟨1, by omega⟩)

/-- Unfolding lemma for `exFeasibleCond1`. -/
theorem exFeasibleCond1_iff (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) :
    exFeasibleCond1 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' ↔
      let p := parametrizedP vBar c yd0 ![x', y'] Δ
      feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨0, by omega⟩ <
        (gUpper ⟨0, by omega⟩ + gLower ⟨0, by omega⟩) * vBar ⟨0, by omega⟩ +
          μ ⟨0, by omega⟩ * (q ⟨0, by omega⟩ - p ⟨0, by omega⟩) :=
  Iff.rfl

/-- Unfolding lemma for `exFeasibleCond2`. -/
theorem exFeasibleCond2_iff (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) :
    exFeasibleCond2 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' ↔
      let p := parametrizedP vBar c yd0 ![x', y'] Δ
      feasibilityPhi k dBar gUpper p q μ vBar c vBar0 r0 ⟨1, by omega⟩ <
        (gUpper ⟨1, by omega⟩ + gLower ⟨1, by omega⟩) * vBar ⟨1, by omega⟩ +
          μ ⟨1, by omega⟩ * (q ⟨1, by omega⟩ - p ⟨1, by omega⟩) :=
  Iff.rfl

private lemma parametrizedP_fin2_zero (vBar c : Fin 2 → ℝ) (yd0 : ℝ) (x0 Δ : Fin 2 → ℝ) :
    parametrizedP vBar c yd0 x0 Δ ⟨0, by omega⟩ =
      |x0 ⟨0, by omega⟩ - yd0| + Δ ⟨0, by omega⟩ := by
  have h := parametrizedP_eq_abs_backstepError_add
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) vBar c (fun _ ↦ yd0) x0 Δ (fun _ ↦ x0) rfl
    ⟨0, by omega⟩
  rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0] at h
  exact h

private lemma parametrizedP_fin2_one (vBar c : Fin 2 → ℝ) (yd0 : ℝ) (x0 Δ : Fin 2 → ℝ) :
    parametrizedP vBar c yd0 x0 Δ ⟨1, by omega⟩ =
      |x0 ⟨1, by omega⟩ - approxFreeCtrl (vBar ⟨0, by omega⟩) (c ⟨0, by omega⟩)
        (auxError (x0 ⟨0, by omega⟩ - yd0)
          (|x0 ⟨0, by omega⟩ - yd0| + Δ ⟨0, by omega⟩))| +
      Δ ⟨1, by omega⟩ := by
  have h0 := parametrizedP_fin2_zero vBar c yd0 x0 Δ
  have h1 := parametrizedP_eq_abs_backstepError_add
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) vBar c (fun _ ↦ yd0) x0 Δ (fun _ ↦ x0) rfl
    ⟨1, by omega⟩
  rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, virtualInput_eq, perfFun_zero,
    backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0, h0] at h1
  exact h1

private lemma fin2_delta0_norm (p : Fin 2 → ℝ) (vBar0 : ℝ) (vBar : Fin 2 → ℝ) :
    ‖feasibilityDelta p vBar0 vBar ⟨0, by omega⟩‖ = |p 0 + vBar0| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, feasibilityDelta_zero, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

private lemma fin2_delta1_norm (p : Fin 2 → ℝ) (vBar0 : ℝ) (vBar : Fin 2 → ℝ) :
    ‖feasibilityDelta p vBar0 vBar ⟨1, by omega⟩‖ =
      Real.sqrt ((p 0 + vBar0) ^ 2 + (p 1 + vBar 0) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    feasibilityDelta_zero]
  have h1 : (feasibilityDelta p vBar0 vBar ⟨1, by omega⟩).ofLp 1 = p 1 + vBar 0 :=
    feasibilityDelta_succ p vBar0 vBar ⟨1, by omega⟩ 0 (by omega : 0 + 1 < 1 + 1)
  rw [h1]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Explicit scalar form of `(C1)` (`\eqref{condex}`, `main.tex:609-613`) in terms of $(x', y')$. -/
theorem exFeasibleCond1_eq (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) :
    exFeasibleCond1 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' ↔
      let p1 := |x' - yd0| + Δ 0
      let p2 := |y' - approxFreeCtrl (vBar 0) (c 0) (auxError (x' - yd0) p1)| + Δ 1
      k 0 * |p1 + vBar0| + dBar 0 + gUpper 0 * p2 + gUpper 0 * vBar 0 + r0 <
        (gUpper 0 + gLower 0) * vBar 0 + μ 0 * (q 0 - p1) := by
  rw [exFeasibleCond1_iff]
  dsimp only
  rw [feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2), fin2_delta0_norm]
  have hp0 : parametrizedP vBar c yd0 ![x', y'] Δ 0 = |x' - yd0| + Δ 0 :=
    parametrizedP_fin2_zero vBar c yd0 ![x', y'] Δ
  have hp1 : parametrizedP vBar c yd0 ![x', y'] Δ ⟨1, by omega⟩ =
      |y' - approxFreeCtrl (vBar 0) (c 0) (auxError (x' - yd0) (|x' - yd0| + Δ 0))| + Δ 1 :=
    parametrizedP_fin2_one vBar c yd0 ![x', y'] Δ
  change k 0 * |parametrizedP vBar c yd0 ![x', y'] Δ 0 + vBar0| + dBar 0 +
      gUpper 0 * parametrizedP vBar c yd0 ![x', y'] Δ ⟨1, by omega⟩ +
      gUpper 0 * vBar 0 + r0 <
    (gUpper 0 + gLower 0) * vBar 0 + μ 0 * (q 0 - parametrizedP vBar c yd0 ![x', y'] Δ 0) ↔ _
  rw [hp0, hp1]

/-- Explicit scalar form of `(C2)` (`\eqref{condex}`, `main.tex:609-614`) in terms of $(x', y')$. -/
theorem exFeasibleCond2_eq (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) :
    exFeasibleCond2 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' ↔
      let p1 := |x' - yd0| + Δ 0
      let p2 := |y' - approxFreeCtrl (vBar 0) (c 0) (auxError (x' - yd0) p1)| + Δ 1
      let φ1 := k 0 * |p1 + vBar0| + dBar 0 + gUpper 0 * p2 + gUpper 0 * vBar 0 + r0
      let r1 := (φ1 / q 0 + μ 0 * (p1 - q 0) / p1) * |phiLower (vBar 0) (c 0)|
      k 1 * Real.sqrt ((p1 + vBar0) ^ 2 + (p2 + vBar 0) ^ 2) + dBar 1 + gUpper 1 * vBar 1 + r1 <
        (gUpper 1 + gLower 1) * vBar 1 + μ 1 * (q 1 - p2) := by
  rw [exFeasibleCond2_iff]
  dsimp only
  rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega),
    feasibilityRate_eq,
    feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2),
    fin2_delta0_norm, fin2_delta1_norm]
  have hp0 : parametrizedP vBar c yd0 ![x', y'] Δ 0 = |x' - yd0| + Δ 0 :=
    parametrizedP_fin2_zero vBar c yd0 ![x', y'] Δ
  have hp1 : parametrizedP vBar c yd0 ![x', y'] Δ 1 =
      |y' - approxFreeCtrl (vBar 0) (c 0) (auxError (x' - yd0) (|x' - yd0| + Δ 0))| + Δ 1 :=
    parametrizedP_fin2_one vBar c yd0 ![x', y'] Δ
  change k 1 * Real.sqrt
      ((parametrizedP vBar c yd0 ![x', y'] Δ 0 + vBar0) ^ 2 +
        (parametrizedP vBar c yd0 ![x', y'] Δ 1 + vBar 0) ^ 2) +
      dBar 1 + gUpper 1 * vBar 1 +
      ((k 0 * |parametrizedP vBar c yd0 ![x', y'] Δ 0 + vBar0| + dBar 0 +
          gUpper 0 * parametrizedP vBar c yd0 ![x', y'] Δ 1 + gUpper 0 * vBar 0 + r0) /
          q 0 +
        μ 0 * (parametrizedP vBar c yd0 ![x', y'] Δ 0 - q 0) /
          parametrizedP vBar c yd0 ![x', y'] Δ 0) *
        |phiLower (vBar 0) (c 0)| <
    (gUpper 1 + gLower 1) * vBar 1 + μ 1 * (q 1 - parametrizedP vBar c yd0 ![x', y'] Δ 1) ↔ _
  rw [hp0, hp1]

/-- Characterization of 2D viable initial-state membership (`\eqref{condex}`,
`main.tex:609-617`) via `(C1)` and `(C2)`. -/
theorem mem_feasibleInitialStateSet_fin2_iff
    (k dBar gLower gUpper q μ vBar c : Fin 2 → ℝ)
    (yd0 vBar0 r0 : ℝ) (Δ : Fin 2 → ℝ) (x' y' : ℝ) :
    (![x', y'] : Fin 2 → ℝ) ∈
        feasibleInitialStateSet k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ ↔
      exFeasibleCond1 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' ∧
        exFeasibleCond2 k dBar gLower gUpper q μ vBar c yd0 vBar0 r0 Δ x' y' := by
  rw [mem_feasibleInitialStateSet_iff, isFeasibleDesign_iff, Fin.forall_fin_two]
  rfl

/-- Transient overshoot margins $\Delta = (0.5, 0.1)$ for Example 1 (`main.tex:600-601`). -/
def ex1Delta : Fin 2 → ℝ := ![1 / 2, 1 / 10]

/-- Selected initial state $x_0 = \xi(0) = (-0.5, 1)$ for Example 1 (`main.tex:600, 617`). -/
def ex1X0 : Fin 2 → ℝ := ![-(1 / 2), 1]

private def ex1PSharp : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 27 / 20

private lemma ex1_u0_val :
    approxFreeCtrl (ex1VBar ⟨0, by omega⟩) (ex1C ⟨0, by omega⟩)
      (auxError (-(1 / 2 : ℝ) - 0) (|-(1 / 2 : ℝ) - 0| + 1 / 2)) = (9 / 4 : ℝ) := by
  have hθ : auxError (-(1 / 2 : ℝ) - 0) (|-(1 / 2 : ℝ) - 0| + 1 / 2) = -(1 / 2 : ℝ) := by
    rw [auxError_def]; norm_num
  rw [hθ]
  simp only [ex1VBar, ex1C]
  rw [approxFreeCtrl_pi_div_two (by norm_num) (by norm_num)]
  norm_num

/-- Exact initial performance bounds $p = (1, 1.35)$ produced by `parametrizedP` for Example 1
at $\xi(0) = (-0.5, 1)$ and $\Delta = (0.5, 0.1)$ (`main.tex:601` rounds $p_2 = 1.35$ to
$1.4$, which corresponds to $\Delta_2 = 0.15$). -/
theorem ex1_parametrizedP_eq :
    parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta = ![1, 27 / 20] := by
  have hyd0 : ex1Yd 0 = 0 := by simp [ex1Yd]
  funext i
  fin_cases i
  · change parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta ⟨0, by omega⟩ = 1
    rw [parametrizedP_fin2_zero, hyd0]
    have hx0 : ex1X0 ⟨0, by omega⟩ = -(1 / 2 : ℝ) := rfl
    have hd0 : ex1Delta ⟨0, by omega⟩ = 1 / 2 := rfl
    rw [hx0, hd0]
    norm_num
  · change parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta ⟨1, by omega⟩ = 27 / 20
    rw [parametrizedP_fin2_one, hyd0]
    have hx0 : ex1X0 ⟨0, by omega⟩ = -(1 / 2 : ℝ) := rfl
    have hx1 : ex1X0 ⟨1, by omega⟩ = 1 := rfl
    have hd0 : ex1Delta ⟨0, by omega⟩ = 1 / 2 := rfl
    have hd1 : ex1Delta ⟨1, by omega⟩ = 1 / 10 := rfl
    rw [hx0, hx1, hd0, hd1, ex1_u0_val]
    norm_num

/-- With $\Delta = (0.5, 0.15)$, `parametrizedP` matches the stated $p = (1, 1.4)$ (`ex1P`)
in Example 1 (`main.tex:601`). -/
theorem ex1_parametrizedP_of_delta15 :
    parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ![1 / 2, 3 / 20] = ex1P := by
  let d15 : Fin 2 → ℝ := ![1 / 2, 3 / 20]
  have hyd0 : ex1Yd 0 = 0 := by simp [ex1Yd]
  change parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 d15 = ex1P
  funext i
  fin_cases i
  · change parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 d15 ⟨0, by omega⟩ = ex1P ⟨0, by omega⟩
    rw [parametrizedP_fin2_zero, hyd0]
    have hx0 : ex1X0 ⟨0, by omega⟩ = -(1 / 2 : ℝ) := rfl
    have hd0 : d15 ⟨0, by omega⟩ = 1 / 2 := rfl
    rw [hx0, hd0]
    simp [ex1P]
    norm_num
  · change parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 d15 ⟨1, by omega⟩ = ex1P ⟨1, by omega⟩
    rw [parametrizedP_fin2_one, hyd0]
    have hx0 : ex1X0 ⟨0, by omega⟩ = -(1 / 2 : ℝ) := rfl
    have hx1 : ex1X0 ⟨1, by omega⟩ = 1 := rfl
    have hd0 : d15 ⟨0, by omega⟩ = 1 / 2 := rfl
    have hd1 : d15 ⟨1, by omega⟩ = 3 / 20 := rfl
    rw [hx0, hx1, hd0, hd1, ex1_u0_val]
    simp [ex1P]
    norm_num

/-- Verification that $x_0 = (-0.5, 1)$ lies in `feasibleInitialStateSet` (`\eqref{condex}`,
`main.tex:609-617`) for Example 1 with $\Delta = (0.5, 0.1)$. -/
theorem ex1_mem_feasibleInitialStateSet :
    ex1X0 ∈ feasibleInitialStateSet ex1K ex1DBar ex1GBound ex1GBound ex1Q ex1Mu
      ex1VBar ex1C (ex1Yd 0) 1 (1 / 2) ex1Delta := by
  have hp_eq : (![1, 27 / 20] : Fin 2 → ℝ) = ex1PSharp := by
    funext i; fin_cases i <;> rfl
  rw [mem_feasibleInitialStateSet_iff, ex1_parametrizedP_eq, hp_eq]
  have hδ0 : ‖feasibilityDelta ex1PSharp 1 ex1VBar ⟨0, by omega⟩‖ = 2 := by
    have h00 : feasibilityDelta ex1PSharp 1 ex1VBar ⟨0, by omega⟩ 0 = 1 + 1 := by
      simp [ex1PSharp]
    have hsq : ‖feasibilityDelta ex1PSharp 1 ex1VBar ⟨0, by omega⟩‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, h00]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta ex1PSharp 1 ex1VBar ⟨0, by omega⟩)]
  have hφ0 : feasibilityPhi ex1K ex1DBar ex1GBound ex1PSharp ex1Q ex1Mu ex1VBar ex1C 1 (1 / 2)
      ⟨0, by omega⟩ = (127 / 20 : ℝ) := by
    rw [feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2), hδ0]
    simp [ex1K, ex1DBar, ex1GBound, ex1VBar, ex1PSharp]
    norm_num
  have hr0 : feasibilityRate ex1K ex1DBar ex1GBound ex1PSharp ex1Q ex1Mu ex1VBar ex1C 1 (1 / 2)
      ⟨0, by omega⟩ = (230139 / 400 : ℝ) := by
    rw [feasibilityRate_eq, hφ0]
    simp only [ex1Q, ex1Mu, ex1VBar, ex1C, ex1PSharp]
    rw [phiLower_pi_div_two]
    simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 45 / 10)]
    norm_num
  have hδ1 : ‖feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩‖ < 7 := by
    have h10 : feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩ 0 = 1 + 1 := by
      simp [ex1PSharp]
    have h11 : feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩ 1 = 27 / 20 + 45 / 10 := by
      simpa [ex1VBar, ex1PSharp] using
        feasibilityDelta_succ ex1PSharp 1 ex1VBar ⟨1, by omega⟩ 0
          (hj := Nat.succ_lt_succ (Nat.zero_lt_succ 0))
    have hsq : ‖feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩‖ ^ 2 < 7 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, h10, h11]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩)]
  have hk1_lt : ex1K ⟨1, by omega⟩ *
      ‖feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩‖ < (98 : ℝ) := by
    have hsqrt2 : Real.sqrt 2 < (142 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    simp only [ex1K]
    nlinarith [norm_nonneg (feasibilityDelta ex1PSharp 1 ex1VBar ⟨1, by omega⟩)]
  rw [isFeasibleDesign_iff]
  intro i
  fin_cases i
  · rw [hφ0]
    simp [ex1GBound, ex1VBar, ex1Mu, ex1Q, ex1PSharp]
    norm_num
  · rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega), hr0]
    simp only [ex1DBar, ex1GBound, ex1VBar, ex1Mu, ex1Q, ex1PSharp]
    linarith

/-! ### Section V, Example 2: Second-order strict-feedback benchmark system -/

/-- Drift vector field $f_1(\xi_1) = 0.5\sin(\xi_1)$, $f_2(\xi_1, \xi_2) = \sin(\xi_1) + \xi_2$
for Example 2 (`main.tex:643-649`). -/
def ex2F : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, v => (1 / 2 : ℝ) * Real.sin (v 0)
  | ⟨1, _⟩, v => Real.sin (v 0) + v 1

/-- Input gain functions $g_1 = 5$, $g_2 = 7$ for Example 2. -/
def ex2G : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, _ => 5
  | ⟨1, _⟩, _ => 7

/-- External disturbances $d_1(t) = 0.2\sin(t)$, $d_2(t) = 0.5\sin(t)$ for Example 2. -/
def ex2D : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, t => (2 / 10 : ℝ) * Real.sin t
  | ⟨1, _⟩, t => (5 / 10 : ℝ) * Real.sin t

/-- Desired trajectory $y_d(t) = 0.5\sin(t)$ for Example 2. -/
def ex2Yd (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin t

/-- Time derivative $\dot{y}_d(t) = 0.5\cos(t)$ for Example 2. -/
def ex2Yd' (t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.cos t

/-- Sharp Euclidean growth constants $k_1 = 0.5$, $k_2 = \sqrt{2}$ for Example 2. -/
def ex2KSharp : Fin 2 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => Real.sqrt 2

/-- Authors' stated growth constants $k_1 = 0.5$, $k_2 = 1$ for Example 2 (`main.tex:650`). -/
def ex2KStated : Fin 2 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1

/-- Gain bounds $\underline{g} = \bar{g} = (5, 7)$ for Example 2. -/
def ex2GBound : Fin 2 → ℝ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 7

/-- Disturbance bounds $\bar{d} = (0.2, 0.5)$ for Example 2. -/
def ex2DBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 2 / 10
  | ⟨1, _⟩ => 5 / 10

/-- Performance upper bounds $p = (1, 0.4)$ matching $\psi_1, \psi_2$ in Example 2. -/
def ex2P : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4 / 10

/-- Performance steady-state bounds $q = (0.08, 0.01)$ for Example 2. -/
def ex2Q : Fin 2 → ℝ
  | ⟨0, _⟩ => 8 / 100
  | ⟨1, _⟩ => 1 / 100

/-- Performance decay rates $\mu = (0.9, 0.5)$ for Example 2. -/
def ex2Mu : Fin 2 → ℝ
  | ⟨0, _⟩ => 9 / 10
  | ⟨1, _⟩ => 5 / 10

/-- Virtual and actual control bounds $\bar{v} = (1, 16)$ for Example 2. -/
def ex2VBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 16

/-- Verification of Assumption 1 for Example 2 with $k = (0.5, \sqrt{2})$. -/
theorem ex2_hasLinearGrowthBound : HasLinearGrowthBound ex2F ex2KSharp := by
  rw [hasLinearGrowthBound_iff]
  intro i v
  fin_cases i
  · simp only [ex2F, ex2KSharp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnorm : |v 0| ≤ ‖v‖ := by
      have hsq : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg (v 0), norm_nonneg v]
    exact mul_le_mul_of_nonneg_left (le_trans Real.abs_sin_le_abs hnorm) (by norm_num)
  · simp only [ex2F, ex2KSharp]
    calc
      |Real.sin (v 0) + v 1| ≤ |Real.sin (v 0)| + |v 1| := abs_add_le _ _
      _ ≤ |v 0| + |v 1| := by linarith [Real.abs_sin_le_abs (x := v 0)]
      _ ≤ Real.sqrt 2 * ‖v‖ := abs_add_abs_le_sqrt_two_mul_norm v

/-- Verification of Assumption 2 for Example 2. -/
theorem ex2_hasGainBounds : HasGainBounds ex2G ex2GBound ex2GBound := by
  rw [hasGainBounds_iff]
  intro i _
  fin_cases i <;> simp [ex2G, ex2GBound]

/-- Verification of Assumption 3 for Example 2 with $\bar{v}_0 = 0.5$,
$r_0 = 0.5$. -/
theorem ex2_hasTrajectoryBounds : HasTrajectoryBounds ex2Yd ex2Yd' (1 / 2) (1 / 2) := by
  refine hasTrajectoryBounds_of_hasDerivAt ?_ ?_ ?_ ?_ ?_
  · exact (continuous_const.mul Real.continuous_sin).continuousOn
  · exact (continuous_const.mul Real.continuous_cos).continuousOn
  · intro t _
    exact ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).congr_deriv (by simp [ex2Yd'])
  · intro t _
    simp only [ex2Yd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_sin_le_one t]
  · intro t _
    simp only [ex2Yd', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [Real.abs_cos_le_one t]

/-- Verification of Assumption 4 for Example 2. -/
theorem ex2_hasDisturbanceBounds : HasDisturbanceBounds ex2D ex2DBar := by
  rw [hasDisturbanceBounds_iff]
  intro i t _
  fin_cases i
  · simp only [ex2D, ex2DBar, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 10)]
    nlinarith [Real.abs_sin_le_one t]
  · simp only [ex2D, ex2DBar, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 10)]
    nlinarith [Real.abs_sin_le_one t]

/-- Verification of initial condition `\eqref{trivcond}` for Example 2 at
$\xi(0) = (0.5, -0.8)$ with $p = (1, 0.4)$. -/
theorem ex2_isInitiallyWithinBounds {ξ : ℝ → Fin 2 → ℝ}
    (h0 : ξ 0 0 = 1 / 2) (h1 : ξ 0 1 = -(8 / 10 : ℝ)) :
    IsInitiallyWithinBounds ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ := by
  rw [isInitiallyWithinBounds_iff]
  intro i
  fin_cases i
  · rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0, perfFun_zero]
    simp [ex2Yd, ex2P, h0]
    norm_num
  · rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, perfFun_zero, virtualInput_eq]
    have hz0 : backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨0, by omega⟩ 0 = 1 / 2 := by
      rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0]
      simp [ex2Yd, h0]
    have hψ0 : perfFun (ex2P ⟨0, by omega⟩) (ex2Q ⟨0, by omega⟩) (ex2Mu ⟨0, by omega⟩) 0 = 1 := by
      rw [perfFun_zero]; simp [ex2P]
    have hθ0 : auxError (backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨0, by omega⟩ 0)
        (perfFun (ex2P ⟨0, by omega⟩) (ex2Q ⟨0, by omega⟩) (ex2Mu ⟨0, by omega⟩) 0) = 1 / 2 := by
      rw [auxError_def, hz0, hψ0]; norm_num
    rw [hθ0]
    have hu0 : approxFreeCtrl (ex2VBar ⟨0, by omega⟩) (ex1C ⟨0, by omega⟩) (1 / 2 : ℝ) =
        -(1 / 2 : ℝ) := by
      rw [approxFreeCtrl_def]
      simp only [ex2VBar, ex1C]
      have harg1 : (Real.pi / 2) * (1 / 2 : ℝ) = Real.pi / 4 := by ring
      have harg2 : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_ne_zero]
      rw [harg1, harg2, Real.tan_pi_div_four, one_mul, Real.arctan_one]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hu0]
    simp only [ex2P]
    change |ξ 0 1 - -(1 / 2 : ℝ)| < 4 / 10
    rw [h1]
    norm_num

private lemma ex2_phi0_and_r0 {k : Fin 2 → ℝ} (hk0 : k ⟨0, by omega⟩ = 1 / 2) :
    feasibilityPhi k ex2DBar ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C (1 / 2) (1 / 2)
        ⟨0, by omega⟩ = (169 / 20 : ℝ) ∧
      feasibilityRate k ex2DBar ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C (1 / 2) (1 / 2)
        ⟨0, by omega⟩ = (106453 / 1000 : ℝ) := by
  have hδ0 : ‖feasibilityDelta ex2P (1 / 2) ex2VBar ⟨0, by omega⟩‖ = 3 / 2 := by
    have h00 : feasibilityDelta ex2P (1 / 2) ex2VBar ⟨0, by omega⟩ 0 = 1 + 1 / 2 := by
      simp [ex2P]
    have hsq : ‖feasibilityDelta ex2P (1 / 2) ex2VBar ⟨0, by omega⟩‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, h00]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta ex2P (1 / 2) ex2VBar ⟨0, by omega⟩)]
  have hφ0 : feasibilityPhi k ex2DBar ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C (1 / 2) (1 / 2)
      ⟨0, by omega⟩ = (169 / 20 : ℝ) := by
    rw [feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2), hδ0, hk0]
    simp [ex2DBar, ex2GBound, ex2P, ex2VBar]
    norm_num
  have hr0 : feasibilityRate k ex2DBar ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C (1 / 2) (1 / 2)
      ⟨0, by omega⟩ = (106453 / 1000 : ℝ) := by
    rw [feasibilityRate_eq, hφ0]
    simp only [ex2Q, ex2Mu, ex2P, ex2VBar, ex1C]
    rw [phiLower_pi_div_two]
    simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
    norm_num
  exact ⟨hφ0, hr0⟩

private lemma ex2_delta1_norm_lt : ‖feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩‖ < 3 := by
  have h10 : feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩ 0 = 1 + 1 / 2 := by
    simp [ex2P]
  have h11 : feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩ 1 = 4 / 10 + 1 := by
    simpa [ex2P, ex2VBar] using
      feasibilityDelta_succ ex2P (1 / 2) ex2VBar ⟨1, by omega⟩ 0
        (hj := Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have hsq : ‖feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, h10, h11]
    norm_num
  nlinarith [norm_nonneg (feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩)]

/-- Verification of recursive feasibility `\eqref{cond}` for Example 2 under the authors' stated
parameters $k = (0.5, 1)$. -/
theorem ex2_isFeasibleDesign_stated :
    IsFeasibleDesign ex2KStated ex2DBar ex2GBound ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C
      (1 / 2) (1 / 2) := by
  rcases ex2_phi0_and_r0 (by simp [ex2KStated] : ex2KStated ⟨0, by omega⟩ = 1 / 2) with
    ⟨hφ0, hr0⟩
  have hδ1 := ex2_delta1_norm_lt
  rw [isFeasibleDesign_iff]
  intro i
  fin_cases i
  · rw [hφ0]
    simp [ex2GBound, ex2VBar, ex2Mu, ex2Q, ex2P]
    norm_num
  · rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega), hr0]
    simp only [ex2KStated, ex2DBar, ex2GBound, ex2VBar, ex2Mu, ex2Q, ex2P]
    linarith

/-- Verification of recursive feasibility `\eqref{cond}` for Example 2 under the sharp Euclidean
growth constants $k = (0.5, \sqrt{2})$. -/
theorem ex2_isFeasibleDesign_sharp :
    IsFeasibleDesign ex2KSharp ex2DBar ex2GBound ex2GBound ex2P ex2Q ex2Mu ex2VBar ex1C
      (1 / 2) (1 / 2) := by
  rcases ex2_phi0_and_r0 (by simp [ex2KSharp] : ex2KSharp ⟨0, by omega⟩ = 1 / 2) with
    ⟨hφ0, hr0⟩
  have hδ1 := ex2_delta1_norm_lt
  have hsqrt2 : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [isFeasibleDesign_iff]
  intro i
  fin_cases i
  · rw [hφ0]
    simp [ex2GBound, ex2VBar, ex2Mu, ex2Q, ex2P]
    norm_num
  · rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega), hr0]
    simp only [ex2KSharp, ex2DBar, ex2GBound, ex2VBar, ex2Mu, ex2Q, ex2P]
    nlinarith [norm_nonneg (feasibilityDelta ex2P (1 / 2) ex2VBar ⟨1, by omega⟩)]

/-- Instantiation of Theorem 1 for Example 2 (`main.tex:643-649`). -/
theorem ex2_theorem1_applied {ξ : ℝ → Fin 2 → ℝ}
    (h0 : ξ 0 0 = 1 / 2) (h1 : ξ 0 1 = -(8 / 10 : ℝ))
    (hsol : IsPureFeedbackSolution ex2F ex2G ex2D
      (virtualInput ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨1, by omega⟩) ξ) :
    (∀ t : ℝ, 0 ≤ t →
      |backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨0, by omega⟩ t| <
        perfFun (ex2P ⟨0, by omega⟩) (ex2Q ⟨0, by omega⟩) (ex2Mu ⟨0, by omega⟩) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      |virtualInput ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨1, by omega⟩ t| < 16) := by
  have hthm := theorem1_pic_tracking (by omega : 0 < 2)
    ex2_hasLinearGrowthBound ex2_hasGainBounds ex2_hasTrajectoryBounds ex2_hasDisturbanceBounds
    (fun i ↦ by fin_cases i <;> simp [ex2Q])
    (fun i ↦ by fin_cases i <;> simp [ex2Q, ex2P] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [ex2Mu])
    (fun i ↦ by fin_cases i <;> simp [ex2VBar])
    (fun _ ↦ Real.pi_div_two_pos)
    ex2_isFeasibleDesign_sharp (ex2_isInitiallyWithinBounds h0 h1) hsol
  exact ⟨hthm.1, hthm.2.1⟩

/-- Transient overshoot margins $\Delta = (0.5, 0.1)$ for Example 2 (`main.tex:650`). -/
def ex2Delta : Fin 2 → ℝ := ![1 / 2, 1 / 10]

/-- Selected initial state $x_0 = \xi(0) = (0.5, -0.8)$ for Example 2 (`main.tex:650`). -/
def ex2X0 : Fin 2 → ℝ := ![1 / 2, -(8 / 10)]

/-- Exact identity `parametrizedP ex2VBar ex1C (ex2Yd 0) ex2X0 ex2Delta = ex2P` for Example 2
(`main.tex:650`). -/
theorem ex2_parametrizedP_eq :
    parametrizedP ex2VBar ex1C (ex2Yd 0) ex2X0 ex2Delta = ex2P := by
  have hu0 : approxFreeCtrl (ex2VBar ⟨0, by omega⟩) (ex1C ⟨0, by omega⟩)
      (auxError ((1 / 2 : ℝ) - 0) (|(1 / 2 : ℝ) - 0| + 1 / 2)) = -(1 / 2 : ℝ) := by
    have hθ : auxError ((1 / 2 : ℝ) - 0) (|(1 / 2 : ℝ) - 0| + 1 / 2) = (1 / 2 : ℝ) := by
      rw [auxError_def]; norm_num
    rw [hθ]
    simp only [ex2VBar, ex1C]
    rw [approxFreeCtrl_pi_div_two (by norm_num) (by norm_num)]
    norm_num
  have hyd0 : ex2Yd 0 = 0 := by simp [ex2Yd]
  funext i
  fin_cases i
  · change parametrizedP ex2VBar ex1C (ex2Yd 0) ex2X0 ex2Delta ⟨0, by omega⟩ = ex2P ⟨0, by omega⟩
    rw [parametrizedP_fin2_zero, hyd0]
    have hx0 : ex2X0 ⟨0, by omega⟩ = 1 / 2 := rfl
    have hd0 : ex2Delta ⟨0, by omega⟩ = 1 / 2 := rfl
    rw [hx0, hd0]
    simp [ex2P]
    norm_num
  · change parametrizedP ex2VBar ex1C (ex2Yd 0) ex2X0 ex2Delta ⟨1, by omega⟩ = ex2P ⟨1, by omega⟩
    rw [parametrizedP_fin2_one, hyd0]
    have hx0 : ex2X0 ⟨0, by omega⟩ = 1 / 2 := rfl
    have hx1 : ex2X0 ⟨1, by omega⟩ = -(8 / 10 : ℝ) := rfl
    have hd0 : ex2Delta ⟨0, by omega⟩ = 1 / 2 := rfl
    have hd1 : ex2Delta ⟨1, by omega⟩ = 1 / 10 := rfl
    rw [hx0, hx1, hd0, hd1, hu0]
    simp [ex2P]
    norm_num

/-- Verification that $x_0 = (0.5, -0.8)$ lies in `feasibleInitialStateSet` (`\eqref{condex}`,
`main.tex:650`) for Example 2 under the sharp growth constants `ex2KSharp`. -/
theorem ex2_mem_feasibleInitialStateSet :
    ex2X0 ∈ feasibleInitialStateSet ex2KSharp ex2DBar ex2GBound ex2GBound ex2Q ex2Mu
      ex2VBar ex1C (ex2Yd 0) (1 / 2) (1 / 2) ex2Delta := by
  rw [mem_feasibleInitialStateSet_iff, ex2_parametrizedP_eq]
  exact ex2_isFeasibleDesign_sharp

/-! ### Unconditional non-degenerate $n = 2$ joint-hypothesis witness for Theorem 1 -/

private def witnessF : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, v => (1 / 10 : ℝ) * Real.sin (v 0)
  | ⟨1, _⟩, v => (1 / 10 : ℝ) * Real.sin (v 1)

private def witnessG : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ
  | ⟨0, _⟩, v => 1 + (1 / 10 : ℝ) * Real.cos (v 0)
  | ⟨1, _⟩, _ => 1

private def witnessK : Fin 2 → ℝ := fun _ ↦ 1 / 10

private def witnessDBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 9 / 4
  | ⟨1, _⟩ => 40

private def witnessGLower : Fin 2 → ℝ
  | ⟨0, _⟩ => 9 / 10
  | ⟨1, _⟩ => 1

private def witnessGUpper : Fin 2 → ℝ
  | ⟨0, _⟩ => 11 / 10
  | ⟨1, _⟩ => 1

private def witnessP : Fin 2 → ℝ := fun _ ↦ 1

private def witnessQ : Fin 2 → ℝ := fun _ ↦ 1 / 2

private def witnessMu : Fin 2 → ℝ := fun _ ↦ 1

private def witnessVBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 150

private def witnessC : Fin 2 → ℝ := fun _ ↦ Real.pi / 2

private def witnessYd (t : ℝ) : ℝ := (1 / 4 : ℝ) * Real.exp (-t)

private def witnessYd' (t : ℝ) : ℝ := -(1 / 4 : ℝ) * Real.exp (-t)

private def witnessXi (t : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => (1 / 2 : ℝ) * Real.exp (-t)
  | ⟨1, _⟩ => -(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t)

private def witnessD : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, t =>
    -(1 / 2 : ℝ) * Real.exp (-t) -
      witnessF ⟨0, by omega⟩ (prefixVec (witnessXi t) ⟨0, by omega⟩) -
      witnessG ⟨0, by omega⟩ (prefixVec (witnessXi t) ⟨0, by omega⟩) *
        witnessXi t ⟨1, by omega⟩
  | ⟨1, _⟩, t =>
    (5 / 2 : ℝ) * Real.exp t / (1 + Real.exp t) ^ 2 - (1 / 4 : ℝ) * Real.exp (-t) -
      witnessF ⟨1, by omega⟩ (prefixVec (witnessXi t) ⟨1, by omega⟩) -
      (-(75 : ℝ) / (1 + Real.exp t))

private lemma witness_virtualInput_zero (t : ℝ) :
    virtualInput witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
      ⟨0, by omega⟩ t = -(5 / 2 : ℝ) / (1 + Real.exp t) := by
  rw [virtualInput_eq]
  have hz0 : backstepError witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
      ⟨0, by omega⟩ t = (1 / 4 : ℝ) * Real.exp (-t) := by
    rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) t]
    simp [witnessXi, witnessYd]
    ring
  have hψ0 : perfFun (witnessP ⟨0, by omega⟩) (witnessQ ⟨0, by omega⟩)
      (witnessMu ⟨0, by omega⟩) t = (1 / 2 : ℝ) * Real.exp (-t) + 1 / 2 := by
    rw [perfFun_def]
    simp [witnessP, witnessQ, witnessMu]
    ring
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hθ_eq : auxError
      (backstepError witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
        ⟨0, by omega⟩ t)
      (perfFun (witnessP ⟨0, by omega⟩) (witnessQ ⟨0, by omega⟩)
        (witnessMu ⟨0, by omega⟩) t) = 1 / (2 * (1 + Real.exp t)) := by
    rw [auxError_def, hz0, hψ0, Real.exp_neg]
    have hden_ne : (1 / 2 : ℝ) * (Real.exp t)⁻¹ + 1 / 2 ≠ 0 := by positivity
    field_simp [hexp_pos.ne', hden_ne]
    ring
  rw [hθ_eq]
  have hθ_pos : 0 < (1 : ℝ) / (2 * (1 + Real.exp t)) := by positivity
  have hθ_lt : (1 : ℝ) / (2 * (1 + Real.exp t)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  simp only [witnessVBar, witnessC]
  rw [approxFreeCtrl_pi_div_two (by linarith) hθ_lt]
  have h1exp : 1 + Real.exp t ≠ 0 := by positivity
  field_simp [h1exp]

private lemma witness_virtualInput_one (t : ℝ) :
    virtualInput witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
      ⟨1, by omega⟩ t = -(75 : ℝ) / (1 + Real.exp t) := by
  rw [virtualInput_eq]
  have hz1 : backstepError witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
      ⟨1, by omega⟩ t = (1 / 4 : ℝ) * Real.exp (-t) := by
    rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) t, witness_virtualInput_zero]
    simp [witnessXi]
  have hψ1 : perfFun (witnessP ⟨1, by omega⟩) (witnessQ ⟨1, by omega⟩)
      (witnessMu ⟨1, by omega⟩) t = (1 / 2 : ℝ) * Real.exp (-t) + 1 / 2 := by
    rw [perfFun_def]
    simp [witnessP, witnessQ, witnessMu]
    ring
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hθ_eq : auxError
      (backstepError witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
        ⟨1, by omega⟩ t)
      (perfFun (witnessP ⟨1, by omega⟩) (witnessQ ⟨1, by omega⟩)
        (witnessMu ⟨1, by omega⟩) t) = 1 / (2 * (1 + Real.exp t)) := by
    rw [auxError_def, hz1, hψ1, Real.exp_neg]
    have hden_ne : (1 / 2 : ℝ) * (Real.exp t)⁻¹ + 1 / 2 ≠ 0 := by positivity
    field_simp [hexp_pos.ne', hden_ne]
    ring
  rw [hθ_eq]
  have hθ_pos : 0 < (1 : ℝ) / (2 * (1 + Real.exp t)) := by positivity
  have hθ_lt : (1 : ℝ) / (2 * (1 + Real.exp t)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  simp only [witnessVBar, witnessC]
  rw [approxFreeCtrl_pi_div_two (by linarith) hθ_lt]
  have h1exp : 1 + Real.exp t ≠ 0 := by positivity
  field_simp [h1exp]
  ring

private lemma witness_ha1 : HasLinearGrowthBound witnessF witnessK := by
  rw [hasLinearGrowthBound_iff]
  intro i v
  fin_cases i
  · simp only [witnessF, witnessK, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hnorm : |v 0| ≤ ‖v‖ := by
      have hsq : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg (v 0), norm_nonneg v]
    exact mul_le_mul_of_nonneg_left (le_trans Real.abs_sin_le_abs hnorm) (by norm_num)
  · simp only [witnessF, witnessK, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hnorm : |v 1| ≤ ‖v‖ := by
      have hsq : |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (v 0)]
      nlinarith [abs_nonneg (v 1), norm_nonneg v]
    exact mul_le_mul_of_nonneg_left (le_trans Real.abs_sin_le_abs hnorm) (by norm_num)

private lemma witness_ha2 : HasGainBounds witnessG witnessGLower witnessGUpper := by
  rw [hasGainBounds_iff]
  intro i v
  fin_cases i
  · simp only [witnessG, witnessGLower, witnessGUpper]
    have h1 : -1 ≤ Real.cos (v 0) := Real.neg_one_le_cos (v 0)
    have h2 : Real.cos (v 0) ≤ 1 := Real.cos_le_one (v 0)
    refine ⟨by norm_num, by linarith, by linarith⟩
  · simp [witnessG, witnessGLower, witnessGUpper]

private lemma witness_ha3 : HasTrajectoryBounds witnessYd witnessYd' (1 / 4) (1 / 4) := by
  refine hasTrajectoryBounds_of_hasDerivAt ?_ ?_ ?_ ?_ ?_
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  · intro t _
    exact (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul
      (1 / 4 : ℝ)).congr_deriv (by simp [witnessYd'])
  · intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [witnessYd, abs_mul, abs_of_pos hexp_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  · intro t ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [witnessYd', abs_mul, abs_neg, abs_of_pos hexp_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith

private lemma witness_ha4 : HasDisturbanceBounds witnessD witnessDBar := by
  rw [hasDisturbanceBounds_iff]
  intro i t ht
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hden_ge : 2 ≤ 1 + Real.exp t := by linarith
  fin_cases i
  · simp only [witnessD, witnessDBar, witnessF, witnessG, prefixVec_apply, Fin.zero_eta,
      witnessXi]
    have hsin : |Real.sin ((1 / 2 : ℝ) * Real.exp (-t))| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos ((1 / 2 : ℝ) * Real.exp (-t))| ≤ 1 := Real.abs_cos_le_one _
    have hg : |1 + (1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))| ≤ 11 / 10 := by
      calc
        |1 + (1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))| ≤
            |1| + |(1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))| := abs_add_le _ _
        _ = 1 + (1 / 10 : ℝ) * |Real.cos ((1 / 2 : ℝ) * Real.exp (-t))| := by
          rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        _ ≤ 11 / 10 := by linarith
    have hdiv : |(5 / 2 : ℝ) / (1 + Real.exp t)| ≤ 5 / 4 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hxi1 : |-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t)| ≤ 3 / 2 := by
      calc
        |-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t)| ≤
            |-(5 / 2 : ℝ) / (1 + Real.exp t)| + |(1 / 4 : ℝ) * Real.exp (-t)| := abs_add_le _ _
        _ = |(5 / 2 : ℝ) / (1 + Real.exp t)| + (1 / 4 : ℝ) * Real.exp (-t) := by
          rw [neg_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos hexp_pos]
        _ ≤ 5 / 4 + 1 / 4 := by linarith
        _ = 3 / 2 := by norm_num
    have hprod : |(1 + (1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))) *
        (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t))| ≤ 33 / 20 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (1 + (1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))),
        abs_nonneg (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t))]
    have ht1 : |-(1 / 2 : ℝ) * Real.exp (-t)| ≤ 1 / 2 := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos hexp_pos]
      linarith
    have ht2 : |(1 / 10 : ℝ) * Real.sin ((1 / 2 : ℝ) * Real.exp (-t))| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      linarith
    have hsub1 := abs_sub
      (-(1 / 2 : ℝ) * Real.exp (-t) - (1 / 10 : ℝ) * Real.sin ((1 / 2 : ℝ) * Real.exp (-t)))
      ((1 + (1 / 10 : ℝ) * Real.cos ((1 / 2 : ℝ) * Real.exp (-t))) *
        (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t)))
    have hsub2 := abs_sub
      (-(1 / 2 : ℝ) * Real.exp (-t))
      ((1 / 10 : ℝ) * Real.sin ((1 / 2 : ℝ) * Real.exp (-t)))
    linarith
  · simp only [witnessD, witnessDBar, witnessF, prefixVec_apply, witnessXi]
    have h4exp : 4 * Real.exp t ≤ (1 + Real.exp t) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp t - 1)]
    have ht1 : |(5 / 2 : ℝ) * Real.exp t / (1 + Real.exp t) ^ 2| ≤ 5 / 8 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have ht2 : |(1 / 4 : ℝ) * Real.exp (-t)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hexp_pos]
      linarith
    have ht3 : |(1 / 10 : ℝ) *
        Real.sin (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t))| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      nlinarith [Real.abs_sin_le_one
        (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t))]
    have ht4 : |-(75 : ℝ) / (1 + Real.exp t)| ≤ 75 / 2 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      linarith
    set a1 := (5 / 2 : ℝ) * Real.exp t / (1 + Real.exp t) ^ 2
    set a2 := (1 / 4 : ℝ) * Real.exp (-t)
    set a3 := (1 / 10 : ℝ) *
      Real.sin (-(5 / 2 : ℝ) / (1 + Real.exp t) + (1 / 4 : ℝ) * Real.exp (-t))
    set a4 := -(75 : ℝ) / (1 + Real.exp t)
    linarith [abs_sub (a1 - a2 - a3) a4, abs_sub (a1 - a2) a3, abs_sub a1 a2]

private lemma witness_hfeas :
    IsFeasibleDesign witnessK witnessDBar witnessGLower witnessGUpper
      witnessP witnessQ witnessMu witnessVBar witnessC (1 / 4) (1 / 4) := by
  have hδ0 : ‖feasibilityDelta witnessP (1 / 4) witnessVBar ⟨0, by omega⟩‖ = 5 / 4 := by
    have h00 : feasibilityDelta witnessP (1 / 4) witnessVBar ⟨0, by omega⟩ 0 = 1 + 1 / 4 := by
      simp [witnessP]
    have hsq : ‖feasibilityDelta witnessP (1 / 4) witnessVBar ⟨0, by omega⟩‖ ^ 2 =
        (5 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, h00]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta witnessP (1 / 4) witnessVBar ⟨0, by omega⟩)]
  have hφ0 : feasibilityPhi witnessK witnessDBar witnessGUpper witnessP witnessQ witnessMu
      witnessVBar witnessC (1 / 4) (1 / 4) ⟨0, by omega⟩ = (369 / 40 : ℝ) := by
    rw [feasibilityPhi_zero_of_one_lt _ _ _ _ _ _ _ _ _ _ (by omega : 1 < 2), hδ0]
    simp [witnessK, witnessDBar, witnessGUpper, witnessP, witnessVBar]
    norm_num
  have hr0 : feasibilityRate witnessK witnessDBar witnessGUpper witnessP witnessQ witnessMu
      witnessVBar witnessC (1 / 4) (1 / 4) ⟨0, by omega⟩ = (379 / 4 : ℝ) := by
    rw [feasibilityRate_eq, hφ0]
    simp only [witnessQ, witnessMu, witnessP, witnessVBar, witnessC]
    rw [phiLower_pi_div_two]
    simp only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    norm_num
  have hδ1 : ‖feasibilityDelta witnessP (1 / 4) witnessVBar ⟨1, by omega⟩‖ < 7 := by
    have h10 : feasibilityDelta witnessP (1 / 4) witnessVBar ⟨1, by omega⟩ 0 = 1 + 1 / 4 := by
      simp [witnessP]
    have h11 : feasibilityDelta witnessP (1 / 4) witnessVBar ⟨1, by omega⟩ 1 = 1 + 5 := by
      simpa [witnessP, witnessVBar] using
        feasibilityDelta_succ witnessP (1 / 4) witnessVBar ⟨1, by omega⟩ 0
          (hj := Nat.succ_lt_succ (Nat.zero_lt_succ 0))
    have hsq : ‖feasibilityDelta witnessP (1 / 4) witnessVBar ⟨1, by omega⟩‖ ^ 2 < 7 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, h10, h11]
      norm_num
    nlinarith [norm_nonneg (feasibilityDelta witnessP (1 / 4) witnessVBar ⟨1, by omega⟩)]
  rw [isFeasibleDesign_iff]
  intro i
  fin_cases i
  · rw [hφ0]
    simp [witnessGUpper, witnessGLower, witnessVBar, witnessMu, witnessQ, witnessP]
    norm_num
  · rw [feasibilityPhi_succ_of_eq _ _ _ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) (by omega), hr0]
    simp only [witnessK, witnessDBar, witnessGUpper, witnessGLower, witnessVBar, witnessMu,
      witnessQ, witnessP]
    linarith

private lemma witness_hinit :
    IsInitiallyWithinBounds witnessP witnessQ witnessMu witnessVBar witnessC
      witnessYd witnessXi := by
  rw [isInitiallyWithinBounds_iff_lt_p]
  intro i
  fin_cases i
  · rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0]
    simp [witnessXi, witnessYd, witnessP]
    norm_num
  · rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, witness_virtualInput_zero]
    simp [witnessXi, witnessP]
    norm_num

private lemma witness_hsol :
    IsPureFeedbackSolution witnessF witnessG witnessD
      (virtualInput witnessP witnessQ witnessMu witnessVBar witnessC witnessYd witnessXi
        ⟨1, by omega⟩)
      witnessXi := by
  refine isPureFeedbackSolution_of_hasDerivAt fun i t _ ↦ ?_
  fin_cases i
  · have hderiv : HasDerivAt (fun s ↦ witnessXi s ⟨0, by omega⟩)
        (-(1 / 2 : ℝ) * Real.exp (-t)) t :=
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)
    refine hderiv.congr_deriv ?_
    simp only [witnessD, show (1 : ℕ) < 2 from by omega, ↓reduceDIte]
    ring
  · have hinv : HasDerivAt (fun s ↦ (1 + Real.exp s)⁻¹)
        (-Real.exp t / (1 + Real.exp t) ^ 2) t :=
      (((Real.hasDerivAt_exp t).const_add (1 : ℝ)).inv (by positivity)).congr_deriv (by ring)
    have hterm1 : HasDerivAt (fun s ↦ -(5 / 2 : ℝ) / (1 + Real.exp s))
        ((5 / 2 : ℝ) * Real.exp t / (1 + Real.exp t) ^ 2) t := by
      simpa only [← div_eq_mul_inv] using (hinv.const_mul (-(5 / 2 : ℝ))).congr_deriv (by ring)
    have hterm2 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Real.exp (-s))
        (-(1 / 4 : ℝ) * Real.exp (-t)) t :=
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul
        (1 / 4 : ℝ)).congr_deriv (by ring)
    refine (hterm1.add hterm2).congr_deriv ?_
    simp only [witness_virtualInput_one, witnessD, witnessG, one_mul,
      show ¬ (1 + 1 < 2) from by omega, ↓reduceDIte]
    ring

/-- Unconditional non-degenerate $n = 2$ joint-hypothesis witness inhabiting all standing
assumptions of Theorem 1 (`theorem1_pic_tracking`) simultaneously with non-zero initial state
$\xi(0) = (1/2, -1)$. -/
theorem theorem1_nonvacuity_witness :
    ∃ (f g : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ)
      (d : Fin 2 → ℝ → ℝ) (k dBar gLower gUpper p q μ vBar c : Fin 2 → ℝ)
      (yd yd' : ℝ → ℝ) (vBar0 r0 : ℝ) (ξ : ℝ → Fin 2 → ℝ),
      HasLinearGrowthBound f k ∧
        HasGainBounds g gLower gUpper ∧
        HasTrajectoryBounds yd yd' vBar0 r0 ∧
        HasDisturbanceBounds d dBar ∧
        (∀ i, 0 < q i) ∧
        (∀ i, q i ≤ p i) ∧
        (∀ i, 0 < μ i) ∧
        (∀ i, 0 < vBar i) ∧
        (∀ i, 0 < c i) ∧
        IsFeasibleDesign k dBar gLower gUpper p q μ vBar c vBar0 r0 ∧
        IsInitiallyWithinBounds p q μ vBar c yd ξ ∧
        IsPureFeedbackSolution f g d (virtualInput p q μ vBar c yd ξ ⟨1, by omega⟩) ξ ∧
        ξ 0 0 ≠ 0 ∧
        ξ 0 1 ≠ 0 := by
  refine ⟨witnessF, witnessG, witnessD, witnessK, witnessDBar, witnessGLower, witnessGUpper,
    witnessP, witnessQ, witnessMu, witnessVBar, witnessC, witnessYd, witnessYd', 1 / 4, 1 / 4,
    witnessXi, witness_ha1, witness_ha2, witness_ha3, witness_ha4, ?_, ?_, ?_, ?_, ?_,
    witness_hfeas, witness_hinit, witness_hsol, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [witnessQ]
  · intro i; fin_cases i <;> simp [witnessQ, witnessP] <;> norm_num
  · intro i; fin_cases i <;> simp [witnessMu]
  · intro i; fin_cases i <;> simp [witnessVBar]
  · intro i; fin_cases i <;> exact Real.pi_div_two_pos
  · simp [witnessXi]
  · simp [witnessXi]; norm_num

/-- Instantiation of `theorem1_pic_tracking` on the unconditional non-degenerate $n = 2$ witness
`theorem1_nonvacuity_witness`, deducing prescribed tracking and input bounds for all $t \ge 0$. -/
theorem theorem1_nonvacuity_applied :
    ∃ (p q μ vBar c : Fin 2 → ℝ) (yd : ℝ → ℝ) (ξ : ℝ → Fin 2 → ℝ),
      (∀ t : ℝ, 0 ≤ t →
        |backstepError p q μ vBar c yd ξ ⟨0, by omega⟩ t| <
          perfFun (p ⟨0, by omega⟩) (q ⟨0, by omega⟩) (μ ⟨0, by omega⟩) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        |virtualInput p q μ vBar c yd ξ ⟨1, by omega⟩ t| < vBar ⟨1, by omega⟩) := by
  rcases theorem1_nonvacuity_witness with
    ⟨f, g, d, k, dBar, gLower, gUpper, p, q, μ, vBar, c, yd, yd', vBar0, r0, ξ,
      ha1, ha2, ha3, ha4, hq0, hqp, hμ, hv, hc, hfeas, hinit, hsol, _, _⟩
  have hthm := theorem1_pic_tracking (by omega : 0 < 2)
    ha1 ha2 ha3 ha4 hq0 hqp hμ hv hc hfeas hinit hsol
  exact ⟨p, q, μ, vBar, c, yd, ξ, hthm.1, hthm.2.1⟩

/-! ### Compiling counterexamples for `README.md` (`## Formalization Notes`) -/

/-- Counterexample to the open left endpoint in `\eqref{vidrange}` ($\Omega_i = (\underline{\phi}_i,
\bar{\phi}_i]$): for $\bar{v} = 1$, $c = 1 \in (0, \pi/2)$, and $\theta = 0 \in (-1, 1)$,
$\phi(0) = \underline{\phi} \notin (\underline{\phi}, \bar{\phi}]$. -/
theorem counterexample_eq_vidrange_left_endpoint :
    (0 : ℝ) ∈ openUnitInterval ∧
      ctrlGain 1 1 0 = phiLower 1 1 ∧
      ctrlGain 1 1 0 ∉ Set.Ioc (phiLower 1 1) (phiUpper 1 1) := by
  have hθ : (0 : ℝ) ∈ openUnitInterval := by
    rw [mem_openUnitInterval_iff]; norm_num
  have hlt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have heq : ctrlGain 1 1 0 = phiLower 1 1 := by
    rw [ctrlGain_def, phiLower_of_lt hlt]
    simp only [mul_zero, Real.cos_zero, one_pow, mul_one, sub_add_cancel]
    have h4 : (4 * (1 : ℝ) ^ 2) ≠ 0 := by norm_num
    field_simp [h4]
    ring
  refine ⟨hθ, heq, ?_⟩
  simp [heq]

/-- Counterexample to `\eqref{vidrange}` at $c = \pi / 2$: $\underline{\phi} = \bar{\phi} = -1$,
so $(\underline{\phi}, \bar{\phi}] = \emptyset$, whereas $\phi(\theta) = -1 \in [\underline{\phi},
\bar{\phi}]$. -/
theorem counterexample_eq_vidrange_degenerate :
    (0 : ℝ) ∈ openUnitInterval ∧
      Set.Ioc (phiLower 1 (Real.pi / 2)) (phiUpper 1 (Real.pi / 2)) = ∅ ∧
      ctrlGain 1 (Real.pi / 2) 0 = -1 := by
  have hθ : (0 : ℝ) ∈ openUnitInterval := by
    rw [mem_openUnitInterval_iff]; norm_num
  have hempty : Set.Ioc (phiLower 1 (Real.pi / 2)) (phiUpper 1 (Real.pi / 2)) = ∅ := by
    rw [phiLower_pi_div_two, phiUpper_pi_div_two, Set.Ioc_self]
  have hval : ctrlGain 1 (Real.pi / 2) 0 = -1 := by
    rw [ctrlGain_def]
    simp only [mul_zero, Real.cos_zero, one_pow, mul_one, sub_add_cancel]
    have h4 : 4 * (Real.pi / 2) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    field_simp [h4]
    ring
  exact ⟨hθ, hempty, hval⟩

/-- Counterexample to strict inequality $|\dot{z}_i| < \varphi_i$ in `\eqref{z1bbbb}` or
`\eqref{z1bbbbn}` when $\bar{g}_i = 0$: for the zero $1$-dimensional system, $|\dot{z}_1(0)| = 0 =
\varphi_1$. -/
theorem counterexample_strict_zdot_bound :
    let f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ := fun _ _ ↦ 0
    let g : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ := fun _ _ ↦ 0
    let d : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let z0 : Fin 1 → ℝ := fun _ ↦ 0
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let q : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let vBar : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let yd : ℝ → ℝ := fun _ ↦ 0
    let ξ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    HasLinearGrowthBound f z0 ∧
      HasGainBounds g z0 z0 ∧
      HasTrajectoryBounds yd yd 0 0 ∧
      HasDisturbanceBounds d z0 ∧
      |backstepErrorDeriv f g d p q μ vBar c yd yd ξ ⟨0, by omega⟩ 0| =
        feasibilityPhi z0 z0 z0 p q μ vBar c 0 0 ⟨0, by omega⟩ := by
  intro f g d z0 p q μ vBar c yd ξ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hasLinearGrowthBound_iff]; intro i v; simp [f, z0]
  · rw [hasGainBounds_iff]; intro i v; simp [g, z0]
  · rw [hasTrajectoryBounds_iff]
    refine ⟨continuousOn_const, continuousOn_const,
      fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      fun t _ ↦ by simp [yd], fun t _ ↦ by simp [yd]⟩
  · rw [hasDisturbanceBounds_iff]; intro i t _; simp [d, z0]
  · rw [backstepErrorDeriv_last f g d p q μ vBar c yd yd ξ 0 (by omega : 0 < 1) (by omega) 0,
      feasibilityPhi_zero_of_eq_one z0 z0 z0 p q μ vBar c 0 0 rfl]
    simp [f, g, d, z0, yd]

/-- Counterexample to the prose typo $p_2 = 0.3$ in Example 2 (`main.tex:650`): at
$\xi(0) = (0.5, -0.8)$ with $y_d(0) = 0$, $p_1 = 1$, $\bar{v}_1 = 1$, $c_1 = \pi/2$, we have
$|z_2(0)| = 0.3$, so $|z_2(0)| < 0.4$ holds while $|z_2(0)| < 0.3$ fails. -/
theorem counterexample_ex2_prose_p2 {ξ : ℝ → Fin 2 → ℝ}
    (h0 : ξ 0 0 = 1 / 2) (h1 : ξ 0 1 = -(8 / 10 : ℝ)) :
    |backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨1, by omega⟩ 0| = 3 / 10 ∧
      ¬ (|backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨1, by omega⟩ 0| < 3 / 10) := by
  rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, virtualInput_eq]
  have hz0 : backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨0, by omega⟩ 0 = 1 / 2 := by
    rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0]
    simp [ex2Yd, h0]
  have hψ0 : perfFun (ex2P ⟨0, by omega⟩) (ex2Q ⟨0, by omega⟩) (ex2Mu ⟨0, by omega⟩) 0 = 1 := by
    rw [perfFun_zero]; simp [ex2P]
  have hθ0 : auxError (backstepError ex2P ex2Q ex2Mu ex2VBar ex1C ex2Yd ξ ⟨0, by omega⟩ 0)
      (perfFun (ex2P ⟨0, by omega⟩) (ex2Q ⟨0, by omega⟩) (ex2Mu ⟨0, by omega⟩) 0) = 1 / 2 := by
    rw [auxError_def, hz0, hψ0]; norm_num
  rw [hθ0]
  have hu0 : approxFreeCtrl (ex2VBar ⟨0, by omega⟩) (ex1C ⟨0, by omega⟩) (1 / 2 : ℝ) =
      -(1 / 2 : ℝ) := by
    rw [approxFreeCtrl_def]
    simp only [ex2VBar, ex1C]
    have harg1 : (Real.pi / 2) * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    have harg2 : Real.pi / (2 * (Real.pi / 2)) = 1 := by field_simp [Real.pi_ne_zero]
    rw [harg1, harg2, Real.tan_pi_div_four, one_mul, Real.arctan_one]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hu0]
  change |ξ 0 1 - -(1 / 2 : ℝ)| = 3 / 10 ∧ ¬(|ξ 0 1 - -(1 / 2 : ℝ)| < 3 / 10)
  rw [h1]
  norm_num

/-- Counterexample to the authors' stated Lipschitz constant $k_2 = 1$ in Example 2
(`main.tex:646, 650`): at $v = (\pi/2, \pi/2)^T$, $|f_2(v)| = 1 + \pi/2 > \pi/\sqrt{2} =
1 \cdot \|v\|_2$. -/
theorem counterexample_ex2_stated_k2 : ¬ HasLinearGrowthBound ex2F ex2KStated := by
  intro h
  rw [hasLinearGrowthBound_iff] at h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ Real.pi / 2)
  have hv := h ⟨1, by omega⟩ v
  have hf_val : ex2F ⟨1, by omega⟩ v = 1 + Real.pi / 2 := by
    simp [ex2F, v]
  have hk_val : ex2KStated ⟨1, by omega⟩ = 1 := by simp [ex2KStated]
  have hf_pos : 0 < 1 + Real.pi / 2 := by positivity [Real.pi_pos]
  rw [hf_val, hk_val, abs_of_pos hf_pos, one_mul] at hv
  have hsq : (1 + Real.pi / 2) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
  have hnorm_sq : ‖v‖ ^ 2 = 2 * (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Real.norm_eq_abs, abs_of_pos (half_pos Real.pi_pos)]
    ring
  rw [hnorm_sq] at hsq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  nlinarith

/-- Counterexample to the lower error-derivative inequality `\eqref{prfl1}` (`main.tex:535`) when
$\bar{d}_1 > 0$: for the $2$-dimensional zero-drift, zero-gain system with $d_i \equiv -1$ and
$\bar{d}_i = 1$, all standing bounds hold and $\dot{z}_1(0) = -1$, violating `\eqref{prfl1}` due
to the omitted $-\bar{d}_1$ term. -/
theorem counterexample_prfl1_missing_dBar :
    let f : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ := fun _ _ ↦ 0
    let g : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (i.1 + 1)) → ℝ := fun _ _ ↦ 0
    let d : Fin 2 → ℝ → ℝ := fun _ _ ↦ -1
    let dBar : Fin 2 → ℝ := fun _ ↦ 1
    let gLower : Fin 2 → ℝ := fun _ ↦ 0
    let gUpper : Fin 2 → ℝ := fun _ ↦ 0
    let k : Fin 2 → ℝ := fun _ ↦ 0
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let vBar : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let yd : ℝ → ℝ := fun _ ↦ 0
    let yd' : ℝ → ℝ := fun _ ↦ 0
    let ξ : ℝ → Fin 2 → ℝ := fun _ _ ↦ 0
    HasLinearGrowthBound f k ∧
      HasGainBounds g gLower gUpper ∧
      HasTrajectoryBounds yd yd' 0 0 ∧
      HasDisturbanceBounds d dBar ∧
      IsInitiallyWithinBounds p q μ vBar c yd ξ ∧
      backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, by omega⟩ 0 = -1 ∧
      ¬ (backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, by omega⟩ 0 >
        -k ⟨0, by omega⟩ * ‖feasibilityDelta p 0 vBar ⟨0, by omega⟩‖ -
          gUpper ⟨0, by omega⟩ * p ⟨1, by omega⟩ +
          g ⟨0, by omega⟩ (prefixVec (ξ 0) ⟨0, by omega⟩) *
            virtualInput p q μ vBar c yd ξ ⟨0, by omega⟩ 0 - yd' 0) := by
  intro f g d dBar gLower gUpper k p q μ vBar c yd yd' ξ
  have hdz : backstepErrorDeriv f g d p q μ vBar c yd yd' ξ ⟨0, by omega⟩ 0 = -1 := by
    rw [backstepErrorDeriv_of_lt f g d p q μ vBar c yd yd' ξ 0 (by omega : 0 + 1 < 2) 0]
    simp [f, g, d, yd']
  refine ⟨?_, ?_, ?_, ?_, ?_, hdz, ?_⟩
  · rw [hasLinearGrowthBound_iff]; intro i v; simp [f, k]
  · rw [hasGainBounds_iff]; intro i v; simp [g, gLower, gUpper]
  · rw [hasTrajectoryBounds_iff]
    refine ⟨continuousOn_const, continuousOn_const,
      fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt,
      fun t _ ↦ by simp [yd], fun t _ ↦ by simp [yd']⟩
  · rw [hasDisturbanceBounds_iff]; intro i t _; simp [d, dBar]
  · rw [isInitiallyWithinBounds_iff_lt_p]
    intro i
    fin_cases i
    · rw [backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0]
      simp [ξ, yd, p]
    · rw [backstepError_succ _ _ _ _ _ _ _ 0 (by omega : 1 < 2) 0, virtualInput_eq,
        backstepError_zero _ _ _ _ _ _ _ (by omega : 0 < 2) 0, perfFun_zero]
      simp [ξ, yd, p, auxError_def]
  · rw [hdz]
    simp [k, gUpper, g, yd']

/-- Counterexample to the Example 1 prose equality $p_2 = 1.4$ at $\xi(0) = (-0.5, 1)$ with
$\Delta_2 = 0.1$ (`main.tex:601`): $|z_2(0)| + \Delta_2 = |1 - 9/4| + 0.1 = 27/20 \ne 14/10$. -/
theorem counterexample_ex1_prose_p2 :
    parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta ⟨1, by omega⟩ = 27 / 20 ∧
      ex1P ⟨1, by omega⟩ = 14 / 10 ∧
      parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta ≠ ex1P := by
  have hp : parametrizedP ex1VBar ex1C (ex1Yd 0) ex1X0 ex1Delta ⟨1, by omega⟩ = 27 / 20 := by
    rw [ex1_parametrizedP_eq]
    rfl
  have hex1P : ex1P ⟨1, by omega⟩ = 14 / 10 := rfl
  refine ⟨hp, hex1P, ?_⟩
  intro h
  have h1 := congr_fun h ⟨1, by omega⟩
  rw [hp, hex1P] at h1
  norm_num at h1

end

end Papers.arxiv_2304_11198
