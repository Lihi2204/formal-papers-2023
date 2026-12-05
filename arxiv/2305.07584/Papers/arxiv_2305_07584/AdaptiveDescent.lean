module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2305_07584.CachingGradients

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Adaptive Gradient Descent Algorithm, Propositions 1–3, Convergence, and Metrics

Formalization of Section 6.2 (`Adaptive Gradient Descent Algorithm`, Eqs. (25), (28)–(38),
Propositions 1–3, Appendices B–D, convergence analysis) and Section 7.2 (`Hit Ratio`, `Average
Delay`, Eqs. (39)–(40)) of `arXiv:2305.07584v1`. Results take `TauCeti.HasLipschitzGrad`
hypotheses directly on `Lw`, `Lr`, `Lm` as in Propositions 1–3 and use standard Lean axioms.

## Main declarations

- **Updates & `φ`**: `gdStep`, `rsuGdStep`, `mbsGdStep`, `penaltyCrossInner`,
  `inner_costGrad_penaltyGrad`, `norm_sq_penaltyObjectiveGrad`.
- **Prop. 1**: `etaW`, `IsValidBetaObj`, `etaW_nonneg`, `etaW_pos`, `prop1_cost_nonincreasing`,
  `prop1_admissible_of_isValidBetaObj`, `prop1_cost_strict_of_pos`.
- **Prop. 2**: `betaRsu`, `etaRsu1`, `etaRsu2`, `betaMbs`, `etaMbs1`, `etaMbs2`,
  `etaRsu1_nonneg`, `etaRsu2_nonneg`, `etaMbs1_nonneg`, `etaMbs2_nonneg`,
  `prop2_rsu_violated_nonincreasing`, `prop2_rsu_violated_strict_of_pos`,
  `prop2_rsu_feasible_preserved`, `mbs_violated_nonincreasing`, `mbs_violated_strict_of_pos`,
  `mbs_feasible_preserved`.
- **Combined rules**: `relaxedCachingCost_le_of_physical_delay_order`,
  `combined_all_feasible_rule`, `combined_all_feasible_rule_of_delay_order`,
  `combined_simultaneous_descent_rule`.
- **Prop. 3**: `epsilonRsu`, `epsilonMbs`, `repairedBetaRsu`, `repairedBetaMbs`,
  `prop3_sharp_repair_rsu`, `prop3_sharp_repair_mbs`, `prop3_sharp_repair_joint`.
- **Practical rule, convergence & metrics**: `practicalBeta`, `practicalBeta_nonneg`,
  `practicalBeta_satisfies_simultaneous_conditions`, `objective_tendsto_of_antitone_nonneg`,
  `exists_convergent_subseq_sigmoid_decisions`, `hitRatio`, `hitRatio_nonneg`, `hitRatio_le_one`,
  `averageDelay`, `averageDelay_nonneg`, `averageDelay_retrievalDelay_nonneg`.

## Source correspondence

- `FINAL_VERSION.tex`: Section 6.2 (Eqs. (25), (28)–(38),
  Propositions 1–3, convergence analysis), Section 7.2 (Eqs. (39)–(40)), and Appendices B–D.

## Formalization Notes

See `Papers.arxiv_2305_07584.ErrataCounterexamples` for compiling genuine-carrier
counterexamples to Propositions 2–3 and Eqs. (5), (28), (32a), (33), (35b), and Algorithm 1
Step 11.
- Eq. (28) omits $\sum_{r\in\mathcal R}, \sum_{m\in\mathcal M}$ on
  $\|(\nabla L)_{\tilde{\mathbf x}_r}\|^2 + \|(\nabla L)_{\tilde{\mathbf y}_m}\|^2$; the exact
  denominator is $\lambda_w \|\nabla L\|^2$ (`norm_sq_penaltyObjectiveGrad`).
- Prop. 2 writes strict `<` on $0 \le \eta \le \eta_r^1$, failing at $\eta = 0$; non-strict `≤`
  holds on $[0, \eta_r^1]$ and strict `<` on $(0, \eta_r^1)$ when $0 < \lambda_r$ and
  $(\nabla L)_{\tilde{\mathbf x}_r} \ne 0$.
- Prop. 2 Part 2 appends `w_{x̃_r} ≠ 0` to the conclusion rather than as a hypothesis, failing
  when `w_{x̃_r} = 0`.
- Eqs. (32a) and (33) have copy-paste $\lambda_r$ typos in the MBS bounds (using $\lambda_m$
  in `etaMbs1` and `etaMbs2`).
- Eq. (34) omits $\eta \le \eta_w$; under the physical delay hierarchy `0 ≤ τMR ≤ τMM` and
  `τMM + τMR ≤ τCM` (`combined_all_feasible_rule_of_delay_order`), `relaxedCachingCost` is
  globally coordinatewise antitone and Eq. (34) holds unconditionally without `η ≤ η_w`, whereas
  `combined_all_feasible_rule` applies to arbitrary real delay parameters via `η ≤ η_w`.
- Eq. (35b) omits $\eta_r^2, \eta_m^2$, needed to preserve non-violated constraints.
- Prop. 3 misprints $P_r > 0, Q_m > 0$ for $\le 0$, "gradient ascent" for descent,
  $\|\mathbf p_m\|^2$ for $\|\mathbf q_m\|^2$ in Eq. (37), and claims
  $\beta \ge \beta_r^{\mathrm{RSU}} + (\eta \|\mathbf p_r\|^2)^{-1}$ prevents overrun for small
  $\eta > 0$; in fact $\eta\|\nabla L\| = \Theta(1)$ and strict overrun persists for all
  $\eta > 0$. `repairedBetaRsu` and `repairedBetaMbs` give global sharp thresholds valid for all
  $\eta > 0$.
-/

namespace Papers.arxiv_2305_07584

open Filter Topology
open scoped RealInnerProductSpace

public section

noncomputable section

/-! ### 1. Gradient Updates, Step Bounds, and Threshold Definitions -/

section Definitions

/-- Joint gradient descent update `z - η • g` on `CachingJointSpace M R F` (Eq. (25)). -/
def gdStep {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F) : CachingJointSpace M R F :=
  z - η • g
theorem gdStep_def {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F) :
    gdStep η z g = z - η • g := by unfold gdStep; rfl
theorem gdStep_ofLp_fst {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (r : Fin R) : (gdStep η z g).ofLp.1 r = z.ofLp.1 r - η • g.ofLp.1 r := by unfold gdStep; rfl
@[simp] theorem gdStep_withLp_fst {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (r : Fin R) :
    (WithLp.fst (gdStep η z g)).ofLp r = (WithLp.fst z).ofLp r - η • (WithLp.fst g).ofLp r := by
  unfold gdStep; rfl
theorem gdStep_ofLp_snd {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (m : Fin M) : (gdStep η z g).ofLp.2 m = z.ofLp.2 m - η • g.ofLp.2 m := by unfold gdStep; rfl
@[simp] theorem gdStep_withLp_snd {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (m : Fin M) :
    (WithLp.snd (gdStep η z g)).ofLp m = (WithLp.snd z).ofLp m - η • (WithLp.snd g).ofLp m := by
  unfold gdStep; rfl

/-- Block RSU gradient descent update `x̃_r - η • g_r` on `EuclideanSpace ℝ (Fin F)`. -/
def rsuGdStep {F : ℕ} (η : ℝ) (xr gr : EuclideanSpace ℝ (Fin F)) : EuclideanSpace ℝ (Fin F) :=
  xr - η • gr
theorem rsuGdStep_def {F : ℕ} (η : ℝ) (xr gr : EuclideanSpace ℝ (Fin F)) :
    rsuGdStep η xr gr = xr - η • gr := by unfold rsuGdStep; rfl
@[simp] theorem rsuGdStep_apply {F : ℕ} (η : ℝ) (xr gr : EuclideanSpace ℝ (Fin F)) (f : Fin F) :
    rsuGdStep η xr gr f = xr f - η * gr f := by unfold rsuGdStep; rfl

/-- Block MBS gradient descent update `ỹ_m - η • g_m` on `EuclideanSpace ℝ (Fin F)`. -/
def mbsGdStep {F : ℕ} (η : ℝ) (ym gm : EuclideanSpace ℝ (Fin F)) : EuclideanSpace ℝ (Fin F) :=
  ym - η • gm
theorem mbsGdStep_def {F : ℕ} (η : ℝ) (ym gm : EuclideanSpace ℝ (Fin F)) :
    mbsGdStep η ym gm = ym - η • gm := by unfold mbsGdStep; rfl
@[simp] theorem mbsGdStep_apply {F : ℕ} (η : ℝ) (ym gm : EuclideanSpace ℝ (Fin F)) (f : Fin F) :
    mbsGdStep η ym gm f = ym f - η * gm f := by unfold mbsGdStep; rfl

theorem gdStep_ofLp_fst_eq_rsuGdStep {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (r : Fin R) : (gdStep η z g).ofLp.1 r = rsuGdStep η (z.ofLp.1 r) (g.ofLp.1 r) := by
  rw [gdStep_ofLp_fst, rsuGdStep_def]

theorem gdStep_ofLp_snd_eq_mbsGdStep {M R F : ℕ} (η : ℝ) (z g : CachingJointSpace M R F)
    (m : Fin M) : (gdStep η z g).ofLp.2 m = mbsGdStep η (z.ofLp.2 m) (g.ofLp.2 m) := by
  rw [gdStep_ofLp_snd, mbsGdStep_def]

/-- Objective step-size upper bound `η_w` from Equation (28). -/
def etaW {M R F : ℕ} (Lw β φ : ℝ) (w g : CachingJointSpace M R F) : ℝ :=
  2 * (‖w‖ ^ 2 + β * φ) /
    (Lw * ((∑ r : Fin R, ‖g.ofLp.1 r‖ ^ 2) + (∑ m : Fin M, ‖g.ofLp.2 m‖ ^ 2)))

theorem etaW_def {M R F : ℕ} (Lw β φ : ℝ) (w g : CachingJointSpace M R F) :
    etaW Lw β φ w g = 2 * (‖w‖ ^ 2 + β * φ) /
      (Lw * ((∑ r : Fin R, ‖g.ofLp.1 r‖ ^ 2) + (∑ m : Fin M, ‖g.ofLp.2 m‖ ^ 2))) := by
  unfold etaW; rfl

theorem etaW_eq_div_norm_sq {M R F : ℕ} (Lw β φ : ℝ) (w g : CachingJointSpace M R F) :
    etaW Lw β φ w g = 2 * (‖w‖ ^ 2 + β * φ) / (Lw * ‖g‖ ^ 2) := by
  have hg : ‖g‖ ^ 2 = (∑ r : Fin R, ‖g.ofLp.1 r‖ ^ 2) + (∑ m : Fin M, ‖g.ofLp.2 m‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      WithLp.ofLp_fst, WithLp.ofLp_snd]
  rw [etaW_def, hg]

/-- Admissibility condition on `β` for Proposition 1 (Eq. (29)). -/
def IsValidBetaObj {M R F : ℕ} (w : CachingJointSpace M R F) (φ β : ℝ) : Prop :=
  (0 ≤ φ ∧ 0 ≤ β) ∨ (φ < 0 ∧ β ≤ -‖w‖ ^ 2 / φ)
@[simp] theorem isValidBetaObj_iff {M R F : ℕ} (w : CachingJointSpace M R F) (φ β : ℝ) :
    IsValidBetaObj w φ β ↔ (0 ≤ φ ∧ 0 ≤ β) ∨ (φ < 0 ∧ β ≤ -‖w‖ ^ 2 / φ) := by
  unfold IsValidBetaObj; rfl

theorem add_mul_nonneg_of_isValidBetaObj {M R F : ℕ} {w : CachingJointSpace M R F} {φ β : ℝ}
    (hβ : IsValidBetaObj w φ β) : 0 ≤ ‖w‖ ^ 2 + β * φ := by
  rw [isValidBetaObj_iff] at hβ
  rcases hβ with ⟨hφ, hβ0⟩ | ⟨hφ, hβle⟩
  · have := sq_nonneg ‖w‖; positivity
  · have hmul := mul_le_mul_of_nonpos_right hβle hφ.le
    rw [div_mul_cancel₀ _ hφ.ne] at hmul; linarith

theorem etaW_nonneg {M R F : ℕ} {Lw β φ : ℝ} {w g : CachingJointSpace M R F}
    (hL : 0 ≤ Lw) (hβ : IsValidBetaObj w φ β) : 0 ≤ etaW Lw β φ w g := by
  rw [etaW_eq_div_norm_sq]; have := add_mul_nonneg_of_isValidBetaObj hβ
  have : 0 ≤ Lw * ‖g‖ ^ 2 := mul_nonneg hL (sq_nonneg _); positivity

theorem etaW_pos {M R F : ℕ} {Lw β φ : ℝ} {w g : CachingJointSpace M R F}
    (hL : 0 < Lw) (hg : g ≠ 0) (hpos : 0 < ‖w‖ ^ 2 + β * φ) : 0 < etaW Lw β φ w g := by
  rw [etaW_eq_div_norm_sq]; have : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg); positivity

/-- RSU penalty threshold `β_r^{RSU} = -(w_r^T p_r) / (ReLU(P_r) ‖p_r‖^2)` (Eq. (30b)). -/
def betaRsu {F : ℕ} (Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  -(inner ℝ wr pr) / (max Pr 0 * ‖pr‖ ^ 2)
theorem betaRsu_def {F : ℕ} (Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) :
    betaRsu Pr pr wr = -(inner ℝ wr pr) / (max Pr 0 * ‖pr‖ ^ 2) := by unfold betaRsu; rfl

/-- RSU violated-constraint step-size bound `η_r^1` (Eq. (30a)). -/
def etaRsu1 {F : ℕ} (Lr β Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  2 * (inner ℝ wr pr + β * max Pr 0 * ‖pr‖ ^ 2) / (Lr * ‖wr + (β * max Pr 0) • pr‖ ^ 2)
theorem etaRsu1_def {F : ℕ} (Lr β Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) :
    etaRsu1 Lr β Pr pr wr = 2 * (inner ℝ wr pr + β * max Pr 0 * ‖pr‖ ^ 2) /
      (Lr * ‖wr + (β * max Pr 0) • pr‖ ^ 2) := by unfold etaRsu1; rfl

/-- RSU feasible-constraint step-size bound `η_r^2` (Eq. (31)). -/
def etaRsu2 {F : ℕ} (Lr Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  (inner ℝ wr pr + Real.sqrt ((inner ℝ wr pr) ^ 2 - 2 * Lr * ‖wr‖ ^ 2 * Pr)) / (Lr * ‖wr‖ ^ 2)
theorem etaRsu2_def {F : ℕ} (Lr Pr : ℝ) (pr wr : EuclideanSpace ℝ (Fin F)) :
    etaRsu2 Lr Pr pr wr = (inner ℝ wr pr +
      Real.sqrt ((inner ℝ wr pr) ^ 2 - 2 * Lr * ‖wr‖ ^ 2 * Pr)) / (Lr * ‖wr‖ ^ 2) := by
  unfold etaRsu2; rfl

/-- MBS penalty threshold `β_m^{MBS} = -(w_m^T q_m) / (ReLU(Q_m) ‖q_m‖^2)` (Eq. (32b)). -/
def betaMbs {F : ℕ} (Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) : ℝ :=
  -(inner ℝ wm qm) / (max Qm 0 * ‖qm‖ ^ 2)
theorem betaMbs_def {F : ℕ} (Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) :
    betaMbs Qm qm wm = -(inner ℝ wm qm) / (max Qm 0 * ‖qm‖ ^ 2) := by unfold betaMbs; rfl

/-- MBS violated-constraint step-size bound `η_m^1` (Eq. (32a), corrected with `Lm`). -/
def etaMbs1 {F : ℕ} (Lm β Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) : ℝ :=
  2 * (inner ℝ wm qm + β * max Qm 0 * ‖qm‖ ^ 2) / (Lm * ‖wm + (β * max Qm 0) • qm‖ ^ 2)
theorem etaMbs1_def {F : ℕ} (Lm β Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) :
    etaMbs1 Lm β Qm qm wm = 2 * (inner ℝ wm qm + β * max Qm 0 * ‖qm‖ ^ 2) /
      (Lm * ‖wm + (β * max Qm 0) • qm‖ ^ 2) := by unfold etaMbs1; rfl

/-- MBS feasible-constraint step-size bound `η_m^2` (Eq. (33), corrected with `Lm`). -/
def etaMbs2 {F : ℕ} (Lm Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) : ℝ :=
  (inner ℝ wm qm + Real.sqrt ((inner ℝ wm qm) ^ 2 - 2 * Lm * ‖wm‖ ^ 2 * Qm)) / (Lm * ‖wm‖ ^ 2)
theorem etaMbs2_def {F : ℕ} (Lm Qm : ℝ) (qm wm : EuclideanSpace ℝ (Fin F)) :
    etaMbs2 Lm Qm qm wm = (inner ℝ wm qm +
      Real.sqrt ((inner ℝ wm qm) ^ 2 - 2 * Lm * ‖wm‖ ^ 2 * Qm)) / (Lm * ‖wm‖ ^ 2) := by
  unfold etaMbs2; rfl

private lemma eta1_nonneg_aux {F : ℕ} {Lc β Pc : ℝ} {p w : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lc) (hPos : 0 < Pc) (hβ : -(inner ℝ w p) / (max Pc 0 * ‖p‖ ^ 2) ≤ β) :
    0 ≤ 2 * (inner ℝ w p + β * max Pc 0 * ‖p‖ ^ 2) / (Lc * ‖w + (β * max Pc 0) • p‖ ^ 2) := by
  by_cases hp : p = 0
  · simp [hp]
  · have hmax : 0 < max Pc 0 * ‖p‖ ^ 2 :=
      mul_pos (lt_max_of_lt_left hPos) (sq_pos_of_pos (norm_pos_iff.mpr hp))
    have hmul := mul_le_mul_of_nonneg_right hβ hmax.le; rw [div_mul_cancel₀ _ hmax.ne'] at hmul
    have : 0 ≤ inner ℝ w p + β * max Pc 0 * ‖p‖ ^ 2 := by linarith
    positivity

private lemma eta2_nonneg_aux {F : ℕ} {Lc Pc : ℝ} {p w : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lc) (hNonpos : Pc ≤ 0) :
    0 ≤ (inner ℝ w p + Real.sqrt ((inner ℝ w p) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * Pc)) /
      (Lc * ‖w‖ ^ 2) := by
  have hterm : 0 ≤ -(2 * Lc * ‖w‖ ^ 2 * Pc) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNonpos)
  have hge : (inner ℝ w p) ^ 2 ≤ (inner ℝ w p) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * Pc := by linarith
  have habs : |inner ℝ w p| ≤ Real.sqrt ((inner ℝ w p) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * Pc) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hge
  have : 0 ≤ inner ℝ w p + Real.sqrt ((inner ℝ w p) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * Pc) := by
    linarith [(abs_le.mp habs).1]
  positivity

theorem etaRsu1_nonneg {F : ℕ} {Lr β Pr : ℝ} {pr wr : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lr) (hPos : 0 < Pr) (hβ : betaRsu Pr pr wr ≤ β) : 0 ≤ etaRsu1 Lr β Pr pr wr := by
  rw [etaRsu1_def]; rw [betaRsu_def] at hβ; exact eta1_nonneg_aux hL hPos hβ

theorem etaRsu2_nonneg {F : ℕ} {Lr Pr : ℝ} {pr wr : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lr) (hNonpos : Pr ≤ 0) : 0 ≤ etaRsu2 Lr Pr pr wr := by
  rw [etaRsu2_def]; exact eta2_nonneg_aux hL hNonpos

theorem etaMbs1_nonneg {F : ℕ} {Lm β Qm : ℝ} {qm wm : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lm) (hPos : 0 < Qm) (hβ : betaMbs Qm qm wm ≤ β) : 0 ≤ etaMbs1 Lm β Qm qm wm := by
  rw [etaMbs1_def]; rw [betaMbs_def] at hβ; exact eta1_nonneg_aux hL hPos hβ

theorem etaMbs2_nonneg {F : ℕ} {Lm Qm : ℝ} {qm wm : EuclideanSpace ℝ (Fin F)}
    (hL : 0 ≤ Lm) (hNonpos : Qm ≤ 0) : 0 ≤ etaMbs2 Lm Qm qm wm := by
  rw [etaMbs2_def]; exact eta2_nonneg_aux hL hNonpos

/-- RSU penalty increment `ϵ_r = (η * ‖p_r‖^2)⁻¹` from Equation (37). -/
def epsilonRsu {F : ℕ} (η : ℝ) (pr : EuclideanSpace ℝ (Fin F)) : ℝ := (η * ‖pr‖ ^ 2)⁻¹
theorem epsilonRsu_def {F : ℕ} (η : ℝ) (pr : EuclideanSpace ℝ (Fin F)) :
    epsilonRsu η pr = (η * ‖pr‖ ^ 2)⁻¹ := by unfold epsilonRsu; rfl

/-- MBS penalty increment `ϵ_m = (η * ‖q_m‖^2)⁻¹` from Equation (37) (corrected `‖q_m‖^2`). -/
def epsilonMbs {F : ℕ} (η : ℝ) (qm : EuclideanSpace ℝ (Fin F)) : ℝ := (η * ‖qm‖ ^ 2)⁻¹
theorem epsilonMbs_def {F : ℕ} (η : ℝ) (qm : EuclideanSpace ℝ (Fin F)) :
    epsilonMbs η qm = (η * ‖qm‖ ^ 2)⁻¹ := by unfold epsilonMbs; rfl

/-- Global sharp RSU penalty threshold `β_r^{sharp}` eliminating overrun for all `η > 0`. -/
def repairedBetaRsu {F : ℕ} (η capRSU Pr : ℝ) (fileSize : Fin F → ℝ)
    (xr pr wr : EuclideanSpace ℝ (Fin F)) : ℝ :=
  let target : ℝ := -((∑ f : Fin F, fileSize f) / capRSU)
  Finset.univ.fold max (0 : ℝ) fun f : Fin F ↦
    if 0 < fileSize f then (xr f - η * wr f - target) / (η * Pr * pr f) else 0
theorem repairedBetaRsu_def {F : ℕ} (η capRSU Pr : ℝ) (fileSize : Fin F → ℝ)
    (xr pr wr : EuclideanSpace ℝ (Fin F)) :
    repairedBetaRsu η capRSU Pr fileSize xr pr wr =
      Finset.univ.fold max (0 : ℝ) fun f : Fin F ↦ if 0 < fileSize f then
        (xr f - η * wr f - -((∑ g : Fin F, fileSize g) / capRSU)) / (η * Pr * pr f) else 0 := by
  unfold repairedBetaRsu; rfl

/-- Global sharp MBS penalty threshold `β_m^{sharp}` eliminating overrun for all `η > 0`. -/
def repairedBetaMbs {F : ℕ} (η capMBS Qm : ℝ) (fileSize : Fin F → ℝ)
    (ym qm wm : EuclideanSpace ℝ (Fin F)) : ℝ :=
  let target : ℝ := -((∑ f : Fin F, fileSize f) / capMBS)
  Finset.univ.fold max (0 : ℝ) fun f : Fin F ↦
    if 0 < fileSize f then (ym f - η * wm f - target) / (η * Qm * qm f) else 0
theorem repairedBetaMbs_def {F : ℕ} (η capMBS Qm : ℝ) (fileSize : Fin F → ℝ)
    (ym qm wm : EuclideanSpace ℝ (Fin F)) :
    repairedBetaMbs η capMBS Qm fileSize ym qm wm =
      Finset.univ.fold max (0 : ℝ) fun f : Fin F ↦ if 0 < fileSize f then
        (ym f - η * wm f - -((∑ g : Fin F, fileSize g) / capMBS)) / (η * Qm * qm f) else 0 := by
  unfold repairedBetaMbs; rfl

end Definitions

/-! ### 2. Shared Smooth Descent & Constraint Helpers -/

section SmoothHelpers

private lemma smooth_gd_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {f : E → E} {L η s : ℝ} {x g : E}
    (hLip : TauCeti.HasLipschitzGrad L F f) (hinner : inner ℝ (f x) g = s)
    (hη : 0 ≤ η ∧ η ≤ 2 * s / (L * ‖g‖ ^ 2)) : F (x - η • g) ≤ F x := by
  by_cases hzero : L * ‖g‖ ^ 2 = 0
  · rw [le_antisymm (hη.2.trans (by rw [hzero, div_zero])) hη.1, zero_smul, sub_zero]
  · have hden_pos : 0 < L * ‖g‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg hLip.nonneg (sq_nonneg _)) (Ne.symm hzero)
    have hquad : L * η * ‖g‖ ^ 2 ≤ 2 * s := by
      have hη_le := hη.2; rw [le_div_iff₀ hden_pos] at hη_le; linarith
    have hle := hLip.apply_le_add_inner_add_div_norm_sq x (x - η • g)
    have hdiff : x - η • g - x = (-η) • g := by rw [sub_sub_cancel_left, neg_smul]
    rw [hdiff, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg hη.1, mul_pow,
      hinner] at hle
    have hid : (-η) * s + L / 2 * (η ^ 2 * ‖g‖ ^ 2) =
        -(η / 2) * (2 * s - L * η * ‖g‖ ^ 2) := by ring
    have hneg : (-η) * s + L / 2 * (η ^ 2 * ‖g‖ ^ 2) ≤ 0 := by
      rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hη.1]) (by linarith)
    linarith

private lemma smooth_gd_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {f : E → E} {L η s : ℝ} {x g : E}
    (hLip : TauCeti.HasLipschitzGrad L F f) (hL : 0 < L) (hg : g ≠ 0)
    (hinner : inner ℝ (f x) g = s) (hη : 0 < η ∧ η < 2 * s / (L * ‖g‖ ^ 2)) :
    F (x - η • g) < F x := by
  have hden_pos : 0 < L * ‖g‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hlt_quad : L * η * ‖g‖ ^ 2 < 2 * s := by
    have hη_lt := hη.2; rw [lt_div_iff₀ hden_pos] at hη_lt; linarith
  have hle := hLip.apply_le_add_inner_add_div_norm_sq x (x - η • g)
  have hdiff : x - η • g - x = (-η) • g := by rw [sub_sub_cancel_left, neg_smul]
  rw [hdiff, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg hη.1.le, mul_pow,
    hinner] at hle
  have hpos : 0 < (η / 2) * (2 * s - L * η * ‖g‖ ^ 2) :=
    mul_pos (half_pos hη.1) (sub_pos.mpr hlt_quad)
  have hid : (-η) * s + L / 2 * (η ^ 2 * ‖g‖ ^ 2) =
      -((η / 2) * (2 * s - L * η * ‖g‖ ^ 2)) := by ring
  linarith

private lemma inner_constraint_penalty {F : ℕ} {P : ℝ} (w p : EuclideanSpace ℝ (Fin F)) (β : ℝ) :
    inner ℝ p (w + (β * max P 0) • p) = inner ℝ w p + β * max P 0 * ‖p‖ ^ 2 := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm p w]

private lemma feasible_preserved_aux {F : ℕ}
    {P : EuclideanSpace ℝ (Fin F) → ℝ} {p : EuclideanSpace ℝ (Fin F) → EuclideanSpace ℝ (Fin F)}
    {Lc η : ℝ} (x w : EuclideanSpace ℝ (Fin F))
    (hLip : TauCeti.HasLipschitzGrad Lc P p) (hNonpos : P x ≤ 0)
    (hη : 0 ≤ η ∧ η ≤ (inner ℝ w (p x) +
      Real.sqrt ((inner ℝ w (p x)) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * P x)) / (Lc * ‖w‖ ^ 2)) :
    P (x - η • w) ≤ 0 := by
  by_cases hden : Lc * ‖w‖ ^ 2 = 0
  · rw [le_antisymm (hη.2.trans (by rw [hden, div_zero])) hη.1, zero_smul, sub_zero]; exact hNonpos
  · have hden_pos : 0 < Lc * ‖w‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg hLip.nonneg (sq_nonneg _)) (Ne.symm hden)
    let disc : ℝ := (inner ℝ w (p x)) ^ 2 - 2 * Lc * ‖w‖ ^ 2 * P x
    have hLc := hLip.nonneg
    have hdisc_ge : (inner ℝ w (p x)) ^ 2 ≤ disc := by
      have : 0 ≤ -(2 * Lc * ‖w‖ ^ 2 * P x) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hNonpos)
      dsimp only [disc]; linarith
    have habs_le : |inner ℝ w (p x)| ≤ Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc_ge
    have hlow : -Real.sqrt disc ≤ Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x) := by
      have := (abs_le.mp habs_le).2; have := mul_nonneg hden_pos.le hη.1; linarith
    have hhigh : Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x) ≤ Real.sqrt disc := by
      have hη_le := hη.2; rw [le_div_iff₀ hden_pos] at hη_le; linarith
    have hsq_le : (Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)) ^ 2 ≤ disc := by
      have habs : |Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)| ≤ Real.sqrt disc := abs_le.mpr ⟨hlow, hhigh⟩
      have hneg_le : -Real.sqrt disc ≤ |Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)| := by
        linarith [Real.sqrt_nonneg disc, abs_nonneg (Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x))]
      calc (Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)) ^ 2
          = |Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.sqrt disc) ^ 2 := sq_le_sq' hneg_le habs
        _ = disc := Real.sq_sqrt ((sq_nonneg _).trans hdisc_ge)
    have hquad_mul : 2 * (Lc * ‖w‖ ^ 2) *
        (P x - η * inner ℝ w (p x) + Lc / 2 * (η ^ 2 * ‖w‖ ^ 2)) ≤ 0 := by
      have hid : 2 * (Lc * ‖w‖ ^ 2) * (P x - η * inner ℝ w (p x) + Lc / 2 * (η ^ 2 * ‖w‖ ^ 2)) =
          (Lc * ‖w‖ ^ 2 * η - inner ℝ w (p x)) ^ 2 - disc := by dsimp only [disc]; ring
      rw [hid]; linarith
    have hquad := nonpos_of_mul_nonpos_right hquad_mul (by positivity)
    have hle := hLip.apply_le_add_inner_add_div_norm_sq x (x - η • w)
    have hdiff : x - η • w - x = (-η) • w := by rw [sub_sub_cancel_left, neg_smul]
    rw [hdiff, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg hη.1, mul_pow,
      real_inner_comm] at hle
    linarith

private lemma sigmoid_lt_div_sum_of_le {t cap S : ℝ}
    (hcap : 0 < cap) (hS : cap < S) (ht : t ≤ -(S / cap)) : Real.sigmoid t < cap / S := by
  have hS_pos : 0 < S := hcap.trans hS
  have hden : S / cap < 1 + Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.sigmoid_def]
  simpa [inv_div] using (inv_lt_inv₀ (by positivity) (div_pos hS_pos hcap)).mpr hden

private lemma sharp_repair_aux {F : ℕ} {P : EuclideanSpace ℝ (Fin F) → ℝ}
    {p : EuclideanSpace ℝ (Fin F) → EuclideanSpace ℝ (Fin F)}
    {cap η : ℝ} {fileSize : Fin F → ℝ} (x w : EuclideanSpace ℝ (Fin F))
    (hP : ∀ u, P u = (∑ f : Fin F, Real.sigmoid (u f) * fileSize f) - cap)
    (hp : ∀ u f, p u f = fileSize f * deriv Real.sigmoid (u f))
    (hcap : 0 < cap) (hs : ∀ f, 0 ≤ fileSize f) (hη : 0 < η) (hPos : 0 < P x) {β : ℝ}
    (hβ : Finset.univ.fold max (0 : ℝ) (fun f : Fin F ↦
      if 0 < fileSize f then
        (x f - η * w f - -((∑ g : Fin F, fileSize g) / cap)) / (η * P x * p x f)
      else 0) ≤ β) :
    P (x - η • (w + (β * max (P x) 0) • p x)) < 0 := by
  let S : ℝ := ∑ f : Fin F, fileSize f
  have hS_gt : cap < S := by
    have h1 : cap < ∑ f : Fin F, Real.sigmoid (x f) * fileSize f := by
      have := hPos; rw [hP] at this; linarith
    exact h1.trans_le (Finset.sum_le_sum fun f _ ↦ by nlinarith [Real.sigmoid_lt_one (x f), hs f])
  have hex_pos : ∃ f : Fin F, 0 < fileSize f := by
    by_contra hnone; push Not at hnone
    have : S = 0 := Finset.sum_eq_zero fun f _ ↦ le_antisymm (hnone f) (hs f); linarith
  have hcoord : ∀ f : Fin F, 0 < fileSize f →
      (x - η • (w + (β * max (P x) 0) • p x)) f ≤ -(S / cap) := by
    intro f hf
    have hfold : (if 0 < fileSize f then
        (x f - η * w f - -(S / cap)) / (η * P x * p x f) else 0) ≤ β :=
      ((Finset.le_fold_max _).mpr (Or.inr ⟨f, Finset.mem_univ f, le_rfl⟩)).trans hβ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hf h)] at hfold
    have hd_pos : 0 < deriv Real.sigmoid (x f) := by
      rw [Real.deriv_sigmoid]
      exact mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))
    have hp_pos : 0 < p x f := by rw [hp]; exact mul_pos hf hd_pos
    rw [div_le_iff₀ (mul_pos (mul_pos hη hPos) hp_pos)] at hfold
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [max_eq_left hPos.le]; linarith
  have hsum_lt : ∑ f : Fin F,
      Real.sigmoid ((x - η • (w + (β * max (P x) 0) • p x)) f) * fileSize f <
      ∑ f : Fin F, (cap / S) * fileSize f := by
    refine Finset.sum_lt_sum (fun f _ ↦ ?_) ?_
    · rcases (hs f).eq_or_lt with hf0 | hfpos
      · simp [← hf0]
      · exact mul_le_mul_of_nonneg_right (sigmoid_lt_div_sum_of_le hcap hS_gt (hcoord f hfpos)).le
          (hs f)
    · obtain ⟨f₀, hf₀⟩ := hex_pos
      exact ⟨f₀, Finset.mem_univ f₀,
        mul_lt_mul_of_pos_right (sigmoid_lt_div_sum_of_le hcap hS_gt (hcoord f₀ hf₀)) hf₀⟩
  have hsum_eq : ∑ f : Fin F, (cap / S) * fileSize f = cap := by
    rw [← Finset.mul_sum]; exact div_mul_cancel₀ cap (hcap.trans hS_gt).ne'
  rw [hP]; linarith

/-- General Proposition 1 descent inequality for any `Lw`-smooth objective `W`. -/
theorem prop1_descent_of_hasLipschitzGrad {M R F : ℕ}
    {W : CachingJointSpace M R F → ℝ} {w : CachingJointSpace M R F → CachingJointSpace M R F}
    {Lw β φ η : ℝ} {z g : CachingJointSpace M R F}
    (hLip : TauCeti.HasLipschitzGrad Lw W w) (hinner : inner ℝ (w z) g = ‖w z‖ ^ 2 + β * φ)
    (hη : 0 ≤ η ∧ η ≤ etaW Lw β φ (w z) g) : W (gdStep η z g) ≤ W z := by
  rw [etaW_eq_div_norm_sq] at hη; rw [gdStep_def]; exact smooth_gd_le hLip hinner hη

end SmoothHelpers

/-! ### 3. Main Caching Network Theorems (Propositions 1–3, Combined & Practical Rules) -/

section NetworkTheorems

variable {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
  (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ) (reqProb : Fin V → Fin F → ℝ)
  (resTime : Fin V → Fin R → ℝ)

/-- Cross-inner product `φ(z)` between objective and violated constraint gradients (Eq. (29)). -/
def penaltyCrossInner (z : CachingJointSpace M R F) : ℝ :=
  (∑ r : Fin R, max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0 *
    inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) +
  (∑ m : Fin M, max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0 *
    inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m))

theorem penaltyCrossInner_def (z : CachingJointSpace M R F) :
    penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z =
      (∑ r : Fin R, max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0 *
        inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
          (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) +
      (∑ m : Fin M, max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0 *
        inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
          (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) := by
  unfold penaltyCrossInner; rfl

/-- Exact inner product identity `⟪w, ∇L⟫ = ‖w‖^2 + β * φ(z)` (Appendix B). -/
theorem inner_costGrad_penaltyGrad (β : ℝ) (z : CachingJointSpace M R F) :
    inner ℝ (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z) =
      ‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z‖ ^ 2 +
        β * penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [relaxedCachingCostGrad_fst, relaxedCachingCostGrad_snd,
    relaxedCachingCostGrad_withLp_fst, relaxedCachingCostGrad_withLp_snd,
    penaltyObjectiveGrad_fst, penaltyObjectiveGrad_snd, penaltyObjectiveGradRsu_apply,
    penaltyObjectiveGradMbs_apply, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, Finset.sum_add_distrib, penaltyCrossInner_def]
  simp_rw [real_inner_comm (relaxedCachingCostGradRsu ..) _,
    real_inner_comm (relaxedCachingCostGradMbs ..) _, mul_assoc, ← Finset.mul_sum]
  ring

/-- Block norm-squared decomposition `‖∇L‖^2 = ∑ r, ‖(∇L)_{x̃_r}‖^2 + ∑ m, ‖(∇L)_{ỹ_m}‖^2`
(correcting omitted summation signs in Eq. (28)). -/
theorem norm_sq_penaltyObjectiveGrad (β : ℝ) (z : CachingJointSpace M R F) :
    ‖penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z‖ ^ 2 =
      (∑ r : Fin R, ‖penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime
        β z r‖ ^ 2) +
      (∑ m : Fin M, ‖penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime
        β z m‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [penaltyObjectiveGrad_withLp_fst, penaltyObjectiveGrad_withLp_snd]

/-- **Proposition 1 (Objective Non-Increase, Eqs. (28)–(29))**. -/
theorem prop1_cost_nonincreasing {Lw β η : ℝ} (z : CachingJointSpace M R F)
    (hLip : TauCeti.HasLipschitzGrad Lw
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime))
    (hη : 0 ≤ η ∧ η ≤ etaW Lw β
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) :
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z :=
  prop1_descent_of_hasLipschitzGrad hLip
    (inner_costGrad_penaltyGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z) hη

/-- **Proposition 1 (Admissible Interval and Descent, Eqs. (28)–(29))**: `IsValidBetaObj` gives
`0 ≤ etaW` and objective non-increase on `[0, etaW]`. -/
theorem prop1_admissible_of_isValidBetaObj {Lw β : ℝ} (z : CachingJointSpace M R F)
    (hLip : TauCeti.HasLipschitzGrad Lw
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime))
    (hβ : IsValidBetaObj (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β) :
    let bound := etaW Lw β
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)
    0 ≤ bound ∧ ∀ η, 0 ≤ η → η ≤ bound →
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z
        (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z :=
  ⟨etaW_nonneg hLip.nonneg hβ, fun _ h0 hle ↦
    prop1_cost_nonincreasing localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z hLip
      ⟨h0, hle⟩⟩

/-- **Proposition 1 (Strict Descent for Positive Stepsize)**. -/
theorem prop1_cost_strict_of_pos {Lw β η : ℝ} (z : CachingJointSpace M R F)
    (hLip : TauCeti.HasLipschitzGrad Lw
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime))
    (hL : 0 < Lw)
    (hg : penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z ≠ 0)
    (hη : 0 < η ∧ η < etaW Lw β
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) :
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) <
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z := by
  rw [etaW_eq_div_norm_sq] at hη; rw [gdStep_def]
  exact smooth_gd_lt hLip hL hg
    (inner_costGrad_penaltyGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z) hη

/-- **Proposition 2, Part 1 (RSU Violated Constraint Non-Increase, Eqs. (30a)–(30b))**. -/
theorem prop2_rsu_violated_nonincreasing {Lr β η : ℝ} (z : CachingJointSpace M R F) (r : Fin R)
    (hLip : TauCeti.HasLipschitzGrad Lr
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hη : 0 ≤ η ∧ η ≤ etaRsu1 Lr β (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r)) ≤
      relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) := by
  rw [rsuGdStep_def, penaltyObjectiveGradRsu_apply]; rw [etaRsu1_def] at hη
  exact smooth_gd_le hLip (inner_constraint_penalty _ _ β) hη

/-- **Proposition 2, Part 1 (Strict Descent for Positive Interior Stepsize)**. -/
theorem prop2_rsu_violated_strict_of_pos {Lr β η : ℝ} (z : CachingJointSpace M R F) (r : Fin R)
    (hLip : TauCeti.HasLipschitzGrad Lr
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hL : 0 < Lr)
    (hg : penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r ≠ 0)
    (hη : 0 < η ∧ η < etaRsu1 Lr β (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r)) <
      relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) := by
  rw [rsuGdStep_def, penaltyObjectiveGradRsu_apply]
  rw [penaltyObjectiveGradRsu_apply] at hg; rw [etaRsu1_def] at hη
  exact smooth_gd_lt hLip hL hg (inner_constraint_penalty _ _ β) hη

/-- **Proposition 2, Part 2 (RSU Feasible Constraint Preservation, Eq. (31))**. -/
theorem prop2_rsu_feasible_preserved {Lr η : ℝ} (z : CachingJointSpace M R F) (r : Fin R)
    (hLip : TauCeti.HasLipschitzGrad Lr
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hNonpos : relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hη : 0 ≤ η ∧ η ≤ etaRsu2 Lr (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) ≤ 0 ∧
      relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
        (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime 0 z r)) ≤
        0 := by
  have h1 : relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) ≤ 0 := by
    rw [rsuGdStep_def]
    exact feasible_preserved_aux (z.ofLp.1 r)
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) hLip hNonpos hη
  exact ⟨h1, by simpa [penaltyObjectiveGradRsu_apply, zero_mul, zero_smul, add_zero] using h1⟩

/-- **MBS Violated Constraint Non-Increase (Eqs. (32a)–(32b), corrected with `Lm`)**. -/
theorem mbs_violated_nonincreasing {Lm β η : ℝ} (z : CachingJointSpace M R F) (m : Fin M)
    (hLip : TauCeti.HasLipschitzGrad Lm
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hη : 0 ≤ η ∧ η ≤ etaMbs1 Lm β (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
      (penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m)) ≤
      relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) := by
  rw [mbsGdStep_def, penaltyObjectiveGradMbs_apply]; rw [etaMbs1_def] at hη
  exact smooth_gd_le hLip (inner_constraint_penalty _ _ β) hη

/-- **MBS Violated Constraint Strict Descent for Positive Interior Stepsize**. -/
theorem mbs_violated_strict_of_pos {Lm β η : ℝ} (z : CachingJointSpace M R F) (m : Fin M)
    (hLip : TauCeti.HasLipschitzGrad Lm
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hL : 0 < Lm)
    (hg : penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m ≠ 0)
    (hη : 0 < η ∧ η < etaMbs1 Lm β (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
      (penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m)) <
      relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) := by
  rw [mbsGdStep_def, penaltyObjectiveGradMbs_apply]
  rw [penaltyObjectiveGradMbs_apply] at hg; rw [etaMbs1_def] at hη
  exact smooth_gd_lt hLip hL hg (inner_constraint_penalty _ _ β) hη

/-- **MBS Feasible Constraint Preservation (Eq. (33), corrected with `Lm`)**. -/
theorem mbs_feasible_preserved {Lm η : ℝ} (z : CachingJointSpace M R F) (m : Fin M)
    (hLip : TauCeti.HasLipschitzGrad Lm
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hNonpos : relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0)
    (hη : 0 ≤ η ∧ η ≤ etaMbs2 Lm (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) ≤ 0 ∧
      relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
        (penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime 0 z m)) ≤
        0 := by
  have h1 : relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) ≤ 0 := by
    rw [mbsGdStep_def]
    exact feasible_preserved_aux (z.ofLp.2 m)
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) hLip hNonpos hη
  exact ⟨h1, by simpa [penaltyObjectiveGradMbs_apply, zero_mul, zero_smul, add_zero] using h1⟩

private lemma retrievalDelayRsuPartial_nonpos_of_delay_order
    (hMR : 0 ≤ τMR) (hMRMM : τMR ≤ τMM) (hCM : τMM + τMR ≤ τCM)
    (hs : ∀ f, 0 ≤ fileSize f) (z : CachingJointSpace M R F) (r r₀ : Fin R) (f : Fin F) :
    retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f ≤ 0 := by
  rw [retrievalDelayRsuPartial_def]
  have hsig_pos : ∀ t : ℝ, 0 ≤ 1 - Real.sigmoid t := fun t ↦
    sub_nonneg.mpr (Real.sigmoid_le_one t)
  have hderiv : 0 ≤ deriv Real.sigmoid (z.ofLp.1 r₀ f) := by
    rw [Real.deriv_sigmoid]
    exact mul_nonneg (Real.sigmoid_nonneg _) (hsig_pos _)
  have ht1 : 0 ≤ if r = r₀ then
      τMR * fileSize f * (1 + (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f))) else 0 := by
    split_ifs
    · exact mul_nonneg (mul_nonneg hMR (hs f)) (by linarith [hsig_pos (z.ofLp.2 (localMbs r) f)])
    · exact le_rfl
  have ht2 : 0 ≤ if r₀ ∈ clusterRsus localMbs (localMbs r) then
      (τMR * fileSize f * (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) +
        (τMM - τMR) * fileSize f * (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f))) *
        ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r₀,
          (1 - Real.sigmoid (z.ofLp.1 r' f)) else 0 := by
    split_ifs
    · refine mul_nonneg (add_nonneg ?_ ?_) (Finset.prod_nonneg fun _ _ ↦ hsig_pos _)
      · exact mul_nonneg (mul_nonneg hMR (hs f)) (Finset.prod_nonneg fun _ _ ↦ hsig_pos _)
      · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hMRMM) (hs f)) (hsig_pos _)
    · exact le_rfl
  have ht3 : 0 ≤ (τCM - τMM - τMR) * fileSize f *
      (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) *
      ∏ r' ∈ Finset.univ.erase r₀, (1 - Real.sigmoid (z.ofLp.1 r' f)) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (hs f)) (Finset.prod_nonneg fun _ _ ↦ hsig_pos _))
      (Finset.prod_nonneg fun _ _ ↦ hsig_pos _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hderiv) (by linarith)

private lemma retrievalDelayMbsPartial_nonpos_of_delay_order
    (hMR : 0 ≤ τMR) (hMRMM : τMR ≤ τMM) (hCM : τMM + τMR ≤ τCM)
    (hs : ∀ f, 0 ≤ fileSize f) (z : CachingJointSpace M R F) (r : Fin R) (m₀ : Fin M)
    (f : Fin F) :
    retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f ≤ 0 := by
  rw [retrievalDelayMbsPartial_def]
  have hsig_pos : ∀ t : ℝ, 0 ≤ 1 - Real.sigmoid t := fun t ↦
    sub_nonneg.mpr (Real.sigmoid_le_one t)
  have hderiv : 0 ≤ deriv Real.sigmoid (z.ofLp.2 m₀ f) := by
    rw [Real.deriv_sigmoid]
    exact mul_nonneg (Real.sigmoid_nonneg _) (hsig_pos _)
  have ht1 : 0 ≤ if localMbs r = m₀ then
      τMR * fileSize f * (1 - Real.sigmoid (z.ofLp.1 r f)) +
        (τMM - τMR) * fileSize f *
          ∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))
    else 0 := by
    split_ifs
    · exact add_nonneg (mul_nonneg (mul_nonneg hMR (hs f)) (hsig_pos _))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hMRMM) (hs f))
          (Finset.prod_nonneg fun _ _ ↦ hsig_pos _))
    · exact le_rfl
  have ht2 : 0 ≤ (τMR * fileSize f *
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) +
      (τCM - τMM - τMR) * fileSize f *
        (∏ r' : Fin R, (1 - Real.sigmoid (z.ofLp.1 r' f)))) *
      ∏ m' ∈ Finset.univ.erase m₀, (1 - Real.sigmoid (z.ofLp.2 m' f)) :=
    mul_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg hMR (hs f)) (Finset.prod_nonneg fun _ _ ↦ hsig_pos _))
        (mul_nonneg (mul_nonneg (by linarith) (hs f)) (Finset.prod_nonneg fun _ _ ↦ hsig_pos _)))
      (Finset.prod_nonneg fun _ _ ↦ hsig_pos _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hderiv) (by linarith)

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

/-- Under the physical link-delay hierarchy `0 ≤ τMR ≤ τMM` and `τMM + τMR ≤ τCM`
(`γ^{MR}, γ^{MM} ≫ γ^{CM}` in Section 3.2 / Table I) and nonnegative file sizes and demand
weights, `relaxedCachingCost` is globally coordinatewise antitone, so any pure cost gradient
descent step `gdStep η z (∇W̃(z))` with `0 ≤ η` never increases `relaxedCachingCost`. -/
theorem relaxedCachingCost_le_of_physical_delay_order
    (hMR : 0 ≤ τMR) (hMRMM : τMR ≤ τMM) (hCM : τMM + τMR ≤ τCM)
    (hs : ∀ f, 0 ≤ fileSize f) (hreq : ∀ v f, 0 ≤ reqProb v f) (hres : ∀ v r, 0 ≤ resTime v r)
    {η : ℝ} (hη : 0 ≤ η) (z : CachingJointSpace M R F) :
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
        (gdStep η z (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z := by
  let g := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
  have hgeR : ∀ r f, z.ofLp.1 r f ≤ (gdStep η z g).ofLp.1 r f := fun r f ↦ by
    have hg : g.ofLp.1 r f ≤ 0 := by
      dsimp only [g]
      rw [relaxedCachingCostGrad_fst, relaxedCachingCostGradRsu_apply]
      exact Finset.sum_nonpos fun r' _ ↦ Finset.sum_nonpos fun v _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hreq v f) (hres v r'))
          (retrievalDelayRsuPartial_nonpos_of_delay_order localMbs τMR τMM τCM fileSize
            hMR hMRMM hCM hs z r' r f)
    rw [gdStep_ofLp_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hgeM : ∀ m f, z.ofLp.2 m f ≤ (gdStep η z g).ofLp.2 m f := fun m f ↦ by
    have hg : g.ofLp.2 m f ≤ 0 := by
      dsimp only [g]
      rw [relaxedCachingCostGrad_snd, relaxedCachingCostGradMbs_apply]
      exact Finset.sum_nonpos fun r' _ ↦ Finset.sum_nonpos fun v _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hreq v f) (hres v r'))
          (retrievalDelayMbsPartial_nonpos_of_delay_order localMbs τMR τMM τCM fileSize
            hMR hMRMM hCM hs z r' m f)
    rw [gdStep_ofLp_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have h1mx : ∀ r f, 0 ≤ 1 - Real.sigmoid ((gdStep η z g).ofLp.1 r f) ∧
      1 - Real.sigmoid ((gdStep η z g).ofLp.1 r f) ≤ 1 - Real.sigmoid (z.ofLp.1 r f) :=
    fun r f ↦ ⟨sub_nonneg.mpr (Real.sigmoid_le_one _),
      sub_le_sub_left (Real.sigmoid_strictMono.monotone (hgeR r f)) 1⟩
  have h1my : ∀ m f, 0 ≤ 1 - Real.sigmoid ((gdStep η z g).ofLp.2 m f) ∧
      1 - Real.sigmoid ((gdStep η z g).ofLp.2 m f) ≤ 1 - Real.sigmoid (z.ofLp.2 m f) :=
    fun m f ↦ ⟨sub_nonneg.mpr (Real.sigmoid_le_one _),
      sub_le_sub_left (Real.sigmoid_strictMono.monotone (hgeM m f)) 1⟩
  rw [relaxedCachingCost_def, relaxedCachingCost_def, expectedCachingCost_def,
    expectedCachingCost_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hreq v f)) (hres v r)
  rw [retrievalDelayPoly_def, retrievalDelayPoly_def]
  simp only [sigmoidRsuVec_apply, sigmoidMbsVec_apply]
  have hPm : ∏ r' ∈ clusterRsus localMbs (localMbs r),
        (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f)) ≤
      ∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f)) :=
    prod_le_prod_nonneg _ (fun r' _ ↦ (h1mx r' f).1) (fun r' _ ↦ (h1mx r' f).2)
  have hP : ∏ r' : Fin R, (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f)) ≤
      ∏ r' : Fin R, (1 - Real.sigmoid (z.ofLp.1 r' f)) :=
    prod_le_prod_nonneg _ (fun r' _ ↦ (h1mx r' f).1) (fun r' _ ↦ (h1mx r' f).2)
  have hQ : ∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f)) ≤
      ∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f)) :=
    prod_le_prod_nonneg _ (fun m' _ ↦ (h1my m' f).1) (fun m' _ ↦ (h1my m' f).2)
  have hQ0 : 0 ≤ ∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f)) :=
    Finset.prod_nonneg fun m' _ ↦ (h1my m' f).1
  have hprod1 : (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r f)) *
        (1 - Real.sigmoid ((gdStep η z g).ofLp.2 (localMbs r) f)) ≤
      (1 - Real.sigmoid (z.ofLp.1 r f)) * (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f)) :=
    mul_le_mul (h1mx r f).2 (h1my (localMbs r) f).2 (h1my (localMbs r) f).1
      (sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hprod2 : (∏ r' ∈ clusterRsus localMbs (localMbs r),
        (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
        (∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f))) ≤
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) *
        (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) :=
    mul_le_mul hPm hQ hQ0 (Finset.prod_nonneg fun r' _ ↦ sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hprod3 : (∏ r' ∈ clusterRsus localMbs (localMbs r),
        (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
        (1 - Real.sigmoid ((gdStep η z g).ofLp.2 (localMbs r) f)) ≤
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) *
        (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f)) :=
    mul_le_mul hPm (h1my (localMbs r) f).2 (h1my (localMbs r) f).1
      (Finset.prod_nonneg fun r' _ ↦ sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hprod4 : (∏ r' : Fin R, (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
        (∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f))) ≤
      (∏ r' : Fin R, (1 - Real.sigmoid (z.ofLp.1 r' f))) *
        (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) :=
    mul_le_mul hP hQ hQ0 (Finset.prod_nonneg fun r' _ ↦ sub_nonneg.mpr (Real.sigmoid_le_one _))
  have hA : τMR * fileSize f *
      ((1 - Real.sigmoid ((gdStep η z g).ofLp.1 r f)) +
        (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r f)) *
          (1 - Real.sigmoid ((gdStep η z g).ofLp.2 (localMbs r) f)) +
        (∏ r' ∈ clusterRsus localMbs (localMbs r),
          (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
          (∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f)))) ≤
      τMR * fileSize f *
      ((1 - Real.sigmoid (z.ofLp.1 r f)) +
        (1 - Real.sigmoid (z.ofLp.1 r f)) * (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f)) +
        (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) *
          (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f)))) :=
    mul_le_mul_of_nonneg_left (by linarith [(h1mx r f).2]) (mul_nonneg hMR (hs f))
  have hB : (τMM - τMR) * fileSize f *
      (∏ r' ∈ clusterRsus localMbs (localMbs r),
        (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
      (1 - Real.sigmoid ((gdStep η z g).ofLp.2 (localMbs r) f)) ≤
      (τMM - τMR) * fileSize f *
      (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) *
      (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f)) := by
    simp_rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod3 (hs f)) (sub_nonneg.mpr hMRMM)
  have hC : (τCM - τMM - τMR) * fileSize f *
      (∏ r' : Fin R, (1 - Real.sigmoid ((gdStep η z g).ofLp.1 r' f))) *
      (∏ m' : Fin M, (1 - Real.sigmoid ((gdStep η z g).ofLp.2 m' f))) ≤
      (τCM - τMM - τMR) * fileSize f *
      (∏ r' : Fin R, (1 - Real.sigmoid (z.ofLp.1 r' f))) *
      (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) := by
    simp_rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod4 (hs f)) (by linarith)
  linarith

/-- **Combined Rule when All Constraints Are Feasible (Eq. (34), exact paper form under physical
delay ordering)**: under `0 ≤ τMR ≤ τMM`, `τMM + τMR ≤ τCM`, and nonnegative file sizes/demand
weights, setting `β = 0` and `0 ≤ η ≤ min(η_r^2, η_m^2)` preserves all constraints and keeps
`relaxedCachingCost` non-increasing **without** requiring `η ≤ η_w`. -/
theorem combined_all_feasible_rule_of_delay_order {Lr : Fin R → ℝ} {Lm : Fin M → ℝ} {η : ℝ}
    (z : CachingJointSpace M R F)
    (hMR : 0 ≤ τMR) (hMRMM : τMR ≤ τMM) (hCM : τMM + τMR ≤ τCM)
    (hs : ∀ f, 0 ≤ fileSize f) (hreq : ∀ v f, 0 ≤ reqProb v f) (hres : ∀ v r, 0 ≤ resTime v r)
    (hLipR : ∀ r : Fin R, TauCeti.HasLipschitzGrad (Lr r)
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hLipM : ∀ m : Fin M, TauCeti.HasLipschitzGrad (Lm m)
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hR_feas : ∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hM_feas : ∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0)
    (hη_nonneg : 0 ≤ η)
    (hη_r : ∀ r : Fin R, η ≤ etaRsu2 (Lr r)
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hη_m : ∀ m : Fin M, η ≤ etaMbs2 (Lm m)
      (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z
    (∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
    (∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) ∧
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z := by
  dsimp only
  have hg_eq : penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
      0 z = relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z := by
    apply WithLp.ofLp_injective; ext r f
    · rw [show ((penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0
          z).ofLp.1.ofLp r) = penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb
          resTime 0 z r from penaltyObjectiveGrad_fst ..,
        show ((relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime
          z).ofLp.1.ofLp r) = relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb
          resTime z r from relaxedCachingCostGrad_fst ..]
      simp [penaltyObjectiveGradRsu_apply]
    · rw [show ((penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0
          z).ofLp.2.ofLp r) = penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb
          resTime 0 z r from penaltyObjectiveGrad_snd ..,
        show ((relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime
          z).ofLp.2.ofLp r) = relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb
          resTime z r from relaxedCachingCostGrad_snd ..]
      simp [penaltyObjectiveGradMbs_apply]
  refine ⟨fun r ↦ ?_, fun m ↦ ?_, ?_⟩
  · rw [gdStep_ofLp_fst_eq_rsuGdStep, penaltyObjectiveGrad_fst]
    exact (prop2_rsu_feasible_preserved localMbs τMR τMM τCM fileSize capRSU reqProb resTime
      z r (hLipR r) (hR_feas r) ⟨hη_nonneg, hη_r r⟩).2
  · rw [gdStep_ofLp_snd_eq_mbsGdStep, penaltyObjectiveGrad_snd]
    exact (mbs_feasible_preserved localMbs τMR τMM τCM fileSize capMBS reqProb resTime
      z m (hLipM m) (hM_feas m) ⟨hη_nonneg, hη_m m⟩).2
  · rw [hg_eq]
    exact relaxedCachingCost_le_of_physical_delay_order localMbs τMR τMM τCM fileSize reqProb
      resTime hMR hMRMM hCM hs hreq hres hη_nonneg z

/-- **Combined Rule when All Constraints Are Feasible (Eq. (34), arbitrary delay parameters via
`η ≤ η_w`)**: preserves all `P_r ≤ 0`, `Q_m ≤ 0` and (via `hLipW` and `η ≤ η_w`) keeps `W`
non-increasing without assuming physical delay ordering. -/
theorem combined_all_feasible_rule {Lw : ℝ} {Lr : Fin R → ℝ} {Lm : Fin M → ℝ} {η : ℝ}
    (z : CachingJointSpace M R F)
    (hLipW : TauCeti.HasLipschitzGrad Lw
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime))
    (hLipR : ∀ r : Fin R, TauCeti.HasLipschitzGrad (Lr r)
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hLipM : ∀ m : Fin M, TauCeti.HasLipschitzGrad (Lm m)
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hR_feas : ∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hM_feas : ∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0)
    (hη_nonneg : 0 ≤ η)
    (hη_r : ∀ r : Fin R, η ≤ etaRsu2 (Lr r)
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hη_m : ∀ m : Fin M, η ≤ etaMbs2 (Lm m)
      (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m))
    (hη_w : η ≤ etaW Lw 0
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z)) :
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z
    (∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
    (∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) ∧
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z := by
  dsimp only
  refine ⟨fun r ↦ ?_, fun m ↦ ?_, prop1_cost_nonincreasing localMbs τMR τMM τCM fileSize capRSU
    capMBS reqProb resTime z hLipW ⟨hη_nonneg, hη_w⟩⟩
  · rw [gdStep_ofLp_fst_eq_rsuGdStep, penaltyObjectiveGrad_fst]
    exact (prop2_rsu_feasible_preserved localMbs τMR τMM τCM fileSize capRSU reqProb resTime
      z r (hLipR r) (hR_feas r) ⟨hη_nonneg, hη_r r⟩).2
  · rw [gdStep_ofLp_snd_eq_mbsGdStep, penaltyObjectiveGrad_snd]
    exact (mbs_feasible_preserved localMbs τMR τMM τCM fileSize capMBS reqProb resTime
      z m (hLipM m) (hM_feas m) ⟨hη_nonneg, hη_m m⟩).2

/-- **Combined Simultaneous Descent Rule (Eqs. (35a)–(35b))**: all step-size bounds are
nonnegative, and for `0 ≤ η` below them, one step keeps `W` and violated constraints
non-increasing and feasible constraints `≤ 0`. -/
theorem combined_simultaneous_descent_rule {Lw : ℝ} {Lr : Fin R → ℝ} {Lm : Fin M → ℝ} {β : ℝ}
    (z : CachingJointSpace M R F)
    (hLipW : TauCeti.HasLipschitzGrad Lw
      (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime))
    (hLipR : ∀ r : Fin R, TauCeti.HasLipschitzGrad (Lr r)
      (relaxedRsuConstraint fileSize (capRSU r)) (relaxedRsuConstraintGrad fileSize))
    (hLipM : ∀ m : Fin M, TauCeti.HasLipschitzGrad (Lm m)
      (relaxedMbsConstraint fileSize (capMBS m)) (relaxedMbsConstraintGrad fileSize))
    (hβ_obj : IsValidBetaObj
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β)
    (hβ_r : ∀ r : Fin R, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β)
    (hβ_m : ∀ m : Fin M, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) :
    let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
    let φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z
    let Pr := fun r ↦ relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)
    let pr := fun r ↦ relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)
    let wr := fun r ↦ relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r
    let Qm := fun m ↦ relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)
    let qm := fun m ↦ relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)
    let wm := fun m ↦ relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m
    (0 ≤ etaW Lw β φ w g ∧
      (∀ r, 0 < Pr r → 0 ≤ etaRsu1 (Lr r) β (Pr r) (pr r) (wr r)) ∧
      (∀ r, Pr r ≤ 0 → 0 ≤ etaRsu2 (Lr r) (Pr r) (pr r) (wr r)) ∧
      (∀ m, 0 < Qm m → 0 ≤ etaMbs1 (Lm m) β (Qm m) (qm m) (wm m)) ∧
      (∀ m, Qm m ≤ 0 → 0 ≤ etaMbs2 (Lm m) (Qm m) (qm m) (wm m))) ∧
    ∀ η : ℝ, 0 ≤ η → η ≤ etaW Lw β φ w g →
      (∀ r, 0 < Pr r → η ≤ etaRsu1 (Lr r) β (Pr r) (pr r) (wr r)) →
      (∀ r, Pr r ≤ 0 → η ≤ etaRsu2 (Lr r) (Pr r) (pr r) (wr r)) →
      (∀ m, 0 < Qm m → η ≤ etaMbs1 (Lm m) β (Qm m) (qm m) (wm m)) →
      (∀ m, Qm m ≤ 0 → η ≤ etaMbs2 (Lm m) (Qm m) (qm m) (wm m)) →
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z ∧
      (∀ r, 0 < Pr r → relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤
        Pr r) ∧
      (∀ r, Pr r ≤ 0 → relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
      (∀ m, 0 < Qm m → relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤
        Qm m) ∧
      (∀ m, Qm m ≤ 0 →
        relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) := by
  dsimp only
  refine ⟨⟨etaW_nonneg hLipW.nonneg hβ_obj,
    fun r hr ↦ etaRsu1_nonneg (hLipR r).nonneg hr (hβ_r r hr),
    fun r hr ↦ etaRsu2_nonneg (hLipR r).nonneg hr,
    fun m hm ↦ etaMbs1_nonneg (hLipM m).nonneg hm (hβ_m m hm),
    fun m hm ↦ etaMbs2_nonneg (hLipM m).nonneg hm⟩,
    fun η hη0 hηw hηrv hηrf hηmv hηmf ↦ ⟨prop1_cost_nonincreasing localMbs τMR τMM τCM fileSize
      capRSU capMBS reqProb resTime z hLipW ⟨hη0, hηw⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr; rw [gdStep_ofLp_fst_eq_rsuGdStep, penaltyObjectiveGrad_fst]
    exact prop2_rsu_violated_nonincreasing localMbs τMR τMM τCM fileSize capRSU reqProb resTime
      z r (hLipR r) ⟨hη0, hηrv r hr⟩
  · intro r hr
    rw [gdStep_ofLp_fst_eq_rsuGdStep, penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply,
      max_eq_right hr, mul_zero, zero_smul, add_zero]
    exact (prop2_rsu_feasible_preserved localMbs τMR τMM τCM fileSize capRSU reqProb resTime
      z r (hLipR r) hr ⟨hη0, hηrf r hr⟩).1
  · intro m hm; rw [gdStep_ofLp_snd_eq_mbsGdStep, penaltyObjectiveGrad_snd]
    exact mbs_violated_nonincreasing localMbs τMR τMM τCM fileSize capMBS reqProb resTime
      z m (hLipM m) ⟨hη0, hηmv m hm⟩
  · intro m hm
    rw [gdStep_ofLp_snd_eq_mbsGdStep, penaltyObjectiveGrad_snd, penaltyObjectiveGradMbs_apply,
      max_eq_right hm, mul_zero, zero_smul, add_zero]
    exact (mbs_feasible_preserved localMbs τMR τMM τCM fileSize capMBS reqProb resTime
      z m (hLipM m) hm ⟨hη0, hηmf m hm⟩).1

/-- **Proposition 3 (Sharp Global Repair for RSU, Eqs. (36)–(37))**: `β ≥ repairedBetaRsu` strictly
eliminates `P_r` overrun for all `η > 0`. -/
theorem prop3_sharp_repair_rsu {η β : ℝ} (z : CachingJointSpace M R F) (r : Fin R)
    (hcap : 0 < capRSU r) (hs : ∀ f, 0 ≤ fileSize f) (hη : 0 < η)
    (hPos : 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
    (hβ : repairedBetaRsu η (capRSU r) (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      fileSize (z.ofLp.1 r) (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r)) <
      0 := by
  rw [rsuGdStep_def, penaltyObjectiveGradRsu_apply]; rw [repairedBetaRsu_def] at hβ
  exact sharp_repair_aux (z.ofLp.1 r)
    (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)
    (fun u ↦ relaxedRsuConstraint_apply fileSize (capRSU r) u)
    (fun u f ↦ relaxedRsuConstraintGrad_apply fileSize u f) hcap hs hη hPos hβ

/-- **Proposition 3 (Sharp Global Repair for MBS)**: `β ≥ repairedBetaMbs` strictly eliminates
`Q_m` overrun for all `η > 0`. -/
theorem prop3_sharp_repair_mbs {η β : ℝ} (z : CachingJointSpace M R F) (m : Fin M)
    (hcap : 0 < capMBS m) (hs : ∀ f, 0 ≤ fileSize f) (hη : 0 < η)
    (hPos : 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
    (hβ : repairedBetaMbs η (capMBS m) (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      fileSize (z.ofLp.2 m) (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) :
    relaxedMbsConstraint fileSize (capMBS m) (mbsGdStep η (z.ofLp.2 m)
      (penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m)) <
      0 := by
  rw [mbsGdStep_def, penaltyObjectiveGradMbs_apply]; rw [repairedBetaMbs_def] at hβ
  exact sharp_repair_aux (z.ofLp.2 m)
    (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)
    (fun u ↦ relaxedMbsConstraint_apply fileSize (capMBS m) u)
    (fun u f ↦ relaxedMbsConstraintGrad_apply fileSize u f) hcap hs hη hPos hβ

/-- **Proposition 3 (Joint Global Repair)**: taking `β` above `repairedBetaRsu` and
`repairedBetaMbs` strictly eliminates all violated constraints simultaneously. -/
theorem prop3_sharp_repair_joint {η β : ℝ} (z : CachingJointSpace M R F)
    (hcapR : ∀ r : Fin R, 0 < capRSU r) (hcapM : ∀ m : Fin M, 0 < capMBS m)
    (hs : ∀ f, 0 ≤ fileSize f) (hη : 0 < η)
    (hβ_r : ∀ r : Fin R, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      repairedBetaRsu η (capRSU r) (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        fileSize (z.ofLp.1 r) (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β)
    (hβ_m : ∀ m : Fin M, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      repairedBetaMbs η (capMBS m) (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        fileSize (z.ofLp.2 m) (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) :
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z
    (∀ r : Fin R, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) < 0) ∧
    (∀ m : Fin M, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) < 0) := by
  dsimp only; refine ⟨fun r hr ↦ ?_, fun m hm ↦ ?_⟩
  · rw [gdStep_ofLp_fst_eq_rsuGdStep, penaltyObjectiveGrad_fst]
    exact prop3_sharp_repair_rsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime z r
      (hcapR r) hs hη hr (hβ_r r hr)
  · rw [gdStep_ofLp_snd_eq_mbsGdStep, penaltyObjectiveGrad_snd]
    exact prop3_sharp_repair_mbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime z m
      (hcapM m) hs hη hm (hβ_m m hm)

/-- Practical adaptive penalty coefficient `β` from Equation (38) and Algorithm 2. -/
def practicalBeta (η : ℝ) (z : CachingJointSpace M R F) : ℝ :=
  let φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
  let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
  let βr := fun r : Fin R ↦ betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
    (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
    (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)
  let βm := fun m : Fin M ↦ betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
    (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
    (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)
  let βmax := max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm)
  if 0 ≤ φ then βmax
  else if βmax < -‖w‖ ^ 2 / φ then -‖w‖ ^ 2 / (2 * φ) + (1 / 2) * βmax
  else max
    (Finset.univ.fold max (0 : ℝ) fun r : Fin R ↦
      if 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) then
        βr r + epsilonRsu η (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)) else 0)
    (Finset.univ.fold max (0 : ℝ) fun m : Fin M ↦
      if 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) then
        βm m + epsilonMbs η (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)) else 0)

theorem practicalBeta_def (η : ℝ) (z : CachingJointSpace M R F) :
    practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z =
      let φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
      let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
      let βr := fun r : Fin R ↦ betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)
      let βm := fun m : Fin M ↦ betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)
      let βmax := max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm)
      if 0 ≤ φ then βmax
      else if βmax < -‖w‖ ^ 2 / φ then -‖w‖ ^ 2 / (2 * φ) + (1 / 2) * βmax
      else max
        (Finset.univ.fold max (0 : ℝ) fun r : Fin R ↦
          if 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) then
            βr r + epsilonRsu η (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)) else 0)
        (Finset.univ.fold max (0 : ℝ) fun m : Fin M ↦
          if 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) then
            βm m + epsilonMbs η (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)) else 0) := by
  unfold practicalBeta; rfl

/-- `practicalBeta` is always nonnegative. -/
theorem practicalBeta_nonneg (η : ℝ) (z : CachingJointSpace M R F) :
    0 ≤ practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z := by
  unfold practicalBeta; dsimp only
  set φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
  set w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
  set βr := fun r : Fin R ↦ _; set βm := fun m : Fin M ↦ _
  set βmax := max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm)
  have hβmax : 0 ≤ βmax := le_max_of_le_left ((Finset.le_fold_max _).mpr (Or.inl le_rfl))
  split_ifs with hφ hcmp
  · exact hβmax
  · have h1 : 0 ≤ -‖w‖ ^ 2 / (2 * φ) :=
      div_nonneg_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (by linarith [not_le.mp hφ])
    linarith
  · exact le_max_of_le_left ((Finset.le_fold_max _).mpr (Or.inl le_rfl))

/-- In the first two regimes of Equation (38), `practicalBeta` simultaneously satisfies
`IsValidBetaObj` and every constraint threshold `betaRsu`, `betaMbs`. -/
theorem practicalBeta_satisfies_simultaneous_conditions (η : ℝ) (z : CachingJointSpace M R F)
    (hregime :
      0 ≤ penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z ∨
      max
        (Finset.univ.fold max (0 : ℝ) fun r : Fin R ↦
          betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
            (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
            (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
        (Finset.univ.fold max (0 : ℝ) fun m : Fin M ↦
          betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
            (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
            (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) <
        -‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z‖ ^ 2 /
          penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) :
    let β := practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z
    IsValidBetaObj (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β ∧
    (∀ r : Fin R, betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β) ∧
    (∀ m : Fin M, betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) := by
  unfold practicalBeta; dsimp only
  set φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
  set w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
  set βr := fun r : Fin R ↦ _; set βm := fun m : Fin M ↦ _
  set βmax := max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm)
  have hβmax_nonneg : 0 ≤ βmax := le_max_of_le_left ((Finset.le_fold_max _).mpr (Or.inl le_rfl))
  have hr_le : ∀ r, βr r ≤ βmax := fun r ↦
    le_max_of_le_left ((Finset.le_fold_max _).mpr (Or.inr ⟨r, Finset.mem_univ r, le_rfl⟩))
  have hm_le : ∀ m, βm m ≤ βmax := fun m ↦
    le_max_of_le_right ((Finset.le_fold_max _).mpr (Or.inr ⟨m, Finset.mem_univ m, le_rfl⟩))
  rcases hregime with hφ | hcmp
  · split_ifs
    exact ⟨(isValidBetaObj_iff _ _ _).mpr (Or.inl ⟨hφ, hβmax_nonneg⟩), hr_le, hm_le⟩
  · split_ifs with hφ
    · exact ⟨(isValidBetaObj_iff _ _ _).mpr (Or.inl ⟨hφ, hβmax_nonneg⟩), hr_le, hm_le⟩
    · have hmid : -‖w‖ ^ 2 / (2 * φ) + (1 / 2) * βmax =
          (1 / 2) * (-‖w‖ ^ 2 / φ) + (1 / 2) * βmax := by ring
      exact ⟨(isValidBetaObj_iff _ _ _).mpr (Or.inr ⟨not_le.mp hφ, by linarith⟩),
        fun r ↦ (hr_le r).trans (by linarith), fun m ↦ (hm_le m).trans (by linarith)⟩

end NetworkTheorems

/-! ### 4. Convergence Analysis (§6.2) and Evaluation Metrics (§7.2, Eqs. (39)–(40)) -/

section ConvergenceAndMetrics

/-- **Objective Convergence (§6.2)**: any non-increasing iterate sequence converges to `L* ≥ 0`. -/
theorem objective_tendsto_of_antitone_nonneg {M R V F : ℕ} (localMbs : Fin R → Fin M)
    {τMR τMM τCM : ℝ} (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM)
    {fileSize : Fin F → ℝ} (hs : ∀ f, 0 ≤ fileSize f)
    {reqProb : Fin V → Fin F → ℝ} (hreq : ∀ v f, 0 ≤ reqProb v f)
    {resTime : Fin V → Fin R → ℝ} (hres : ∀ v r, 0 ≤ resTime v r)
    {zSeq : ℕ → CachingJointSpace M R F}
    (hmono : ∀ k : ℕ,
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq (k + 1)) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)) :
    0 ≤ (⨅ k : ℕ, relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)) ∧
      Tendsto (fun k : ℕ ↦ relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
        (zSeq k)) atTop (𝓝 (⨅ k : ℕ,
          relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k))) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
      (zSeq k) := fun k ↦ by
    rw [relaxedCachingCost_def]
    exact expectedCachingCost_nonneg localMbs hMR hMM hCM hs hreq hres
      (fun r f ↦ by rw [sigmoidRsuVec_apply]; exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)
      (fun m f ↦ by rw [sigmoidMbsVec_apply]; exact ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)
  exact ⟨le_ciInf hnonneg,
    tendsto_atTop_ciInf (antitone_nat_of_succ_le hmono) ⟨0, by rintro y ⟨k, rfl⟩; exact hnonneg k⟩⟩

/-- **Subsequential Convergence of Sigmoid Caching Decisions (§6.2)**: `(σ(x̃_k), σ(ỹ_k))`
admits a convergent subsequence in `[0, 1]^{R×F} × [0, 1]^{M×F}`. -/
theorem exists_convergent_subseq_sigmoid_decisions {M R F : ℕ}
    (zSeq : ℕ → CachingJointSpace M R F) :
    ∃ (xStar : Fin R → Fin F → ℝ) (yStar : Fin M → Fin F → ℝ),
      (∀ r f, xStar r f ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ m f, yStar m f ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦
        (sigmoidRsuVec (zSeq (φ k)).ofLp.1, sigmoidMbsVec (zSeq (φ k)).ofLp.2))
        atTop (𝓝 (xStar, yStar)) := by
  let K₁ : Set (Fin R → Fin F → ℝ) :=
    Set.univ.pi fun _ : Fin R ↦ Set.univ.pi fun _ : Fin F ↦ Set.Icc (0 : ℝ) 1
  let K₂ : Set (Fin M → Fin F → ℝ) :=
    Set.univ.pi fun _ : Fin M ↦ Set.univ.pi fun _ : Fin F ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact (K₁ ×ˢ K₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem : ∀ k : ℕ,
      (sigmoidRsuVec (zSeq k).ofLp.1, sigmoidMbsVec (zSeq k).ofLp.2) ∈ K₁ ×ˢ K₂ := fun k ↦
    ⟨fun r _ f _ ↦ by simp only [sigmoidRsuVec_apply]; exact ⟨Real.sigmoid_nonneg _,
        Real.sigmoid_le_one _⟩,
      fun m _ f _ ↦ by simp only [sigmoidMbsVec_apply]; exact ⟨Real.sigmoid_nonneg _,
        Real.sigmoid_le_one _⟩⟩
  obtain ⟨⟨xStar, yStar⟩, hStar_mem, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨xStar, yStar, fun r f ↦ hStar_mem.1 r (Set.mem_univ r) f (Set.mem_univ f),
    fun m f ↦ hStar_mem.2 m (Set.mem_univ m) f (Set.mem_univ f), φ, hφ, hlim⟩

/-- Cache hit ratio `hits / (hits + misses)` (Section 7.2, Equation (39)). -/
def hitRatio (hits misses : ℝ) : ℝ := hits / (hits + misses)
theorem hitRatio_def : hitRatio = fun hits misses : ℝ ↦ hits / (hits + misses) := by
  unfold hitRatio; rfl
@[simp] theorem hitRatio_apply (hits misses : ℝ) :
    hitRatio hits misses = hits / (hits + misses) := by unfold hitRatio; rfl

theorem hitRatio_nonneg {hits misses : ℝ} (hh : 0 ≤ hits) (hm : 0 ≤ misses) :
    0 ≤ hitRatio hits misses := by rw [hitRatio_apply]; positivity

theorem hitRatio_le_one {hits misses : ℝ} (hh : 0 ≤ hits) (hm : 0 ≤ misses) :
    hitRatio hits misses ≤ 1 := by
  rw [hitRatio_apply]
  rcases eq_or_lt_of_le (add_nonneg hh hm) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (by linarith)

/-- Average content retrieval delay `totalDelay / totalRequests` (Section 7.2, Equation (40)). -/
def averageDelay (totalDelay totalRequests : ℝ) : ℝ := totalDelay / totalRequests
theorem averageDelay_def :
    averageDelay = fun totalDelay totalRequests : ℝ ↦ totalDelay / totalRequests := by
  unfold averageDelay; rfl
@[simp] theorem averageDelay_apply (totalDelay totalRequests : ℝ) :
    averageDelay totalDelay totalRequests = totalDelay / totalRequests := by
  unfold averageDelay; rfl

theorem averageDelay_nonneg {totalDelay totalRequests : ℝ}
    (hd : 0 ≤ totalDelay) (hn : 0 ≤ totalRequests) :
    0 ≤ averageDelay totalDelay totalRequests := by rw [averageDelay_apply]; positivity

/-- Nonnegativity of `averageDelay` aggregated over `retrievalDelay` (Eq. (4)). -/
theorem averageDelay_retrievalDelay_nonneg {M R F : ℕ} (localMbs : Fin R → Fin M)
    {τMR τMM τCM : ℝ} (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM)
    {fileSize : Fin F → ℝ} (hs : ∀ f, 0 ≤ fileSize f)
    {x : Fin R → Fin F → ℝ} {y : Fin M → Fin F → ℝ}
    (hx : ∀ r f, 0 ≤ x r f ∧ x r f ≤ 1) (hy : ∀ m f, 0 ≤ y m f ∧ y m f ≤ 1)
    {reqCount : Fin R → Fin F → ℝ} (hc : ∀ r f, 0 ≤ reqCount r f) :
    0 ≤ averageDelay (∑ r : Fin R, ∑ f : Fin F,
      reqCount r f * retrievalDelay localMbs τMR τMM τCM fileSize x y r f)
      (∑ r : Fin R, ∑ f : Fin F, reqCount r f) :=
  averageDelay_nonneg
    (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun f _ ↦
      mul_nonneg (hc r f) (retrievalDelay_nonneg_of_binary localMbs hMR hMM hCM hs hx hy r f))
    (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun f _ ↦ hc r f)

end ConvergenceAndMetrics

end

end

end Papers.arxiv_2305_07584
