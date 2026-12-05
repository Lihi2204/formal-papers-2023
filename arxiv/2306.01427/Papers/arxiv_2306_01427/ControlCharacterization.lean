module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01427.Pontryagin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hamiltonian Control Gradients, Closed-Form Box Minimizers, and Gradient Descent Step

This module formalizes the eight partial derivatives $g_{ij}(D_{ij}) = \partial \mathcal{H} /
\partial D_{ij}$ of the Pontryagin Hamiltonian, the unique closed-form box minimizers on
`controlBox dMax`, the almost-everywhere optimal control characterization along optimal MDT
processes, and the steepest-descent control update from Section 5.1 (Eq. (16)–(17)) of Nayak,
Sangeetha, and Vamsi, `arXiv:2306.01427v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_01427.controlGradient`,
  `Papers.arxiv_2306_01427.hasDerivAt_hamiltonian_control_coord`: exact eight-component control
  gradient vector $(g_{11}, g_{12}, g_{13}, g_{21}, g_{22}, g_{23}, g_{31}, g_{33})$ equal to
  $\partial \mathcal{H} / \partial D_{ij}$.
* `Papers.arxiv_2306_01427.hamiltonianMinimizer`,
  `Papers.arxiv_2306_01427.hamiltonianMinimizer_mem_controlBox`,
  `Papers.arxiv_2306_01427.isMinOn_hamiltonian_controlBox_iff`,
  `Papers.arxiv_2306_01427.eq_hamiltonianMinimizer_of_isMinOn`,
  `Papers.arxiv_2306_01427.ae_eq_hamiltonianMinimizer_of_isOptimalProcess`: closed-form
  projection/cubic-quadratic minimizer of $\mathcal{H}(x, \cdot, \lambda)$ on `controlBox dMax`
  and its unique optimality characterization.
* `Papers.arxiv_2306_01427.gradientUpdateStep`,
  `Papers.arxiv_2306_01427.exists_pos_hamiltonian_strict_descent`: gradient-method update
  $D^{k+1} = D^k - \theta \nabla_D \mathcal{H}(x, D^k, \lambda)$ (Eq. (16)–(17)) and strict
  Hamiltonian descent for small positive step sizes $\theta > 0$.

## Source correspondence

* `arXiv:2306.01427v1`, Section 5.1, Eq. (16)–(17) and the
  eight displayed gradients $g_{ij}$: `controlGradient`, `hasDerivAt_hamiltonian_control_coord`,
  `hamiltonianMinimizer`, `isMinOn_hamiltonian_controlBox_iff`,
  `ae_eq_hamiltonianMinimizer_of_isOptimalProcess`, `gradientUpdateStep`,
  `exists_pos_hamiltonian_strict_descent`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2306_01427

/-! ### Eight-component Hamiltonian control gradient vector -/

/-- Control gradient vector $g(x, u, \lambda) = \nabla_u \mathcal{H}(x, u, \lambda)$ with
components $(g_{11}, g_{12}, g_{13}, g_{21}, g_{22}, g_{23}, g_{31}, g_{33})$ as displayed in
Section 5.1 of `arXiv:2306.01427v1`. -/
@[expose] def controlGradient (w : CostWeights) (_p : LepraParams)
    (x : State) (u : Control) (lam : State) : Control :=
  mkControl
    (2 * w.pWeight * u ctrlD11 - lam idxS * x idxS)
    (2 * w.pWeight * u ctrlD12 - lam idxI * x idxI)
    (3 * w.pWeight * (u ctrlD13) ^ 2 - 2 * lam idxB * u ctrlD13 * x idxB)
    (2 * w.qWeight * u ctrlD21 - lam idxS * x idxS)
    (2 * w.qWeight * u ctrlD22 - lam idxI * x idxI)
    (3 * w.qWeight * (u ctrlD23) ^ 2 - 2 * lam idxB * u ctrlD23 * x idxI)
    (2 * w.rWeight * u ctrlD31 + lam idxS * x idxS)
    (2 * w.rWeight * u ctrlD33 - lam idxB * x idxI)

/-- Definitional unfolding of `controlGradient`. -/
theorem controlGradient_def (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam = mkControl
      (2 * w.pWeight * u ctrlD11 - lam idxS * x idxS)
      (2 * w.pWeight * u ctrlD12 - lam idxI * x idxI)
      (3 * w.pWeight * (u ctrlD13) ^ 2 - 2 * lam idxB * u ctrlD13 * x idxB)
      (2 * w.qWeight * u ctrlD21 - lam idxS * x idxS)
      (2 * w.qWeight * u ctrlD22 - lam idxI * x idxI)
      (3 * w.qWeight * (u ctrlD23) ^ 2 - 2 * lam idxB * u ctrlD23 * x idxI)
      (2 * w.rWeight * u ctrlD31 + lam idxS * x idxS)
      (2 * w.rWeight * u ctrlD33 - lam idxB * x idxI) := rfl

@[simp, grind =] theorem controlGradient_ctrlD11 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD11 = 2 * w.pWeight * u ctrlD11 - lam idxS * x idxS := rfl

@[simp, grind =] theorem controlGradient_ctrlD12 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD12 = 2 * w.pWeight * u ctrlD12 - lam idxI * x idxI := rfl

@[simp, grind =] theorem controlGradient_ctrlD13 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD13 =
      3 * w.pWeight * (u ctrlD13) ^ 2 - 2 * lam idxB * u ctrlD13 * x idxB := rfl

@[simp, grind =] theorem controlGradient_ctrlD21 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD21 = 2 * w.qWeight * u ctrlD21 - lam idxS * x idxS := rfl

@[simp, grind =] theorem controlGradient_ctrlD22 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD22 = 2 * w.qWeight * u ctrlD22 - lam idxI * x idxI := rfl

@[simp, grind =] theorem controlGradient_ctrlD23 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD23 =
      3 * w.qWeight * (u ctrlD23) ^ 2 - 2 * lam idxB * u ctrlD23 * x idxI := rfl

@[simp, grind =] theorem controlGradient_ctrlD31 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD31 = 2 * w.rWeight * u ctrlD31 + lam idxS * x idxS := rfl

@[simp, grind =] theorem controlGradient_ctrlD33 (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) :
    controlGradient w p x u lam ctrlD33 = 2 * w.rWeight * u ctrlD33 - lam idxB * x idxI := rfl

private lemma sum_fin_nine_ctrl (g : Fin 9 → ℝ) :
    ∑ j : Fin 9, g j =
      g idxS + g idxI + g idxB + g idxIgamma + g idxTalpha +
        g idxI10 + g idxI12 + g idxI15 + g idxI17 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change g idxS + (g idxI + g idxB + g idxIgamma + g idxTalpha +
    g idxI10 + g idxI12 + g idxI15 + g idxI17) = _
  ring

private def hamCtrlSep (w : CostWeights) (x : State) (lam : State) (k : Fin 8) (r : ℝ) : ℝ :=
  match k with
  | 0 => w.pWeight * r ^ 2 - lam idxS * x idxS * r
  | 1 => w.pWeight * r ^ 2 - lam idxI * x idxI * r
  | 2 => w.pWeight * r ^ 3 - lam idxB * x idxB * r ^ 2
  | 3 => w.qWeight * r ^ 2 - lam idxS * x idxS * r
  | 4 => w.qWeight * r ^ 2 - lam idxI * x idxI * r
  | 5 => w.qWeight * r ^ 3 - lam idxB * x idxI * r ^ 2
  | 6 => w.rWeight * r ^ 2 + lam idxS * x idxS * r
  | 7 => w.rWeight * r ^ 2 - lam idxB * x idxI * r

private lemma hamiltonian_sub_eq_sum_hamCtrlSep (w : CostWeights) (p : LepraParams)
    (x : State) (v u : Control) (lam : State) :
    hamiltonian w p x v lam - hamiltonian w p x u lam =
      ∑ k : Fin 8, (hamCtrlSep w x lam k (v k) - hamCtrlSep w x lam k (u k)) := by
  rw [Fin.sum_univ_eight]
  simp only [hamiltonian_eq_sum, runningCost_apply, sum_fin_nine_ctrl, stateRHS_idxS,
    stateRHS_idxI, stateRHS_idxB, stateRHS_idxIgamma, stateRHS_idxTalpha, stateRHS_idxI10,
    stateRHS_idxI12, stateRHS_idxI15, stateRHS_idxI17]
  change _ =
    (hamCtrlSep w x lam ctrlD11 (v ctrlD11) - hamCtrlSep w x lam ctrlD11 (u ctrlD11)) +
    (hamCtrlSep w x lam ctrlD12 (v ctrlD12) - hamCtrlSep w x lam ctrlD12 (u ctrlD12)) +
    (hamCtrlSep w x lam ctrlD13 (v ctrlD13) - hamCtrlSep w x lam ctrlD13 (u ctrlD13)) +
    (hamCtrlSep w x lam ctrlD21 (v ctrlD21) - hamCtrlSep w x lam ctrlD21 (u ctrlD21)) +
    (hamCtrlSep w x lam ctrlD22 (v ctrlD22) - hamCtrlSep w x lam ctrlD22 (u ctrlD22)) +
    (hamCtrlSep w x lam ctrlD23 (v ctrlD23) - hamCtrlSep w x lam ctrlD23 (u ctrlD23)) +
    (hamCtrlSep w x lam ctrlD31 (v ctrlD31) - hamCtrlSep w x lam ctrlD31 (u ctrlD31)) +
    (hamCtrlSep w x lam ctrlD33 (v ctrlD33) - hamCtrlSep w x lam ctrlD33 (u ctrlD33))
  simp only [hamCtrlSep]
  ring

private lemma hasDerivAt_hamCtrlSep (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (k : Fin 8) :
    HasDerivAt (hamCtrlSep w x lam k) (controlGradient w p x u lam k) (u k) := by
  fin_cases k
  · exact (((hasDerivAt_pow 2 (u ctrlD11)).const_mul w.pWeight).sub
      ((hasDerivAt_id (u ctrlD11)).const_mul (lam idxS * x idxS))).congr_deriv
      (by simp [controlGradient_ctrlD11]; ring)
  · exact (((hasDerivAt_pow 2 (u ctrlD12)).const_mul w.pWeight).sub
      ((hasDerivAt_id (u ctrlD12)).const_mul (lam idxI * x idxI))).congr_deriv
      (by simp [controlGradient_ctrlD12]; ring)
  · exact (((hasDerivAt_pow 3 (u ctrlD13)).const_mul w.pWeight).sub
      ((hasDerivAt_pow 2 (u ctrlD13)).const_mul (lam idxB * x idxB))).congr_deriv
      (by simp [controlGradient_ctrlD13]; ring)
  · exact (((hasDerivAt_pow 2 (u ctrlD21)).const_mul w.qWeight).sub
      ((hasDerivAt_id (u ctrlD21)).const_mul (lam idxS * x idxS))).congr_deriv
      (by simp [controlGradient_ctrlD21]; ring)
  · exact (((hasDerivAt_pow 2 (u ctrlD22)).const_mul w.qWeight).sub
      ((hasDerivAt_id (u ctrlD22)).const_mul (lam idxI * x idxI))).congr_deriv
      (by simp [controlGradient_ctrlD22]; ring)
  · exact (((hasDerivAt_pow 3 (u ctrlD23)).const_mul w.qWeight).sub
      ((hasDerivAt_pow 2 (u ctrlD23)).const_mul (lam idxB * x idxI))).congr_deriv
      (by simp [controlGradient_ctrlD23]; ring)
  · exact (((hasDerivAt_pow 2 (u ctrlD31)).const_mul w.rWeight).add
      ((hasDerivAt_id (u ctrlD31)).const_mul (lam idxS * x idxS))).congr_deriv
      (by simp [controlGradient_ctrlD31]; ring)
  · exact (((hasDerivAt_pow 2 (u ctrlD33)).const_mul w.rWeight).sub
      ((hasDerivAt_id (u ctrlD33)).const_mul (lam idxB * x idxI))).congr_deriv
      (by simp [controlGradient_ctrlD33]; ring)

/-- Coordinatewise partial derivative $\partial \mathcal{H} / \partial D_{ij}$ of the Pontryagin
Hamiltonian with respect to the $k$-th control variable equals `controlGradient w p x u lam k`. -/
theorem hasDerivAt_hamiltonian_control_coord (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (k : Fin 8) :
    HasDerivAt (fun r : ℝ ↦ hamiltonian w p x (Function.update u k r) lam)
      (controlGradient w p x u lam k) (u k) := by
  have heq : (fun r : ℝ ↦ hamiltonian w p x (Function.update u k r) lam) =
      fun r : ℝ ↦
        (hamiltonian w p x u lam - hamCtrlSep w x lam k (u k)) + hamCtrlSep w x lam k r := by
    ext r
    have hsub := hamiltonian_sub_eq_sum_hamCtrlSep w p x (Function.update u k r) u lam
    have hsingle : (∑ j : Fin 8,
        (hamCtrlSep w x lam j (Function.update u k r j) - hamCtrlSep w x lam j (u j))) =
        hamCtrlSep w x lam k r - hamCtrlSep w x lam k (u k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Function.update_of_ne hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    linarith
  rw [heq]
  exact (hasDerivAt_hamCtrlSep w p x u lam k).const_add _

/-! ### Closed-form box minimizer of the Pontryagin Hamiltonian -/

private lemma quad_box_min_sub_ge {a b M r : ℝ} (ha : 0 < a) (hr : r ∈ Icc 0 M) :
    let rOpt := max 0 (min M (b / (2 * a)))
    a * (r - rOpt) ^ 2 ≤ (a * r ^ 2 - b * r) - (a * rOpt ^ 2 - b * rOpt) := by
  intro rOpt
  have hM : 0 ≤ M := hr.1.trans hr.2
  have hid : (a * r ^ 2 - b * r) - (a * rOpt ^ 2 - b * rOpt) =
      (r - rOpt) * (2 * a * rOpt - b) + a * (r - rOpt) ^ 2 := by ring
  rw [hid]
  suffices h : 0 ≤ (r - rOpt) * (2 * a * rOpt - b) by linarith
  rcases le_total (b / (2 * a)) 0 with hb0 | hb0
  · have hmin : min M (b / (2 * a)) = b / (2 * a) := min_eq_right (hb0.trans hM)
    have hrOpt : rOpt = 0 := by dsimp only [rOpt]; rw [hmin, max_eq_left hb0]
    have hb_le : b ≤ 0 := (div_nonpos_iff.mp hb0).resolve_left (fun h ↦ by linarith [h.2]) |>.1
    rw [hrOpt]
    nlinarith [hr.1]
  · have hrOpt_eq : rOpt = min M (b / (2 * a)) := by
      dsimp only [rOpt]; exact max_eq_right (le_min hM hb0)
    rcases le_total M (b / (2 * a)) with hMb | hMb
    · have hrOpt : rOpt = M := hrOpt_eq.trans (min_eq_left hMb)
      have hb_ge : M * (2 * a) ≤ b := (le_div_iff₀ (by positivity)).mp hMb
      rw [hrOpt]
      nlinarith [hr.2]
    · have hrOpt : rOpt = b / (2 * a) := hrOpt_eq.trans (min_eq_right hMb)
      have hb_eq : 2 * a * rOpt = b := by rw [hrOpt]; field_simp [ha.ne']
      rw [hb_eq, sub_self, mul_zero]

private lemma cubic_box_min_sub_ge {a b M r : ℝ} (ha : 0 < a) (hr : r ∈ Icc 0 M) :
    let rOpt := max 0 (min M (2 * b / (3 * a)))
    0 ≤ (a * r ^ 3 - b * r ^ 2) - (a * rOpt ^ 3 - b * rOpt ^ 2) ∧
      ((a * r ^ 3 - b * r ^ 2) - (a * rOpt ^ 3 - b * rOpt ^ 2) = 0 → r = rOpt) := by
  intro rOpt
  have hM : 0 ≤ M := hr.1.trans hr.2
  rcases le_total b 0 with hb0 | hb0
  · have hdiv0 : 2 * b / (3 * a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hrOpt : rOpt = 0 := by
      dsimp only [rOpt]; rw [min_eq_right (hdiv0.trans hM), max_eq_left hdiv0]
    rw [hrOpt]
    have hfac : (a * r ^ 3 - b * r ^ 2) - (a * (0 : ℝ) ^ 3 - b * 0 ^ 2) =
        r ^ 2 * (a * r - b) := by ring
    rw [hfac]
    refine ⟨mul_nonneg (sq_nonneg r) (by nlinarith [hr.1]), fun h0 ↦ ?_⟩
    rcases mul_eq_zero.mp h0 with hsq | hlin
    · exact sq_eq_zero_iff.mp hsq
    · nlinarith [hr.1]
  · have hdiv0 : 0 ≤ 2 * b / (3 * a) := div_nonneg (by linarith) (by positivity)
    have hrOpt_eq : rOpt = min M (2 * b / (3 * a)) := by
      dsimp only [rOpt]; exact max_eq_right (le_min hM hdiv0)
    rcases le_total M (2 * b / (3 * a)) with hMb | hMb
    · have hrOpt : rOpt = M := hrOpt_eq.trans (min_eq_left hMb)
      have hb_ge : M * (3 * a) ≤ 2 * b := (le_div_iff₀ (by positivity)).mp hMb
      rw [hrOpt]
      have hfac : (a * r ^ 3 - b * r ^ 2) - (a * M ^ 3 - b * M ^ 2) =
          (M - r) * (b * (M + r) - a * (M ^ 2 + M * r + r ^ 2)) := by ring
      rw [hfac]
      have hbr_ge : 2 * (b * (M + r) - a * (M ^ 2 + M * r + r ^ 2)) ≥
          a * (M - r) * (M + 2 * r) := by
        have h1 : M * (3 * a) * (M + r) ≤ 2 * b * (M + r) :=
          mul_le_mul_of_nonneg_right hb_ge (by linarith [hr.1])
        linarith
      have hpos3 : 0 ≤ a * (M - r) * (M + 2 * r) :=
        mul_nonneg (mul_nonneg ha.le (by linarith [hr.2])) (by linarith [hr.1, hr.2])
      refine ⟨mul_nonneg (by linarith [hr.2]) (by linarith), fun h0 ↦ ?_⟩
      rcases le_or_gt M 0 with hM0 | hM_pos
      · have hM_eq0 : M = 0 := le_antisymm hM0 hM
        have hr_eq0 : r = 0 := le_antisymm (hM_eq0 ▸ hr.2) hr.1
        exact hr_eq0.trans hM_eq0.symm
      · rcases mul_eq_zero.mp h0 with hMr | hbr
        · linarith
        · have hM2r_pos : 0 < M + 2 * r := by linarith [hr.1]
          have haM2r_pos : 0 < a * (M + 2 * r) := mul_pos ha hM2r_pos
          have hMr_le : M - r ≤ 0 := by nlinarith
          linarith [hr.2]
    · have hrOpt : rOpt = 2 * b / (3 * a) := hrOpt_eq.trans (min_eq_right hMb)
      have hb_eq : 2 * b = 3 * a * rOpt := by rw [hrOpt]; field_simp [ha.ne']
      have hrOpt_nn : 0 ≤ rOpt := by rw [hrOpt]; positivity
      have hfac : (a * r ^ 3 - b * r ^ 2) - (a * rOpt ^ 3 - b * rOpt ^ 2) =
          a * (r - rOpt) ^ 2 * (r + rOpt / 2) := by
        have hb_eq' : b = 3 * a * rOpt / 2 := by linarith
        rw [hb_eq']; ring
      rw [hfac]
      refine ⟨mul_nonneg (mul_nonneg ha.le (sq_nonneg _)) (by linarith [hr.1]), fun h0 ↦ ?_⟩
      rcases hr.1.eq_or_lt with rfl | hr_pos
      · rcases hb0.eq_or_lt with rfl | hb_pos
        · rw [hrOpt]; ring
        · have hrOpt_pos : 0 < rOpt := by rw [hrOpt]; positivity
          have hpos_fac : 0 < a * (0 + rOpt / 2) := mul_pos ha (by linarith)
          have hsq0 : (0 - rOpt) ^ 2 = 0 := by
            by_contra hne
            have hpos_sq : 0 < (0 - rOpt) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
            nlinarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · have hpos_fac : 0 < a * (r + rOpt / 2) := mul_pos ha (by linarith)
        have hsq0 : (r - rOpt) ^ 2 = 0 := by
          by_contra hne
          have hpos_sq : 0 < (r - rOpt) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
          nlinarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Unique closed-form box minimizer of the Pontryagin Hamiltonian $\mathcal{H}(x, \cdot, \lambda)$
over `controlBox dMax` when $P, Q, R > 0$ and $0 \le dMax$. -/
@[expose] noncomputable def hamiltonianMinimizer (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) : Control :=
  mkControl
    (max 0 (min (dMax ctrlD11) (lam idxS * x idxS / (2 * w.pWeight))))
    (max 0 (min (dMax ctrlD12) (lam idxI * x idxI / (2 * w.pWeight))))
    (max 0 (min (dMax ctrlD13) (2 * lam idxB * x idxB / (3 * w.pWeight))))
    (max 0 (min (dMax ctrlD21) (lam idxS * x idxS / (2 * w.qWeight))))
    (max 0 (min (dMax ctrlD22) (lam idxI * x idxI / (2 * w.qWeight))))
    (max 0 (min (dMax ctrlD23) (2 * lam idxB * x idxI / (3 * w.qWeight))))
    (max 0 (min (dMax ctrlD31) (-lam idxS * x idxS / (2 * w.rWeight))))
    (max 0 (min (dMax ctrlD33) (lam idxB * x idxI / (2 * w.rWeight))))

/-- Definitional unfolding of `hamiltonianMinimizer`. -/
theorem hamiltonianMinimizer_def (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam = mkControl
      (max 0 (min (dMax ctrlD11) (lam idxS * x idxS / (2 * w.pWeight))))
      (max 0 (min (dMax ctrlD12) (lam idxI * x idxI / (2 * w.pWeight))))
      (max 0 (min (dMax ctrlD13) (2 * lam idxB * x idxB / (3 * w.pWeight))))
      (max 0 (min (dMax ctrlD21) (lam idxS * x idxS / (2 * w.qWeight))))
      (max 0 (min (dMax ctrlD22) (lam idxI * x idxI / (2 * w.qWeight))))
      (max 0 (min (dMax ctrlD23) (2 * lam idxB * x idxI / (3 * w.qWeight))))
      (max 0 (min (dMax ctrlD31) (-lam idxS * x idxS / (2 * w.rWeight))))
      (max 0 (min (dMax ctrlD33) (lam idxB * x idxI / (2 * w.rWeight)))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD11 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD11 =
      max 0 (min (dMax ctrlD11) (lam idxS * x idxS / (2 * w.pWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD12 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD12 =
      max 0 (min (dMax ctrlD12) (lam idxI * x idxI / (2 * w.pWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD13 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD13 =
      max 0 (min (dMax ctrlD13) (2 * lam idxB * x idxB / (3 * w.pWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD21 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD21 =
      max 0 (min (dMax ctrlD21) (lam idxS * x idxS / (2 * w.qWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD22 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD22 =
      max 0 (min (dMax ctrlD22) (lam idxI * x idxI / (2 * w.qWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD23 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD23 =
      max 0 (min (dMax ctrlD23) (2 * lam idxB * x idxI / (3 * w.qWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD31 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD31 =
      max 0 (min (dMax ctrlD31) (-lam idxS * x idxS / (2 * w.rWeight))) := rfl

@[simp, grind =] theorem hamiltonianMinimizer_ctrlD33 (w : CostWeights) (dMax : Control)
    (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ctrlD33 =
      max 0 (min (dMax ctrlD33) (lam idxB * x idxI / (2 * w.rWeight))) := rfl

private lemma projIcc_zero_mem {M z : ℝ} (hM : 0 ≤ M) : max 0 (min M z) ∈ Icc 0 M :=
  ⟨le_max_left 0 _, max_le hM (min_le_left M z)⟩

/-- `hamiltonianMinimizer w dMax x lam` belongs to `controlBox dMax` whenever `∀ k, 0 ≤ dMax k`. -/
theorem hamiltonianMinimizer_mem_controlBox (w : CostWeights) {dMax : Control}
    (hdMax : ∀ k, 0 ≤ dMax k) (x : State) (lam : State) :
    hamiltonianMinimizer w dMax x lam ∈ controlBox dMax := by
  intro k
  fin_cases k <;> exact projIcc_zero_mem (hdMax _)

private lemma hamCtrlSep_minimizer_le (w : CostWeights) (hw : w.HasPos) {dMax : Control}
    (x : State) (lam : State) (k : Fin 8) {v : Control} (hv : v ∈ controlBox dMax) :
    0 ≤ hamCtrlSep w x lam k (v k) -
      hamCtrlSep w x lam k (hamiltonianMinimizer w dMax x lam k) := by
  rcases hw with ⟨hP, hQ, hR⟩
  fin_cases k
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD11_def] using
      (mul_nonneg hP.le (sq_nonneg _)).trans
        (quad_box_min_sub_ge (a := w.pWeight) (b := lam idxS * x idxS) hP (hv 0))
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD12_def] using
      (mul_nonneg hP.le (sq_nonneg _)).trans
        (quad_box_min_sub_ge (a := w.pWeight) (b := lam idxI * x idxI) hP (hv 1))
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD13_def, mul_assoc] using
      (cubic_box_min_sub_ge (a := w.pWeight) (b := lam idxB * x idxB) hP (hv 2)).1
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD21_def] using
      (mul_nonneg hQ.le (sq_nonneg _)).trans
        (quad_box_min_sub_ge (a := w.qWeight) (b := lam idxS * x idxS) hQ (hv 3))
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD22_def] using
      (mul_nonneg hQ.le (sq_nonneg _)).trans
        (quad_box_min_sub_ge (a := w.qWeight) (b := lam idxI * x idxI) hQ (hv 4))
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD23_def, mul_assoc] using
      (cubic_box_min_sub_ge (a := w.qWeight) (b := lam idxB * x idxI) hQ (hv 5)).1
  · have h := (mul_nonneg hR.le (sq_nonneg _)).trans
      (quad_box_min_sub_ge (a := w.rWeight) (b := -lam idxS * x idxS) hR (hv 6))
    simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD31_def, sub_eq_add_neg,
      neg_mul] using h
  · simpa [hamCtrlSep, hamiltonianMinimizer, mkControl_def, ctrlD33_def] using
      (mul_nonneg hR.le (sq_nonneg _)).trans
        (quad_box_min_sub_ge (a := w.rWeight) (b := lam idxB * x idxI) hR (hv 7))

/-- Global minimization of the Pontryagin Hamiltonian on `controlBox dMax` at
`hamiltonianMinimizer w dMax x lam` whenever `w.HasPos`. -/
theorem hamiltonian_hamiltonMinimizer_le {w : CostWeights} (hw : w.HasPos)
    (p : LepraParams) {dMax : Control} (x : State) (lam : State)
    {v : Control} (hv : v ∈ controlBox dMax) :
    hamiltonian w p x (hamiltonianMinimizer w dMax x lam) lam ≤ hamiltonian w p x v lam := by
  have hsub := hamiltonian_sub_eq_sum_hamCtrlSep w p x v (hamiltonianMinimizer w dMax x lam) lam
  have hsum : 0 ≤ ∑ k : Fin 8,
      (hamCtrlSep w x lam k (v k) -
        hamCtrlSep w x lam k (hamiltonianMinimizer w dMax x lam k)) :=
    Finset.sum_nonneg fun k _ ↦ hamCtrlSep_minimizer_le w hw x lam k hv
  linarith

/-- Uniqueness of the Hamiltonian box minimizer on `controlBox dMax` when `w.HasPos` and
`∀ k, 0 ≤ dMax k`. -/
theorem eq_hamiltonianMinimizer_of_isMinOn {w : CostWeights} (hw : w.HasPos)
    (p : LepraParams) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (x : State) (lam : State) {u : Control} (hu : u ∈ controlBox dMax)
    (hmin : ∀ v ∈ controlBox dMax, hamiltonian w p x u lam ≤ hamiltonian w p x v lam) :
    u = hamiltonianMinimizer w dMax x lam := by
  have hle0 := hmin (hamiltonianMinimizer w dMax x lam)
    (hamiltonianMinimizer_mem_controlBox w hdMax x lam)
  have hsub := hamiltonian_sub_eq_sum_hamCtrlSep w p x u (hamiltonianMinimizer w dMax x lam) lam
  have hsum0 : (∑ k : Fin 8,
      (hamCtrlSep w x lam k (u k) -
        hamCtrlSep w x lam k (hamiltonianMinimizer w dMax x lam k))) = 0 := by
    have hnn : 0 ≤ ∑ k : Fin 8,
        (hamCtrlSep w x lam k (u k) -
          hamCtrlSep w x lam k (hamiltonianMinimizer w dMax x lam k)) :=
      Finset.sum_nonneg fun k _ ↦ hamCtrlSep_minimizer_le w hw x lam k hu
    linarith
  have hterm0 : ∀ k ∈ (Finset.univ : Finset (Fin 8)),
      hamCtrlSep w x lam k (u k) -
        hamCtrlSep w x lam k (hamiltonianMinimizer w dMax x lam k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      hamCtrlSep_minimizer_le w hw x lam k hu).mp hsum0
  rcases hw with ⟨hP, hQ, hR⟩
  ext k
  have hk0 := hterm0 k (Finset.mem_univ k)
  fin_cases k
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD11] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD11_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.pWeight) (b := lam idxS * x idxS) hP (hu 0)
    dsimp only at hq
    have hsq0 : (u 0 - max 0 (min (dMax 0)
        (lam idxS * x idxS / (2 * w.pWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD12] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD12_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.pWeight) (b := lam idxI * x idxI) hP (hu 1)
    dsimp only at hq
    have hsq0 : (u 1 - max 0 (min (dMax 1)
        (lam idxI * x idxI / (2 * w.pWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD13] at hk0 ⊢
    rw [mul_assoc (2 : ℝ)] at hk0 ⊢
    exact (cubic_box_min_sub_ge (a := w.pWeight) (b := lam idxB * x idxB) hP (hu 2)).2 hk0
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD21] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD21_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.qWeight) (b := lam idxS * x idxS) hQ (hu 3)
    dsimp only at hq
    have hsq0 : (u 3 - max 0 (min (dMax 3)
        (lam idxS * x idxS / (2 * w.qWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD22] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD22_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.qWeight) (b := lam idxI * x idxI) hQ (hu 4)
    dsimp only at hq
    have hsq0 : (u 4 - max 0 (min (dMax 4)
        (lam idxI * x idxI / (2 * w.qWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD23] at hk0 ⊢
    rw [mul_assoc (2 : ℝ)] at hk0 ⊢
    exact (cubic_box_min_sub_ge (a := w.qWeight) (b := lam idxB * x idxI) hQ (hu 5)).2 hk0
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD31, neg_mul] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD31_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.rWeight) (b := -lam idxS * x idxS) hR (hu 6)
    simp only [neg_mul] at hq
    have hsq0 : (u 6 - max 0 (min (dMax 6)
        (-(lam idxS * x idxS) / (2 * w.rWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · simp only [Fin.reduceFinMk, Fin.isValue, hamiltonianMinimizer_ctrlD33] at hk0 ⊢
    dsimp only [hamCtrlSep] at hk0; rw [ctrlD33_def] at hk0
    have hq := quad_box_min_sub_ge (a := w.rWeight) (b := lam idxB * x idxI) hR (hu 7)
    dsimp only at hq
    have hsq0 : (u 7 - max 0 (min (dMax 7)
        (lam idxB * x idxI / (2 * w.rWeight)))) ^ 2 = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Necessary and sufficient closed-form characterization of Hamiltonian minimization over
`controlBox dMax` for `w.HasPos` and `∀ k, 0 ≤ dMax k`. -/
theorem isMinOn_hamiltonian_controlBox_iff {w : CostWeights} (hw : w.HasPos)
    (p : LepraParams) {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    (x : State) (lam : State) {u : Control} (hu : u ∈ controlBox dMax) :
    (∀ v ∈ controlBox dMax, hamiltonian w p x u lam ≤ hamiltonian w p x v lam) ↔
      u = hamiltonianMinimizer w dMax x lam :=
  ⟨eq_hamiltonianMinimizer_of_isMinOn hw p hdMax x lam hu,
    fun h _ hv ↦ by rw [h]; exact hamiltonian_hamiltonMinimizer_le hw p x lam hv⟩

/-- **Almost-everywhere optimal MDT control formula:** along any unconstrained optimal process
`(xOpt, dOpt)` with `w.HasPos` and `∀ k, 0 ≤ dMax k`, there exists a co-state trajectory `lamOpt`
such that `dOpt t = hamiltonianMinimizer w dMax (xOpt t) (lamOpt t)` for almost every
`t ∈ [0, T]`. -/
theorem ae_eq_hamiltonianMinimizer_of_isOptimalProcess {p : LepraParams} {w : CostWeights}
    (hw : w.HasPos) {T : ℝ} {dMax : Control} (hdMax : ∀ k, 0 ≤ dMax k)
    {x0 : State} {xOpt : ℝ → State} {dOpt : ℝ → Control}
    (hT : 0 ≤ T) (hOpt : IsOptimalProcess p w T dMax x0 xOpt dOpt) :
    ∃ lamOpt : ℝ → State, IsCostateTrajectory p T xOpt dOpt lamOpt ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        dOpt t = hamiltonianMinimizer w dMax (xOpt t) (lamOpt t) := by
  obtain ⟨lamOpt, hlamOpt, hmin⟩ := pontryagin_minimum_principle hT hOpt
  refine ⟨lamOpt, hlamOpt, ?_⟩
  have hbox : ∀ t ∈ Icc 0 T, dOpt t ∈ controlBox dMax := (mem_admissibleControls_iff.mp hOpt.1).2
  filter_upwards [hmin, ae_restrict_mem measurableSet_Icc] with t ht_min ht_Icc
  exact eq_hamiltonianMinimizer_of_isMinOn hw p hdMax (xOpt t) (lamOpt t) (hbox t ht_Icc) ht_min

/-! ### Gradient-method update and Hamiltonian descent -/

/-- Gradient-descent control update $D^{k+1}(t) = D^k(t) - \theta \nabla_D \mathcal{H}(x, D^k,
\lambda)$ from Section 5.1 Eq. (16)–(17). -/
@[expose] def gradientUpdateStep (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (θ : ℝ) : Control :=
  fun k ↦ u k - θ * controlGradient w p x u lam k

/-- Definitional unfolding of `gradientUpdateStep`. -/
theorem gradientUpdateStep_def (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (θ : ℝ) :
    gradientUpdateStep w p x u lam θ =
      fun k ↦ u k - θ * controlGradient w p x u lam k := rfl

@[simp, grind =] theorem gradientUpdateStep_apply (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (θ : ℝ) (k : Fin 8) :
    gradientUpdateStep w p x u lam θ k = u k - θ * controlGradient w p x u lam k := rfl

private lemma hasDerivAt_hamCtrlSep_step (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (k : Fin 8) :
    HasDerivAt (fun θ : ℝ ↦ hamCtrlSep w x lam k (gradientUpdateStep w p x u lam θ k))
      (-(controlGradient w p x u lam k) ^ 2) 0 := by
  have hd_step : HasDerivAt (fun θ : ℝ ↦ u k - θ * controlGradient w p x u lam k)
      (-controlGradient w p x u lam k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (controlGradient w p x u lam k)).const_sub (u k)
  have hd_sep : HasDerivAt (hamCtrlSep w x lam k) (controlGradient w p x u lam k)
      (u k - (0 : ℝ) * controlGradient w p x u lam k) := by
    rw [zero_mul, sub_zero]
    exact hasDerivAt_hamCtrlSep w p x u lam k
  refine (hd_sep.comp 0 hd_step).congr_deriv ?_
  ring

/-- **Strict Hamiltonian descent along the negative control gradient:** whenever
`controlGradient w p x u lam ≠ 0`, there exists a positive step size `θ > 0` such that
`hamiltonian w p x (gradientUpdateStep w p x u lam θ) lam < hamiltonian w p x u lam`. -/
theorem exists_pos_hamiltonian_strict_descent (w : CostWeights) (p : LepraParams)
    (x : State) (u : Control) (lam : State) (hne : controlGradient w p x u lam ≠ 0) :
    ∃ θ > 0,
      hamiltonian w p x (gradientUpdateStep w p x u lam θ) lam < hamiltonian w p x u lam := by
  have hderiv : HasDerivAt (fun θ : ℝ ↦ hamiltonian w p x (gradientUpdateStep w p x u lam θ) lam)
      (-∑ k : Fin 8, (controlGradient w p x u lam k) ^ 2) 0 := by
    have heq : (fun θ : ℝ ↦ hamiltonian w p x (gradientUpdateStep w p x u lam θ) lam) =
        fun θ : ℝ ↦
          (hamiltonian w p x u lam - ∑ k : Fin 8, hamCtrlSep w x lam k (u k)) +
            ∑ k : Fin 8, hamCtrlSep w x lam k (gradientUpdateStep w p x u lam θ k) := by
      ext θ
      have hsub := hamiltonian_sub_eq_sum_hamCtrlSep w p x
        (gradientUpdateStep w p x u lam θ) u lam
      rw [Finset.sum_sub_distrib] at hsub
      linarith
    rw [heq]
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_hamCtrlSep_step w p x u lam k
    simpa [Finset.sum_neg_distrib] using
      hsum.const_add (hamiltonian w p x u lam - ∑ k : Fin 8, hamCtrlSep w x lam k (u k))
  have hneg_deriv : -∑ k : Fin 8, (controlGradient w p x u lam k) ^ 2 < 0 := by
    have hpos_sum : 0 < ∑ k : Fin 8, (controlGradient w p x u lam k) ^ 2 := by
      by_contra! hle
      have h0 : (∑ k : Fin 8, (controlGradient w p x u lam k) ^ 2) = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0
      apply hne
      ext k
      exact sq_eq_zero_iff.mp (hk0 k (Finset.mem_univ k))
    linarith
  have hev := eventually_nhdsWithin_iff.mp
    (hderiv.tendsto_slope_zero.eventually (gt_mem_nhds hneg_deriv))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
    linarith
  have h0 : gradientUpdateStep w p x u lam 0 = u := by
    ext k; simp [gradientUpdateStep]
  have hsl_raw := hball hmem (half_pos hδ_pos).ne'
  rw [zero_add, h0] at hsl_raw
  have hsl : (δ / 2)⁻¹ *
      (hamiltonian w p x (gradientUpdateStep w p x u lam (δ / 2)) lam -
        hamiltonian w p x u lam) < 0 := by
    rw [smul_eq_mul] at hsl_raw
    linarith
  rwa [inv_mul_lt_iff₀ (half_pos hδ_pos), mul_zero, sub_lt_zero] at hsl

end Papers.arxiv_2306_01427
