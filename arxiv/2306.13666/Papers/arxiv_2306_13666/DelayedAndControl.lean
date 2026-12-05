module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_13666.Defs
public import Papers.arxiv_2306_13666.DelayedComparison
public import Papers.arxiv_2306_13666.DelayedModels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blow-Up Boundary Analysis and Linear Feedback Control (Sections 4–5)

This module formalizes Section 4 (linear feedback control `\eqref{f1model}`, `\eqref{45}`,
`\eqref{48}`, `Remarks 6–7`) and Section 5 (the blow-up boundary analysis, `Conjecture 1` &
`Conjecture 2`) of Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`) under standard
Lean axioms, building on `Papers.arxiv_2306_13666.DelayedComparison` and
`Papers.arxiv_2306_13666.DelayedModels`:

- **Blow-up boundary (`Conjecture 1` & `Conjecture 2`)**: supercritical blow-up time estimate
  `supercritical_blowup_time_estimate` and explicit counterexamples `not_blowUpBoundaryConjecture`
  and `not_delayedBlowUpBoundaryConjecture` refuting `Conjectures 1–2` when `D < E / A`.
- **Linear feedback control (`\eqref{f1model}`, `\eqref{45}`, `\eqref{48}`, `Remarks 6–7`)**:
  exact Jacobian trace and determinant at the interior equilibrium
  `feedbackJacobianMatrix_interiorEq`, large-data blow-up persistence `feedback_blowup_large_data`,
  parameter verifications `remark_feed1_params_satisfy_45` and `remark_feed2_params_satisfy_48`,
  and subcritical non-blow-up theorems `feedback_no_blowup_of_lt_ratio`,
  `delayed_feedback_no_blowup_of_lt_ratio`, `remark_feed1_no_blowup`, and
  `remark_feed2_no_blowup`.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Section 5: Blow-up boundary (`Conjecture 1` & `Conjecture 2`) -/

/-- Supercritical blow-up time upper estimate `T ≤ 1 / (δ₁ * |Y 0|)` for the non-delayed model
when `0 < δ₁ ≤ D - E / A`. -/
theorem supercritical_blowup_time_estimate {R K M C D E A p δ₁ T : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hδ₁ : 0 < δ₁) (hT : 0 < T)
    (hδ₁_le : δ₁ ≤ D - E / A)
    (hsol : IsPositiveSolution R K M C D E A p T X Y) :
    T ≤ 1 / (δ₁ * |Y 0|) := by
  obtain ⟨hclass, hpos⟩ := hsol
  have hY0 : 0 < Y 0 := (hpos 0 ⟨le_rfl, hT⟩).2
  rw [abs_of_pos hY0]
  refine (riccati_supercritical_bound hδ₁ hT
    (fun t ht ↦ (hpos t ht).2) (fun t ht ↦ (hclass t ht).2.hasDerivWithinAt) ?_).1
  intro t ht
  rw [predatorRhs_def]
  have hXA : 0 < X t + A := add_pos (hpos t ht).1 hA
  have hdiv : E / (X t + A) ≤ E / A :=
    div_le_div_of_nonneg_left hE.le hA (by linarith [(hpos t ht).1])
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Refutation of `BlowUpBoundaryConjecture`: explicit parameters with `D < E / A` satisfy all
largeness hypotheses of `BlowUpBoundaryConjecture`, yet no positive trajectory can blow up in
finite time. -/
theorem not_blowUpBoundaryConjecture : ¬ BlowUpBoundaryConjecture := by
  intro hconj
  have hlog :
      1 / ((1 / 2 : ℝ) * |(10 : ℝ)|) < Real.log (|(10 : ℝ)| / (2 / (1 - 1 / 2) - 1)) := by
    norm_num
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    nlinarith [Real.exp_pos (1 / 5 : ℝ)]
  obtain ⟨X, Y, T, _, _, hsol, hblow, _⟩ :=
    hconj 1 1 1 2 1 2 (1 / 2) 10 10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog
  obtain ⟨hclass, hpos⟩ := hsol
  have hT : 0 < T := hblow.1
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T, preyRhs 1 1 1 1 2 (X t) (Y t) ≤ X t := by
    intro t ht
    rw [preyRhs_def]
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have hden : 0 < X t ^ (2 : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le (2 : ℝ)) zero_lt_one
    have hterm : 0 < 1 * X t * Y t / (X t ^ (2 : ℝ) + 1) :=
      div_pos (mul_pos (mul_pos zero_lt_one hXt) hYt) hden
    nlinarith
  let Xmax := X 0 * Real.exp T
  have hXbdd : ∀ t ∈ Set.Ico 0 T, X t ≤ Xmax :=
    prey_exp_upper_bound hT (fun t ht ↦ (hpos t ht).1)
      (fun t ht ↦ (hclass t ht).1.hasDerivWithinAt) hX_upper1
  let Kden := Xmax ^ (2 : ℝ) + 1
  have hXmax_pos : 0 < Xmax := mul_pos (hpos 0 ⟨le_rfl, hT⟩).1 (Real.exp_pos T)
  have hKden_pos : 0 < Kden :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXmax_pos.le (2 : ℝ)) zero_lt_one
  refine subcritical_no_blowup_aux (by norm_num) (by norm_num) (by norm_num)
    (div_pos zero_lt_one hKden_pos) hT (by norm_num) hpos
    (fun t ht ↦ (hclass t ht).1.hasDerivWithinAt)
    (fun t ht ↦ (hclass t ht).2.hasDerivWithinAt) ?_ hblow
  intro t ht
  rw [preyRhs_def]
  have hXt := (hpos t ht).1
  have hYt := (hpos t ht).2
  have hden_le : X t ^ (2 : ℝ) + 1 ≤ Kden :=
    add_le_add (Real.rpow_le_rpow hXt.le (hXbdd t ht) (by norm_num)) le_rfl
  have hden_pos : 0 < X t ^ (2 : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le (2 : ℝ)) zero_lt_one
  have hnum_nonneg : 0 ≤ 1 * X t * Y t := mul_nonneg (mul_nonneg zero_le_one hXt.le) hYt.le
  have hfrac : (1 / Kden) * X t * Y t ≤ 1 * X t * Y t / (X t ^ (2 : ℝ) + 1) := by
    calc (1 / Kden) * X t * Y t = 1 * X t * Y t / Kden := by ring
      _ ≤ 1 * X t * Y t / (X t ^ (2 : ℝ) + 1) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  nlinarith

/-- Refutation of `DelayedBlowUpBoundaryConjecture`: explicit parameters with `D < E / A` and
constant positive histories satisfy all hypotheses of `DelayedBlowUpBoundaryConjecture`, yet no
prey-delayed trajectory can blow up in finite time. -/
theorem not_delayedBlowUpBoundaryConjecture : ¬ DelayedBlowUpBoundaryConjecture := by
  intro hconj
  have hlog :
      1 / ((1 / 2 : ℝ) * |(10 : ℝ)|) < Real.log (|(10 : ℝ)| / (2 / (1 - 1 / 2) - 1)) := by
    norm_num
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
    nlinarith [Real.exp_pos (1 / 5 : ℝ)]
  obtain ⟨X, Y, T, _, hsol, hblow⟩ :=
    hconj 1 1 1 2 1 2 1 (1 / 2) (fun _ ↦ 10) (fun _ ↦ 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (by norm_num) hlog
  exact prey_delayed_no_blowup_of_lt_ratio
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hsol hblow

/-! ### Section 4: Linear feedback control `\eqref{f1model}` -/

/-- Exact trace and determinant of the linear feedback Jacobian matrix at the interior
equilibrium `(X*, Y*) = interiorEq 1 1 M C D E A p`. -/
theorem feedbackJacobianMatrix_interiorEq {M C D E A p u : ℝ}
    (hM : M ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0)
    (hden : (E / D - A) ^ p + C ≠ 0) :
    let Xstar := (interiorEq 1 1 M C D E A p).1
    let Ystar := (interiorEq 1 1 M C D E A p).2
    let A11 := M * p * Ystar * Xstar ^ p / (Xstar ^ p + C) ^ 2
    let A12 := M * Xstar / (Xstar ^ p + C)
    let A21 := D ^ 2 * Ystar ^ 2 / E
    Matrix.trace (feedbackJacobianMatrix M C D E A p u Xstar Ystar) = A11 - Xstar - 2 * u ∧
      Matrix.det (feedbackJacobianMatrix M C D E A p u Xstar Ystar) =
        u ^ 2 - (A11 - Xstar) * u + A12 * A21 ∧
      (Matrix.trace (feedbackJacobianMatrix M C D E A p u Xstar Ystar) < 0 ∧
          0 < Matrix.det (feedbackJacobianMatrix M C D E A p u Xstar Ystar) ↔
        u > (1 / 2) * (A11 - Xstar) ∧ 0 < u ^ 2 - (A11 - Xstar) * u + A12 * A21) := by
  intro Xstar Ystar A11 A12 A21
  have hXstar : Xstar = E / D - A :=
    (interiorEq_fst 1 1 M C D E A p).trans (interiorPreyEq_def D E A)
  have hdenX : Xstar ^ p + C ≠ 0 := by rwa [hXstar]
  have hYstar : Ystar = (1 - Xstar) * (Xstar ^ p + C) / M := by
    calc Ystar = interiorPredatorEq 1 1 M C D E A p := interiorEq_snd 1 1 M C D E A p
      _ = 1 * (1 - interiorPreyEq D E A / 1) * (interiorPreyEq D E A ^ p + C) / M :=
          interiorPredatorEq_def 1 1 M C D E A p
      _ = (1 - Xstar) * (Xstar ^ p + C) / M := by
          rw [interiorPreyEq_def, ← hXstar]
          ring
  have hAX : A + Xstar = E / D := by rw [hXstar]; ring
  have hJ00 : feedbackJacobianMatrix M C D E A p u Xstar Ystar 0 0 = A11 - Xstar - u := by
    rw [feedbackJacobianMatrix_def]
    simp only [jacobianMatrix_zero_zero, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    dsimp [A11]
    rw [add_comm C (Xstar ^ p), hYstar]
    field_simp [hM, hdenX]
    ring
  have hJ01 : feedbackJacobianMatrix M C D E A p u Xstar Ystar 0 1 = -A12 := by
    rw [feedbackJacobianMatrix_def]
    simp only [jacobianMatrix_zero_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul,
      mul_zero, sub_zero]
    dsimp [A12]
    rw [add_comm C (Xstar ^ p)]
  have hJ10 : feedbackJacobianMatrix M C D E A p u Xstar Ystar 1 0 = A21 := by
    rw [feedbackJacobianMatrix_def]
    simp only [jacobianMatrix_one_zero, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul,
      mul_zero, sub_zero]
    dsimp [A21]
    rw [hAX]
    field_simp [hD, hE]
  have hJ11 : feedbackJacobianMatrix M C D E A p u Xstar Ystar 1 1 = -u := by
    rw [feedbackJacobianMatrix_def]
    simp only [jacobianMatrix_one_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hAX]
    field_simp [hD, hE]
    ring
  have htr : Matrix.trace (feedbackJacobianMatrix M C D E A p u Xstar Ystar) =
      A11 - Xstar - 2 * u := by
    rw [Matrix.trace_fin_two, hJ00, hJ11]
    ring
  have hdet : Matrix.det (feedbackJacobianMatrix M C D E A p u Xstar Ystar) =
      u ^ 2 - (A11 - Xstar) * u + A12 * A21 := by
    rw [Matrix.det_fin_two, hJ00, hJ01, hJ10, hJ11]
    ring
  refine ⟨htr, hdet, ?_⟩
  rw [htr, hdet]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

/-- Large-data finite-time blow-up persistence under linear feedback control: when `E / A < D`,
if `Y 0` is large enough that `(D - E / A) * (Y 0) ^ 2 - u * (Y 0 - Ystar) ≥ δ * (Y 0) ^ 2`
and `u ≤ 2 * (D - E / A - δ) * Y 0` for some `0 < δ < D - E / A`, any positive feedback trajectory
satisfies `T ≤ 1 / (δ * Y 0)` and blows up if unbounded on `[0, T)`. -/
theorem feedback_blowup_large_data {M C D E A p u Xstar Ystar T δ : ℝ} {X Y : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hT : 0 < T) (hδ : 0 < δ) (hδ_lt : δ < D - E / A)
    (hlarge : δ * (Y 0) ^ 2 ≤ (D - E / A) * (Y 0) ^ 2 - u * (Y 0 - Ystar))
    (hu_bound : u ≤ 2 * (D - E / A - δ) * Y 0)
    (hsol : IsFeedbackSolution M C D E A p u Xstar Ystar T X Y) :
    T ≤ 1 / (δ * Y 0) ∧
      (∀ t ∈ Set.Ico 0 T, 1 / (1 / Y 0 - δ * t) ≤ Y t) ∧
      (¬ BddAbove (Y '' Set.Ico 0 T) → BlowsUpAt Y T) := by
  obtain ⟨hpos, hderiv⟩ := hsol
  have hY0 : 0 < Y 0 := (hpos 0 ⟨le_rfl, hT⟩).2
  have hcδ : 0 < D - E / A - δ := sub_pos.mpr hδ_lt
  have hY_ge_Y0 : ∀ t ∈ Set.Ico 0 T, Y 0 ≤ Y t := by
    intro t ht
    refine barrier_lower_bound
      (Y' := fun s ↦ feedbackPredatorRhs D E A u Ystar (X s) (Y s))
      le_rfl ?_ ?_ ?_ t ⟨ht.1, le_rfl⟩
    · intro s hs
      exact (hderiv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).2.continuousAt.continuousWithinAt
    · intro s hs
      exact (hderiv s ⟨hs.1, lt_trans hs.2 ht.2⟩).2.hasDerivWithinAt
    · intro s hs hYs_eq
      have hs_ico : s ∈ Set.Ico 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
      rw [hYs_eq, feedbackPredatorRhs_def, predatorRhs_def]
      have hXA : 0 < X s + A := add_pos (hpos s hs_ico).1 hA
      have hdiv : E / (X s + A) ≤ E / A :=
        div_le_div_of_nonneg_left hE.le hA (by linarith [(hpos s hs_ico).1])
      have hquad : (D - E / A) * (Y 0) ^ 2 ≤ (D - E / (X s + A)) * (Y 0) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hδY0 : 0 < δ * (Y 0) ^ 2 := mul_pos hδ (sq_pos_of_pos hY0)
      linarith
  refine riccati_supercritical_bound hδ hT
    (fun t ht ↦ (hpos t ht).2) (fun t ht ↦ (hderiv t ht).2.hasDerivWithinAt) ?_
  intro t ht
  rw [feedbackPredatorRhs_def, predatorRhs_def]
  have hXA : 0 < X t + A := add_pos (hpos t ht).1 hA
  have hdiv : E / (X t + A) ≤ E / A :=
    div_le_div_of_nonneg_left hE.le hA (by linarith [(hpos t ht).1])
  have hquad : (D - E / A) * (Y t) ^ 2 ≤ (D - E / (X t + A)) * (Y t) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hYt_ge : Y 0 ≤ Y t := hY_ge_Y0 t ht
  have hsum : 0 ≤ Y t + Y 0 := by linarith
  have hdiff_id : (D - E / A - δ) * (Y t) ^ 2 - u * (Y t - Ystar) =
      ((D - E / A - δ) * (Y 0) ^ 2 - u * (Y 0 - Ystar)) +
        (Y t - Y 0) * ((D - E / A - δ) * (Y t + Y 0) - u) := by
    ring
  have hstep : 0 ≤ (Y t - Y 0) * ((D - E / A - δ) * (Y t + Y 0) - u) :=
    mul_nonneg (sub_nonneg.mpr hYt_ge) (by nlinarith [hcδ.le, hsum])
  linarith [hdiff_id]

/-- Subcritical non-blow-up for the non-delayed linear feedback control system `\eqref{f1model}`:
when `D < E / A` and `0 ≤ u, Xstar, Ystar`, no positive feedback solution can blow up in finite
time. -/
theorem feedback_no_blowup_of_lt_ratio {M C D E A p u Xstar Ystar T : ℝ} {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hXstar : 0 ≤ Xstar) (hYstar : 0 ≤ Ystar) (hratio : D < E / A)
    (hsol : IsFeedbackSolution M C D E A p u Xstar Ystar T X Y) :
    ¬ BlowsUpAt Y T := by
  intro ⟨hT, hYblow⟩
  obtain ⟨hpos, hderiv⟩ := hsol
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T,
      feedbackPreyRhs M C p u Xstar (X t) (Y t) ≤ X t + u * Xstar := by
    intro t ht
    rw [feedbackPreyRhs_def, preyRhs_def]
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have hden : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
    have hterm : 0 < M * X t * Y t / (X t ^ p + C) :=
      div_pos (mul_pos (mul_pos hM hXt) hYt) hden
    have huX : 0 ≤ u * X t := mul_nonneg hu hXt.le
    nlinarith [sq_nonneg (X t)]
  let Xmax := (X 0 + u * Xstar) * Real.exp T
  have hXbdd : ∀ t ∈ Set.Ico 0 T, X t ≤ Xmax :=
    prey_feedback_exp_upper_bound hT (mul_nonneg hu hXstar) (fun t ht ↦ (hpos t ht).1)
      (fun t ht ↦ (hderiv t ht).1.hasDerivWithinAt) hX_upper1
  let Kden := Xmax ^ p + C
  have hXmax_pos : 0 < Xmax :=
    mul_pos (by linarith [(hpos 0 ⟨le_rfl, hT⟩).1, mul_nonneg hu hXstar]) (Real.exp_pos T)
  have hKden_pos : 0 < Kden := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXmax_pos.le p) hC
  refine subcritical_feedback_no_blowup_aux hD hE hA (div_pos hM hKden_pos)
    hu hXstar hYstar hratio hpos
    (fun t ht ↦ (hderiv t ht).1.hasDerivWithinAt)
    (fun t ht ↦ (hderiv t ht).2.hasDerivWithinAt)
    ?_ (fun t ht ↦ by rw [feedbackPredatorRhs_def, predatorRhs_def]) ⟨hT, hYblow⟩
  intro t ht
  rw [feedbackPreyRhs_def, preyRhs_def]
  have hXt := (hpos t ht).1
  have hYt := (hpos t ht).2
  have hden_le : X t ^ p + C ≤ Kden :=
    add_le_add (Real.rpow_le_rpow hXt.le (hXbdd t ht) hp) le_rfl
  have hden_pos : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
  have hnum_nonneg : 0 ≤ M * X t * Y t := mul_nonneg (mul_nonneg hM.le hXt.le) hYt.le
  have hfrac : (M / Kden) * X t * Y t ≤ M * X t * Y t / (X t ^ p + C) := by
    calc (M / Kden) * X t * Y t = M * X t * Y t / Kden := by ring
      _ ≤ M * X t * Y t / (X t ^ p + C) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  nlinarith [sq_nonneg (X t)]

/-- Subcritical non-blow-up for the delayed linear feedback control system `\eqref{f1model}`:
when `D < E / A` and `0 ≤ u, τ, Xstar, Ystar`, no positive delayed feedback solution can blow up in
finite time. -/
theorem delayed_feedback_no_blowup_of_lt_ratio {M C D E A p u τ Xstar Ystar T : ℝ}
    {X Y : ℝ → ℝ}
    (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hA : 0 < A) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hτ : 0 ≤ τ) (hXstar : 0 ≤ Xstar) (hYstar : 0 ≤ Ystar) (hratio : D < E / A)
    (hsol : IsDelayedFeedbackSolution M C D E A p u τ Xstar Ystar T X Y) :
    ¬ BlowsUpAt Y T := by
  intro ⟨hT, hYblow⟩
  obtain ⟨_, _, hhist, hpos, hderiv⟩ := hsol
  have hX_upper1 : ∀ t ∈ Set.Ico 0 T,
      X t * (1 - X (t - τ)) - M * X t * Y t / (X t ^ p + C) - u * (X t - Xstar) ≤
        X t + u * Xstar := by
    intro t ht
    have hXt := (hpos t ht).1
    have hYt := (hpos t ht).2
    have hXdel : 0 < X (t - τ) := by
      by_cases hle : t - τ ≤ 0
      · exact (hhist (t - τ) ⟨by linarith [ht.1], hle⟩).1
      · push Not at hle
        exact (hpos (t - τ) ⟨hle.le, by linarith [ht.2, hτ]⟩).1
    have hden : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
    have hterm : 0 < M * X t * Y t / (X t ^ p + C) :=
      div_pos (mul_pos (mul_pos hM hXt) hYt) hden
    have huX : 0 ≤ u * X t := mul_nonneg hu hXt.le
    nlinarith
  let Xmax := (X 0 + u * Xstar) * Real.exp T
  have hXbdd : ∀ t ∈ Set.Ico 0 T, X t ≤ Xmax :=
    prey_feedback_exp_upper_bound hT (mul_nonneg hu hXstar) (fun t ht ↦ (hpos t ht).1)
      (fun t ht ↦ (hderiv t ht).1) hX_upper1
  let Kden := Xmax ^ p + C
  have hXmax_pos : 0 < Xmax :=
    mul_pos (by linarith [(hpos 0 ⟨le_rfl, hT⟩).1, mul_nonneg hu hXstar]) (Real.exp_pos T)
  have hKden_pos : 0 < Kden := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXmax_pos.le p) hC
  refine subcritical_feedback_no_blowup_aux hD hE hA (div_pos hM hKden_pos)
    hu hXstar hYstar hratio hpos
    (fun t ht ↦ (hderiv t ht).1)
    (fun t ht ↦ (hderiv t ht).2)
    ?_ (fun t ht ↦ by rw [feedbackPredatorRhs_def, predatorRhs_def]) ⟨hT, hYblow⟩
  intro t ht
  have hXt := (hpos t ht).1
  have hYt := (hpos t ht).2
  have hXdel : 0 < X (t - τ) := by
    by_cases hle : t - τ ≤ 0
    · exact (hhist (t - τ) ⟨by linarith [ht.1], hle⟩).1
    · push Not at hle
      exact (hpos (t - τ) ⟨hle.le, by linarith [ht.2, hτ]⟩).1
  have hden_le : X t ^ p + C ≤ Kden :=
    add_le_add (Real.rpow_le_rpow hXt.le (hXbdd t ht) hp) le_rfl
  have hden_pos : 0 < X t ^ p + C := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hXt.le p) hC
  have hnum_nonneg : 0 ≤ M * X t * Y t := mul_nonneg (mul_nonneg hM.le hXt.le) hYt.le
  have hfrac : (M / Kden) * X t * Y t ≤ M * X t * Y t / (X t ^ p + C) := by
    calc (M / Kden) * X t * Y t = M * X t * Y t / Kden := by ring
      _ ≤ M * X t * Y t / (X t ^ p + C) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  nlinarith

/-- Exact parameter verification for the non-delayed linear feedback control parameters
`M = 1.2, p = 2, C = 0.3, D = 0.4, E = 0.2, A = 0.2, u = 0.02`: the interior equilibrium
`(X*, Y*)` lies in the positive quadrant and satisfies both Routh–Hurwitz stability
inequalities. -/
theorem remark_feed1_params_satisfy_45 :
    let M : ℝ := 1.2
    let p : ℝ := 2
    let C : ℝ := 0.3
    let D : ℝ := 0.4
    let E : ℝ := 0.2
    let A : ℝ := 0.2
    let u : ℝ := 0.02
    let Xstar := (interiorEq 1 1 M C D E A p).1
    let Ystar := (interiorEq 1 1 M C D E A p).2
    let A11 := M * p * Ystar * Xstar ^ p / (Xstar ^ p + C) ^ 2
    let A12 := M * Xstar / (Xstar ^ p + C)
    let A21 := D ^ 2 * Ystar ^ 2 / E
    0 < Xstar ∧ 0 < Ystar ∧
      u > (1 / 2) * (A11 - Xstar) ∧
      0 < u ^ 2 - (A11 - Xstar) * u + A12 * A21 := by
  dsimp only
  rw [interiorEq_fst, interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def]
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Counterexample to the finite-time blow-up claim in `Remark 6` (`\label{rem:feed1}`,
`sn-article.tex`, lines 541–545): for `M = 1.2, p = 2, C = 0.3, D = 0.4, E = 0.2, A = 0.2`,
`u = 0.02`, we have `D = 0.4 < 1 = E / A`, so no positive trajectory of the non-delayed feedback
system blows up in finite time. -/
theorem remark_feed1_no_blowup {T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsFeedbackSolution 1.2 0.3 0.4 0.2 0.2 2 0.02
      (interiorEq 1 1 1.2 0.3 0.4 0.2 0.2 2).1
      (interiorEq 1 1 1.2 0.3 0.4 0.2 0.2 2).2 T X Y) :
    ¬ BlowsUpAt Y T := by
  refine feedback_no_blowup_of_lt_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) hsol
  · rw [interiorEq_fst, interiorPreyEq_def]
    norm_num
  · rw [interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def]
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-- Existence of a positive characteristic frequency `ω > 0` satisfying both the equality and
strict inequality conditions of `\eqref{48}` for the delayed linear feedback parameters
`M = 1.2, C = 0.3, D = 0.4, E = 0.2, A = 0.2, p = 2, u = 0.06, τ = 2`. -/
theorem remark_feed2_params_satisfy_48 :
    ∃ ω : ℝ, 0 < ω ∧ feedbackDelayCharEq 1.2 0.3 0.4 0.2 0.2 2 0.06 2 ω := by
  let f₁ : ℝ → ℝ := fun ω ↦
    14583 / 650000 + (9 / 500) * Real.cos (ω * 2) - ω ^ 2 + (3 / 10) * ω * Real.sin (ω * 2)
  let f₂ : ℝ → ℝ := fun ω ↦
    -(66 / 325) * ω + (3 / 10) * ω * Real.cos (ω * 2) - (9 / 500) * Real.sin (ω * 2)
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₁_29 : 0 < f₁ (29 / 100) := by
    dsimp [f₁]
    have hcos : 1 - ((29 / 100 : ℝ) * 2) ^ 2 / 2 ≤ Real.cos ((29 / 100 : ℝ) * 2) :=
      Real.one_sub_sq_div_two_le_cos
    have hsin : (29 / 100 : ℝ) * 2 - ((29 / 100 : ℝ) * 2) ^ 3 / 6 <
        Real.sin ((29 / 100 : ℝ) * 2) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  have hf₁_30 : f₁ (3 / 10) < 0 := by
    dsimp [f₁]
    have hsin3_lb : (3 / 10 : ℝ) - (3 / 10) ^ 3 / 6 < Real.sin (3 / 10) :=
      Real.sin_gt_sub_cube (by norm_num)
    have hsin3_ub : Real.sin (3 / 10) < 3 / 10 := Real.sin_lt (by norm_num)
    have hcos6_ub : Real.cos ((3 / 10 : ℝ) * 2) ≤
      1 - 2 * ((3 / 10 : ℝ) - (3 / 10) ^ 3 / 6) ^ 2 := by
      have hsq : ((3 / 10 : ℝ) - (3 / 10) ^ 3 / 6) ^ 2 ≤ Real.sin (3 / 10) ^ 2 := by
        nlinarith [hsin3_lb]
      have hid : Real.cos ((3 / 10 : ℝ) * 2) = 1 - 2 * Real.sin (3 / 10) ^ 2 := by
        have h := Real.sin_sq_eq_half_sub (3 / 10 : ℝ)
        rw [show (2 : ℝ) * (3 / 10) = (3 / 10 : ℝ) * 2 by ring] at h
        linarith
      linarith
    have hsin15_lb : (3 / 20 : ℝ) - (3 / 20) ^ 3 / 6 < Real.sin (3 / 20) :=
      Real.sin_gt_sub_cube (by norm_num)
    have hcos3_ub : Real.cos (3 / 10) ≤ 1 - 2 * ((3 / 20 : ℝ) - (3 / 20) ^ 3 / 6) ^ 2 := by
      have hsq : ((3 / 20 : ℝ) - (3 / 20) ^ 3 / 6) ^ 2 ≤ Real.sin (3 / 20) ^ 2 := by
        nlinarith [hsin15_lb]
      have hid : Real.cos (3 / 10) = 1 - 2 * Real.sin (3 / 20) ^ 2 := by
        have h := Real.sin_sq_eq_half_sub (3 / 20 : ℝ)
        rw [show (2 : ℝ) * (3 / 20) = (3 / 10 : ℝ) by ring] at h
        linarith
      linarith
    have hsin6_ub : Real.sin ((3 / 10 : ℝ) * 2) ≤
        2 * (3 / 10) * (1 - 2 * ((3 / 20 : ℝ) - (3 / 20) ^ 3 / 6) ^ 2) := by
      rw [show (3 / 10 : ℝ) * 2 = 2 * (3 / 10) by ring, Real.sin_two_mul]
      have hsin3_pos : 0 ≤ Real.sin (3 / 10) := by linarith
      nlinarith
    linarith
  obtain ⟨ω, hω_mem, hω_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (29 / 100 : ℝ) ≤ 3 / 10) hf₁_cont.continuousOn
      ⟨hf₁_30, hf₁_29⟩
  have hf₂_pos : 0 < f₂ ω := by
    dsimp [f₂]
    have h2ω_pos : 0 < ω * 2 := by linarith [hω_mem.1]
    have hsin_ub : Real.sin (ω * 2) < ω * 2 := Real.sin_lt h2ω_pos
    have hcos_lb : 1 - (ω * 2) ^ 2 / 2 ≤ Real.cos (ω * 2) :=
      Real.one_sub_sq_div_two_le_cos
    have hcos_lb' : 1 - (3 / 5 : ℝ) ^ 2 / 2 ≤ Real.cos (ω * 2) := by
      nlinarith [hω_mem.1, hω_mem.2, hcos_lb]
    have hprod : (3 / 10 : ℝ) * ω * (1 - (3 / 5 : ℝ) ^ 2 / 2) ≤
        (3 / 10 : ℝ) * ω * Real.cos (ω * 2) :=
      mul_le_mul_of_nonneg_left hcos_lb' (by linarith [hω_mem.1])
    linarith [hω_mem.1, hω_mem.2, hsin_ub, hprod]
  refine ⟨ω, by linarith [hω_mem.1], ?_⟩
  rw [feedbackDelayCharEq_def]
  dsimp only
  have hrpow2 : ((0.2 / 0.4 - 0.2 : ℝ) ^ (2 : ℝ)) = (0.2 / 0.4 - 0.2 : ℝ) ^ (2 : ℕ) :=
    Real.rpow_two _
  rw [hrpow2]
  dsimp [f₁, f₂] at hω_eq hf₂_pos
  constructor <;> (norm_num; linarith)

/-- Existence of a positive characteristic frequency `ω > 0` solving the real-part transcendental
equation for the delayed linear feedback parameters
`M = 1.2, p = 2, C = 0.3, D = 0.4, E = 0.2, A = 0.2, τ = 2, u = 0.06`. -/
theorem remark_feed2_params_satisfy_48_real :
    let M : ℝ := 1.2
    let p : ℝ := 2
    let C : ℝ := 0.3
    let D : ℝ := 0.4
    let E : ℝ := 0.2
    let A : ℝ := 0.2
    let τ : ℝ := 2
    let u : ℝ := 0.06
    let Xstar := E / D - A
    let Ystar := (1 - Xstar) * (Xstar ^ p + C) / M
    let A11 := M * p * Ystar * Xstar ^ p / (Xstar ^ p + C) ^ 2
    let A12 := M * Xstar / (Xstar ^ p + C)
    let A21 := D ^ 2 * Ystar ^ 2 / E
    ∃ ω : ℝ, 0 < ω ∧
      u ^ 2 - A11 * u + A12 * A21 + Xstar * u * Real.cos (ω * τ) - ω ^ 2 +
        Xstar * ω * Real.sin (ω * τ) = 0 := by
  obtain ⟨ω, hω_pos, hω_eq, _⟩ := remark_feed2_params_satisfy_48
  exact ⟨ω, hω_pos, hω_eq⟩

/-- Counterexample to the finite-time blow-up claim in `Remark 7` (`\label{rem:feed2}`,
`sn-article.tex`, lines 556–560): for `M = 1.2, p = 2, C = 0.3, D = 0.4, E = 0.2, A = 0.2, τ = 2`,
`u = 0.06`, we have `D = 0.4 < 1 = E / A`, so no positive trajectory of the delayed feedback system
blows up in finite time. -/
theorem remark_feed2_no_blowup {T : ℝ} {X Y : ℝ → ℝ}
    (hsol : IsDelayedFeedbackSolution 1.2 0.3 0.4 0.2 0.2 2 0.06 2
      (interiorEq 1 1 1.2 0.3 0.4 0.2 0.2 2).1
      (interiorEq 1 1 1.2 0.3 0.4 0.2 0.2 2).2 T X Y) :
    ¬ BlowsUpAt Y T := by
  refine delayed_feedback_no_blowup_of_lt_ratio (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num) hsol
  · rw [interiorEq_fst, interiorPreyEq_def]
    norm_num
  · rw [interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def]
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

end

end Papers.arxiv_2306_13666

