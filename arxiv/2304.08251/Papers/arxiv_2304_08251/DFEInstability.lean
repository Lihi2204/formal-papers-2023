module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.StabilityEndemic
public import Papers.arxiv_2304_08251.OptimalControlExistence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Nonlinear Lyapunov Instability of the Disease-Free Equilibrium When $R_0 > 1$

This module strengthens the linearized spectral instability of the disease-free equilibrium
$E_0 = (Q_0 / \mu, 0, 0, 0)$ in `StabilityEndemic.lean` to full nonlinear Lyapunov instability
and failure of local asymptotic stability whenever $R_0 > 1$, completing Theorem 5 Part 1 of
`arXiv:2304.08251v1` (*Stability analysis and optimal control of an HIV/AIDS epidemic model* by
Nouar Chorfi, Salem Abdelmalek, and Samir Bendoukha).

## Proof overview

1. From `exists_pos_eigenvalue_reducedJacobianDFE_of_R0_gt_one`, the reduced $3 \times 3$ DFE
   Jacobian admits a strictly positive real eigenvalue $r > 0$.
2. We construct an explicit nonnegative left eigenvector $(1, w_2, w_3)$ of $J_{\mathrm{red}}(E_0)$
   for the eigenvalue $r$, and define the linear functional $V(x) = x_1 + w_2 x_2 + w_3 x_3$.
3. Along the full nonlinear vector field `hivVectorField`, on a sufficiently small neighborhood of
   $E_0$ in the nonnegative orthant, the directional derivative satisfies
   $\dot{V}(x) \ge (r / 2) V(x)$.
4. Using `existsUnique_controlled_trajectory` with constant control $(u_1, 1, 1)$, every small
   perturbation $E_0 + \eta e_1$ yields a classical $C^1$ local forward ODE solution on $[0, T]$
   for arbitrarily large $T > 0$, on which `TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`
   forces exponential growth $V(x(T)) \ge \eta e^{(r / 2) T}$, contradicting Lyapunov stability.

## Main declarations

* `Papers.arxiv_2304_08251.dfe_not_isLyapunovStable_of_R0_gt_one`
* `Papers.arxiv_2304_08251.dfe_not_isLocallyAsymptoticallyStable_of_R0_gt_one`

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 5.2, Theorem 5 Part 1 (`\label{theo 5}`, L554–562):
    `dfe_not_isLyapunovStable_of_R0_gt_one`,
    `dfe_not_isLocallyAsymptoticallyStable_of_R0_gt_one`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2304_08251

/-! ### Private Coordinate, Continuity, and Local Forward Solution Helpers -/

private noncomputable def dfeCoordCLM (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma dfeCoordCLM_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    dfeCoordCLM i x = x i := rfl

private lemma abs_coord_sub_le_norm (x y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma norm_hivState_e1 : ‖hivState 0 1 0 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, hivState_apply_zero, hivState_apply_one,
    hivState_apply_two, hivState_apply_three]

private lemma constControl_mem_admissibleControlSet {u₁ T : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) :
    (fun _ : ℝ ↦ controlVec u₁ 1 1) ∈ admissibleControlSet T := by
  rw [mem_admissibleControlSet_iff]
  refine ⟨aestronglyMeasurable_const, fun _ _ i ↦ ?_⟩
  fin_cases i
  · simpa [controlVec_apply_zero] using hu₁
  · simp [controlVec_apply_one]
  · simp [controlVec_apply_two]

private lemma controlledHivField_constControl (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x (controlVec u₁ 1 1) =
      hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x := by
  ext i
  fin_cases i <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      controlledHivField_apply_zero, controlledHivField_apply_one,
      controlledHivField_apply_two, controlledHivField_apply_three,
      hivVectorField_apply_zero, hivVectorField_apply_one,
      hivVectorField_apply_two, hivVectorField_apply_three,
      controlVec_apply_zero, controlVec_apply_one, controlVec_apply_two]

private lemma continuousOn_hivVectorField_comp
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) {s : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx : ContinuousOn x s)
    (hN : ∀ t ∈ s, totalPop (x t) ≠ 0) :
    ContinuousOn (fun t ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) s := by
  have hc : ∀ i : Fin 4, ContinuousOn (fun t ↦ x t i) s := fun i ↦
    (dfeCoordCLM i).continuous.comp_continuousOn hx
  have hpop : ContinuousOn (fun t ↦ totalPop (x t)) s := by
    have heq : (fun t ↦ totalPop (x t)) = fun t ↦ x t 0 + x t 1 + x t 2 + x t 3 := by
      ext t; exact totalPop_apply (x t)
    rw [heq]
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have hβm : ContinuousOn (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x t)) s := by
    have heq : (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x t)) =
        fun t ↦ (1 - u₁) * (β₁ * c₁ * x t 1 + β₂ * c₂ * x t 2 + β₃ * c₃ * x t 3) /
          totalPop (x t) := by
      ext t; exact infectionForce_apply β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x t)
    rw [heq]
    refine ContinuousOn.div ?_ hpop hN
    exact continuousOn_const.mul
      (((continuousOn_const.mul (hc 1)).add (continuousOn_const.mul (hc 2))).add
        (continuousOn_const.mul (hc 3)))
  have hpi : ContinuousOn
      (fun t i ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) i) s := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · change ContinuousOn
        (fun t ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 0) s
      simp_rw [hivVectorField_apply_zero]
      exact (continuousOn_const.sub (hβm.mul (hc 0))).sub (continuousOn_const.mul (hc 0))
    · change ContinuousOn
        (fun t ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 1) s
      simp_rw [hivVectorField_apply_one]
      exact (hβm.mul (hc 0)).sub (continuousOn_const.mul (hc 1))
    · change ContinuousOn
        (fun t ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 2) s
      simp_rw [hivVectorField_apply_two]
      exact (continuousOn_const.mul (hc 1)).sub (continuousOn_const.mul (hc 2))
    · change ContinuousOn
        (fun t ↦ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 3) s
      simp_rw [hivVectorField_apply_three]
      exact (((continuousOn_const.mul (hc 1)).add (continuousOn_const.mul (hc 2))).add
        (continuousOn_const.mul (hc 2))).sub (continuousOn_const.mul (hc 3))
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn hpi

private lemma exists_classical_forwardSol_hivVectorField
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop y₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      ContinuousOn x (Icc 0 T) ∧
      x 0 = y₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) ∧
      ODE.IsLocalForwardODESol
        (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) univ y₀ T x := by
  let f := hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁
  obtain ⟨x, hx_ac, hx_init, hx_strip, hx_eq, -, -⟩ := existsUnique_controlled_trajectory
    hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT hy₀ hN₀
    (constControl_mem_admissibleControlSet (T := T) hu₁)
  have hNmin_pos : 0 < min (totalPop y₀) (Q₀ / (μ + α)) :=
    lt_min hN₀ (div_pos hQ₀ (by linarith))
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hx_ac.continuousOn
  have hx_pos : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t) := by
    intro t ht
    have hs := mem_invariantPopStrip_iff.mp (hx_strip t ht)
    exact ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (hs.1 i).1, lt_of_lt_of_le hNmin_pos hs.2.1⟩
  have hx_intEq : ∀ t ∈ Icc 0 T, x t = y₀ + ∫ s in (0 : ℝ)..t, f (x s) := by
    intro t ht
    simpa only [f, controlledHivField_constControl] using hx_eq t ht
  have hf_cont : ContinuousOn (fun s ↦ f (x s)) (Icc 0 T) :=
    continuousOn_hivVectorField_comp Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hx_cont
      fun t ht ↦ (hx_pos t ht).2.ne'
  have hf_int : IntervalIntegrable (fun s ↦ f (x s)) volume 0 T :=
    hf_cont.intervalIntegrable_of_Icc hT
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t := by
    intro t ht
    have hft_int : IntervalIntegrable (fun s ↦ f (x s)) volume 0 t :=
      hf_int.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hT] using ht))
    have hsm : StronglyMeasurableAtFilter (fun s ↦ f (x s)) (𝓝[Icc 0 T] t) volume :=
      hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hprim := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
      hft_int hsm (hf_cont t ht)).const_add y₀
    exact hprim.congr (fun s hs ↦ hx_intEq s hs) (hx_intEq t ht)
  exact ⟨x, hx_cont, hx_init, hx_pos,
    ODE.isLocalForwardODESol_iff.mpr ⟨hT, hx_init, fun _ _ ↦ trivial, hderiv⟩⟩

/-! ### Private Left-Eigenvector Growth Estimate Near $E_0$ -/

private lemma leftEigenvector_first_coord_eq_zero
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ r : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hr : 0 < r)
    (heval : (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly.eval r = 0) :
    let B := θ + δ + μ
    let C := δ + μ + π
    let D := δ + π
    let E := α + μ
    let Λ₁ := (1 - u₁) * β₁ * c₁
    let Λ₂ := (1 - u₁) * β₂ * c₂
    let Λ₃ := (1 - u₁) * β₃ * c₃
    let w₃ := Λ₃ / (E + r)
    let w₂ := (Λ₂ + w₃ * D) / (C + r)
    (Λ₁ - B - r) + w₂ * θ + w₃ * δ = 0 := by
  intro B C D E Λ₁ Λ₂ Λ₃ w₃ w₂
  have hB : θ + δ + μ ≠ 0 := by positivity
  have hC : δ + μ + π ≠ 0 := by positivity
  have hE : α + μ ≠ 0 := by positivity
  have hCr : C + r ≠ 0 := by dsimp only [C]; positivity
  have hEr : E + r ≠ 0 := by dsimp only [E]; positivity
  have hpoly := reducedJacobianDFE_charpoly_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB hC hE
  have hroot : r ^ 3 + dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ * r ^ 2 +
      dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ * r +
      dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ = 0 := by
    simpa [hpoly] using heval
  have hmul : (C + r) * (E + r) * ((Λ₁ - B - r) + w₂ * θ + w₃ * δ) =
      -(r ^ 3 + dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ * r ^ 2 +
        dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ * r +
        dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
    dsimp only [B, C, D, E, Λ₁, Λ₂, Λ₃, w₂, w₃]
    simp only [dfeCharCoeffA1_def, dfeCharCoeffA2_def, dfeCharCoeffA3_def,
      basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def,
      reprodZeta3_def, reprodZeta4_def]
    field_simp [hB, hC, hE, hCr, hEr]
    ring
  rw [hroot, neg_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hCr hEr)

private lemma hivVectorField_leftEigenvector_identity
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ r w₂ w₃ : ℝ}
    (hw₃ : (1 - u₁) * β₃ * c₃ - w₃ * (α + μ + r) = 0)
    (hw₂ : (1 - u₁) * β₂ * c₂ - w₂ * (δ + μ + π + r) + w₃ * (δ + π) = 0)
    (hw₁ : (1 - u₁) * β₁ * c₁ - (θ + δ + μ) - r + w₂ * θ + w₃ * δ = 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 1 +
        w₂ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 2 +
        w₃ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 3 =
      r * (x 1 + w₂ * x 2 + w₃ * x 3) -
        (1 - x 0 / totalPop x) *
          ((1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 +
            (1 - u₁) * β₃ * c₃ * x 3) := by
  simp only [hivVectorField_apply_one, hivVectorField_apply_two, hivVectorField_apply_three,
    infectionForce_apply]
  have h1 : (1 - u₁) * (β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) / totalPop x * x 0 =
      ((1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 + (1 - u₁) * β₃ * c₃ * x 3) -
        (1 - x 0 / totalPop x) *
          ((1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 +
            (1 - u₁) * β₃ * c₃ * x 3) := by
    field_simp [hN]
    ring
  rw [h1]
  linear_combination x 1 * hw₁ + x 2 * hw₂ + x 3 * hw₃

private lemma leftEigenvector_growth_near_dfe
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ r w₂ w₃ K ε₀ : ℝ}
    (hQ₀ : 0 < Q₀) (hμ : 0 < μ) (hr : 0 < r) (hK : 0 < K)
    (hΛ₁ : 0 ≤ (1 - u₁) * β₁ * c₁) (hΛ₂ : 0 ≤ (1 - u₁) * β₂ * c₂)
    (hΛ₃ : 0 ≤ (1 - u₁) * β₃ * c₃)
    (hΛ₁_le : (1 - u₁) * β₁ * c₁ ≤ K)
    (hΛ₂_le : (1 - u₁) * β₂ * c₂ ≤ K * w₂)
    (hΛ₃_le : (1 - u₁) * β₃ * c₃ ≤ K * w₃)
    (hw₃ : (1 - u₁) * β₃ * c₃ - w₃ * (α + μ + r) = 0)
    (hw₂ : (1 - u₁) * β₂ * c₂ - w₂ * (δ + μ + π + r) + w₃ * (δ + π) = 0)
    (hw₁ : (1 - u₁) * β₁ * c₁ - (θ + δ + μ) - r + w₂ * θ + w₃ * δ = 0)
    (hε₀_pos : 0 < ε₀) (hε₀_le1 : ε₀ ≤ Q₀ / (4 * μ)) (hε₀_le2 : ε₀ ≤ r * Q₀ / (24 * μ * K))
    {x : EuclideanSpace ℝ (Fin 4)}
    (hx_nn : x ∈ ODE.nonnegOrthant (Fin 4)) (hx_pop : 0 < totalPop x)
    (hx_ball : ‖x - diseaseFreeEq Q₀ μ‖ < ε₀) :
    (r / 2) * (x 1 + w₂ * x 2 + w₃ * x 3) ≤
      hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 1 +
        w₂ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 2 +
        w₃ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 3 := by
  have hnn : ∀ i : Fin 4, 0 ≤ x i := ODE.mem_nonnegOrthant_iff.mp hx_nn
  have h0 : |x 0 - Q₀ / μ| < ε₀ := by
    simpa [diseaseFreeEq_apply_zero] using
      lt_of_le_of_lt (abs_coord_sub_le_norm x (diseaseFreeEq Q₀ μ) 0) hx_ball
  have h1 : x 1 < ε₀ := by
    have := lt_of_le_of_lt (abs_coord_sub_le_norm x (diseaseFreeEq Q₀ μ) 1) hx_ball
    simpa [diseaseFreeEq_apply_one, abs_of_nonneg (hnn 1)] using this
  have h2 : x 2 < ε₀ := by
    have := lt_of_le_of_lt (abs_coord_sub_le_norm x (diseaseFreeEq Q₀ μ) 2) hx_ball
    simpa [diseaseFreeEq_apply_two, abs_of_nonneg (hnn 2)] using this
  have h3 : x 3 < ε₀ := by
    have := lt_of_le_of_lt (abs_coord_sub_le_norm x (diseaseFreeEq Q₀ μ) 3) hx_ball
    simpa [diseaseFreeEq_apply_three, abs_of_nonneg (hnn 3)] using this
  have hx0_lb : Q₀ / (2 * μ) < totalPop x := by
    have hx0_gt : Q₀ / μ - ε₀ < x 0 := by linarith [(abs_lt.mp h0).1]
    have hpop_ge : x 0 ≤ totalPop x := by
      rw [totalPop_apply]; linarith [hnn 1, hnn 2, hnn 3]
    have hq : Q₀ / (2 * μ) + Q₀ / (4 * μ) < Q₀ / μ := by
      have hpos : 0 < Q₀ / (4 * μ) := by positivity
      have heq : Q₀ / (2 * μ) + Q₀ / (4 * μ) + Q₀ / (4 * μ) = Q₀ / μ := by
        field_simp [hμ.ne']; ring
      linarith
    linarith
  have hfrac_eq : 1 - x 0 / totalPop x = (x 1 + x 2 + x 3) / totalPop x := by
    field_simp [hx_pop.ne']
    rw [totalPop_apply]
    ring
  have hfrac_le : 1 - x 0 / totalPop x ≤ r / (2 * K) := by
    rw [hfrac_eq]
    have hstep1 : (x 1 + x 2 + x 3) / totalPop x ≤ (3 * ε₀) / (Q₀ / (2 * μ)) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hx0_lb.le
    have hstep2 : (3 * ε₀) / (Q₀ / (2 * μ)) = 6 * μ * ε₀ / Q₀ := by
      field_simp [hQ₀.ne', hμ.ne']; ring
    have hstep3 : 6 * μ * ε₀ / Q₀ ≤ r / (4 * K) := by
      have hmul : 6 * μ * ε₀ ≤ 6 * μ * (r * Q₀ / (24 * μ * K)) :=
        mul_le_mul_of_nonneg_left hε₀_le2 (by positivity)
      have hcalc : 6 * μ * (r * Q₀ / (24 * μ * K)) / Q₀ = r / (4 * K) := by
        field_simp [hQ₀.ne', hμ.ne', hK.ne']; ring
      exact (div_le_div_of_nonneg_right hmul hQ₀.le).trans_eq hcalc
    have hstep4 : r / (4 * K) ≤ r / (2 * K) := by
      have hdiff : r / (2 * K) - r / (4 * K) = r / (4 * K) := by field_simp [hK.ne']; ring
      have hpos : 0 < r / (4 * K) := by positivity
      linarith
    linarith
  have hlin_nn : 0 ≤ (1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 +
      (1 - u₁) * β₃ * c₃ * x 3 :=
    add_nonneg (add_nonneg (mul_nonneg hΛ₁ (hnn 1)) (mul_nonneg hΛ₂ (hnn 2)))
      (mul_nonneg hΛ₃ (hnn 3))
  have hlin_le : (1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 +
      (1 - u₁) * β₃ * c₃ * x 3 ≤ K * (x 1 + w₂ * x 2 + w₃ * x 3) := by
    have hm1 := mul_le_mul_of_nonneg_right hΛ₁_le (hnn 1)
    have hm2 := mul_le_mul_of_nonneg_right hΛ₂_le (hnn 2)
    have hm3 := mul_le_mul_of_nonneg_right hΛ₃_le (hnn 3)
    linarith
  have hprod_le : (1 - x 0 / totalPop x) *
      ((1 - u₁) * β₁ * c₁ * x 1 + (1 - u₁) * β₂ * c₂ * x 2 +
        (1 - u₁) * β₃ * c₃ * x 3) ≤ (r / 2) * (x 1 + w₂ * x 2 + w₃ * x 3) := by
    have hm := mul_le_mul hfrac_le hlin_le hlin_nn (by positivity)
    have hsimp : r / (2 * K) * (K * (x 1 + w₂ * x 2 + w₃ * x 3)) =
        (r / 2) * (x 1 + w₂ * x 2 + w₃ * x 3) := by
      field_simp [hK.ne']
    linarith
  have hid := hivVectorField_leftEigenvector_identity (Q₀ := Q₀) hw₃ hw₂ hw₁ hx_pop.ne'
  linarith

/-! ### Theorem 5 Part 1: Nonlinear Instability of $E_0$ When $R_0 > 1$ -/

/-- **Theorem 5 Part 1 (nonlinear Lyapunov instability of the DFE)**: For the HIV/AIDS system,
whenever $R_0 > 1$, the disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ is not Lyapunov
stable. -/
theorem dfe_not_isLyapunovStable_of_R0_gt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ¬ ODE.IsLyapunovStable
        (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) (diseaseFreeEq Q₀ μ) := by
  intro hstab
  obtain ⟨r, hr_pos, hr_eval⟩ :=
    exists_pos_eigenvalue_reducedJacobianDFE_of_R0_gt_one hθ hπ hδ hα hμ hR₀
  have h1u : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁.2
  let C : ℝ := δ + μ + π
  let D : ℝ := δ + π
  let E : ℝ := α + μ
  let Λ₁ : ℝ := (1 - u₁) * β₁ * c₁
  let Λ₂ : ℝ := (1 - u₁) * β₂ * c₂
  let Λ₃ : ℝ := (1 - u₁) * β₃ * c₃
  have hCr_pos : 0 < C + r := by dsimp only [C]; positivity
  have hEr_pos : 0 < E + r := by dsimp only [E]; positivity
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hΛ₁_nn : 0 ≤ Λ₁ := by dsimp only [Λ₁]; positivity
  have hΛ₂_nn : 0 ≤ Λ₂ := by dsimp only [Λ₂]; positivity
  have hΛ₃_nn : 0 ≤ Λ₃ := by dsimp only [Λ₃]; positivity
  let w₃ : ℝ := Λ₃ / (E + r)
  let w₂ : ℝ := (Λ₂ + w₃ * D) / (C + r)
  have hw₃_nn : 0 ≤ w₃ := by dsimp only [w₃]; positivity
  have hw₂_nn : 0 ≤ w₂ := by dsimp only [w₂]; positivity
  have hw₃_eq : Λ₃ - w₃ * (α + μ + r) = 0 := by
    dsimp only [w₃, E]; field_simp [hEr_pos.ne']; ring
  have hw₂_eq : Λ₂ - w₂ * (δ + μ + π + r) + w₃ * (δ + π) = 0 := by
    dsimp only [w₂, C, D]; field_simp [hCr_pos.ne']; ring
  have hw₁_eq : Λ₁ - (θ + δ + μ) - r + w₂ * θ + w₃ * δ = 0 :=
    leftEigenvector_first_coord_eq_zero hθ hπ hδ hα hμ hr_pos hr_eval
  let K : ℝ := Λ₁ + (C + r) + (E + r)
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hΛ₁_le : Λ₁ ≤ K := by dsimp only [K]; linarith
  have hΛ₂_le : Λ₂ ≤ K * w₂ := by
    have h1 : Λ₂ ≤ (C + r) * w₂ := by
      have heq : (C + r) * w₂ = Λ₂ + w₃ * D := by dsimp only [w₂]; field_simp [hCr_pos.ne']
      linarith [mul_nonneg hw₃_nn hD_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hw₂_nn)
  have hΛ₃_le : Λ₃ ≤ K * w₃ := by
    have heq : Λ₃ = (E + r) * w₃ := by dsimp only [w₃]; field_simp [hEr_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hw₃_nn
  let ε₀ : ℝ := min (Q₀ / (4 * μ)) (r * Q₀ / (24 * μ * K))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 ε₀ hε₀_pos
  let η : ℝ := min (δ₀ / 2) (ε₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (half_pos hε₀_pos)
  have hη_lt_δ₀ : η < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hη_le_half_ε₀ : η ≤ ε₀ / 2 := min_le_right _ _
  let y₀ : EuclideanSpace ℝ (Fin 4) := diseaseFreeEq Q₀ μ + η • hivState 0 1 0 0
  have hy₀_mem : y₀ ∈ ODE.nonnegOrthant (Fin 4) := by
    rw [ODE.mem_nonnegOrthant_iff]
    intro i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, y₀,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diseaseFreeEq_apply_zero, diseaseFreeEq_apply_one,
        diseaseFreeEq_apply_two, diseaseFreeEq_apply_three,
        hivState_apply_zero, hivState_apply_one, hivState_apply_two, hivState_apply_three] <;>
      positivity
  have hy₀_pop : 0 < totalPop y₀ := by
    have hsum : totalPop y₀ = Q₀ / μ + η := by simp [y₀, totalPop_apply]
    rw [hsum]; positivity
  have hy₀_dist : ‖y₀ - diseaseFreeEq Q₀ μ‖ < δ₀ := by
    have hsub : y₀ - diseaseFreeEq Q₀ μ = η • hivState 0 1 0 0 := add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, norm_hivState_e1, mul_one]
    exact hη_lt_δ₀
  let VCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    dfeCoordCLM 1 + w₂ • dfeCoordCLM 2 + w₃ • dfeCoordCLM 3
  have hVCLM : ∀ x : EuclideanSpace ℝ (Fin 4), VCLM x = x 1 + w₂ * x 2 + w₃ * x 3 := fun x ↦ by
    simp [VCLM, dfeCoordCLM_apply]
  let M : ℝ := (1 + w₂ + w₃) * ε₀ + 1
  have hM_gt : η < M := by
    have h1 : ε₀ ≤ (1 + w₂ + w₃) * ε₀ := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + w₂ + w₃ by linarith) hε₀_pos.le
    dsimp only [M]; linarith
  have hlog_pos : 0 < Real.log (M / η) := Real.log_pos ((one_lt_div hη_pos).mpr hM_gt)
  let T : ℝ := (2 / r) * Real.log (M / η) + 1
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  obtain ⟨x, hx_cont, hx_init, hx_pos, hx_sol⟩ := exists_classical_forwardSol_hivVectorField
    hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hT_pos.le hy₀_mem hy₀_pop
  have hx_stay : ∀ t ∈ Icc 0 T, ‖x t - diseaseFreeEq Q₀ μ‖ < ε₀ :=
    hball T hT_pos.le x (by rwa [hx_init]) (by rwa [hx_init])
  let g : ℝ → ℝ := fun t ↦ VCLM (x t)
  let g' : ℝ → ℝ := fun t ↦ VCLM (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t))
  have hg_cont : ContinuousOn g (Icc 0 T) := VCLM.continuous.comp_continuousOn hx_cont
  have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t := by
    intro t ht
    have hxt : HasDerivWithinAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t))
        (Icc 0 T) t :=
      (ODE.isLocalForwardODESol_iff.mp hx_sol).2.2.2 t (Ioo_subset_Icc_self ht)
    exact VCLM.hasFDerivAt.comp_hasDerivAt t (hxt.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hg_ineq : ∀ t ∈ Ioo 0 T, 0 ≤ g' t + (-(r / 2)) * g t := by
    intro t ht
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hge := leftEigenvector_growth_near_dfe hQ₀ hμ hr_pos hK_pos
      hΛ₁_nn hΛ₂_nn hΛ₃_nn hΛ₁_le hΛ₂_le hΛ₃_le hw₃_eq hw₂_eq hw₁_eq
      hε₀_pos (min_le_left _ _) (min_le_right _ _)
      (hx_pos t htIcc).1 (hx_pos t htIcc).2 (hx_stay t htIcc)
    have hgt : g t = x t 1 + w₂ * x t 2 + w₃ * x t 3 := hVCLM (x t)
    have hgt' : g' t = hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 1 +
        w₂ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 2 +
        w₃ * hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) 3 := hVCLM _
    rw [hgt, hgt']
    linarith only [hge]
  have hgrow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hT_pos.le
    hg_cont continuousOn_const intervalIntegrable_const hg_deriv hg_ineq
  have hint : -(∫ _ in (0 : ℝ)..T, -(r / 2)) = (r / 2) * T := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint] at hgrow
  have hg0 : g 0 = η := by
    simp [g, hx_init, hVCLM, y₀]
  rw [hg0] at hgrow
  have hlower : (1 + w₂ + w₃) * ε₀ < η * Real.exp ((r / 2) * T) := by
    have hexp_arg : Real.log (M / η) < (r / 2) * T := by
      have heq : (r / 2) * T = Real.log (M / η) + r / 2 := by
        dsimp only [T]; field_simp [hr_pos.ne']
      linarith only [heq, hr_pos]
    have hM_pos : 0 < M := lt_trans hη_pos hM_gt
    have hexp_gt : M / η < Real.exp ((r / 2) * T) := by
      calc M / η = Real.exp (Real.log (M / η)) := (Real.exp_log (div_pos hM_pos hη_pos)).symm
        _ < Real.exp ((r / 2) * T) := Real.exp_lt_exp.mpr hexp_arg
    have hmul : M < η * Real.exp ((r / 2) * T) := by
      have hm := mul_lt_mul_of_pos_left hexp_gt hη_pos
      rwa [mul_div_cancel₀ _ hη_pos.ne'] at hm
    dsimp only [M] at hmul
    linarith only [hmul]
  have hupper : g T < (1 + w₂ + w₃) * ε₀ := by
    have hT_mem : T ∈ Icc 0 T := ⟨hT_pos.le, le_rfl⟩
    have hT_nn : ∀ i : Fin 4, 0 ≤ x T i := ODE.mem_nonnegOrthant_iff.mp (hx_pos T hT_mem).1
    have hT_ball : ‖x T - diseaseFreeEq Q₀ μ‖ < ε₀ := hx_stay T hT_mem
    have h1 : x T 1 < ε₀ := by
      have := lt_of_le_of_lt (abs_coord_sub_le_norm (x T) (diseaseFreeEq Q₀ μ) 1) hT_ball
      simpa [diseaseFreeEq_apply_one, abs_of_nonneg (hT_nn 1)] using this
    have h2 : x T 2 < ε₀ := by
      have := lt_of_le_of_lt (abs_coord_sub_le_norm (x T) (diseaseFreeEq Q₀ μ) 2) hT_ball
      simpa [diseaseFreeEq_apply_two, abs_of_nonneg (hT_nn 2)] using this
    have h3 : x T 3 < ε₀ := by
      have := lt_of_le_of_lt (abs_coord_sub_le_norm (x T) (diseaseFreeEq Q₀ μ) 3) hT_ball
      simpa [diseaseFreeEq_apply_three, abs_of_nonneg (hT_nn 3)] using this
    have hm2 : w₂ * x T 2 ≤ w₂ * ε₀ := mul_le_mul_of_nonneg_left h2.le hw₂_nn
    have hm3 : w₃ * x T 3 ≤ w₃ * ε₀ := mul_le_mul_of_nonneg_left h3.le hw₃_nn
    have hgt : g T = x T 1 + w₂ * x T 2 + w₃ * x T 3 := hVCLM (x T)
    linarith only [hgt, h1, hm2, hm3]
  linarith only [hgrow, hlower, hupper]

/-- **Theorem 5 Part 1 (failure of local asymptotic stability of the DFE)**: For the HIV/AIDS
system, whenever $R_0 > 1$, the disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ is not
locally asymptotically stable. -/
theorem dfe_not_isLocallyAsymptoticallyStable_of_R0_gt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hR₀ : 1 < basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) :
    ¬ ODE.IsLocallyAsymptoticallyStable
        (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) (diseaseFreeEq Q₀ μ) :=
  fun h ↦ dfe_not_isLyapunovStable_of_R0_gt_one
    hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀ h.isLyapunovStable

end Papers.arxiv_2304_08251
