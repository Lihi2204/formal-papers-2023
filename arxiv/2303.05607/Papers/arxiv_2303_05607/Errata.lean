module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v1), https://arxiv.org/abs/2303.05607v1, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.PredictorCorrectorBounds
public import Papers.arxiv_2303_05607.PredictorErrorBound
public import Papers.arxiv_2303_05607.SensitivityTheorems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples Clarifying Regularity, Localization, and Tolerance Hypotheses

Compiling, standard-Lean-axioms counterexamples under full standing hypotheses of
`arXiv:2303.05607v1`:
1. **Counterexample 1a (`thm:MaxD2`, `Eq:Errorbound`)**: `doubleWellNLP` satisfies all standing
   assumptions (`HasC3Regularity`, `HasC2Regularity`, `IsKKTPoint`, `HasLICQ`,
   `HasStrictComplementarity`, `HasSSOSC`, `IsStrictLocalMinOn`, `IsIsolatedLocalMinOn`) at both
   `w₁ = (1)` and `w₂ = (-1)` when `p = 0`, so `2 ≤ localKKTRadius` for `δ ≥ 2` and
   `localKKTRadius` does not converge to `0` as `ε_tol → 0⁺`.
2. **Counterexample 1b (`thm:MaxD2`, `alg:SensitivityTraining2`)**: `eqConstrainedQuadNLP`
   satisfies all standing assumptions at `(0, 0, 0, 0)`, yet `lagrangianGrad = 0` along the
   unbounded ray `s_t = (t, -t)` with `|t| ≤ ‖s_t - sStar‖`.
3. **Counterexample 2 (`thm:MaxD`, `thm:MaxD2`)**:
   `not_tendsto_prob_le_zero_slack_of_boundary_estimator` exhibits consistent estimators
   `θ₁ M → θ_hat` on the error boundary for which the zero-slack event probability stays `1 / 2`.
4. **Counterexample 3 (`asm:TwiceDifferentiable`, `Eq:Taylor`, `thm:MaxD`)**:
   `c2NonLipschitzHessianNLP` is globally $C^2$ and satisfies all standing assumptions at `(0, 0)`
   with unit sensitivity, yet no continuous local KKT branch has `O(‖Δp‖^2)` predictor error near
   `0`.

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for mathematical discussion.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Counterexample 1a: Global vs. Localized KKT Sublevel Set (`thm:MaxD2`) -/

section Counterexample1a

/-- Smooth double-well unconstrained parametric NLP (`n_w = 1`, `n_p = 1`, `n_c = 0`, `n_g = 0`)
with `J(w, p) = (1 / 4) w_0^4 - (1 / 2) w_0^2 - p_0 w_0`. -/
@[expose] noncomputable def doubleWellNLP : ParametricNLP 1 1 0 0 where
  obj w p :=
    (1 / 4 : ℝ) * (w.ofLp 0) ^ 4 - (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 - (p.ofLp 0) * (w.ofLp 0)
  eqCon := Fin.elim0
  ineqCon := Fin.elim0

@[simp, grind =]
theorem doubleWellNLP_obj_apply (w p : EuclideanSpace ℝ (Fin 1)) :
    doubleWellNLP.obj w p =
      (1 / 4 : ℝ) * (w.ofLp 0) ^ 4 - (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 - (p.ofLp 0) * (w.ofLp 0) :=
  rfl

private lemma doubleWellNLP_hasFDerivAt_obj (w : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ doubleWellNLP.obj x 0)
      (((w.ofLp 0) ^ 3 - w.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) w := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd := (((p0.hasFDerivAt (x := w)).pow 4).const_mul (1 / 4 : ℝ)).fun_sub
    (((p0.hasFDerivAt (x := w)).pow 2).const_mul (1 / 2 : ℝ))
  refine (hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [doubleWellNLP, p0])).congr_fderiv ?_
  ext v; simp only [sub_apply, smul_apply, p0, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul]; ring

private lemma doubleWellNLP_hasC3Regularity (w p : EuclideanSpace ℝ (Fin 1)) :
    doubleWellNLP.HasC3Regularity w p := by
  rw [ParametricNLP.hasC3Regularity_iff]
  let projW0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
  let projP0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  have hcont : ContDiff ℝ 3 (Function.uncurry doubleWellNLP.obj) := by
    change ContDiff ℝ 3 (fun z ↦ (1 / 4 : ℝ) * (projW0 z) ^ 4 -
      (1 / 2 : ℝ) * (projW0 z) ^ 2 - (projP0 z) * (projW0 z))
    exact ((contDiff_const.mul (projW0.contDiff.pow 4)).sub
      (contDiff_const.mul (projW0.contDiff.pow 2))).sub (projP0.contDiff.mul projW0.contDiff)
  exact ⟨hcont.contDiffAt, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

private lemma doubleWellNLP_standing_at (c : ℝ) (hc : c ^ 2 = 1) :
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c
    doubleWellNLP.HasC3Regularity w 0 ∧ doubleWellNLP.HasC2Regularity w 0 ∧
      doubleWellNLP.IsKKTPoint w Fin.elim0 Fin.elim0 0 ∧ doubleWellNLP.HasLICQ w 0 ∧
      doubleWellNLP.HasStrictComplementarity w Fin.elim0 0 ∧
      doubleWellNLP.HasSSOSC w Fin.elim0 Fin.elim0 0 ∧
      Optimization.IsStrictLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w ∧
      Optimization.IsIsolatedLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w := by
  intro w
  have hw0 : w.ofLp 0 = c := by simp [w]
  have hC3 := doubleWellNLP_hasC3Regularity w 0
  have hC2 := hC3.hasC2Regularity
  have hkkt : doubleWellNLP.IsKKTPoint w Fin.elim0 Fin.elim0 0 := by
    rw [doubleWellNLP.isKKTPoint_iff]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, ?_⟩
    ext r; obtain rfl := Subsingleton.elim r 0
    rw [doubleWellNLP.lagrangianGrad_eq_gradient_add w Fin.elim0 Fin.elim0 0
      (doubleWellNLP_hasFDerivAt_obj w).differentiableAt (fun i ↦ Fin.elim0 i)
      (fun j ↦ Fin.elim0 j)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, PiLp.zero_apply,
      ← coordDerivW_eq_gradient_apply, coordDerivW_def, (doubleWellNLP_hasFDerivAt_obj w).fderiv,
      smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one, hw0]
    linear_combination c * hc
  have hlicq : doubleWellNLP.HasLICQ w 0 := by
    rw [doubleWellNLP.hasLICQ_iff, Optimization.ParametricNLP.hasLICQ_iff_toNonlinearProgram,
      (doubleWellNLP.toNonlinearProgram 0).hasLICQ_iff_forall_sum_eq_zero w]
    intro _ _ _ _; exact ⟨funext fun i ↦ Fin.elim0 i, funext fun j ↦ Fin.elim0 j⟩
  have hsc : doubleWellNLP.HasStrictComplementarity w Fin.elim0 0 := by
    rw [doubleWellNLP.hasStrictComplementarity_iff_ineqCon]; exact fun j ↦ Fin.elim0 j
  have hssosc : doubleWellNLP.HasSSOSC w Fin.elim0 Fin.elim0 0 := by
    intro d _ hd_ne
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hLag_all : ∀ x : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (fun y ↦ doubleWellNLP.lagrangian y 0 Fin.elim0 Fin.elim0) x =
          ((x.ofLp 0) ^ 3 - x.ofLp 0) • p0 := fun x ↦ by
      have hev : (fun y ↦ doubleWellNLP.lagrangian y 0 Fin.elim0 Fin.elim0) =
          fun y ↦ doubleWellNLP.obj y 0 := by
        ext y; simp [Optimization.ParametricNLP.lagrangian_apply]
      rw [hev, (doubleWellNLP_hasFDerivAt_obj x).fderiv]
    have h2 : HasFDerivAt
        (fun x ↦ fderiv ℝ (fun y ↦ doubleWellNLP.lagrangian y 0 Fin.elim0 Fin.elim0) x)
        (((3 * c ^ 2 - 1) • p0).smulRight p0) w := by
      rw [funext hLag_all]
      have hd3 := ((p0.hasFDerivAt (x := w)).pow 3).fun_sub (p0.hasFDerivAt (x := w))
      refine (hd3.smul_const p0).congr_fderiv ?_
      ext u v; simp only [ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, p0,
        PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul, hw0]; ring
    change 0 < (fderiv ℝ (fun x ↦
      fderiv ℝ (fun y ↦ doubleWellNLP.lagrangian y 0 Fin.elim0 Fin.elim0) x) w d) d
    rw [h2.fderiv]; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, p0,
      PiLp.proj_apply, smul_eq_mul]
    have hpos : 0 < (d.ofLp 0) ^ 2 :=
      sq_pos_of_ne_zero fun h ↦ hd_ne (PiLp.ext fun r ↦ by fin_cases r; exact h)
    nlinarith [hc]
  exact ⟨hC3, hC2, hkkt, hlicq, hsc, hssosc,
    doubleWellNLP.isStrictLocalMinOn_of_hasSSOSC hC2 hkkt hsc hssosc,
    doubleWellNLP.isIsolatedLocalMinOn_of_hasSSOSC hC2 hkkt hlicq hsc hssosc⟩

/-- **Standing hypotheses for Counterexample 1a**: at `p = 0`, both `w₁ = (1)` and
`w₂ = (-1)` satisfy all standing assumptions (`HasC3Regularity`, `HasC2Regularity`,
`IsKKTPoint`, `HasLICQ`, `HasStrictComplementarity`, `HasSSOSC`, `IsStrictLocalMinOn`,
and `IsIsolatedLocalMinOn`). -/
theorem doubleWellNLP_standing_hypotheses :
    let w₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let w₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    (doubleWellNLP.HasC3Regularity w₁ 0 ∧ doubleWellNLP.HasC2Regularity w₁ 0 ∧
      doubleWellNLP.IsKKTPoint w₁ Fin.elim0 Fin.elim0 0 ∧ doubleWellNLP.HasLICQ w₁ 0 ∧
      doubleWellNLP.HasStrictComplementarity w₁ Fin.elim0 0 ∧
      doubleWellNLP.HasSSOSC w₁ Fin.elim0 Fin.elim0 0 ∧
      Optimization.IsStrictLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w₁ ∧
      Optimization.IsIsolatedLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w₁) ∧
    (doubleWellNLP.HasC3Regularity w₂ 0 ∧ doubleWellNLP.HasC2Regularity w₂ 0 ∧
      doubleWellNLP.IsKKTPoint w₂ Fin.elim0 Fin.elim0 0 ∧ doubleWellNLP.HasLICQ w₂ 0 ∧
      doubleWellNLP.HasStrictComplementarity w₂ Fin.elim0 0 ∧
      doubleWellNLP.HasSSOSC w₂ Fin.elim0 Fin.elim0 0 ∧
      Optimization.IsStrictLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w₂ ∧
      Optimization.IsIsolatedLocalMinOn (fun x ↦ doubleWellNLP.obj x 0)
        (doubleWellNLP.feasibleSet 0) w₂) :=
  ⟨doubleWellNLP_standing_at 1 (by norm_num), doubleWellNLP_standing_at (-1) (by norm_num)⟩

/-- **Counterexample 1a (`thm:MaxD2`, `Eq:Errorbound`)**: at `p = 0`, both `s₁^* = (1)` and
`s₂^* = (-1)` satisfy `compactKKTMap doubleWellNLP ∅ s_i^* 0 = 0`, and `‖s₂^* - s₁^*‖ = 2`,
so `2 ≤ localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol` whenever `δ ≥ 2` and `ε_tol ≥ 0`. -/
theorem doubleWellNLP_global_sublevel_radius_ge_two {δ ε_tol : ℝ}
    (hδ : 2 ≤ δ) (hε : 0 ≤ ε_tol) :
    let s₁ : ActiveState 1 0 ∅ :=
      ofPrimalDual ∅ (EuclideanSpace.single 0 1) Fin.elim0 Fin.elim0
    let s₂ : ActiveState 1 0 ∅ :=
      ofPrimalDual ∅ (EuclideanSpace.single 0 (-1)) Fin.elim0 Fin.elim0
    compactKKTMap doubleWellNLP ∅ s₁ 0 = 0 ∧ compactKKTMap doubleWellNLP ∅ s₂ 0 = 0 ∧
      2 ≤ localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol := by
  intro s₁ s₂
  have h1 := (doubleWellNLP_standing_at 1 (by norm_num)).2.2.1
  have h2 := (doubleWellNLP_standing_at (-1) (by norm_num)).2.2.1
  rw [doubleWellNLP.isKKTPoint_iff] at h1 h2
  have hφ1 : compactKKTMap doubleWellNLP ∅ s₁ 0 = 0 := by
    rw [compactKKTMap_eq_zero_iff]
    exact ⟨by simpa [s₁, ParametricNLP.lagrangianGrad_def] using h1.2.2.2,
      fun i ↦ Fin.elim0 i, by simp⟩
  have hφ2 : compactKKTMap doubleWellNLP ∅ s₂ 0 = 0 := by
    rw [compactKKTMap_eq_zero_iff]
    exact ⟨by simpa [s₂, ParametricNLP.lagrangianGrad_def] using h2.2.2.2,
      fun i ↦ Fin.elim0 i, by simp⟩
  have hdist : ‖s₂ - s₁‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine le_of_sq_le_sq ?_ (by norm_num)
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [s₁, s₂]; norm_num
    · have h0 : |(s₂ - s₁).ofLp (Sum.inl 0)| ≤ ‖s₂ - s₁‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (s₂ - s₁) (Sum.inl 0)
      have hval : |(s₂ - s₁).ofLp (Sum.inl 0)| = 2 := by simp [s₁, s₂]; norm_num
      linarith
  have hmem2 : s₂ ∈ localKKTSublevelSet doubleWellNLP ∅ 0 s₁ δ ε_tol :=
    ⟨by rw [Metric.mem_closedBall, dist_eq_norm, hdist]; exact hδ, by simpa [hφ2] using hε⟩
  refine ⟨hφ1, hφ2, ?_⟩
  calc (2 : ℝ) = ‖s₂ - s₁‖ := hdist.symm
    _ ≤ localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol :=
        norm_sub_le_localKKTRadius doubleWellNLP ∅ 0 hmem2

/-- **Counterexample 1a (`thm:MaxD2`, `Eq:Errorbound`, non-vanishing limit)**: when `δ ≥ 2`,
`localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol` does not converge to `0` as `ε_tol → 0⁺`. -/
theorem doubleWellNLP_not_tendsto_localKKTRadius {δ : ℝ} (hδ : 2 ≤ δ) :
    let s₁ : ActiveState 1 0 ∅ :=
      ofPrimalDual ∅ (EuclideanSpace.single 0 1) Fin.elim0 Fin.elim0
    ¬ Tendsto (fun ε_tol ↦ localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol)
        (𝓝[≥] 0) (𝓝 0) := by
  intro s₁ htend
  have hev : ∀ᶠ ε_tol in 𝓝[≥] (0 : ℝ),
      2 ≤ localKKTRadius doubleWellNLP ∅ 0 s₁ s₁ δ ε_tol := by
    filter_upwards [self_mem_nhdsWithin] with ε_tol (hε : 0 ≤ ε_tol)
    exact (doubleWellNLP_global_sublevel_radius_ge_two hδ hε).2.2
  have hle : (2 : ℝ) ≤ 0 := ge_of_tendsto htend hev
  norm_num at hle

end Counterexample1a

/-! ### 2. Counterexample 1b: Stationarity-Only Residual vs. Full Active KKT Residual -/

section Counterexample1b

/-- Strictly convex quadratic equality-constrained parametric NLP (`n_w = 1`, `n_p = 1`, `n_c = 1`,
`n_g = 0`) with `J(w, p) = (1 / 2) w_0^2` and `c(w, p) = w_0 - p_0`. -/
@[expose] noncomputable def eqConstrainedQuadNLP : ParametricNLP 1 1 1 0 where
  obj w _ := (1 / 2 : ℝ) * (w.ofLp 0) ^ 2
  eqCon _ w p := w.ofLp 0 - p.ofLp 0
  ineqCon := Fin.elim0

@[simp, grind =]
theorem eqConstrainedQuadNLP_obj_apply (w p : EuclideanSpace ℝ (Fin 1)) :
    eqConstrainedQuadNLP.obj w p = (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem eqConstrainedQuadNLP_eqCon_apply (i : Fin 1) (w p : EuclideanSpace ℝ (Fin 1)) :
    eqConstrainedQuadNLP.eqCon i w p = w.ofLp 0 - p.ofLp 0 := rfl

private lemma eqConstrainedQuadNLP_hasFDerivAt_obj (w : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ eqConstrainedQuadNLP.obj x 0)
      ((w.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) w := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd2 := ((p0.hasFDerivAt (x := w)).pow 2).const_mul (1 / 2 : ℝ)
  refine (hd2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [eqConstrainedQuadNLP, p0])).congr_fderiv ?_
  ext v; simp only [smul_apply, p0, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul]; ring

private lemma eqConstrainedQuadNLP_hasFDerivAt_eqCon (w : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ eqConstrainedQuadNLP.eqCon 0 x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := w)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by simp [eqConstrainedQuadNLP])

/-- **Standing hypotheses for Counterexample 1b**: at `p = 0`, `w = 0`, `lam = 0`, `mu = Fin.elim0`,
`eqConstrainedQuadNLP` satisfies all standing assumptions (`HasC3Regularity`, `HasC2Regularity`,
`IsKKTPoint`, `HasLICQ`, `HasStrictComplementarity`, and `HasSSOSC`). -/
theorem eqConstrainedQuadNLP_standing_hypotheses :
    eqConstrainedQuadNLP.HasC3Regularity 0 0 ∧ eqConstrainedQuadNLP.HasC2Regularity 0 0 ∧
      eqConstrainedQuadNLP.IsKKTPoint 0 0 Fin.elim0 0 ∧ eqConstrainedQuadNLP.HasLICQ 0 0 ∧
      eqConstrainedQuadNLP.HasStrictComplementarity 0 Fin.elim0 0 ∧
      eqConstrainedQuadNLP.HasSSOSC 0 0 Fin.elim0 0 := by
  have hC3 : eqConstrainedQuadNLP.HasC3Regularity 0 0 := by
    rw [ParametricNLP.hasC3Regularity_iff]
    let projW0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
    let projP0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hObj : ContDiff ℝ 3 (Function.uncurry eqConstrainedQuadNLP.obj) := by
      change ContDiff ℝ 3 (fun z ↦ (1 / 2 : ℝ) * (projW0 z) ^ 2)
      exact contDiff_const.mul (projW0.contDiff.pow 2)
    have hEq : ContDiff ℝ 3 (Function.uncurry (eqConstrainedQuadNLP.eqCon 0)) := by
      change ContDiff ℝ 3 (fun z ↦ projW0 z - projP0 z)
      exact projW0.contDiff.sub projP0.contDiff
    exact ⟨hObj.contDiffAt, fun i ↦ by fin_cases i; exact hEq.contDiffAt,
      fun j ↦ Fin.elim0 j⟩
  have hC2 := hC3.hasC2Regularity
  have hkkt : eqConstrainedQuadNLP.IsKKTPoint 0 0 Fin.elim0 0 := by
    rw [eqConstrainedQuadNLP.isKKTPoint_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; simp, fun j ↦ Fin.elim0 j⟩, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, ?_⟩
    ext r; obtain rfl := Subsingleton.elim r 0
    rw [eqConstrainedQuadNLP.lagrangianGrad_eq_gradient_add 0 0 Fin.elim0 0
      (eqConstrainedQuadNLP_hasFDerivAt_obj 0).differentiableAt
      (fun _ ↦ (eqConstrainedQuadNLP_hasFDerivAt_eqCon 0).differentiableAt)
      (fun j ↦ Fin.elim0 j)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Pi.zero_apply, PiLp.zero_apply, ← coordDerivW_eq_gradient_apply,
      coordDerivW_def, (eqConstrainedQuadNLP_hasFDerivAt_obj 0).fderiv,
      (eqConstrainedQuadNLP_hasFDerivAt_eqCon 0).fderiv, smul_apply, PiLp.proj_apply,
      PiLp.single_apply, zero_mul, add_zero]
  have hlicq : eqConstrainedQuadNLP.HasLICQ 0 0 := by
    rw [eqConstrainedQuadNLP.hasLICQ_iff, Optimization.ParametricNLP.hasLICQ_iff_toNonlinearProgram,
      (eqConstrainedQuadNLP.toNonlinearProgram 0).hasLICQ_iff_forall_sum_eq_zero 0]
    intro lam _ _ hsum
    have hfun : (eqConstrainedQuadNLP.toNonlinearProgram 0).eqCon 0 =
        fun x ↦ eqConstrainedQuadNLP.eqCon 0 x 0 :=
      funext fun x ↦ Optimization.ParametricNLP.toNonlinearProgram_eqCon eqConstrainedQuadNLP 0 0 x
    have hf0 : fderiv ℝ ((eqConstrainedQuadNLP.toNonlinearProgram 0).eqCon 0) 0 =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      rw [hfun]; exact (eqConstrainedQuadNLP_hasFDerivAt_eqCon 0).fderiv
    have h0 := congr_arg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single 0 1)) hsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, smul_apply, hf0, smul_eq_mul, zero_apply, PiLp.proj_apply,
      PiLp.single_apply, ↓reduceIte, mul_one] at h0
    refine ⟨funext fun i ↦ ?_, funext fun j ↦ Fin.elim0 j⟩
    fin_cases i; exact h0
  have hsc : eqConstrainedQuadNLP.HasStrictComplementarity 0 Fin.elim0 0 := by
    rw [eqConstrainedQuadNLP.hasStrictComplementarity_iff_ineqCon]; exact fun j ↦ Fin.elim0 j
  have hssosc : eqConstrainedQuadNLP.HasSSOSC 0 0 Fin.elim0 0 := by
    intro d hd_cone hd_ne
    have hker :=
      (Optimization.ParametricNLP.mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity
        hkkt hsc).1 hd_cone
    have hd0 := hker.1 0
    rw [(eqConstrainedQuadNLP_hasFDerivAt_eqCon 0).fderiv] at hd0
    exact False.elim (hd_ne (PiLp.ext fun r ↦ by fin_cases r; exact hd0))
  exact ⟨hC3, hC2, hkkt, hlicq, hsc, hssosc⟩

/-- **Counterexample 1b (`thm:MaxD2`, `alg:SensitivityTraining2`)**: on `eqConstrainedQuadNLP` at
`p = 0`, the unique KKT point is `s^* = (0, 0)`, yet for every `t : ℝ` the primal-dual point
`s_t = (t, -t)` has zero Lagrangian stationarity gradient `lagrangianGrad = 0` while
`|t| ≤ ‖s_t - s^*‖` is unbounded. -/
theorem eqConstrainedQuadNLP_stationarity_only_unbounded (t : ℝ) :
    let w_t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
    let lam_t : Fin 1 → ℝ := fun _ ↦ -t
    let s_t : ActiveState 1 1 ∅ := ofPrimalDual ∅ w_t lam_t Fin.elim0
    let sStar : ActiveState 1 1 ∅ := 0
    eqConstrainedQuadNLP.lagrangianGrad w_t lam_t Fin.elim0 0 = 0 ∧
      |t| ≤ ‖s_t - sStar‖ := by
  intro w_t lam_t s_t sStar
  refine ⟨?_, ?_⟩
  · ext r; obtain rfl := Subsingleton.elim r 0
    rw [eqConstrainedQuadNLP.lagrangianGrad_eq_gradient_add w_t lam_t Fin.elim0 0
      (eqConstrainedQuadNLP_hasFDerivAt_obj w_t).differentiableAt
      (fun _ ↦ (eqConstrainedQuadNLP_hasFDerivAt_eqCon w_t).differentiableAt)
      (fun j ↦ Fin.elim0 j)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      ← coordDerivW_eq_gradient_apply, coordDerivW_def,
      (eqConstrainedQuadNLP_hasFDerivAt_obj w_t).fderiv,
      (eqConstrainedQuadNLP_hasFDerivAt_eqCon w_t).fderiv,
      smul_apply, PiLp.proj_apply, w_t, lam_t, PiLp.single_apply, ↓reduceIte]
    ring
  · have h0 : |(s_t - sStar).ofLp (Sum.inl 0)| ≤ ‖s_t - sStar‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (s_t - sStar) (Sum.inl 0)
    simpa [s_t, sStar, w_t] using h0

end Counterexample1b

/-! ### 3. Counterexample 2: Zero-Slack Boundary Probability (`thm:MaxD`, `thm:MaxD2`) -/

section Counterexample2

/-- Fair coin probability measure `(1 / 2) • Measure.count` on `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

theorem fairCoinMeasure_def : fairCoinMeasure = (1 / 2 : ℝ≥0∞) • Measure.count := rfl

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    rw [fairCoinMeasure, smul_apply, Measure.count_univ, ENat.card]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Counterexample 2 (`thm:MaxD`, `thm:MaxD2`)**: there exists a probability space `(Bool, P)`,
a smooth (hence continuous) policy `π`, a realizing parameter `θ_hat` on the error boundary
`‖π(p; θ_hat) - u^*(p)‖ = 1`, and a measurable sequence of estimators `θ₁ M` converging in
probability to `θ_hat` as `M → ∞` such that `P.real {ω | ‖π(p; θ₁ M ω) - u^*(p)‖ ≤ 1} = 1 / 2`
for every `M : ℕ`, so the zero-slack event probability does not converge to `1`. -/
theorem not_tendsto_prob_le_zero_slack_of_boundary_estimator :
    ∃ (π : ParametricPolicy 1 1 1 1) (p uStar θ_hat : EuclideanSpace ℝ (Fin 1))
      (θ₁ : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ (fun θ ↦ π.eval p θ) ∧ Continuous (fun θ ↦ π.eval p θ) ∧
      (∀ M : ℕ, Measurable (θ₁ M)) ∧ ‖π.eval p θ_hat - uStar‖ = 1 ∧
      (∀ η > 0, Tendsto (fun M ↦ fairCoinMeasure.real {ω | η ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0)) ∧
      (∀ M : ℕ, fairCoinMeasure.real {ω | ‖π.eval p (θ₁ M ω) - uStar‖ ≤ 1} = 1 / 2) ∧
      ¬ Tendsto (fun M ↦ fairCoinMeasure.real {ω | ‖π.eval p (θ₁ M ω) - uStar‖ ≤ 1})
          atTop (𝓝 1) := by
  let π : ParametricPolicy 1 1 1 1 :=
    { eval := fun _ θ ↦ θ, actionSlice := id, injective_actionSlice := Function.injective_id }
  let θ_hat : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let θ₁ : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun M b ↦
    if b then EuclideanSpace.single 0 (1 + ((M : ℝ) + 1)⁻¹)
    else EuclideanSpace.single 0 (1 - ((M : ℝ) + 1)⁻¹)
  have hnorm_single : ∀ c : ℝ, ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1))‖ = |c| :=
    fun c ↦ by rw [PiLp.norm_single, Real.norm_eq_abs]
  have hcons : ∀ η > 0,
      Tendsto (fun M ↦ fairCoinMeasure.real {ω | η ≤ ‖θ₁ M ω - θ_hat‖}) atTop (𝓝 0) := by
    intro η hη; obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
    have hev : ∀ᶠ M in atTop, fairCoinMeasure.real {ω | η ≤ ‖θ₁ M ω - θ_hat‖} = 0 := by
      rw [eventually_atTop]; refine ⟨N, fun M hM ↦ ?_⟩
      have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hinv_lt : ((M : ℝ) + 1)⁻¹ < η :=
        (inv_lt_comm₀ hpos hη).mpr (hN.trans_le ((Nat.cast_le (α := ℝ).mpr hM).trans (by linarith)))
      have hemp : {ω : Bool | η ≤ ‖θ₁ M ω - θ_hat‖} = ∅ := by
        ext b; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        cases b
        · have hsub : θ₁ M false - θ_hat = EuclideanSpace.single 0 (-((M : ℝ) + 1)⁻¹) := by
            ext i; fin_cases i; simp [θ₁, θ_hat]
          rw [hsub, hnorm_single, abs_neg, abs_of_pos (inv_pos.mpr hpos)]; exact hinv_lt
        · have hsub : θ₁ M true - θ_hat = EuclideanSpace.single 0 (((M : ℝ) + 1)⁻¹) := by
            ext i; fin_cases i; simp [θ₁, θ_hat]
          rw [hsub, hnorm_single, abs_of_pos (inv_pos.mpr hpos)]; exact hinv_lt
      simp [hemp]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hprob : ∀ M : ℕ, fairCoinMeasure.real {ω | ‖π.eval 0 (θ₁ M ω) - 0‖ ≤ 1} = 1 / 2 := by
    intro M; have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hinv_pos : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ := inv_pos.mpr hpos
    have hset : {ω : Bool | ‖π.eval 0 (θ₁ M ω) - 0‖ ≤ 1} = {false} := by
      ext b; simp only [Set.mem_ofPred_eq, mem_singleton_iff]; cases b
      · simp only [Bool.false_eq_true, iff_true, π, sub_zero, θ₁, ↓reduceIte, hnorm_single, abs_le]
        have hle1 : ((M : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
        exact ⟨by linarith, by linarith⟩
      · simp only [↓reduceIte, π, sub_zero, θ₁, hnorm_single, Bool.true_eq_false, iff_false,
          not_le]
        rw [abs_of_pos (by linarith)]; linarith
    rw [hset]; simp [fairCoinMeasure, Measure.real]
  refine ⟨π, 0, 0, θ_hat, θ₁, contDiff_id, continuous_id, fun _ ↦ measurable_of_finite _,
    by simp [π, θ_hat, hnorm_single], hcons, hprob, ?_⟩
  simp_rw [hprob]; intro hlim
  have heq : (1 : ℝ) = (1 / 2 : ℝ) := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at heq

end Counterexample2

/-! ### 4. Counterexample 3: $C^2$ Regularity Alone Does Not Yield `O(‖Δp‖^2)` Predictor Error -/

section Counterexample3

/-- Globally $C^2$ unconstrained parametric NLP (`n_w = 1`, `n_p = 1`, `n_c = 0`, `n_g = 0`) with
objective `J(w, p) = (1 / 2) w_0^2 + (4 / 15) w_0^2 √|w_0| - p_0 w_0`, whose second derivative
`1 + √|w_0|` is continuous everywhere but not Lipschitz at `w_0 = 0`. -/
@[expose] noncomputable def c2NonLipschitzHessianNLP : ParametricNLP 1 1 0 0 where
  obj w p :=
    (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 +
      (4 / 15 : ℝ) * (w.ofLp 0) ^ 2 * Real.sqrt |w.ofLp 0| -
      (p.ofLp 0) * (w.ofLp 0)
  eqCon := Fin.elim0
  ineqCon := Fin.elim0

@[simp, grind =]
theorem c2NonLipschitzHessianNLP_obj_apply (w p : EuclideanSpace ℝ (Fin 1)) :
    c2NonLipschitzHessianNLP.obj w p =
      (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 +
        (4 / 15 : ℝ) * (w.ofLp 0) ^ 2 * Real.sqrt |w.ofLp 0| -
        (p.ofLp 0) * (w.ofLp 0) := rfl

private noncomputable def c2Scalar (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 + (4 / 15 : ℝ) * x ^ 2 * Real.sqrt |x|

private noncomputable def c2ScalarDeriv (x : ℝ) : ℝ := x + (2 / 3 : ℝ) * x * Real.sqrt |x|

private lemma hasDerivAt_mul_sqrt_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.sqrt |t|) ((3 / 2 : ℝ) * Real.sqrt |x|) x := by
  have hs_ne : Real.sqrt |x| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hx)
  rcases lt_or_gt_of_ne hx with h | h
  · have hsqrt := (hasDerivAt_abs_neg h).sqrt (abs_ne_zero.mpr hx)
    refine ((hasDerivAt_id x).mul hsqrt).congr_deriv ?_
    have hs_sq : Real.sqrt |x| * Real.sqrt |x| = -x := by
      rw [abs_of_neg h, Real.mul_self_sqrt (neg_nonneg.mpr h.le)]
    have hdiv : x / Real.sqrt |x| = -Real.sqrt |x| := by
      calc x / Real.sqrt |x| = (Real.sqrt |x| * (-Real.sqrt |x|)) / Real.sqrt |x| := by
            congr 1; linear_combination -hs_sq.symm
        _ = -Real.sqrt |x| := mul_div_cancel_left₀ _ hs_ne
    calc 1 * Real.sqrt |x| + x * (-1 / (2 * Real.sqrt |x|))
        = Real.sqrt |x| - (1 / 2 : ℝ) * (x / Real.sqrt |x|) := by ring
      _ = (3 / 2 : ℝ) * Real.sqrt |x| := by rw [hdiv]; ring
  · have hsqrt := (hasDerivAt_abs_pos h).sqrt (abs_ne_zero.mpr hx)
    refine ((hasDerivAt_id x).mul hsqrt).congr_deriv ?_
    have hs_sq : Real.sqrt |x| * Real.sqrt |x| = x := by
      rw [abs_of_pos h, Real.mul_self_sqrt h.le]
    have hdiv : x / Real.sqrt |x| = Real.sqrt |x| := by
      calc x / Real.sqrt |x| = (Real.sqrt |x| * Real.sqrt |x|) / Real.sqrt |x| := by
            congr 1; exact hs_sq.symm
        _ = Real.sqrt |x| := mul_div_cancel_left₀ _ hs_ne
    calc 1 * Real.sqrt |x| + x * (1 / (2 * Real.sqrt |x|))
        = Real.sqrt |x| + (1 / 2 : ℝ) * (x / Real.sqrt |x|) := by ring
      _ = (3 / 2 : ℝ) * Real.sqrt |x| := by rw [hdiv]; ring

private lemma hasDerivAt_c2Scalar (x : ℝ) : HasDerivAt c2Scalar (c2ScalarDeriv x) x := by
  by_cases hx : x = 0
  · subst hx; rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : c2Scalar 0 = 0 := by simp [c2Scalar]
    have hd0 : c2ScalarDeriv 0 = 0 := by simp [c2ScalarDeriv]
    rw [h0, hd0]
    have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (4 / 15 : ℝ) * t * Real.sqrt |t|) := by
      fun_prop
    have htend : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (4 / 15 : ℝ) * t * Real.sqrt |t|)
        (𝓝[≠] 0) (𝓝 0) := by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, sub_zero, smul_eq_mul, c2Scalar]; field_simp
  · have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    have hm := (hasDerivAt_id x).fun_mul (hasDerivAt_mul_sqrt_abs hx)
    have htot : HasDerivAt c2Scalar
        (x + (4 / 15 : ℝ) * (1 * (x * Real.sqrt |x|) + x * ((3 / 2 : ℝ) * Real.sqrt |x|))) x :=
      (hsq.fun_add (hm.const_mul (4 / 15 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [c2Scalar, id_eq]; ring)
    refine htot.congr_deriv ?_
    simp only [c2ScalarDeriv]; ring

private lemma hasDerivAt_c2ScalarDeriv (x : ℝ) :
    HasDerivAt c2ScalarDeriv (1 + Real.sqrt |x|) x := by
  by_cases hx : x = 0
  · subst hx; rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd0 : c2ScalarDeriv 0 = 0 := by simp [c2ScalarDeriv]
    rw [hd0]
    have hcont : Continuous (fun t : ℝ ↦ 1 + (2 / 3 : ℝ) * Real.sqrt |t|) := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ 1 + (2 / 3 : ℝ) * Real.sqrt |t|)
        (𝓝[≠] 0) (𝓝 (1 + Real.sqrt |0|)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, sub_zero, smul_eq_mul, c2ScalarDeriv]; field_simp
  · have htot : HasDerivAt c2ScalarDeriv (1 + (2 / 3 : ℝ) * ((3 / 2 : ℝ) * Real.sqrt |x|)) x :=
      ((hasDerivAt_id x).fun_add
        ((hasDerivAt_mul_sqrt_abs hx).const_mul (2 / 3 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp only [c2ScalarDeriv, id_eq]; ring)
    refine htot.congr_deriv ?_; ring

private lemma contDiff_c2Scalar : ContDiff ℝ 2 c2Scalar := by
  have hd1 : Differentiable ℝ c2Scalar := fun x ↦ (hasDerivAt_c2Scalar x).differentiableAt
  have heq1 : deriv c2Scalar = c2ScalarDeriv := funext fun x ↦ (hasDerivAt_c2Scalar x).deriv
  have hd2 : Differentiable ℝ c2ScalarDeriv := fun x ↦ (hasDerivAt_c2ScalarDeriv x).differentiableAt
  have heq2 : deriv c2ScalarDeriv = fun x ↦ 1 + Real.sqrt |x| :=
    funext fun x ↦ (hasDerivAt_c2ScalarDeriv x).deriv
  have hcont2 : Continuous (fun x : ℝ ↦ 1 + Real.sqrt |x|) :=
    continuous_const.add continuous_abs.sqrt
  have hcd1 : ContDiff ℝ 1 c2ScalarDeriv := contDiff_one_iff_deriv.2 ⟨hd2, heq2 ▸ hcont2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hd1, fun h ↦ by simp at h, heq1 ▸ hcd1⟩

private lemma c2NonLipschitzHessianNLP_hasFDerivAt_obj (w p : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x ↦ c2NonLipschitzHessianNLP.obj x p)
      ((c2ScalarDeriv (w.ofLp 0) - p.ofLp 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) w := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h1 : HasFDerivAt (fun x ↦ c2Scalar (x.ofLp 0)) ((c2ScalarDeriv (w.ofLp 0)) • p0) w := by
    refine ((hasDerivAt_c2Scalar (w.ofLp 0)).hasFDerivAt.comp w
      (p0.hasFDerivAt (x := w))).congr_fderiv ?_
    ext v; simp [p0, mul_comm]
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (p.ofLp 0) * (x.ofLp 0))
      ((p.ofLp 0) • p0) w := by
    refine ((p0.hasFDerivAt (x := w)).const_mul (p.ofLp 0)).congr_fderiv ?_; ext v; simp [p0]
  refine ((h1.fun_sub h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by
      simp [c2NonLipschitzHessianNLP, c2Scalar])).congr_fderiv ?_
  ext v; simp only [sub_apply, smul_apply, smul_eq_mul]; ring

private lemma c2NonLipschitzHessianNLP_lagrangianGrad (w p : EuclideanSpace ℝ (Fin 1)) :
    c2NonLipschitzHessianNLP.lagrangianGrad w Fin.elim0 Fin.elim0 p =
      EuclideanSpace.single 0 (c2ScalarDeriv (w.ofLp 0) - p.ofLp 0) := by
  ext r; obtain rfl := Subsingleton.elim r 0
  rw [c2NonLipschitzHessianNLP.lagrangianGrad_eq_gradient_add w Fin.elim0 Fin.elim0 p
    (c2NonLipschitzHessianNLP_hasFDerivAt_obj w p).differentiableAt
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← coordDerivW_eq_gradient_apply,
    coordDerivW_def, (c2NonLipschitzHessianNLP_hasFDerivAt_obj w p).fderiv, smul_apply,
    PiLp.proj_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]

private lemma c2NonLipschitzHessianNLP_hasC2Regularity (w p : EuclideanSpace ℝ (Fin 1)) :
    c2NonLipschitzHessianNLP.HasC2Regularity w p := by
  rw [ParametricNLP.hasC2Regularity_iff]
  let projW0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
  let projP0 : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  have heq : Function.uncurry c2NonLipschitzHessianNLP.obj =
      fun z ↦ c2Scalar (projW0 z) - (projP0 z) * (projW0 z) := rfl
  have hObj : ContDiff ℝ 2 (Function.uncurry c2NonLipschitzHessianNLP.obj) := by
    rw [heq]
    exact (contDiff_c2Scalar.comp projW0.contDiff).sub (projP0.contDiff.mul projW0.contDiff)
  exact ⟨hObj.contDiffAt, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

/-- **Standing hypotheses for Counterexample 3**: at `w₀ = 0`, `p₀ = 0`,
`c2NonLipschitzHessianNLP` satisfies `HasC2Regularity`, `IsKKTPoint`, `HasLICQ`,
`HasStrictComplementarity`, and `HasSSOSC` (with unit Hessian `1 > 0` and unit sensitivity entry
`1`), so the first-order sensitivity linear predictor equals
`ofPrimalDual ∅ Δp Fin.elim0 Fin.elim0`. -/
theorem c2NonLipschitzHessianNLP_standing_hypotheses :
    c2NonLipschitzHessianNLP.HasC2Regularity 0 0 ∧
      c2NonLipschitzHessianNLP.IsKKTPoint 0 Fin.elim0 Fin.elim0 0 ∧
      c2NonLipschitzHessianNLP.HasLICQ 0 0 ∧
      c2NonLipschitzHessianNLP.HasStrictComplementarity 0 Fin.elim0 0 ∧
      c2NonLipschitzHessianNLP.HasSSOSC 0 Fin.elim0 Fin.elim0 0 ∧
      sensitivityMatrix c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 (Sum.inl 0) 0 = 1 ∧
      ∀ Δp : EuclideanSpace ℝ (Fin 1),
        linearPredictor c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 Δp =
          ofPrimalDual ∅ Δp Fin.elim0 Fin.elim0 := by
  have hC2 := c2NonLipschitzHessianNLP_hasC2Regularity 0 0
  have hkkt : c2NonLipschitzHessianNLP.IsKKTPoint 0 Fin.elim0 Fin.elim0 0 := by
    rw [c2NonLipschitzHessianNLP.isKKTPoint_iff]
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, ?_⟩
    rw [c2NonLipschitzHessianNLP_lagrangianGrad]; simp [c2ScalarDeriv]
  have hlicq : c2NonLipschitzHessianNLP.HasLICQ 0 0 := by
    rw [c2NonLipschitzHessianNLP.hasLICQ_iff,
      Optimization.ParametricNLP.hasLICQ_iff_toNonlinearProgram,
      (c2NonLipschitzHessianNLP.toNonlinearProgram 0).hasLICQ_iff_forall_sum_eq_zero 0]
    intro _ _ _ _; exact ⟨funext fun i ↦ Fin.elim0 i, funext fun j ↦ Fin.elim0 j⟩
  have hsc : c2NonLipschitzHessianNLP.HasStrictComplementarity 0 Fin.elim0 0 := by
    rw [c2NonLipschitzHessianNLP.hasStrictComplementarity_iff_ineqCon]; exact fun j ↦ Fin.elim0 j
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h2_fderiv : HasFDerivAt
      (fun x ↦ fderiv ℝ (fun y ↦ c2NonLipschitzHessianNLP.obj y 0) x) (p0.smulRight p0) 0 := by
    have hev : (fun x ↦ fderiv ℝ (fun y ↦ c2NonLipschitzHessianNLP.obj y 0) x) =
        fun x ↦ (c2ScalarDeriv (x.ofLp 0)) • p0 := funext fun x ↦ by
      simpa [sub_zero] using (c2NonLipschitzHessianNLP_hasFDerivAt_obj x 0).fderiv
    rw [hev]
    have hsmul : HasFDerivAt (fun x ↦ c2ScalarDeriv (x.ofLp 0)) p0 0 := by
      refine ((hasDerivAt_c2ScalarDeriv 0).hasFDerivAt.comp 0
        (p0.hasFDerivAt (x := 0))).congr_fderiv ?_
      ext v; simp [p0]
    refine (hsmul.smul_const p0).congr_fderiv ?_; ext u v; simp [p0]
  have hssosc : c2NonLipschitzHessianNLP.HasSSOSC 0 Fin.elim0 Fin.elim0 0 := by
    intro d _ hd_ne
    have hev : (fun y ↦ c2NonLipschitzHessianNLP.lagrangian y 0 Fin.elim0 Fin.elim0) =
        fun y ↦ c2NonLipschitzHessianNLP.obj y 0 := by
      ext y; simp [Optimization.ParametricNLP.lagrangian_apply]
    change 0 < (fderiv ℝ (fun x ↦
      fderiv ℝ (fun y ↦ c2NonLipschitzHessianNLP.lagrangian y 0 Fin.elim0 Fin.elim0) x) 0 d) d
    simp_rw [hev]; rw [h2_fderiv.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, p0, PiLp.proj_apply, smul_eq_mul]
    exact mul_self_pos.mpr fun h ↦ hd_ne (PiLp.ext fun r ↦ by fin_cases r; exact h)
  have hM : kktMatrix c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 = 1 := by
    ext row col
    rcases row with r | (i | ⟨j, hj⟩) <;> rcases col with s | (i' | ⟨j', hj'⟩)
    · obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim s 0
      simp only [kktMatrix_ww, coordSecondDerivW_def, Matrix.one_apply_eq]
      simp_rw [← lagrangianGrad_ofLp_eq_coordDerivW, c2NonLipschitzHessianNLP_lagrangianGrad]
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.single (0 : Fin 1) (c2ScalarDeriv (y.ofLp 0) -
            (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0)).ofLp 0) p0 0 := by
        have hcomp := (hasDerivAt_c2ScalarDeriv 0).hasFDerivAt.comp 0 (p0.hasFDerivAt (x := 0))
        refine (hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [p0])).congr_fderiv ?_
        ext v; simp [p0]
      rw [hfd.fderiv]; simp [p0]
    · exact Fin.elim0 i'
    · exact Fin.elim0 j'
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  have hN : paramSensitivityMatrix c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 =
      Matrix.of fun row _ ↦ match row with
        | Sum.inl _ => (-1 : ℝ)
        | Sum.inr (Sum.inl i) => Fin.elim0 i
        | Sum.inr (Sum.inr j) => Fin.elim0 j.1 := by
    ext row q
    rcases row with r | (i | ⟨j, hj⟩)
    · obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim q 0
      simp only [paramSensitivityMatrix_w, coordDerivP_def, Matrix.of_apply]
      simp_rw [← lagrangianGrad_ofLp_eq_coordDerivW, c2NonLipschitzHessianNLP_lagrangianGrad]
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.single (0 : Fin 1) (c2ScalarDeriv
            ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) - y.ofLp 0)).ofLp 0) (-p0) 0 := by
        refine ((p0.hasFDerivAt (x := 0)).fun_neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [c2ScalarDeriv, p0])).congr_fderiv ?_
        ext v; simp [p0]
      rw [hfd.fderiv]; simp [p0]
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  have hH_mat : sensitivityMatrix c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 =
      Matrix.of fun row _ ↦ match row with
        | Sum.inl _ => (1 : ℝ)
        | Sum.inr (Sum.inl i) => Fin.elim0 i
        | Sum.inr (Sum.inr j) => Fin.elim0 j.1 := by
    rw [sensitivityMatrix_def, hM, inv_one, Matrix.one_mul, hN]
    ext row col
    rcases row with r | (i | ⟨j, hj⟩)
    · obtain rfl := Subsingleton.elim r 0; obtain rfl := Subsingleton.elim col 0; simp
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  refine ⟨hC2, hkkt, hlicq, hsc, hssosc, by rw [hH_mat]; rfl, fun Δp ↦ ?_⟩
  rw [linearPredictor_def, hH_mat]
  refine PiLp.ext fun k ↦ ?_
  rcases k with r | (i | ⟨j, hj⟩)
  · obtain rfl := Subsingleton.elim r 0
    change 0 + Matrix.mulVec (Matrix.of _) Δp.ofLp (Sum.inl 0) = Δp.ofLp 0
    simp [Matrix.mulVec, dotProduct]
  · exact Fin.elim0 i
  · exact Fin.elim0 j

/-- **Counterexample 3 (`asm:TwiceDifferentiable`, `Eq:Taylor`, `thm:MaxD`)**: on
`c2NonLipschitzHessianNLP` (which satisfies `HasC2Regularity`, `IsKKTPoint`, `HasLICQ`,
`HasStrictComplementarity`, and `HasSSOSC` at `0`), for any continuous local KKT branch
`sStar` with `sStar 0 = 0`, there does NOT exist `L_p : ℝ` such that
`‖sStar (0 + Δp) - linearPredictor c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 Δp‖ ≤`
`L_p * ‖Δp‖ ^ 2` near `Δp = 0`. -/
theorem c2NonLipschitzHessianNLP_not_quadratic_predictor_error
    (sStar : EuclideanSpace ℝ (Fin 1) → ActiveState 1 0 ∅)
    (hs₀ : sStar 0 = 0)
    (hcont : ContinuousAt sStar 0)
    (hkkt : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
      compactKKTMap c2NonLipschitzHessianNLP ∅ (sStar p) p = 0) :
    ¬ ∃ L_p : ℝ, ∀ᶠ Δp in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
      ‖sStar (0 + Δp) -
          linearPredictor c2NonLipschitzHessianNLP ∅ 0 Fin.elim0 Fin.elim0 0 Δp‖ ≤
        L_p * ‖Δp‖ ^ 2 := by
  rintro ⟨L_p, hquad⟩
  have hsmall : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), ‖sStar p - 0‖ < 1 := by
    have ht := hcont.tendsto; rw [hs₀] at ht; exact ht (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.1 (hkkt.and (hquad.and hsmall))
  let t : ℝ := min (r / 2) (1 / (36 * L_p ^ 2 + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have ht_quad_lt : 18 * L_p ^ 2 * t < 1 := by
    have hden : (0 : ℝ) < 36 * L_p ^ 2 + 1 := by positivity
    have h1 : 18 * L_p ^ 2 * t ≤ 18 * L_p ^ 2 * (1 / (36 * L_p ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h2 : 18 * L_p ^ 2 * (1 / (36 * L_p ^ 2 + 1)) < 1 := by
      rw [mul_one_div, div_lt_one hden]; linarith [sq_nonneg L_p]
    exact h1.trans_lt h2
  let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hp_norm : ‖p‖ = t := by rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht_pos]
  obtain ⟨hφ_p, hquad_p, hsmall_p⟩ := hr_sub (by rw [dist_zero_right, hp_norm]; exact ht_lt_r)
  let x : ℝ := (stateW (sStar p)).ofLp 0
  have hkkt_eq : x + (2 / 3 : ℝ) * x * Real.sqrt |x| = t := by
    rw [compactKKTMap_eq_zero_iff] at hφ_p
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hφ_p.1
    rw [gradient_lagrangian_ofLp_eq_coordDerivW, ← lagrangianGrad_ofLp_eq_coordDerivW,
      Subsingleton.elim (stateLam (sStar p)) Fin.elim0,
      Subsingleton.elim (stateMu (sStar p)) Fin.elim0,
      c2NonLipschitzHessianNLP_lagrangianGrad] at h0
    simp only [PiLp.single_apply, ↓reduceIte, PiLp.zero_apply, p, c2ScalarDeriv] at h0
    linarith
  have hx_pos : 0 < x := by
    have hfac_pos : 0 < 1 + (2 / 3 : ℝ) * Real.sqrt |x| := by positivity
    have hprod : x * (1 + (2 / 3 : ℝ) * Real.sqrt |x|) = t := by linarith [hkkt_eq]
    rw [eq_div_of_mul_eq hfac_pos.ne' hprod]
    exact div_pos ht_pos hfac_pos
  have hkkt_pos : t = x * (1 + (2 / 3 : ℝ) * Real.sqrt x) := by
    rw [abs_of_pos hx_pos] at hkkt_eq; linarith [hkkt_eq]
  have hx_lt_one : x < 1 := by
    have h0 : |(sStar p - 0).ofLp (Sum.inl 0)| ≤ ‖sStar p - 0‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (sStar p - 0) (Sum.inl 0)
    have hval : (sStar p - 0).ofLp (Sum.inl 0) = x := by simp [x]
    rw [hval, abs_of_pos hx_pos] at h0; exact h0.trans_lt hsmall_p
  have hx_ge_half : t / 2 ≤ x := by
    have hsqrt_le : Real.sqrt x ≤ 1 := (Real.sqrt_le_sqrt hx_lt_one.le).trans_eq Real.sqrt_one
    have ht_le : t ≤ x * 2 := by
      rw [hkkt_pos]; exact mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
    linarith
  have herr_le : (2 / 3 : ℝ) * x * Real.sqrt x ≤ L_p * t ^ 2 := by
    rw [zero_add, c2NonLipschitzHessianNLP_standing_hypotheses.2.2.2.2.2.2 p, hp_norm] at hquad_p
    have h0 : |(sStar p - ofPrimalDual ∅ p Fin.elim0 Fin.elim0).ofLp (Sum.inl 0)| ≤
        ‖sStar p - ofPrimalDual ∅ p Fin.elim0 Fin.elim0‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ (Sum.inl 0)
    have hcoord : (sStar p - ofPrimalDual ∅ p Fin.elim0 Fin.elim0).ofLp (Sum.inl 0) =
        -((2 / 3 : ℝ) * x * Real.sqrt x) := by
      have hp0 : p.ofLp 0 = t := by simp [p]
      change x - p.ofLp 0 = -((2 / 3 : ℝ) * x * Real.sqrt x)
      rw [hp0, hkkt_pos]; ring
    rw [hcoord, abs_neg, abs_of_nonneg (by positivity)] at h0
    exact h0.trans hquad_p
  have hlow : (1 / 3 : ℝ) * t * Real.sqrt (t / 2) ≤ L_p * t ^ 2 := by
    have hsqrt_mono : Real.sqrt (t / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_ge_half
    have h2 : (2 / 3 : ℝ) * (t / 2) * Real.sqrt (t / 2) ≤ (2 / 3 : ℝ) * x * Real.sqrt x := by
      gcongr
    linarith [show (1 / 3 : ℝ) * t * Real.sqrt (t / 2) =
      (2 / 3 : ℝ) * (t / 2) * Real.sqrt (t / 2) by ring, h2, herr_le]
  have hLp_nonneg : 0 ≤ L_p := by
    have hpos_lhs : 0 ≤ (1 / 3 : ℝ) * t * Real.sqrt (t / 2) := by positivity
    nlinarith [hpos_lhs, hlow, sq_pos_of_pos ht_pos]
  have hsqrt_le : Real.sqrt (t / 2) ≤ 3 * L_p * t := le_of_mul_le_mul_left (by linarith) ht_pos
  have hsq_le : t / 2 ≤ 9 * L_p ^ 2 * t ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith [show (3 * L_p * t) ^ 2 = 9 * L_p ^ 2 * t ^ 2 by ring]
  have hdiv : (1 / 2 : ℝ) ≤ 9 * L_p ^ 2 * t := le_of_mul_le_mul_left (by linarith) ht_pos
  linarith

end Counterexample3

end Papers.arxiv_2303_05607
