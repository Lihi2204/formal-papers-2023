module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_07318.LagrangianDuality
public import Papers.arxiv_2307_07318.SaddleConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Numerical Simulation Examples: Box-Constrained Bilinear Saddle and Logistic Resource Allocation

Analytical verification of Section V of Yi Huang, Ziyang Meng, Jian Sun, and Wei Ren, *A Unified
Distributed Method for Constrained Networked Optimization via Saddle-Point Dynamics*
(`arXiv:2307.07318`, `\eqref{hy5}`, lines 573–630):

1. **Example 1 (`\eqref{hy5}`)**:
   $\min_{x \in [-5, 5]^{10}} \max_{y \in [-2, 2]^{10}} x^{\top} B y$ has saddle point $(0, 0)$ with
   value $0$; primal-dual OGDA and EG converge to a saddle point with $O(1/T)$ ergodic gaps and
   limit $0$ from any initialization (including $x_0 = y_0 = 10 \cdot \mathbf{1}_{10}$ at
   $\alpha = 0.01$), while projected GDA diverges on `B = 1`.
2. **Example 2**: $h_i(y_i) = a_i y_i + b_i \log(1 + e^{c_i y_i})$ on $\Omega_i = [-1, 1]$ is
   differentiable, convex, and $(b_i c_i^2 / 4)$-gradient-Lipschitz for $b_i \ge 0$, satisfies
   Slater interior feasibility at $0$, and admits a saddle point of $L_2$.

## Main declarations

- **Example 1 (`Papers.arxiv_2307_07318`)**: `simBox10`, `simBox10_def`, `mem_simBox10_iff`,
  `nonempty_simBox10`, `isClosed_simBox10`, `convex_simBox10`, `simEx1_isSaddlePointOn_zero`,
  `simEx1_ogda_convergence`, `simEx1_eg_convergence`, `simEx1_paper_convergence`,
  `simEx1_gda_nonconvergence`.
- **Example 2 (`Papers.arxiv_2307_07318`)**: `simEx2Obj`, `simEx2Obj_def`, `simEx2Obj_apply`,
  `differentiable_simEx2Obj`, `gradient_simEx2Obj`, `convexOn_simEx2Obj`,
  `norm_gradient_simEx2Obj_sub_le`, `simEx2_slater_feasible`, `simEx2_exists_saddlePoint`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`), Section V (`\eqref{hy5}`, lines
573–630).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2307_07318

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

/-! ### Section V, Example 1 — Box-Constrained Bilinear Saddle-Point Problem -/

section SimulationExample1

/-- Closed centered hypercube `[-r, r]^{10}` in `EuclideanSpace ℝ (Fin 10)`. -/
def simBox10 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 10)) :=
  {x | ∀ i : Fin 10, x i ∈ Set.Icc (-r) r}
/-- Definitional unfolding of `simBox10`. -/
theorem simBox10_def (r : ℝ) :
    simBox10 r = {x : EuclideanSpace ℝ (Fin 10) | ∀ i : Fin 10, x i ∈ Set.Icc (-r) r} := rfl
/-- Coordinatewise characterization of membership in `simBox10 r`. -/
@[simp, grind =] theorem mem_simBox10_iff {r : ℝ} {x : EuclideanSpace ℝ (Fin 10)} :
    x ∈ simBox10 r ↔ ∀ i : Fin 10, x i ∈ Set.Icc (-r) r := Iff.rfl
/-- Nonemptiness of `simBox10 r` whenever `0 ≤ r`. -/
theorem nonempty_simBox10 {r : ℝ} (hr : 0 ≤ r) : (simBox10 r).Nonempty :=
  ⟨0, fun _ ↦ ⟨neg_nonpos.mpr hr, hr⟩⟩
/-- Closedness of `simBox10 r` in `EuclideanSpace ℝ (Fin 10)`. -/
theorem isClosed_simBox10 (r : ℝ) : IsClosed (simBox10 r) := by
  rw [show simBox10 r = ⋂ i : Fin 10, (fun x : EuclideanSpace ℝ (Fin 10) ↦ x i) ⁻¹' Set.Icc (-r) r
    by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
/-- Convexity of `simBox10 r` over `ℝ`. -/
theorem convex_simBox10 (r : ℝ) : Convex ℝ (simBox10 r) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-r) r (hx i) (hy i) ha hb hab

private lemma zero_mem_simBox10 {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin 10)) ∈ simBox10 r := fun _ ↦ ⟨neg_nonpos.mpr hr, hr⟩

/-- `(0, 0)` is a saddle point of `bilinearSaddleObj B` on `simBox10 5 × simBox10 2` with
saddle value `0`. -/
theorem simEx1_isSaddlePointOn_zero (B : Matrix (Fin 10) (Fin 10) ℝ) :
    IsSaddlePointOn (simBox10 5) (simBox10 2) (bilinearSaddleObj B) 0 0 ∧
      bilinearSaddleObj B 0 0 = 0 :=
  ⟨fun _ _ _ _ ↦ by simp only [bilinearSaddleObj_def, map_zero, inner_zero_left, inner_zero_right,
      le_refl], by simp only [bilinearSaddleObj_def, map_zero, inner_zero_left]⟩

private lemma continuous_bilinearSaddleObj (B : Matrix (Fin 10) (Fin 10) ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 10) × EuclideanSpace ℝ (Fin 10) ↦
      bilinearSaddleObj B p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 10) × EuclideanSpace ℝ (Fin 10) ↦
      bilinearSaddleObj B p.1 p.2) = fun p ↦ ⟪p.1, (Matrix.toEuclideanLin B).toContinuousLinearMap
        p.2⟫_ℝ from funext fun p ↦ bilinearSaddleObj_def B p.1 p.2]
  exact continuous_fst.inner ((Matrix.toEuclideanLin B).toContinuousLinearMap.continuous.comp
    continuous_snd)

private lemma saddlePoint_bilinearSaddleObj_eq_zero {B : Matrix (Fin 10) (Fin 10) ℝ}
    {xInf yInf : EuclideanSpace ℝ (Fin 10)} (hx : xInf ∈ simBox10 5) (hy : yInf ∈ simBox10 2)
    (hs : IsSaddlePointOn (simBox10 5) (simBox10 2) (bilinearSaddleObj B) xInf yInf) :
    bilinearSaddleObj B xInf yInf = 0 := by
  have h1 := hs 0 (zero_mem_simBox10 (by norm_num)) yInf hy
  have h2 := hs xInf hx 0 (zero_mem_simBox10 (by norm_num))
  simp only [bilinearSaddleObj_def, map_zero, inner_zero_left, inner_zero_right] at h1 h2
  exact le_antisymm h1 h2

/-- Global OGDA convergence on `simBox10 5 × simBox10 2` for `bilinearSaddleObj B` under
`0 < α` and `4 * α * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 1`: iterates from any
`(x₀, y₀)` converge to a saddle point with $O(1/T)$ ergodic gaps and objective limit `0`. -/
theorem simEx1_ogda_convergence (B : Matrix (Fin 10) (Fin 10) ℝ) {α : ℝ} (hα : 0 < α)
    (hstep : 4 * α * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 1)
    (x₀ y₀ : EuclideanSpace ℝ (Fin 10)) :
    (let X := simBox10 5; let Y := simBox10 2
    let hne5 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5)
    let hne2 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2)
    let xSeq := primalDualOgdaX X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5)
      Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2)
      (bilinearSaddleObj B) α x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5)
      Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2)
      (bilinearSaddleObj B) α x₀ x₀ y₀ y₀
    let xHat := ergodicAvg fun k ↦ xSeq (k + 1); let yHat := ergodicAvg fun k ↦ ySeq (k + 1)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y (bilinearSaddleObj B) xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ T : ℕ, 1 ≤ T → let C := (2 * α * (T : ℝ))⁻¹ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)
      (0 ≤ bilinearSaddleObj B (xHat T) 0 - bilinearSaddleObj B 0 (yHat T) ∧
        bilinearSaddleObj B (xHat T) 0 - bilinearSaddleObj B 0 (yHat T) ≤ C) ∧
      (0 ≤ bilinearSaddleObj B (xHat T) 0 ∧ bilinearSaddleObj B (xHat T) 0 ≤ C) ∧
      (0 ≤ -bilinearSaddleObj B 0 (yHat T) ∧ -bilinearSaddleObj B 0 (yHat T) ≤ C)) ∧
    Tendsto (fun T ↦ bilinearSaddleObj B (xHat T) (yHat T)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ bilinearSaddleObj B (xSeq k) (ySeq k)) atTop (𝓝 0)) := by
  let hne5 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5); let hcv5 := convex_simBox10 5
  let hne2 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2); let hcv2 := convex_simBox10 2
  obtain ⟨⟨xInf, hxInf, yInf, hyInf, hsInf, hlimX, hlimY⟩, hgaps⟩ :=
    saddle_ogda_convergence_of_lipschitz_global hne5 (isClosed_simBox10 5) hcv5 hne2
      (isClosed_simBox10 2) hcv2 (fun y _ ↦ convexOn_bilinearSaddleObj_fst B hcv5 y)
      (fun x _ ↦ concaveOn_bilinearSaddleObj_snd B x hcv2)
      (fun x _ y _ ↦ differentiableAt_bilinearSaddleObj_fst B x y)
      (fun x _ y _ ↦ differentiableAt_bilinearSaddleObj_snd B x y)
      ⟨0, zero_mem_simBox10 (by norm_num), 0, zero_mem_simBox10 (by norm_num),
        (simEx1_isSaddlePointOn_zero B).1⟩
      (norm_saddleOperator_bilinearSaddleObj_sub_le B) hα (by linarith) x₀ y₀
  have h0 := hgaps 0 (zero_mem_simBox10 (by norm_num)) 0 (zero_mem_simBox10 (by norm_num))
    (simEx1_isSaddlePointOn_zero B).1
  simp only [(simEx1_isSaddlePointOn_zero B).2, sub_zero, zero_sub] at h0
  have hobj := (continuous_bilinearSaddleObj B).continuousAt.tendsto.comp (hlimX.prodMk_nhds hlimY)
  rw [saddlePoint_bilinearSaddleObj_eq_zero hxInf hyInf hsInf] at hobj
  exact ⟨⟨xInf, hxInf, yInf, hyInf, hsInf, hlimX, hlimY⟩, h0.1, h0.2, hobj⟩

/-- Global EG convergence on `simBox10 5 × simBox10 2` for `bilinearSaddleObj B` under
`0 < α` and `2 * α * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 1`: iterates from any
`(x₀, y₀)` converge to a saddle point with $O(1/T)$ ergodic gaps and objective limit `0`. -/
theorem simEx1_eg_convergence (B : Matrix (Fin 10) (Fin 10) ℝ) {α : ℝ} (hα : 0 < α)
    (hstep : 2 * α * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 1)
    (x₀ y₀ : EuclideanSpace ℝ (Fin 10)) :
    (let X := simBox10 5; let Y := simBox10 2
    let hne5 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5)
    let hne2 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2)
    let xSeq := primalDualEgX X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5)
      Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B) α x₀ y₀
    let ySeq := primalDualEgY X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5)
      Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B) α x₀ y₀
    let xHat := ergodicAvg (primalDualEgMidX X hne5 (isClosed_simBox10 5).isComplete
      (convex_simBox10 5) Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2)
      (bilinearSaddleObj B) α x₀ y₀)
    let yHat := ergodicAvg (primalDualEgMidY X hne5 (isClosed_simBox10 5).isComplete
      (convex_simBox10 5) Y hne2 (isClosed_simBox10 2).isComplete (convex_simBox10 2)
      (bilinearSaddleObj B) α x₀ y₀)
    (∃ xInf ∈ X, ∃ yInf ∈ Y, IsSaddlePointOn X Y (bilinearSaddleObj B) xInf yInf ∧
      Tendsto xSeq atTop (𝓝 xInf) ∧ Tendsto ySeq atTop (𝓝 yInf)) ∧
    (∀ T : ℕ, 1 ≤ T → let C := (2 * α * (T : ℝ))⁻¹ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)
      (0 ≤ bilinearSaddleObj B (xHat T) 0 - bilinearSaddleObj B 0 (yHat T) ∧
        bilinearSaddleObj B (xHat T) 0 - bilinearSaddleObj B 0 (yHat T) ≤ C) ∧
      (0 ≤ bilinearSaddleObj B (xHat T) 0 ∧ bilinearSaddleObj B (xHat T) 0 ≤ C) ∧
      (0 ≤ -bilinearSaddleObj B 0 (yHat T) ∧ -bilinearSaddleObj B 0 (yHat T) ≤ C)) ∧
    Tendsto (fun T ↦ bilinearSaddleObj B (xHat T) (yHat T)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ bilinearSaddleObj B (xSeq k) (ySeq k)) atTop (𝓝 0)) := by
  let hne5 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5); let hcv5 := convex_simBox10 5
  let hne2 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2); let hcv2 := convex_simBox10 2
  obtain ⟨⟨xInf, hxInf, yInf, hyInf, hsInf, hlimX, hlimY⟩, hgaps⟩ :=
    saddle_eg_convergence_of_lipschitz_global hne5 (isClosed_simBox10 5) hcv5 hne2
      (isClosed_simBox10 2) hcv2 (fun y _ ↦ convexOn_bilinearSaddleObj_fst B hcv5 y)
      (fun x _ ↦ concaveOn_bilinearSaddleObj_snd B x hcv2)
      (fun x _ y _ ↦ differentiableAt_bilinearSaddleObj_fst B x y)
      (fun x _ y _ ↦ differentiableAt_bilinearSaddleObj_snd B x y)
      ⟨0, zero_mem_simBox10 (by norm_num), 0, zero_mem_simBox10 (by norm_num),
        (simEx1_isSaddlePointOn_zero B).1⟩
      (norm_saddleOperator_bilinearSaddleObj_sub_le B) hα (by linarith) x₀ y₀
  have h0 := hgaps 0 (zero_mem_simBox10 (by norm_num)) 0 (zero_mem_simBox10 (by norm_num))
    (simEx1_isSaddlePointOn_zero B).1
  simp only [(simEx1_isSaddlePointOn_zero B).2, sub_zero, zero_sub] at h0
  have hobj := (continuous_bilinearSaddleObj B).continuousAt.tendsto.comp (hlimX.prodMk_nhds hlimY)
  rw [saddlePoint_bilinearSaddleObj_eq_zero hxInf hyInf hsInf] at hobj
  exact ⟨⟨xInf, hxInf, yInf, hyInf, hsInf, hlimX, hlimY⟩, h0.1, h0.2, hobj⟩

/-- Specialization of `simEx1_ogda_convergence` and `simEx1_eg_convergence` to `α = 1 / 100`
and initialization `x₀ = y₀ = WithLp.toLp 2 (fun _ ↦ 10)`. -/
theorem simEx1_paper_convergence (B : Matrix (Fin 10) (Fin 10) ℝ) :
    (let X := simBox10 5; let Y := simBox10 2
    let hne5 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5)
    let hne2 := nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2)
    let z₁₀ : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 (fun _ ↦ 10)
    (‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 25 →
      Tendsto (fun k ↦ bilinearSaddleObj B
        (primalDualOgdaX X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5) Y hne2
          (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B)
          (1 / 100) z₁₀ z₁₀ z₁₀ z₁₀ k)
        (primalDualOgdaY X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5) Y hne2
          (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B)
          (1 / 100) z₁₀ z₁₀ z₁₀ z₁₀ k)) atTop (𝓝 0)) ∧
    (‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ < 50 →
      Tendsto (fun k ↦ bilinearSaddleObj B
        (primalDualEgX X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5) Y hne2
          (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B)
          (1 / 100) z₁₀ z₁₀ k)
        (primalDualEgY X hne5 (isClosed_simBox10 5).isComplete (convex_simBox10 5) Y hne2
          (isClosed_simBox10 2).isComplete (convex_simBox10 2) (bilinearSaddleObj B)
          (1 / 100) z₁₀ z₁₀ k)) atTop (𝓝 0))) :=
  ⟨fun hB ↦ (simEx1_ogda_convergence B (α := 1 / 100) (by norm_num) (by linarith) _ _).2.2.2,
   fun hB ↦ (simEx1_eg_convergence B (α := 1 / 100) (by norm_num) (by linarith) _ _).2.2.2⟩

private lemma hilbertProjection_simBox10 {r : ℝ} (hr : 0 ≤ r)
    {hne : (simBox10 r).Nonempty} {hcomp : IsComplete (simBox10 r)} {hconv : Convex ℝ (simBox10 r)}
    (u : EuclideanSpace ℝ (Fin 10)) (i : Fin 10) :
    GameTheory.hilbertProjection (simBox10 r) hne hcomp hconv u i = max (-r) (min r (u i)) := by
  let p : EuclideanSpace ℝ (Fin 10) := WithLp.toLp 2 fun j ↦ max (-r) (min r (u j))
  have hp : p = GameTheory.hilbertProjection (simBox10 r) hne hcomp hconv u := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun j ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, RCLike.conj_to_real, p, mul_comm]
    rcases le_total (u j) (-r) with hua | hau
    · rw [max_eq_left (min_le_of_right_le hua)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hua) (sub_nonneg.mpr (hy j).1)
    · rcases le_total (u j) r with hub | hbu
      · rw [min_eq_right hub, max_eq_right hau, sub_self, zero_mul]
      · rw [min_eq_left hbu, max_eq_right (by linarith)]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbu) (sub_nonpos.mpr (hy j).2)
  simpa [p] using congrFun (congrArg WithLp.ofLp hp.symm) i

private lemma rect_gda_step_sq_ge_four (α : ℝ) {u v : ℝ} (huv : 4 ≤ u ^ 2 + v ^ 2) :
    4 ≤ (max (-5 : ℝ) (min 5 (u - α * v))) ^ 2 + (max (-2 : ℝ) (min 2 (v + α * u))) ^ 2 := by
  set u' := max (-5 : ℝ) (min 5 (u - α * v)); set v' := max (-2 : ℝ) (min 2 (v + α * u))
  rcases le_or_gt (u - α * v) (-5) with hu1 | hu1
  · rw [show u' = -5 by simp [u', min_le_of_right_le hu1]]; nlinarith [sq_nonneg v']
  · rcases le_or_gt 5 (u - α * v) with hu2 | hu2
    · rw [show u' = 5 by simp [u', min_eq_left hu2]]; nlinarith [sq_nonneg v']
    · rcases le_or_gt (v + α * u) (-2) with hv1 | hv1
      · rw [show v' = -2 by simp [v', min_le_of_right_le hv1]]; nlinarith [sq_nonneg u']
      · rcases le_or_gt 2 (v + α * u) with hv2 | hv2
        · rw [show v' = 2 by simp [v', min_eq_left hv2]]; nlinarith [sq_nonneg u']
        · rw [show u' = u - α * v by simp [u', min_eq_right hu2.le, max_eq_right hu1.le],
            show v' = v + α * u by simp [v', min_eq_right hv2.le, max_eq_right hv1.le],
            show (u - α * v) ^ 2 + (v + α * u) ^ 2 = (1 + α ^ 2) * (u ^ 2 + v ^ 2) by ring]
          nlinarith [sq_nonneg α]

private lemma eq_zero_of_isSaddlePointOn_bilinear_one {xStar yStar : EuclideanSpace ℝ (Fin 10)}
    (hs : IsSaddlePointOn (simBox10 5) (simBox10 2)
      (bilinearSaddleObj (1 : Matrix (Fin 10) (Fin 10) ℝ)) xStar yStar) :
    xStar = 0 ∧ yStar = 0 := by
  have hmem : ∀ (r c : ℝ) (_ : |c| ≤ r) (i : Fin 10), EuclideanSpace.single i c ∈ simBox10 r :=
    fun r c hr i j ↦ by
      rw [PiLp.single_apply]; split_ifs
      · exact Set.mem_Icc.mpr (abs_le.mp hr)
      · exact Set.mem_Icc.mpr ⟨by linarith [abs_nonneg c], by linarith [abs_nonneg c]⟩
  have hx0 : ∀ i, xStar i = 0 := fun i ↦ by
    have hp := hs 0 (zero_mem_simBox10 (by norm_num)) _ (hmem 2 2 (by norm_num) i)
    have hn := hs 0 (zero_mem_simBox10 (by norm_num)) _ (hmem 2 (-2) (by norm_num) i)
    simp only [bilinearSaddleObj_def, Matrix.toLpLin_one, LinearMap.id_apply, inner_zero_left,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hp hn; linarith
  have hy0 : ∀ i, yStar i = 0 := fun i ↦ by
    have hp := hs _ (hmem 5 5 (by norm_num) i) 0 (zero_mem_simBox10 (by norm_num))
    have hn := hs _ (hmem 5 (-5) (by norm_num) i) 0 (zero_mem_simBox10 (by norm_num))
    simp only [bilinearSaddleObj_def, Matrix.toLpLin_one, LinearMap.id_apply, map_zero,
      inner_zero_right, EuclideanSpace.inner_single_left, RCLike.conj_to_real] at hp hn; linarith
  exact ⟨by ext i; exact hx0 i, by ext i; exact hy0 i⟩

/-- Concrete non-convergence separation lemma for projected GDA (`forwardGradSeq`) on
`simBox10 5 × simBox10 2` with `B = 1`: for any `α > 0` and any initialization `(x₀, y₀)` with
`4 ≤ x₀ i ^ 2 + y₀ i ^ 2` at some coordinate `i` (including `x₀ = y₀ = WithLp.toLp 2 (fun _ ↦ 10)`
and `(5, 0)`), every GDA iterate satisfies `4 ≤ ‖z_k‖ ^ 2`, and `z_k` diverges. -/
theorem simEx1_gda_nonconvergence {α : ℝ} (hα : 0 < α)
    {x₀ y₀ : EuclideanSpace ℝ (Fin 10)} (hinit : ∃ i : Fin 10, 4 ≤ x₀ i ^ 2 + y₀ i ^ 2) :
    (let X := simBox10 5; let Y := simBox10 2; let K := prodSetLp X Y
    let hneK := nonempty_prodSetLp (nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5))
      (nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2))
    let hcompK := isComplete_prodSetLp (isClosed_simBox10 5).isComplete
      (isClosed_simBox10 2).isComplete
    let hconvK := convex_prodSetLp (convex_simBox10 5) (convex_simBox10 2)
    let F := saddleOperator (bilinearSaddleObj (1 : Matrix (Fin 10) (Fin 10) ℝ))
    let zSeq := forwardGradSeq K hneK hcompK hconvK F α (WithLp.toLp 2 (x₀, y₀))
    (∀ k : ℕ, 4 ≤ ‖zSeq k‖ ^ 2) ∧ ∀ zInf, ¬ Tendsto zSeq atTop (𝓝 zInf)) := by
  intro X Y K hneK hcompK hconvK F zSeq; obtain ⟨i₀, hi₀⟩ := hinit
  have hF_eq : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin 10) × EuclideanSpace ℝ (Fin 10)),
      F z = WithLp.toLp 2 (z.snd, -z.fst) := fun z ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (by change (F z).fst = z.snd
        rw [saddleOperator_fst, gradient_bilinearSaddleObj_fst, Matrix.toLpLin_one]; rfl)
    (by change (F z).snd = -z.fst
        rw [saddleOperator_snd, gradient_bilinearSaddleObj_snd, Matrix.transpose_one,
          Matrix.toLpLin_one]; rfl)
  have hinv : ∀ k : ℕ, 4 ≤ (zSeq k).fst i₀ ^ 2 + (zSeq k).snd i₀ ^ 2 := fun k ↦ by
    induction k with
    | zero => simpa [zSeq, forwardGradSeq_zero] using hi₀
    | succ m hm =>
        dsimp only [zSeq]
        rw [forwardGradSeq_succ,
          hilbertProjection_prodSetLp (nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 5))
            (isClosed_simBox10 5).isComplete (convex_simBox10 5)
            (nonempty_simBox10 (by norm_num : (0 : ℝ) ≤ 2))
            (isClosed_simBox10 2).isComplete (convex_simBox10 2)]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        rw [hilbertProjection_simBox10 (by norm_num : (0 : ℝ) ≤ 5),
          hilbertProjection_simBox10 (by norm_num : (0 : ℝ) ≤ 2),
          WithLp.sub_fst, WithLp.smul_fst, WithLp.sub_snd, WithLp.smul_snd, hF_eq]
        simpa [WithLp.toLp_fst, WithLp.toLp_snd, sub_eq_add_neg] using rect_gda_step_sq_ge_four α hm
  have hnorm4 : ∀ k : ℕ, 4 ≤ ‖zSeq k‖ ^ 2 := fun k ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have h1 := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(zSeq k).fst i‖) (Finset.mem_univ i₀)
    have h2 := Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(zSeq k).snd i‖) (Finset.mem_univ i₀)
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2 ⊢; linarith [hinv k]
  refine ⟨hnorm4, fun zInf hlim ↦ ?_⟩
  have hzInf_mem : zInf ∈ K :=
    (isClosed_prodSetLp (isClosed_simBox10 5) (isClosed_simBox10 2)).mem_of_tendsto hlim <| by
      filter_upwards [eventually_ge_atTop 1] with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      dsimp only [zSeq]; rw [forwardGradSeq_succ]; exact GameTheory.hilbertProjection_mem _ _ _ _ _
  have hF_cont : Continuous F := by
    rw [funext hF_eq]
    have hc := WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 10)) (EuclideanSpace ℝ (Fin 10))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_snd.comp hc).prodMk (continuous_fst.comp hc).neg)
  have hT_lim : Tendsto (fun k ↦ zSeq (k + 1)) atTop
      (𝓝 (GameTheory.hilbertProjection K hneK hcompK hconvK (zInf - α • F zInf))) := by
    simp_rw [show ∀ k, zSeq (k + 1) =
        GameTheory.hilbertProjection K hneK hcompK hconvK (zSeq k - α • F (zSeq k)) from
      fun k ↦ forwardGradSeq_succ K hneK hcompK hconvK F α (WithLp.toLp 2 (x₀, y₀)) k]
    exact (GameTheory.continuous_hilbertProjection K hneK hcompK hconvK).continuousAt.tendsto.comp
      (hlim.sub (tendsto_const_nhds.smul (hF_cont.continuousAt.tendsto.comp hlim)))
  have hvi : GameTheory.IsVariationalInequalitySol K F zInf :=
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hneK hcompK hconvK hα).mpr
      (tendsto_nhds_unique hT_lim ((tendsto_add_atTop_iff_nat 1).mpr hlim))
  obtain ⟨hx0, hy0⟩ := eq_zero_of_isSaddlePointOn_bilinear_one <|
    (isSaddlePointOn_iff_saddleOperator_vi hzInf_mem.1 hzInf_mem.2
      (fun y _ ↦ convexOn_bilinearSaddleObj_fst 1 (convex_simBox10 5) y)
      (fun x _ ↦ concaveOn_bilinearSaddleObj_snd 1 x (convex_simBox10 2))
      (differentiableAt_bilinearSaddleObj_fst 1 zInf.fst zInf.snd)
      (differentiableAt_bilinearSaddleObj_snd 1 zInf.fst zInf.snd)).mpr hvi
  have hz0 : zInf = 0 := WithLp.ofLp_injective 2 (Prod.ext hx0 hy0)
  linarith [ge_of_tendsto (by simpa [hz0] using (hlim.norm).pow 2 :
    Tendsto (fun k ↦ ‖zSeq k‖ ^ 2) atTop (𝓝 0)) (Eventually.of_forall hnorm4)]

end SimulationExample1

/-! ### Section V, Example 2 — Logistic-Linear Resource Allocation Objective -/

section SimulationExample2

/-- One-dimensional logistic-linear local cost function
`u ↦ a * u 0 + b * Real.log (1 + Real.exp (c * u 0))` on `EuclideanSpace ℝ (Fin 1)`. -/
def simEx2Obj (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  a * u 0 + b * Real.log (1 + Real.exp (c * u 0))
/-- Definitional unfolding of `simEx2Obj`. -/
theorem simEx2Obj_def (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    simEx2Obj a b c u = a * u 0 + b * Real.log (1 + Real.exp (c * u 0)) := rfl
/-- Evaluation formula for `simEx2Obj a b c`. -/
@[simp, grind =] theorem simEx2Obj_apply (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    simEx2Obj a b c u = a * u 0 + b * Real.log (1 + Real.exp (c * u 0)) := rfl

private def simEx2Scalar (a b c t : ℝ) : ℝ := a * t + b * Real.log (1 + Real.exp (c * t))
private def simEx2Deriv (a b c t : ℝ) : ℝ := a + b * c * Real.exp (c * t) / (1 + Real.exp (c * t))

private lemma hasDerivAt_simEx2Scalar (a b c t : ℝ) :
    HasDerivAt (simEx2Scalar a b c) (simEx2Deriv a b c t) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have hlog := (((Real.hasDerivAt_exp (c * t)).comp t hc).const_add 1).log
    (add_pos zero_lt_one (Real.exp_pos (c * t))).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  convert hlin.add (hlog.const_mul b) using 1
  · funext s; dsimp [simEx2Scalar, Function.comp]
  · dsimp [simEx2Deriv, Function.comp]; ring

private lemma hasDerivAt_simEx2Deriv (a b c t : ℝ) :
    HasDerivAt (simEx2Deriv a b c)
      (b * c ^ 2 * Real.exp (c * t) / (1 + Real.exp (c * t)) ^ 2) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have he := (Real.hasDerivAt_exp (c * t)).comp t hc
  convert ((he.div (he.const_add 1) (add_pos zero_lt_one (Real.exp_pos _)).ne').const_mul
    (b * c)).const_add a using 1
  · funext s; dsimp [simEx2Deriv, Function.comp]; ring
  · dsimp [simEx2Deriv, Function.comp]; ring

private lemma hasGradientAt_simEx2Obj (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (simEx2Obj a b c) (WithLp.toLp 2 ![simEx2Deriv a b c (u 0)]) u := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  refine ((hasDerivAt_simEx2Scalar a b c (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun du ↦ ?_)
  simp [p0, PiLp.inner_apply]; ring

/-- Global differentiability of `simEx2Obj a b c` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem differentiable_simEx2Obj (a b c : ℝ) : Differentiable ℝ (simEx2Obj a b c) :=
  fun u ↦ (hasGradientAt_simEx2Obj a b c u).differentiableAt

/-- Exact gradient formula for `simEx2Obj a b c`. -/
theorem gradient_simEx2Obj (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    gradient (simEx2Obj a b c) u =
      WithLp.toLp 2 ![a + b * c * Real.exp (c * u 0) / (1 + Real.exp (c * u 0))] :=
  (hasGradientAt_simEx2Obj a b c u).gradient

/-- Global convexity of `simEx2Obj a b c` on `Set.univ` whenever `0 ≤ b`. -/
theorem convexOn_simEx2Obj (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) :
    ConvexOn ℝ Set.univ (simEx2Obj a b c) := by
  have hmono : Monotone (deriv (simEx2Scalar a b c)) := by
    rw [show deriv (simEx2Scalar a b c) = simEx2Deriv a b c from
      funext fun t ↦ (hasDerivAt_simEx2Scalar a b c t).deriv]
    refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_simEx2Deriv a b c t).differentiableAt) ?_
    intro t; rw [(hasDerivAt_simEx2Deriv a b c t).deriv]; positivity
  have hconv := (hmono.monotoneOn _).convexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_simEx2Scalar a b c t).continuousAt).continuousOn
    (fun t _ ↦ (hasDerivAt_simEx2Scalar a b c t).differentiableAt.differentiableWithinAt)
  exact ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ by
    simpa [simEx2Obj, simEx2Scalar] using
      hconv.2 (Set.mem_univ (u 0)) (Set.mem_univ (v 0)) hs ht hst⟩

/-- Global `(b * c ^ 2 / 4)`-Lipschitz gradient bound for `simEx2Obj a b c` whenever `0 ≤ b`. -/
theorem norm_gradient_simEx2Obj_sub_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (simEx2Obj a b c) u - gradient (simEx2Obj a b c) v‖ ≤
      (b * c ^ 2 / 4) * ‖u - v‖ := by
  rw [gradient_simEx2Obj, gradient_simEx2Obj]
  have hbd : ∀ t : ℝ, ‖b * c ^ 2 * Real.exp (c * t) / (1 + Real.exp (c * t)) ^ 2‖ ≤
      b * c ^ 2 / 4 := fun t ↦ by
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4 : 4 * Real.exp (c * t) ≤ (1 + Real.exp (c * t)) ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.exp (c * t))]
    nlinarith [mul_nonneg hb (sq_nonneg c)]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_simEx2Deriv a b c t).hasDerivWithinAt)
    (fun t _ ↦ hbd t) (Set.mem_univ (v 0)) (Set.mem_univ (u 0))
  have hsq : ‖WithLp.toLp 2 ![simEx2Deriv a b c (u 0)] -
      WithLp.toLp 2 ![simEx2Deriv a b c (v 0)]‖ ^ 2 =
      ‖simEx2Deriv a b c (u 0) - simEx2Deriv a b c (v 0)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp
  have hnorm : ‖WithLp.toLp 2 ![simEx2Deriv a b c (u 0)] -
      WithLp.toLp 2 ![simEx2Deriv a b c (v 0)]‖ ≤
      ‖simEx2Deriv a b c (u 0) - simEx2Deriv a b c (v 0)‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![simEx2Deriv a b c (u 0)] -
      WithLp.toLp 2 ![simEx2Deriv a b c (v 0)]),
      norm_nonneg (simEx2Deriv a b c (u 0) - simEx2Deriv a b c (v 0))]
  exact hnorm.trans (hmvt.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) 0)
    (by positivity)))

/-- Slater interior membership of `0` inside the product box `∏ i, [-1, 1]`. -/
theorem simEx2_slater_feasible (N : ℕ) :
    let Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc (-1 : ℝ) 1}
    (0 : ConsensusSpace N 1) ∈ interior (piSetLp _ Ω) := by
  intro Ω; rw [mem_interior_piSetLp_iff]; intro i
  refine mem_interior.mpr ⟨{u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Ioo (-1 : ℝ) 1},
    fun u hu ↦ Set.Ioo_subset_Icc_self hu,
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0), ?_⟩
  simp only [Set.mem_ofPred_eq, PiLp.zero_apply, Set.mem_Ioo]; norm_num

/-- Under connected communication graph `G`, `0 ≤ b i`, balanced demand `∑ i, d i = 0`, and
some nonzero scalar coupling weight `W i₀ 0 0 ≠ 0`, the Example 2 resource allocation problem admits
both an optimal primal solution and a saddle point of `resourceModLag G h W d`. -/
theorem simEx2_exists_saddlePoint {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (a b c : Fin N → ℝ) (hb : ∀ i, 0 ≤ b i)
    (W : ∀ _ : Fin N, Matrix (Fin 1) (Fin 1) ℝ) (hW : ∃ i₀ : Fin N, W i₀ 0 0 ≠ 0)
    (d : ConsensusSpace N 1) (hd : ∑ i : Fin N, d i = 0) :
    let Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ {u : EuclideanSpace ℝ (Fin 1) | u 0 ∈ Set.Icc (-1 : ℝ) 1}
    let h : ∀ _ : Fin N, EuclideanSpace ℝ (Fin 1) → ℝ := fun i ↦ simEx2Obj (a i) (b i) (c i)
    ∃ yStar zStar lamStar, IsResourceAllocSol Ω h W d yStar ∧
      IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
        (resourceModLag G h W d) (WithLp.toLp 2 (yStar, zStar)) lamStar := by
  intro Ω h
  let K : Set (ConsensusSpace N 1) :=
    {y ∈ piSetLp _ Ω | ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) = ∑ i : Fin N, d i}
  have hΩ_conv : ∀ i : Fin N, Convex ℝ (Ω i) := fun _ x hx y hy s t hs ht hst ↦
    convex_Icc (-1 : ℝ) 1 hx hy hs ht hst
  have h0_int : (0 : ConsensusSpace N 1) ∈ interior (piSetLp _ Ω) := simEx2_slater_feasible N
  have hK_cl : IsClosed K := by
    change IsClosed (piSetLp _ Ω ∩ {y : ConsensusSpace N 1 |
      ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) = ∑ i : Fin N, d i})
    refine (isClosed_piSetLp fun _ ↦
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
        (Matrix.toEuclideanLin (W i)).toContinuousLinearMap.continuous.comp
          (PiLp.continuous_apply 2 _ i)) continuous_const)
  have hK_bdd : K ⊆ Metric.closedBall (0 : ConsensusSpace N 1) (Real.sqrt N) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_; rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin N, ‖y i‖ ^ 2
        = ∑ i : Fin N, (y i 0) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hyi : y i 0 ∈ Set.Icc (-1 : ℝ) 1 := mem_piSetLp_iff.mp hy.1 i
          rw [Set.mem_Icc] at hyi; nlinarith [hyi.1, hyi.2]
      _ = N := by simp
  have hobj_cont : Continuous (resourceObj h) := by
    rw [resourceObj_def h]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (differentiable_simEx2Obj (a i) (b i) (c i)).continuous.comp (PiLp.continuous_apply 2 _ i)
  have hK_cmp : IsCompact K :=
    (isCompact_closedBall (0 : ConsensusSpace N 1) (Real.sqrt N)).of_isClosed_subset hK_cl hK_bdd
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ :=
    hK_cmp.exists_isMinOn ⟨0, ⟨interior_subset h0_int, by simp [hd]⟩⟩ hobj_cont.continuousOn
  have hopt : IsResourceAllocSol Ω h W d yStar :=
    ⟨hyStar_mem.1, hyStar_mem.2, fun y hy hy_eq ↦ hyStar_min ⟨hy, hy_eq⟩⟩
  have hsurj : Function.Surjective
      (fun y : ResourceSpace (fun _ : Fin N ↦ 1) ↦
        ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i)) := fun v ↦ by
    obtain ⟨i₀, hi₀⟩ := hW
    refine ⟨WithLp.toLp 2 fun i ↦ if i = i₀ then WithLp.toLp 2 ![v 0 / W i₀ 0 0] else 0, ?_⟩
    dsimp only; rw [Finset.sum_eq_single i₀]
    · ext k; fin_cases k
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        mul_div_cancel₀ _ hi₀]
    · intro i _ hi; simp [hi]
    · intro hi; exact (hi (Finset.mem_univ i₀)).elim
  have hslater := zero_mem_interior_resourceConstraint_of_slater (Ω := Ω) (W := W) (d := d)
    ⟨0, h0_int, by simp [hd]⟩ hsurj
  obtain ⟨zStar, lamStar, hsaddle⟩ := exists_isSaddlePointOn_resourceModLag_of_slater
    hG hΩ_conv (fun i ↦ (convexOn_simEx2Obj (a i) (hb i) (c i)).subset (Set.subset_univ _)
      (hΩ_conv i)) hopt hslater
  exact ⟨yStar, zStar, lamStar, hopt, hsaddle⟩

end SimulationExample2

end Papers.arxiv_2307_07318
