module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Papers.arxiv_2308_14188.DeepONet
public import Papers.arxiv_2308_14188.TwoScaleHomogenization

import Mathlib.Analysis.Calculus.Taylor

/-!
# Patch-Based Deep Operator Learning, Observability Obstruction, and Finite-Difference Recovery

This module formalizes Section 4 ("Proposed Methodology", Algorithms 1 and 2, Remarks 1 and 2,
lines 209–289 of `main.tex`, Figure 2 in `patch_demon.tex`, and Figure 3 in `work_flow.tex`) of
Zecheng Zhang, Christian Moya, Wing Tat Leung, Guang Lin, and Hayden Schaeffer, *Bayesian deep
operator learning for homogenized to fine-scale maps for multiscale PDE*, `arXiv:2308.14188v1`,
under standard Lean axioms.

1. **Vanilla Operator Learning (Algorithm 1, Remark 1)**: single-sensor `vanillaDONEval`, MSE losses
   `vanillaEmpiricalLoss` and `vanillaSampledEmpiricalLoss`, zero-loss interpolation equivalence,
   bridge to `NumericalAnalysis.rootMeanSquareError`, and continuous query evaluation on `ℝ^d`.
2. **Single-Point Observability Obstruction**: whenever `ε ≠ 0` and `χ j₀ (ε⁻¹ • x₀) ≠ 0`
   (instantiated on `patchTrigCorrector`), smooth functions `u₁, u₂` with `u₁ x₀ = u₂ x₀` yield
   identical vanilla predictions yet strictly different `downscalingOperator` targets, giving a
   universal positive worst-case error lower bound across all `StackedDeepONet 1 d K`.
3. **Stencils and Patch Workflow (Figures 2–3, Algorithm 2)**: `PatchStencil`, centered `1D`
   `(2r+1)` stencils (`r = 0` vanilla, `r = 1` 3-point), centered `2D` `(2r+1) × (2r+1)` Cartesian
   patches (including the `5 × 5` Figure 2 patch centered at `(-3, 1)` with `h = 1/2`),
   `patchDONEval`, `patchEmpiricalLoss`, and `r = 0` reduction to Algorithm 1.
4. **Finite-Difference Recovery and Nested-Patch Decay (Remark 2(1))**: explicit
   `finiteDiffPatchDON1D` and `finiteDiffPatchDON` achieving zero error on quadratics (including
   `u₀(x) = (f/(2 aBar)) x (1 - x)`) and `O(ε h²)` error on `C^3` coarse inputs, stencil lifting
   `StackedDeepONet.liftPatch`, antitone infimum losses/errors under patch enlargement
   (`patchEmbed1D`, `patchEmbed2D`, `centeredCrossEmbed2D`), and strict `r = 0` to `r = 1` decay.
5. **Discretization Non-Invariance (Remark 2(2))**: branch input `finrank` mismatch for `N₁ ≠ N₂`
   and `|ε χ₀(x/ε)| |h₂/h₁ - 1| > 0` error under step-size mismatch `h₂ ≠ h₁`.

## Main declarations

* **Algorithm 1 & obstruction**: `vanillaDONEval`, `vanillaEmpiricalLoss`,
  `vanillaSampledEmpiricalLoss`, `vanillaEmpiricalLoss_nonneg`, `vanillaEmpiricalLoss_eq_zero_iff`,
  `vanillaEmpiricalLoss_eq_rootMeanSquareError_sq`, `continuous_vanillaDONEval`,
  `vanillaDONEval_eq_of_eq_at`, `patchTrigCorrector`, `vanilla_single_point_obstruction`,
  `vanilla_single_point_obstruction_trig`.
* **Algorithm 2 & patches**: `PatchStencil`, `patchNode`, `patchSample`, `patchStencilZero`,
  `patchStencil1D`, `patchStencil1D_radiusOne`, `patchStencil2D`, `patchStencil2D_fig2`,
  `patchDONEval`, `patchEmpiricalLoss`, `patchSampledEmpiricalLoss`,
  `patchEmpiricalLoss_eq_zero_iff`, `patchEmpiricalLoss_eq_rootMeanSquareError_sq`,
  `patchDONEval_zero_eq_vanillaDONEval`, `patchEmpiricalLoss_zero_eq_vanillaEmpiricalLoss`,
  `patchSampledEmpiricalLoss_zero_eq_vanillaSampledEmpiricalLoss`.
* **Recovery & monotonicity**: `finiteDiffPatchDON1D`, `patchDONEval_finiteDiffPatchDON1D_eq`,
  `patchDONEval_finiteDiffPatchDON1D_quadratic_eq`, `patchDONEval_finiteDiffPatchDON1D_homog1D_eq`,
  `abs_patchDONEval_finiteDiffPatchDON1D_sub_downscaling_le`, `centeredCrossStencil`,
  `finiteDiffPatchDON`, `patchDONEval_finiteDiffPatchDON_quadratic_eq`,
  `abs_patchDONEval_finiteDiffPatchDON_sub_downscaling_le`, `centeredCrossEmbed2D`,
  `patchDONEval_finiteDiffPatchDON2D_quadratic_eq`, `StackedDeepONet.liftPatch`,
  `patchDONEval_liftPatch`, `patchTestRelL2Error`, `patchInfEmpiricalLoss`,
  `patchInfTestRelL2Error`, `patchEmbed1D`, `patchEmbed2D`, `patchInfEmpiricalLoss_antitone`,
  `patchInfTestRelL2Error_antitone`, `patchInfEmpiricalLoss_strict_decay_zero_one_1D`,
  `patchInfTestRelL2Error_strict_decay_zero_one_1D`, `patchInfChenChenEmpiricalLoss_antitone`.
* **Discretization non-invariance**: `patchInput_finrank_ne_of_ne`,
  `patchDONEval_finiteDiffPatchDON1D_step_mismatch_eq`,
  `patchDONEval_finiteDiffPatchDON1D_step_mismatch_ne`, `patchSample_step_mismatch_ne_trig`.

## Source correspondence

* `main.tex` (`arXiv:2308.14188v1`), Section 4 (lines 209–289):
  Algorithm 1 & Remark 1 (lines 212–236) -> `vanillaDONEval`, `vanillaEmpiricalLoss`,
  `continuous_vanillaDONEval`; observability obstruction (lines 238–239) ->
  `vanilla_single_point_obstruction`, `vanilla_single_point_obstruction_trig`; Figures 2–3 &
  Algorithm 2 (lines 240–280, `patch_demon.tex`, `work_flow.tex`) -> `PatchStencil`,
  `patchStencil1D`, `patchStencil2D_fig2`, `patchDONEval`, `patchEmpiricalLoss`; Remark 2(1)
  (lines 283–286) -> `finiteDiffPatchDON1D`, `finiteDiffPatchDON`, `StackedDeepONet.liftPatch`,
  `patchInfEmpiricalLoss_antitone`, `patchInfTestRelL2Error_antitone`,
  `patchInfEmpiricalLoss_strict_decay_zero_one_1D`,
  `patchInfTestRelL2Error_strict_decay_zero_one_1D`; Remark 2(2) (lines 287–288) ->
  `patchInput_finrank_ne_of_ne`, `patchDONEval_finiteDiffPatchDON1D_step_mismatch_ne`,
  `patchSample_step_mismatch_ne_trig`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_14188

open scoped InnerProductSpace

/-! ### Part 1: Vanilla Operator Learning Without Patch (Algorithm 1) -/

section VanillaOperatorLearning

variable {d K N_p : ℕ}

/-- Pointwise single-sensor evaluation of a `StackedDeepONet 1 d K` on `u₀` at query `x`,
feeding only `u₀ x` as the `1`-dimensional branch sensor vector. -/
def vanillaDONEval (D : StackedDeepONet 1 d K) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  D.evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀ x) x

/-- Definitional unfolding of `vanillaDONEval`. -/
theorem vanillaDONEval_def (D : StackedDeepONet 1 d K) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vanillaDONEval D u₀ x = D.evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀ x) x := rfl

@[simp, grind =]
theorem vanillaDONEval_apply (D : StackedDeepONet 1 d K) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vanillaDONEval D u₀ x =
      ⟪D.branchVec (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀ x), D.trunkNet x⟫_ℝ := rfl

/-- `vanillaDONEval` coincides with `D.evalOp` on the constant sensor map `fun _ ↦ x`. -/
theorem vanillaDONEval_eq_evalOp_const (D : StackedDeepONet 1 d K)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vanillaDONEval D u₀ x = D.evalOp (fun _ : Fin 1 ↦ x) u₀ x := rfl

/-- Any two coarse functions taking the same value at `x₀` produce identical vanilla DON
predictions at `x₀`. -/
theorem vanillaDONEval_eq_of_eq_at (D : StackedDeepONet 1 d K)
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : u₀ x₀ = v₀ x₀) : vanillaDONEval D u₀ x₀ = vanillaDONEval D v₀ x₀ := by simp [h]

/-- Single-sensor empirical MSE training loss on `N_p` triplets `(u₀_obs i, x_obs i, u_obs i)`. -/
def vanillaEmpiricalLoss {Θ : Type*} (G_θ : Θ → StackedDeepONet 1 d K)
    (u₀_obs : Fin N_p → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ)
    (θ : Θ) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
    ((G_θ θ).evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀_obs i) (x_obs i) - u_obs i) ^ 2

theorem vanillaEmpiricalLoss_def {Θ : Type*} (G_θ : Θ → StackedDeepONet 1 d K)
    (u₀_obs : Fin N_p → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ)
    (θ : Θ) : vanillaEmpiricalLoss G_θ u₀_obs x_obs u_obs θ = (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
      ((G_θ θ).evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀_obs i) (x_obs i) - u_obs i) ^ 2 :=
  rfl

/-- Function-sampled single-sensor empirical MSE training loss. -/
def vanillaSampledEmpiricalLoss {Θ : Type*} (G_θ : Θ → StackedDeepONet 1 d K)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, (vanillaDONEval (G_θ θ) (u₀ i) (x_obs i) - u_obs i) ^ 2

theorem vanillaSampledEmpiricalLoss_def {Θ : Type*} (G_θ : Θ → StackedDeepONet 1 d K)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) :
    vanillaSampledEmpiricalLoss G_θ u₀ x_obs u_obs θ =
      (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, (vanillaDONEval (G_θ θ) (u₀ i) (x_obs i) - u_obs i) ^ 2 := rfl

theorem vanillaSampledEmpiricalLoss_eq_vanillaEmpiricalLoss {Θ : Type*}
    (G_θ : Θ → StackedDeepONet 1 d K) (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    vanillaSampledEmpiricalLoss G_θ u₀ x_obs u_obs θ =
      vanillaEmpiricalLoss G_θ (fun i ↦ u₀ i (x_obs i)) x_obs u_obs θ := rfl

theorem vanillaEmpiricalLoss_nonneg {Θ : Type*} (G_θ : Θ → StackedDeepONet 1 d K)
    (u₀_obs : Fin N_p → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ)
    (θ : Θ) : 0 ≤ vanillaEmpiricalLoss G_θ u₀_obs x_obs u_obs θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_p)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero-loss characterization for `vanillaEmpiricalLoss` when `N_p ≠ 0`. -/
theorem vanillaEmpiricalLoss_eq_zero_iff [NeZero N_p] {Θ : Type*}
    (G_θ : Θ → StackedDeepONet 1 d K) (u₀_obs : Fin N_p → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    vanillaEmpiricalLoss G_θ u₀_obs x_obs u_obs θ = 0 ↔ ∀ i : Fin N_p,
      (G_θ θ).evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀_obs i) (x_obs i) = u_obs i := by
  have hN : (N_p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N_p))
  rw [vanillaEmpiricalLoss_def, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Exact bridge relating `vanillaEmpiricalLoss` to `NumericalAnalysis.rootMeanSquareError`². -/
theorem vanillaEmpiricalLoss_eq_rootMeanSquareError_sq {Θ : Type*}
    (G_θ : Θ → StackedDeepONet 1 d K) (u₀_obs : Fin N_p → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    vanillaEmpiricalLoss G_θ u₀_obs x_obs u_obs θ =
      (NumericalAnalysis.rootMeanSquareError (fun i : Fin N_p ↦
        (G_θ θ).evalSensors (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀_obs i) (x_obs i)) u_obs) ^ 2 := by
  rw [vanillaEmpiricalLoss_def, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin,
    div_eq_inv_mul]

/-- Mesh-free spatial continuity: for continuous `D` and `u₀`,
`x ↦ vanillaDONEval D u₀ x` is globally continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_vanillaDONEval {D : StackedDeepONet 1 d K}
    (hBr : ∀ k : Fin K, Continuous (D.branchSubnets k)) (hTr : Continuous D.trunkNet)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : Continuous u₀) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ vanillaDONEval D u₀ x) := by
  have hsens : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u₀ x : EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ hu₀)
  exact (D.continuous_evalSensors hBr hTr).comp (hsens.prodMk continuous_id)

end VanillaOperatorLearning

/-! ### Part 2: Single-Point Observability Obstruction for Multiscale Downscaling -/

section SinglePointObstruction

private lemma coordPartial_linear_diff {d : ℕ} (c : ℝ) (j₀ j : Fin d)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin d) ↦ c * (z.ofLp j₀ - x₀.ofLp j₀)) j x =
      if j = j₀ then c else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := c • EuclideanSpace.proj j₀
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ c * (z.ofLp j₀ - x₀.ofLp j₀)) =
      fun z ↦ L z - c * x₀.ofLp j₀ := by
    ext z; simp [L, mul_sub]
  rw [hfun, coordPartial_sub L.differentiableAt (differentiableAt_const _), coordPartial_const,
    sub_zero, coordPartial_apply, L.fderiv]
  simp [L, eq_comm]

/-- Explicit periodic unit-cell corrector family `\chi_0(y) = (4\pi)^{-1} \sin(2\pi y_0)` and
`\chi_j(y) = 0` (`j \neq 0`) matching `trigCellCorrector` on `EuclideanSpace ℝ (Fin d)`. -/
def patchTrigCorrector (d : ℕ) [NeZero d] (j : Fin d) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if j = 0 then (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * y.ofLp 0) else 0

@[simp, grind =]
theorem patchTrigCorrector_apply (d : ℕ) [NeZero d] (j : Fin d)
    (y : EuclideanSpace ℝ (Fin d)) :
    patchTrigCorrector d j y =
      if j = 0 then (4 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * y.ofLp 0) else 0 := rfl

private lemma patchTrigCorrector_quarter_eq (d : ℕ) [NeZero d] {ε : ℝ} (hε : ε ≠ 0) :
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (ε / 4)
    patchTrigCorrector d 0 (ε⁻¹ • x₀) = (4 * Real.pi)⁻¹ := by
  intro x₀
  have harg : (ε⁻¹ • x₀).ofLp 0 = (1 / 4 : ℝ) := by
    simp only [x₀, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul]
    field_simp [hε]
  rw [patchTrigCorrector_apply]
  simp only [↓reduceIte, harg, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]

/-- **Single-point observability obstruction**: whenever `\varepsilon \neq 0` and there exist
`x_0 : EuclideanSpace ℝ (Fin d)` and coordinate `j_0 : Fin d` with
`\chi_{j_0}(\varepsilon^{-1} x_0) \neq 0`, there exist smooth coarse functions
`u_0^{(1)}, u_0^{(2)} : EuclideanSpace ℝ (Fin d) → ℝ` with `u_0^{(1)}(x_0) = u_0^{(2)}(x_0)`—so
every `StackedDeepONet 1 d K` produces identical vanilla predictions at `x_0`—yet strictly
distinct fine-scale targets and a universal worst-case error lower bound across all `K` and `D`. -/
theorem vanilla_single_point_obstruction {d : ℕ}
    (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin d)} {j₀ : Fin d} (hχ : χ j₀ (ε⁻¹ • x₀) ≠ 0) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ⊤ u₁ ∧ ContDiff ℝ ⊤ u₂ ∧
      u₁ x₀ = u₂ x₀ ∧
      coordPartial u₁ j₀ x₀ = 0 ∧
      coordPartial u₂ j₀ x₀ = 1 ∧
      downscalingOperator χ ε u₁ x₀ ≠ downscalingOperator χ ε u₂ x₀ ∧
      0 < (1 / 2 : ℝ) *
        |ε * χ j₀ (ε⁻¹ • x₀) * (coordPartial u₁ j₀ x₀ - coordPartial u₂ j₀ x₀)| ∧
      ∀ (K : ℕ) (D : StackedDeepONet 1 d K),
        vanillaDONEval D u₁ x₀ = vanillaDONEval D u₂ x₀ ∧
        (1 / 2 : ℝ) * |ε * χ j₀ (ε⁻¹ • x₀) * (coordPartial u₁ j₀ x₀ - coordPartial u₂ j₀ x₀)| ≤
          max |vanillaDONEval D u₁ x₀ - downscalingOperator χ ε u₁ x₀|
              |vanillaDONEval D u₂ x₀ - downscalingOperator χ ε u₂ x₀| := by
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x.ofLp j₀ - x₀.ofLp j₀
  have hu₁_smooth : ContDiff ℝ ⊤ u₁ := contDiff_const
  have hu₂_smooth : ContDiff ℝ ⊤ u₂ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j₀).contDiff.sub contDiff_const
  have heq_at : u₁ x₀ = u₂ x₀ := by simp [u₁, u₂]
  have hdu₁ : ∀ j : Fin d, coordPartial u₁ j x₀ = 0 := fun j ↦ coordPartial_const 0 j x₀
  have hdu₂ : ∀ j : Fin d, coordPartial u₂ j x₀ = if j = j₀ then 1 else 0 := fun j ↦ by
    simpa [u₂] using coordPartial_linear_diff 1 j₀ j x₀ x₀
  have hdu_ne : coordPartial u₁ j₀ x₀ ≠ coordPartial u₂ j₀ x₀ := by
    rw [hdu₁ j₀, hdu₂ j₀]; simp
  have hG₁ : downscalingOperator χ ε u₁ x₀ = 0 := by
    rw [downscalingOperator_apply]; simp_rw [hdu₁]; simp [u₁]
  have hG₂ : downscalingOperator χ ε u₂ x₀ = ε * χ j₀ (ε⁻¹ • x₀) := by
    rw [downscalingOperator_apply]; simp_rw [hdu₂]; simp [u₂]
  have hdiff_G : downscalingOperator χ ε u₁ x₀ - downscalingOperator χ ε u₂ x₀ =
      ε * χ j₀ (ε⁻¹ • x₀) * (coordPartial u₁ j₀ x₀ - coordPartial u₂ j₀ x₀) := by
    rw [hG₁, hG₂, hdu₁ j₀, hdu₂ j₀]; simp
  have hpos_coef : 0 < |ε * χ j₀ (ε⁻¹ • x₀) * (coordPartial u₁ j₀ x₀ - coordPartial u₂ j₀ x₀)| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero hε hχ) (sub_ne_zero.mpr hdu_ne))
  have hG_ne : downscalingOperator χ ε u₁ x₀ ≠ downscalingOperator χ ε u₂ x₀ := by
    intro heq; rw [heq, sub_self] at hdiff_G; rw [← hdiff_G, abs_zero] at hpos_coef
    exact lt_irrefl 0 hpos_coef
  refine ⟨u₁, u₂, hu₁_smooth, hu₂_smooth, heq_at, hdu₁ j₀, by simpa using hdu₂ j₀,
    hG_ne, by linarith, fun K D ↦ ?_⟩
  have hv_eq : vanillaDONEval D u₁ x₀ = vanillaDONEval D u₂ x₀ :=
    vanillaDONEval_eq_of_eq_at D heq_at
  refine ⟨hv_eq, ?_⟩
  have htri : |downscalingOperator χ ε u₁ x₀ - downscalingOperator χ ε u₂ x₀| ≤
      |vanillaDONEval D u₁ x₀ - downscalingOperator χ ε u₁ x₀| +
        |vanillaDONEval D u₂ x₀ - downscalingOperator χ ε u₂ x₀| := by
    have hsplit : downscalingOperator χ ε u₁ x₀ - downscalingOperator χ ε u₂ x₀ =
        (vanillaDONEval D u₂ x₀ - downscalingOperator χ ε u₂ x₀) -
          (vanillaDONEval D u₁ x₀ - downscalingOperator χ ε u₁ x₀) := by rw [hv_eq]; ring
    rw [hsplit, add_comm]
    exact abs_sub _ _
  rw [← hdiff_G]
  linarith [le_max_left |vanillaDONEval D u₁ x₀ - downscalingOperator χ ε u₁ x₀|
      |vanillaDONEval D u₂ x₀ - downscalingOperator χ ε u₂ x₀|,
    le_max_right |vanillaDONEval D u₁ x₀ - downscalingOperator χ ε u₁ x₀|
      |vanillaDONEval D u₂ x₀ - downscalingOperator χ ε u₂ x₀|]

/-- Concrete instantiation of `vanilla_single_point_obstruction` on `patchTrigCorrector d`
(`d ≥ 1`) at `x₀ = (ε / 4) • e₀`: every single-point `StackedDeepONet 1 d K` incurs worst-case
error at least `|ε| / (8 π) > 0` between `u₁` and `u₂` sharing `u₁ x₀ = u₂ x₀`. -/
theorem vanilla_single_point_obstruction_trig {d : ℕ} [NeZero d] {ε : ℝ} (hε : ε ≠ 0) :
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (ε / 4)
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ⊤ u₁ ∧ ContDiff ℝ ⊤ u₂ ∧
      u₁ x₀ = u₂ x₀ ∧
      downscalingOperator (patchTrigCorrector d) ε u₁ x₀ ≠
        downscalingOperator (patchTrigCorrector d) ε u₂ x₀ ∧
      ∀ (K : ℕ) (D : StackedDeepONet 1 d K),
        vanillaDONEval D u₁ x₀ = vanillaDONEval D u₂ x₀ ∧
        |ε| / (8 * Real.pi) ≤
          max |vanillaDONEval D u₁ x₀ - downscalingOperator (patchTrigCorrector d) ε u₁ x₀|
              |vanillaDONEval D u₂ x₀ - downscalingOperator (patchTrigCorrector d) ε u₂ x₀| := by
  intro x₀
  have hχ : patchTrigCorrector d 0 (ε⁻¹ • x₀) = (4 * Real.pi)⁻¹ :=
    patchTrigCorrector_quarter_eq d hε
  have hχ_ne : patchTrigCorrector d 0 (ε⁻¹ • x₀) ≠ 0 := by
    rw [hχ]; exact inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  obtain ⟨u₁, u₂, hs₁, hs₂, heq, hdu₁, hdu₂, hG_ne, _, hbound⟩ :=
    vanilla_single_point_obstruction (patchTrigCorrector d) hε hχ_ne
  refine ⟨u₁, u₂, hs₁, hs₂, heq, hG_ne, fun K D ↦ ?_⟩
  obtain ⟨hv, hlb⟩ := hbound K D
  refine ⟨hv, le_trans ?_ hlb⟩
  rw [hχ, hdu₁, hdu₂, zero_sub, mul_neg_one, abs_neg, abs_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  exact le_of_eq (by ring)

end SinglePointObstruction

/-! ### Part 3: Stencils, Centered Cartesian Patches, and Patch Workflow (Algorithm 2) -/

section PatchStencilsAndWorkflow

/-- General `N`-node local translation stencil in `EuclideanSpace ℝ (Fin d)`. -/
abbrev PatchStencil (N d : ℕ) : Type := Fin N → EuclideanSpace ℝ (Fin d)

/-- Spatial coordinate `x + offsets j` of the `j`-th patch node centered at `x`. -/
def patchNode {N d : ℕ} (offsets : PatchStencil N d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    EuclideanSpace ℝ (Fin d) := x + offsets j

theorem patchNode_def {N d : ℕ} (offsets : PatchStencil N d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin N) : patchNode offsets x j = x + offsets j := rfl

@[simp, grind =]
theorem patchNode_apply {N d : ℕ} (offsets : PatchStencil N d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin N) : patchNode offsets x j = x + offsets j := rfl

/-- Patch coarse-scale sample vector `\hat{u}_x = (u_0(x + \delta_j))_j` centered around `x`. -/
def patchSample {N d : ℕ} (offsets : PatchStencil N d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N) :=
  sensorDiscretize (patchNode offsets x) u₀

theorem patchSample_def {N d : ℕ} (offsets : PatchStencil N d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    patchSample offsets u₀ x = sensorDiscretize (patchNode offsets x) u₀ := rfl

@[simp, grind =]
theorem patchSample_ofLp {N d : ℕ} (offsets : PatchStencil N d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    (patchSample offsets u₀ x).ofLp j = u₀ (x + offsets j) := rfl

/-- Trivial `1`-point centered stencil `{0}` corresponding to single-point vanilla sampling. -/
def patchStencilZero (d : ℕ) : PatchStencil 1 d := fun _ ↦ 0

@[simp, grind =]
theorem patchStencilZero_apply (d : ℕ) (j : Fin 1) : patchStencilZero d j = 0 := rfl

/-- Centered `1D` `(2r + 1)`-point uniform stencil with offsets `((m : ℝ) - (r : ℝ)) * h`. -/
def patchStencil1D (r : ℕ) (h : ℝ) : PatchStencil (2 * r + 1) 1 :=
  fun m ↦ EuclideanSpace.single 0 (((m : ℝ) - (r : ℝ)) * h)

theorem patchStencil1D_def (r : ℕ) (h : ℝ) (m : Fin (2 * r + 1)) :
    patchStencil1D r h m = EuclideanSpace.single 0 (((m : ℝ) - (r : ℝ)) * h) := rfl

@[simp, grind =]
theorem patchStencil1D_ofLp (r : ℕ) (h : ℝ) (m : Fin (2 * r + 1)) :
    (patchStencil1D r h m).ofLp 0 = ((m : ℝ) - (r : ℝ)) * h := by simp [patchStencil1D]

theorem patchStencil1D_zero (h : ℝ) : patchStencil1D 0 h = patchStencilZero 1 := by
  ext m i; fin_cases m; fin_cases i; simp [patchStencil1D]

/-- For `r = 1`, `patchStencil1D 1 h` yields the three-point stencil `{x - h, x, x + h}`. -/
theorem patchStencil1D_radiusOne (h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (patchNode (patchStencil1D 1 h) x 0).ofLp 0 = x.ofLp 0 - h ∧
    (patchNode (patchStencil1D 1 h) x 1).ofLp 0 = x.ofLp 0 ∧
    (patchNode (patchStencil1D 1 h) x 2).ofLp 0 = x.ofLp 0 + h := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [patchNode] <;> ring

/-- Centered `2D` `(2r + 1) × (2r + 1)` Cartesian grid stencil. -/
def patchStencil2D (r : ℕ) (h : ℝ) : PatchStencil ((2 * r + 1) * (2 * r + 1)) 2 := fun idx ↦
  let ij := finProdFinEquiv.symm idx
  WithLp.toLp 2 (Fin.cons (((ij.1 : ℝ) - (r : ℝ)) * h)
    (Fin.cons (((ij.2 : ℝ) - (r : ℝ)) * h) finZeroElim))

@[simp, grind =]
theorem patchStencil2D_ofLp_zero (r : ℕ) (h : ℝ) (i j : Fin (2 * r + 1)) :
    (patchStencil2D r h (finProdFinEquiv (i, j))).ofLp 0 = ((i : ℝ) - (r : ℝ)) * h := by
  simp [patchStencil2D]

@[simp, grind =]
theorem patchStencil2D_ofLp_one (r : ℕ) (h : ℝ) (i j : Fin (2 * r + 1)) :
    (patchStencil2D r h (finProdFinEquiv (i, j))).ofLp 1 = ((j : ℝ) - (r : ℝ)) * h := by
  simp [patchStencil2D]

theorem patchStencil2D_zero (h : ℝ) : patchStencil2D 0 h = patchStencilZero 2 := by
  ext idx k; fin_cases idx; fin_cases k <;> simp [patchStencil2D]

/-- Explicit `5 × 5` Cartesian stencil (`r = 2, h = 1/2`) centered at `(-3, 1)`: for all
`i, j : Fin 5`, node `(i, j)` lies at `(-4 + i / 2, j / 2)`, with center `(2, 2)` at `(-3, 1)`. -/
theorem patchStencil2D_fig2 :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Fin.cons (-3 : ℝ) (Fin.cons 1 finZeroElim))
    let S := patchStencil2D 2 (1 / 2)
    (∀ i j : Fin 5,
      (patchNode S x₀ (finProdFinEquiv (i, j))).ofLp 0 = -4 + (i : ℝ) / 2 ∧
      (patchNode S x₀ (finProdFinEquiv (i, j))).ofLp 1 = (j : ℝ) / 2) ∧
    (patchNode S x₀ (finProdFinEquiv (2, 2))).ofLp 0 = -3 ∧
    (patchNode S x₀ (finProdFinEquiv (2, 2))).ofLp 1 = 1 := by
  intro x₀ S; refine ⟨fun i j ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [S, x₀]; rw [patchNode_apply, PiLp.add_apply, PiLp.toLp_apply, Fin.cons_zero,
      patchStencil2D_ofLp_zero]; norm_num; ring
  · dsimp only [S, x₀]; rw [patchNode_apply, PiLp.add_apply, PiLp.toLp_apply, Fin.cons_one,
      patchStencil2D_ofLp_one]; norm_num; ring
  · dsimp only [S, x₀]; rw [patchNode_apply, PiLp.add_apply, PiLp.toLp_apply, Fin.cons_zero,
      patchStencil2D_ofLp_zero]; norm_num
  · dsimp only [S, x₀]; rw [patchNode_apply, PiLp.add_apply, PiLp.toLp_apply, Fin.cons_one,
      patchStencil2D_ofLp_one]; norm_num

/-- Patch DeepONet evaluation on a local translation stencil `offsets` around `x`. -/
def patchDONEval {N d K : ℕ} (D : StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  D.evalSensors (patchSample offsets u₀ x) x

theorem patchDONEval_def {N d K : ℕ} (D : StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval D offsets u₀ x = D.evalSensors (patchSample offsets u₀ x) x := rfl

@[simp, grind =]
theorem patchDONEval_apply {N d K : ℕ} (D : StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval D offsets u₀ x =
      ⟪D.branchVec (patchSample offsets u₀ x), D.trunkNet x⟫_ℝ := rfl

theorem patchDONEval_eq_evalOp {N d K : ℕ} (D : StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval D offsets u₀ x = D.evalOp (patchNode offsets x) u₀ x := rfl

theorem patchDONEval_eq_sum {N d K : ℕ} (D : StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval D offsets u₀ x =
      ∑ k : Fin K, D.branchSubnets k (patchSample offsets u₀ x) * (D.trunkNet x).ofLp k :=
  D.evalSensors_eq_sum (patchSample offsets u₀ x) x

/-- Spatial continuity of `x ↦ patchDONEval D offsets u₀ x` when `D` and `u₀` are continuous. -/
theorem continuous_patchDONEval {N d K : ℕ} {D : StackedDeepONet N d K}
    (hBr : ∀ k : Fin K, Continuous (D.branchSubnets k)) (hTr : Continuous D.trunkNet)
    (offsets : PatchStencil N d) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : Continuous u₀) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ patchDONEval D offsets u₀ x) := by
  have hsample : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ patchSample offsets u₀ x) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ hu₀.comp (continuous_id.add continuous_const))
  exact (D.continuous_evalSensors hBr hTr).comp (hsample.prodMk continuous_id)

/-- Patch-based empirical MSE training loss given `N_p` triplets `(\hat{u}_i, x_i, u(x_i))`. -/
def patchEmpiricalLoss {N d K N_p : ℕ} {Θ : Type*} (G_θ : Θ → StackedDeepONet N d K)
    (u_hat : Fin N_p → EuclideanSpace ℝ (Fin N))
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, ((G_θ θ).evalSensors (u_hat i) (x_obs i) - u_obs i) ^ 2

theorem patchEmpiricalLoss_def {N d K N_p : ℕ} {Θ : Type*} (G_θ : Θ → StackedDeepONet N d K)
    (u_hat : Fin N_p → EuclideanSpace ℝ (Fin N)) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) : patchEmpiricalLoss G_θ u_hat x_obs u_obs θ =
      (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, ((G_θ θ).evalSensors (u_hat i) (x_obs i) - u_obs i) ^ 2 := rfl

/-- Coarse-function-sampled patch empirical MSE training loss on stencil `offsets`. -/
def patchSampledEmpiricalLoss {N d K N_p : ℕ} {Θ : Type*} (G_θ : Θ → StackedDeepONet N d K)
    (offsets : PatchStencil N d) (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) : ℝ :=
  (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, (patchDONEval (G_θ θ) offsets (u₀ i) (x_obs i) - u_obs i) ^ 2

theorem patchSampledEmpiricalLoss_def {N d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) : patchSampledEmpiricalLoss G_θ offsets u₀ x_obs u_obs θ =
      (N_p : ℝ)⁻¹ * ∑ i : Fin N_p, (patchDONEval (G_θ θ) offsets (u₀ i) (x_obs i) - u_obs i) ^ 2 :=
  rfl

theorem patchSampledEmpiricalLoss_eq_patchEmpiricalLoss {N d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet N d K) (offsets : PatchStencil N d)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) : patchSampledEmpiricalLoss G_θ offsets u₀ x_obs u_obs θ =
      patchEmpiricalLoss G_θ (fun i ↦ patchSample offsets (u₀ i) (x_obs i)) x_obs u_obs θ := rfl

theorem patchEmpiricalLoss_nonneg {N d K N_p : ℕ} {Θ : Type*} (G_θ : Θ → StackedDeepONet N d K)
    (u_hat : Fin N_p → EuclideanSpace ℝ (Fin N)) (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d))
    (u_obs : Fin N_p → ℝ) (θ : Θ) : 0 ≤ patchEmpiricalLoss G_θ u_hat x_obs u_obs θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_p)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero-loss characterization for `patchEmpiricalLoss` when `N_p ≠ 0`. -/
theorem patchEmpiricalLoss_eq_zero_iff {N d K N_p : ℕ} [NeZero N_p] {Θ : Type*}
    (G_θ : Θ → StackedDeepONet N d K) (u_hat : Fin N_p → EuclideanSpace ℝ (Fin N))
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    patchEmpiricalLoss G_θ u_hat x_obs u_obs θ = 0 ↔
      ∀ i : Fin N_p, (G_θ θ).evalSensors (u_hat i) (x_obs i) = u_obs i := by
  have hN : (N_p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N_p))
  rw [patchEmpiricalLoss_def, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Exact bridge relating `patchEmpiricalLoss` to `NumericalAnalysis.rootMeanSquareError`². -/
theorem patchEmpiricalLoss_eq_rootMeanSquareError_sq {N d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet N d K) (u_hat : Fin N_p → EuclideanSpace ℝ (Fin N))
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    patchEmpiricalLoss G_θ u_hat x_obs u_obs θ = (NumericalAnalysis.rootMeanSquareError
      (fun i : Fin N_p ↦ (G_θ θ).evalSensors (u_hat i) (x_obs i)) u_obs) ^ 2 := by
  rw [patchEmpiricalLoss_def, NumericalAnalysis.rootMeanSquareError_sq, Fintype.card_fin,
    div_eq_inv_mul]

/-- Exact reduction of `patchDONEval` on `patchStencilZero d` to `vanillaDONEval`. -/
theorem patchDONEval_zero_eq_vanillaDONEval {d K : ℕ} (D : StackedDeepONet 1 d K)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval D (patchStencilZero d) u₀ x = vanillaDONEval D u₀ x := by
  simp [patchDONEval, vanillaDONEval, patchSample_def, sensorDiscretize_def]

theorem patchDONEval_patchStencil1D_zero {K : ℕ} (D : StackedDeepONet 1 1 K) (h : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    patchDONEval D (patchStencil1D 0 h) u₀ x = vanillaDONEval D u₀ x := by
  rw [patchStencil1D_zero, patchDONEval_zero_eq_vanillaDONEval]

theorem patchDONEval_patchStencil2D_zero {K : ℕ} (D : StackedDeepONet 1 2 K) (h : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    patchDONEval D (patchStencil2D 0 h) u₀ x = vanillaDONEval D u₀ x := by
  rw [patchStencil2D_zero, patchDONEval_zero_eq_vanillaDONEval]

theorem patchEmpiricalLoss_zero_eq_vanillaEmpiricalLoss {d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet 1 d K) (u₀_obs : Fin N_p → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    patchEmpiricalLoss G_θ (fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u₀_obs i) x_obs u_obs θ =
      vanillaEmpiricalLoss G_θ u₀_obs x_obs u_obs θ := rfl

theorem patchSampledEmpiricalLoss_zero_eq_vanillaSampledEmpiricalLoss {d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet 1 d K) (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    patchSampledEmpiricalLoss G_θ (patchStencilZero d) u₀ x_obs u_obs θ =
      vanillaSampledEmpiricalLoss G_θ u₀ x_obs u_obs θ := by
  simp only [patchSampledEmpiricalLoss_def, vanillaSampledEmpiricalLoss_def,
    patchDONEval_zero_eq_vanillaDONEval]

end PatchStencilsAndWorkflow

/-! ### Part 4: Finite-Difference Recovery of `firstOrderFineApprox` and Monotone Patch Decay -/

section FiniteDifferenceRecovery

/-- Explicit `StackedDeepONet (2 * r + 1) 1 2` on `patchStencil1D r h` (`r ≥ 1`) implementing
central finite-difference recovery of `downscalingOperator χ ε u₀ x`. -/
def finiteDiffPatchDON1D (r : ℕ) (hr : 1 ≤ r) (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
    (ε h : ℝ) : StackedDeepONet (2 * r + 1) 1 2 where
  branchSubnets k uVec :=
    if k = 0 then uVec.ofLp ⟨r, by omega⟩
    else (uVec.ofLp ⟨r + 1, by omega⟩ - uVec.ofLp ⟨r - 1, by omega⟩) / (2 * h)
  trunkNet x :=
    WithLp.toLp 2 (Fin.cons 1 (Fin.cons (ε * χ 0 (ε⁻¹ • x)) finZeroElim))

/-- Exact pointwise formula for `patchDONEval` of `finiteDiffPatchDON1D` on `patchStencil1D r h`. -/
theorem patchDONEval_finiteDiffPatchDON1D_eq {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    patchDONEval (finiteDiffPatchDON1D r hr χ ε h) (patchStencil1D r h) u₀ x =
      u₀ x + ε * χ 0 (ε⁻¹ • x) *
        ((u₀ (x + EuclideanSpace.single 0 h) - u₀ (x - EuclideanSpace.single 0 h)) / (2 * h)) := by
  rw [patchDONEval_eq_sum, Fin.sum_univ_two]
  simp only [finiteDiffPatchDON1D, patchSample_ofLp, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, Fin.cons_zero, Fin.cons_one]
  have hr_off : patchStencil1D r h ⟨r, by omega⟩ = 0 := by ext i; fin_cases i; simp [patchStencil1D]
  have hr_plus : patchStencil1D r h ⟨r + 1, by omega⟩ = EuclideanSpace.single 0 h := by
    ext i; fin_cases i; simp [patchStencil1D]
  have hr_minus : patchStencil1D r h ⟨r - 1, by omega⟩ = -EuclideanSpace.single 0 h := by
    ext i; fin_cases i
    simp only [patchStencil1D, PiLp.neg_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [Nat.cast_sub hr]; push_cast; ring
  rw [hr_off, add_zero, hr_plus, hr_minus, ← sub_eq_add_neg]; ring

private lemma quadratic_central_diff_eq (a b c t h : ℝ) (hh : h ≠ 0) :
    let q : ℝ → ℝ := fun s ↦ a * s ^ 2 + b * s + c
    (q (t + h) - q (t - h)) / (2 * h) = 2 * a * t + b := by
  intro q
  have hdiff : q (t + h) - q (t - h) = 2 * h * (2 * a * t + b) := by dsimp only [q]; ring
  rw [hdiff, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hh)]

private lemma quadratic_coordPartial_fin1 (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    coordPartial (fun z : EuclideanSpace ℝ (Fin 1) ↦
      a * (z.ofLp 0) ^ 2 + b * z.ofLp 0 + c) 0 x = 2 * a * x.ofLp 0 + b := by
  rw [coordPartial_fin1_comp_ofLp (fun s : ℝ ↦ a * s ^ 2 + b * s + c) x]
  have hd : HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * x.ofLp 0 + b) (x.ofLp 0) :=
    (((hasDerivAt_pow 2 (x.ofLp 0)).const_mul a).add
      ((hasDerivAt_id (x.ofLp 0)).const_mul b)).add (hasDerivAt_const (x.ofLp 0) c) |>.congr_deriv
      (by ring)
  exact hd.deriv

/-- **Exact zero-error recovery on all 1D quadratic coarse functions**: for every `r ≥ 1`, `h ≠ 0`,
cell corrector `χ`, scale `ε`, and quadratic polynomial `u_0(x) = a x_0^2 + b x_0 + c`,
`finiteDiffPatchDON1D` recovers `downscalingOperator χ ε u₀ x` with **zero error** everywhere. -/
theorem patchDONEval_finiteDiffPatchDON1D_quadratic_eq {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) (hh : h ≠ 0) (a b c : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ a * (z.ofLp 0) ^ 2 + b * z.ofLp 0 + c
    patchDONEval (finiteDiffPatchDON1D r hr χ ε h) (patchStencil1D r h) u₀ x =
      downscalingOperator χ ε u₀ x := by
  intro u₀
  rw [patchDONEval_finiteDiffPatchDON1D_eq, downscalingOperator_apply, Fin.sum_univ_one]
  have hpt_plus : (x + EuclideanSpace.single (0 : Fin 1) h).ofLp 0 = x.ofLp 0 + h := by simp
  have hpt_minus : (x - EuclideanSpace.single (0 : Fin 1) h).ofLp 0 = x.ofLp 0 - h := by simp
  have hcd : (u₀ (x + EuclideanSpace.single 0 h) - u₀ (x - EuclideanSpace.single 0 h)) / (2 * h) =
      2 * a * x.ofLp 0 + b := by
    dsimp only [u₀]; rw [hpt_plus, hpt_minus]; exact quadratic_central_diff_eq a b c (x.ofLp 0) h hh
  rw [hcd, quadratic_coordPartial_fin1 a b c x]; ring

/-- **Exact recovery of the 1D homogenized elliptic solution**: for any constant forcing `f`,
homogenized effective diffusivity `aBar`, `r ≥ 1`, and `h ≠ 0`, the exact `1D` homogenized
Dirichlet solution `u_0(x) = (f / (2 aBar)) x_0 (1 - x_0)` is recovered with **zero error**
everywhere by `finiteDiffPatchDON1D`. -/
theorem patchDONEval_finiteDiffPatchDON1D_homog1D_eq {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) (hh : h ≠ 0)
    (f aBar : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z ↦ (f / (2 * aBar)) * z.ofLp 0 * (1 - z.ofLp 0)
    patchDONEval (finiteDiffPatchDON1D r hr χ ε h) (patchStencil1D r h) u₀ x =
      downscalingOperator χ ε u₀ x := by
  intro u₀
  have hu₀_eq : u₀ = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (-(f / (2 * aBar))) * (z.ofLp 0) ^ 2 + (f / (2 * aBar)) * z.ofLp 0 + 0 := by
    ext z; dsimp only [u₀]; ring
  rw [hu₀_eq]
  exact patchDONEval_finiteDiffPatchDON1D_quadratic_eq hr χ ε h hh (-(f / (2 * aBar)))
    (f / (2 * aBar)) 0 x

private lemma taylor_quadratic_remainder_bound {g : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 3 g) (hM₃ : ∀ s ∈ Set.Icc (t - h) (t + h), |iteratedDeriv 3 g s| ≤ M₃) :
    |(g (t + h) - g (t - h)) / (2 * h) - deriv g t| ≤ M₃ / 6 * h ^ 2 := by
  have ht_pos : t ≠ t + h := by linarith
  have ht_neg : t ≠ t - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hrem₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ht_pos hg.contDiffOn
  obtain ⟨ξ₂, hξ₂_mem, hrem₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ht_neg hg.contDiffOn
  have htaylor_eval : ∀ (S : Set ℝ) (hs : UniqueDiffOn ℝ S) (htS : t ∈ S) (s : ℝ),
      taylorWithinEval g 2 S t s =
        g t + deriv g t * (s - t) + (1 / 2 : ℝ) * iteratedDeriv 2 g t * (s - t) ^ 2 := by
    intro S hs htS s
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hg1 : DifferentiableAt ℝ g t := hg.differentiable (by norm_num) t
    have hg2 : ContDiffAt ℝ 2 g t := (hg.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    have h1 : iteratedDerivWithin 1 g S t = deriv g t := by
      rw [iteratedDerivWithin_one, hg1.hasDerivAt.hasDerivWithinAt.derivWithin (hs t htS)]
    have h2 : iteratedDerivWithin 2 g S t = iteratedDeriv 2 g t := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hs hg2 htS]
    simp only [iteratedDerivWithin_zero, h1, h2]
    norm_num [Nat.factorial]; ring
  rw [htaylor_eval _ (uniqueDiffOn_uIcc ht_pos) Set.left_mem_uIcc (t + h)] at hrem₁
  rw [htaylor_eval _ (uniqueDiffOn_uIcc ht_neg) Set.left_mem_uIcc (t - h)] at hrem₂
  have hdiff_id : (g (t + h) - g (t - h)) / (2 * h) - deriv g t =
      (iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂) / 12 * h ^ 2 := by
    have hfac : (((2 + 1).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    have h1 : g (t + h) = g t + deriv g t * h + (1 / 2 : ℝ) * iteratedDeriv 2 g t * h ^ 2 +
        iteratedDeriv 3 g ξ₁ * h ^ 3 / 6 := by
      have hs : t + h - t = h := by ring
      rw [hs, hfac] at hrem₁; linarith
    have h2 : g (t - h) = g t - deriv g t * h + (1 / 2 : ℝ) * iteratedDeriv 2 g t * h ^ 2 -
        iteratedDeriv 3 g ξ₂ * h ^ 3 / 6 := by
      have hs : t - h - t = -h := by ring
      rw [hs, hfac] at hrem₂
      linarith [show iteratedDeriv 3 g ξ₂ * (-h) ^ (2 + 1) / 6 =
        -(iteratedDeriv 3 g ξ₂ * h ^ 3 / 6) by ring]
    rw [h1, h2]; field_simp [hh.ne']; ring
  have hξ₁_Icc : ξ₁ ∈ Set.Icc (t - h) (t + h) :=
    ⟨by linarith [hξ₁_mem.1, le_min (by linarith : t - h ≤ t) (by linarith : t - h ≤ t + h)],
     by linarith [hξ₁_mem.2, max_le (by linarith : t ≤ t + h) le_rfl]⟩
  have hξ₂_Icc : ξ₂ ∈ Set.Icc (t - h) (t + h) :=
    ⟨by linarith [hξ₂_mem.1, le_min (by linarith : t - h ≤ t) le_rfl],
     by linarith [hξ₂_mem.2, max_le (by linarith : t ≤ t + h) (by linarith : t - h ≤ t + h)]⟩
  rw [hdiff_id, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    abs_of_nonneg (sq_nonneg h)]
  have hsum : |iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂| ≤ 2 * M₃ :=
    (abs_add_le _ _).trans (by linarith [hM₃ ξ₁ hξ₁_Icc, hM₃ ξ₂ hξ₂_Icc])
  calc |iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂| / 12 * h ^ 2
      ≤ (2 * M₃) / 12 * h ^ 2 := by gcongr
    _ = M₃ / 6 * h ^ 2 := by ring

private lemma slice_coord_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    x + EuclideanSpace.single j s =
      x + (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))) s := by
  ext i
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> ring

private lemma contDiff_slice_coord {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : WithTop ℕ∞} (hu : ContDiff ℝ n u) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ContDiff ℝ n (fun s : ℝ ↦ u (x + EuclideanSpace.single j s)) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
  have hfun : (fun s : ℝ ↦ u (x + EuclideanSpace.single j s)) = fun s ↦ u (x + L s) := by
    ext s; exact congrArg u (slice_coord_eq x j s)
  rw [hfun]; exact hu.comp (contDiff_const.add L.contDiff)

private lemma coordPartial_eq_deriv_slice {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Differentiable ℝ u) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordPartial u j x = deriv (fun s : ℝ ↦ u (x + EuclideanSpace.single j s)) 0 := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
  have hL0 : x + L 0 = x := by simp [L]
  have hL1 : L 1 = EuclideanSpace.single j (1 : ℝ) := by simp [L]
  have hfun : (fun s : ℝ ↦ u (x + EuclideanSpace.single j s)) = fun s ↦ u (x + L s) := by
    ext s; exact congrArg u (slice_coord_eq x j s)
  rw [hfun]
  have hstep : HasDerivAt (fun s : ℝ ↦ x + L s) (L 1) 0 :=
    ((hasDerivAt_const (0 : ℝ) x).add L.hasDerivAt).congr_deriv (zero_add _)
  have hcomp : HasDerivAt (fun s : ℝ ↦ u (x + L s)) (fderiv ℝ u (x + L 0) (L 1)) 0 :=
    (hu (x + L 0)).hasFDerivAt.comp_hasDerivAt 0 hstep
  rw [hcomp.deriv, hL0, hL1, coordPartial_apply]

/-- **Quantitative `O(ε h^2)` downscaling approximation bound for 1D `C^3` coarse functions**:
for any `r ≥ 1`, step `h > 0`, corrector `χ`, scale `ε`, `C^3` function `u₀`, and point `x` where
the third directional derivative along `[-h, h]` around `x` is bounded by `M₃`,
`finiteDiffPatchDON1D` approximates `downscalingOperator χ ε u₀ x` within
`|ε| * |χ 0 (ε⁻¹ • x)| * (M₃ / 6) * h^2`. -/
theorem abs_patchDONEval_finiteDiffPatchDON1D_sub_downscaling_le {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε : ℝ) {h M₃ : ℝ} (hh : 0 < h)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} (hu₀ : ContDiff ℝ 3 u₀) (x : EuclideanSpace ℝ (Fin 1))
    (hM₃ : ∀ s ∈ Set.Icc (-h) h,
      |iteratedDeriv 3 (fun t : ℝ ↦ u₀ (x + EuclideanSpace.single 0 t)) s| ≤ M₃) :
    |patchDONEval (finiteDiffPatchDON1D r hr χ ε h) (patchStencil1D r h) u₀ x -
        downscalingOperator χ ε u₀ x| ≤ |ε| * |χ 0 (ε⁻¹ • x)| * (M₃ / 6) * h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ u₀ (x + EuclideanSpace.single 0 t)
  have hu₀_diff : Differentiable ℝ u₀ := hu₀.differentiable (by norm_num)
  have hsub : x - EuclideanSpace.single (0 : Fin 1) h =
      x + EuclideanSpace.single (0 : Fin 1) (-h) := by ext i; fin_cases i; simp [sub_eq_add_neg]
  have hcd_eq : (u₀ (x + EuclideanSpace.single 0 h) - u₀ (x - EuclideanSpace.single 0 h)) /
        (2 * h) - coordPartial u₀ 0 x = (g (0 + h) - g (0 - h)) / (2 * h) - deriv g 0 := by
    rw [coordPartial_eq_deriv_slice hu₀_diff x 0]; simp only [g, zero_add, zero_sub, hsub]
  have hbound := taylor_quadratic_remainder_bound (t := 0) hh (contDiff_slice_coord hu₀ x 0)
    (by simpa [g] using hM₃)
  rw [patchDONEval_finiteDiffPatchDON1D_eq, downscalingOperator_apply, Fin.sum_univ_one]
  have hdiff : u₀ x + ε * χ 0 (ε⁻¹ • x) * ((u₀ (x + EuclideanSpace.single 0 h) -
        u₀ (x - EuclideanSpace.single 0 h)) / (2 * h)) -
      (u₀ x + ε * (χ 0 (ε⁻¹ • x) * coordPartial u₀ 0 x)) = ε * χ 0 (ε⁻¹ • x) *
      ((u₀ (x + EuclideanSpace.single 0 h) - u₀ (x - EuclideanSpace.single 0 h)) / (2 * h) -
        coordPartial u₀ 0 x) := by ring
  rw [hdiff, hcd_eq, abs_mul, abs_mul]
  calc |ε| * |χ 0 (ε⁻¹ • x)| * |(g (0 + h) - g (0 - h)) / (2 * h) - deriv g 0|
      ≤ |ε| * |χ 0 (ε⁻¹ • x)| * (M₃ / 6 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |ε| * |χ 0 (ε⁻¹ • x)| * (M₃ / 6) * h ^ 2 := by ring

/-- Centered `(1 + 2d)`-point finite-difference cross stencil in `d` spatial dimensions with
step `h`: index `0` is `0`, `1 + 2j` is `+h • e_j`, and `2 + 2j` is `-h • e_j` (`j : Fin d`). -/
def centeredCrossStencil (d : ℕ) (h : ℝ) : PatchStencil (1 + 2 * d) d := fun m ↦
  if hm : m.1 = 0 then 0
  else
    let j : Fin d := ⟨(m.1 - 1) / 2, by omega⟩
    if (m.1 - 1) % 2 = 0 then EuclideanSpace.single j h else -EuclideanSpace.single j h

private lemma centeredCrossStencil_zero (d : ℕ) (h : ℝ) :
    centeredCrossStencil d h 0 = 0 := by simp [centeredCrossStencil]

private lemma centeredCrossStencil_pos (d : ℕ) (h : ℝ) (j : Fin d) :
    centeredCrossStencil d h ⟨1 + 2 * j.1, by omega⟩ = EuclideanSpace.single j h := by
  have h1 : (1 + 2 * j.1 - 1) % 2 = 0 := by omega
  have h2 : (1 + 2 * j.1 - 1) / 2 = j.1 := by omega
  simp only [centeredCrossStencil, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte, h1,
    ↓reduceIte]
  congr 1; ext; exact h2

private lemma centeredCrossStencil_neg (d : ℕ) (h : ℝ) (j : Fin d) :
    centeredCrossStencil d h ⟨2 + 2 * j.1, by omega⟩ = -EuclideanSpace.single j h := by
  have h1 : (2 + 2 * j.1 - 1) % 2 ≠ 0 := by omega
  have h2 : (2 + 2 * j.1 - 1) / 2 = j.1 := by omega
  simp only [centeredCrossStencil, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
    ↓reduceDIte, h1, ↓reduceIte]
  congr 1; congr 1; ext; exact h2

/-- Explicit `d`-dimensional `StackedDeepONet (1 + 2 * d) d (1 + d)` on `centeredCrossStencil d h`
computing central differences along every coordinate direction in the branch sub-networks and
`(1, ε χ_0(x/ε), …, ε χ_{d-1}(x/ε))` in the trunk network. -/
def finiteDiffPatchDON (d : ℕ) (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε h : ℝ) :
    StackedDeepONet (1 + 2 * d) d (1 + d) where
  branchSubnets k uVec :=
    if hk : k.1 = 0 then uVec.ofLp 0
    else
      let j : Fin d := ⟨k.1 - 1, by omega⟩
      (uVec.ofLp ⟨1 + 2 * j.1, by omega⟩ - uVec.ofLp ⟨2 + 2 * j.1, by omega⟩) / (2 * h)
  trunkNet x :=
    WithLp.toLp 2 fun k : Fin (1 + d) ↦
      if hk : k.1 = 0 then 1 else ε * χ ⟨k.1 - 1, by omega⟩ (ε⁻¹ • x)

/-- Exact pointwise evaluation formula for `finiteDiffPatchDON` on `centeredCrossStencil d h`. -/
theorem patchDONEval_finiteDiffPatchDON_eq (d : ℕ) (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε h : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval (finiteDiffPatchDON d χ ε h) (centeredCrossStencil d h) u₀ x =
      u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) *
        ((u₀ (x + EuclideanSpace.single j h) - u₀ (x - EuclideanSpace.single j h)) / (2 * h)) := by
  rw [patchDONEval_eq_sum]
  have hsplit : ∀ f : Fin (1 + d) → ℝ,
      (∑ k : Fin (1 + d), f k) = f 0 + ∑ j : Fin d, f ⟨j.1 + 1, by omega⟩ := fun f ↦ by
    have h0 : (∑ k : Fin (d + 1), f ⟨k.1, by omega⟩) =
        f ⟨0, by omega⟩ + ∑ j : Fin d, f ⟨j.succ.1, by omega⟩ :=
      Fin.sum_univ_succ (fun k : Fin (d + 1) ↦ f ⟨k.1, by omega⟩)
    rw [← show (∑ k : Fin (1 + d), f k) = ∑ k : Fin (d + 1), f ⟨k.1, by omega⟩ from
      Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ by ext; simpa using congrArg Fin.val hab)
        (fun m _ ↦ ⟨⟨m.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) (fun _ _ ↦ rfl)] at h0
    exact h0
  rw [hsplit]
  simp only [finiteDiffPatchDON, patchSample_ofLp, centeredCrossStencil_zero, add_zero,
    Fin.val_zero, ↓reduceDIte, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (⟨j.1 + 1, by omega⟩ : Fin (1 + d)).1 - 1 = j.1 := by simp
  simp only [hj, centeredCrossStencil_pos, centeredCrossStencil_neg, ← sub_eq_add_neg]; ring

private lemma quadratic_multi_central_diff_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (c h : ℝ) (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (∑ p : Fin d, ∑ q : Fin d, A p q * z.ofLp p * z.ofLp q) +
        (∑ p : Fin d, b p * z.ofLp p) + c
    (u₀ (x + EuclideanSpace.single j h) - u₀ (x - EuclideanSpace.single j h)) / (2 * h) =
      coordPartial u₀ j x := by
  intro u₀
  have hu₀_diff : Differentiable ℝ u₀ := by
    refine ((Differentiable.fun_sum fun p _ ↦ Differentiable.fun_sum fun q _ ↦ ?_).add
      (Differentiable.fun_sum fun p _ ↦ ?_)).add (differentiable_const c)
    · exact ((differentiable_const _).mul
        (EuclideanSpace.proj (𝕜 := ℝ) p).differentiable).mul
        (EuclideanSpace.proj (𝕜 := ℝ) q).differentiable
    · exact (differentiable_const _).mul (EuclideanSpace.proj (𝕜 := ℝ) p).differentiable
  let a₂ : ℝ := ∑ p : Fin d, ∑ q : Fin d, A p q * (if p = j ∧ q = j then 1 else 0)
  let a₁ : ℝ := (∑ p : Fin d, ∑ q : Fin d,
    A p q * ((if p = j then x.ofLp q else 0) + (if q = j then x.ofLp p else 0))) +
    ∑ p : Fin d, b p * (if p = j then 1 else 0)
  let a₀ : ℝ := (∑ p : Fin d, ∑ q : Fin d, A p q * x.ofLp p * x.ofLp q) +
    (∑ p : Fin d, b p * x.ofLp p) + c
  have hg_eq : ∀ t : ℝ, u₀ (x + EuclideanSpace.single j t) = a₂ * t ^ 2 + a₁ * t + a₀ := by
    intro t
    have hcoord : ∀ p : Fin d, (x + EuclideanSpace.single j t).ofLp p =
        x.ofLp p + if p = j then t else 0 := fun p ↦ by
      simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    have hexp1 : ∀ p q : Fin d,
        A p q * (x.ofLp p + (if p = j then t else 0)) *
          (x.ofLp q + (if q = j then t else 0)) =
        A p q * x.ofLp p * x.ofLp q +
          t * (A p q * ((if p = j then x.ofLp q else 0) + (if q = j then x.ofLp p else 0))) +
          t ^ 2 * (A p q * (if p = j ∧ q = j then 1 else 0)) := fun p q ↦ by
      by_cases hp : p = j <;> by_cases hq : q = j <;> simp [hp, hq] <;> ring
    have hexp2 : ∀ p : Fin d, b p * (x.ofLp p + (if p = j then t else 0)) =
        b p * x.ofLp p + t * (b p * (if p = j then 1 else 0)) := fun p ↦ by
      by_cases hp : p = j <;> simp [hp]; ring
    dsimp only [u₀, a₂, a₁, a₀]
    simp_rw [hcoord, hexp1, hexp2, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hsub : x - EuclideanSpace.single j h = x + EuclideanSpace.single j (-h) := by
    ext i; simp [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
  rw [coordPartial_eq_deriv_slice hu₀_diff x j, hsub,
    show (fun s : ℝ ↦ u₀ (x + EuclideanSpace.single j s)) = fun s ↦ a₂ * s ^ 2 + a₁ * s + a₀
      from funext hg_eq,
    show u₀ (x + EuclideanSpace.single j h) = a₂ * (0 + h) ^ 2 + a₁ * (0 + h) + a₀ from by
      simpa using hg_eq h,
    show u₀ (x + EuclideanSpace.single j (-h)) = a₂ * (0 - h) ^ 2 + a₁ * (0 - h) + a₀ from by
      simpa using hg_eq (-h),
    quadratic_central_diff_eq a₂ a₁ a₀ 0 h hh]
  have hd : HasDerivAt (fun s ↦ a₂ * s ^ 2 + a₁ * s + a₀) a₁ 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul a₂).add
      ((hasDerivAt_id (0 : ℝ)).const_mul a₁)).add (hasDerivAt_const (0 : ℝ) a₀) |>.congr_deriv
      (by ring)
  rw [hd.deriv]; ring

/-- **Exact zero-error recovery on multivariate quadratic polynomials (`d ≥ 1`)**: for every
quadratic form `u_0(z) = \sum_{p, q} A_{pq} z_p z_q + \sum_p b_p z_p + c`, step `h ≠ 0`, and
corrector `χ`, `finiteDiffPatchDON` on `centeredCrossStencil d h` recovers `downscalingOperator χ ε
u_0 x` with **zero error** everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem patchDONEval_finiteDiffPatchDON_quadratic_eq (d : ℕ)
    (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε h : ℝ) (hh : h ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (∑ p : Fin d, ∑ q : Fin d, A p q * z.ofLp p * z.ofLp q) +
        (∑ p : Fin d, b p * z.ofLp p) + c
    patchDONEval (finiteDiffPatchDON d χ ε h) (centeredCrossStencil d h) u₀ x =
      downscalingOperator χ ε u₀ x := by
  intro u₀; rw [patchDONEval_finiteDiffPatchDON_eq, downscalingOperator_apply]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadratic_multi_central_diff_eq A b c h hh x j]

/-- **Quantitative `O(ε h^2)` downscaling approximation bound in arbitrary dimension `d`**: for
any `h > 0`, `C^3` coarse function `u₀`, and uniform coordinate-wise third-derivative bound `M₃` on
`[-h, h]` along every coordinate ray `t ↦ u₀(x + t e_j)`, `finiteDiffPatchDON` approximates
`downscalingOperator χ ε u₀ x` within `(|ε| * ∑ j, |χ j (ε⁻¹ • x)|) * (M₃ / 6) * h^2`. -/
theorem abs_patchDONEval_finiteDiffPatchDON_sub_downscaling_le (d : ℕ)
    (χ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) {h M₃ : ℝ} (hh : 0 < h)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 3 u₀)
    (x : EuclideanSpace ℝ (Fin d))
    (hM₃ : ∀ (j : Fin d) (s : ℝ), s ∈ Set.Icc (-h) h →
      |iteratedDeriv 3 (fun t : ℝ ↦ u₀ (x + EuclideanSpace.single j t)) s| ≤ M₃) :
    |patchDONEval (finiteDiffPatchDON d χ ε h) (centeredCrossStencil d h) u₀ x -
        downscalingOperator χ ε u₀ x| ≤
      (|ε| * ∑ j : Fin d, |χ j (ε⁻¹ • x)|) * (M₃ / 6) * h ^ 2 := by
  have hu₀_diff : Differentiable ℝ u₀ := hu₀.differentiable (by norm_num)
  rw [patchDONEval_finiteDiffPatchDON_eq, downscalingOperator_apply]
  have hdiff : u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * ((u₀ (x + EuclideanSpace.single j h) -
        u₀ (x - EuclideanSpace.single j h)) / (2 * h)) -
      (u₀ x + ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * coordPartial u₀ j x) =
      ε * ∑ j : Fin d, χ j (ε⁻¹ • x) * ((u₀ (x + EuclideanSpace.single j h) -
        u₀ (x - EuclideanSpace.single j h)) / (2 * h) - coordPartial u₀ j x) := by
    rw [sub_add_eq_sub_sub, add_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff, abs_mul]
  have hsum_le : |∑ j : Fin d, χ j (ε⁻¹ • x) * ((u₀ (x + EuclideanSpace.single j h) -
        u₀ (x - EuclideanSpace.single j h)) / (2 * h) - coordPartial u₀ j x)| ≤
      ∑ j : Fin d, |χ j (ε⁻¹ • x)| * (M₃ / 6 * h ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hsub : x - EuclideanSpace.single j h = x + EuclideanSpace.single j (-h) := by
      ext i; simp [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
    rw [coordPartial_eq_deriv_slice hu₀_diff x j, hsub]
    simpa [zero_add, zero_sub] using
      taylor_quadratic_remainder_bound (t := 0) hh (contDiff_slice_coord hu₀ x j)
        (by simpa using hM₃ j)
  calc |ε| * |∑ j : Fin d, χ j (ε⁻¹ • x) * ((u₀ (x + EuclideanSpace.single j h) -
          u₀ (x - EuclideanSpace.single j h)) / (2 * h) - coordPartial u₀ j x)|
      ≤ |ε| * ∑ j : Fin d, |χ j (ε⁻¹ • x)| * (M₃ / 6 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (|ε| * ∑ j : Fin d, |χ j (ε⁻¹ • x)|) * (M₃ / 6) * h ^ 2 := by
        rw [← Finset.sum_mul]; ring

/-- Canonical stencil lifting of a `StackedDeepONet N₁ d K` along an index map
`ι : Fin N₁ → Fin N₂`: composes every branch sub-network with coordinate restriction. -/
def StackedDeepONet.liftPatch {N₁ N₂ d K : ℕ} (D : StackedDeepONet N₁ d K)
    (ι : Fin N₁ → Fin N₂) : StackedDeepONet N₂ d K where
  branchSubnets k v := D.branchSubnets k (WithLp.toLp 2 fun j ↦ v.ofLp (ι j))
  trunkNet := D.trunkNet

/-- Lifting a `StackedDeepONet` along any compatible patch embedding `ι : Fin N₁ → Fin N₂`
(`S₂ ∘ ι = S₁`) preserves `patchDONEval` identically. -/
theorem patchDONEval_liftPatch {N₁ N₂ d K : ℕ} (D : StackedDeepONet N₁ d K)
    {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d} (ι : Fin N₁ → Fin N₂)
    (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    patchDONEval (D.liftPatch ι) S₂ u₀ x = patchDONEval D S₁ u₀ x := by
  rw [patchDONEval_eq_sum, patchDONEval_eq_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (WithLp.toLp 2 fun j : Fin N₁ ↦ (patchSample S₂ u₀ x).ofLp (ι j)) =
      patchSample S₁ u₀ x := by ext j; simp only [patchSample_ofLp, hι j]
  simp only [StackedDeepONet.liftPatch, hvec]

/-- Lifting preserves `patchSampledEmpiricalLoss` identically across arbitrary training data. -/
theorem patchSampledEmpiricalLoss_liftPatch {N₁ N₂ d K N_p : ℕ}
    (D : StackedDeepONet N₁ d K) {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d}
    (ι : Fin N₁ → Fin N₂) (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) :
    patchSampledEmpiricalLoss (fun _ : Unit ↦ D.liftPatch ι) S₂ u₀ x_obs u_obs () =
      patchSampledEmpiricalLoss (fun _ : Unit ↦ D) S₁ u₀ x_obs u_obs () := by
  simp only [patchSampledEmpiricalLoss_def, patchDONEval_liftPatch D ι hι]

/-- Embedding of the `5`-point `2D` centered cross `centeredCrossStencil 2 h` into the
`(2r + 1) × (2r + 1)` Cartesian grid `patchStencil2D r h` for every `r ≥ 1`. -/
def centeredCrossEmbed2D (r : ℕ) (hr : 1 ≤ r) :
    Fin (1 + 2 * 2) → Fin ((2 * r + 1) * (2 * r + 1)) := fun m ↦
  match m with
  | 0 => finProdFinEquiv (⟨r, by omega⟩, ⟨r, by omega⟩)
  | 1 => finProdFinEquiv (⟨r + 1, by omega⟩, ⟨r, by omega⟩)
  | 2 => finProdFinEquiv (⟨r - 1, by omega⟩, ⟨r, by omega⟩)
  | 3 => finProdFinEquiv (⟨r, by omega⟩, ⟨r + 1, by omega⟩)
  | 4 => finProdFinEquiv (⟨r, by omega⟩, ⟨r - 1, by omega⟩)

/-- `centeredCrossEmbed2D` maps `centeredCrossStencil 2 h` compatibly into `patchStencil2D r h`. -/
theorem patchStencil2D_comp_centeredCrossEmbed2D (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (m : Fin 5) :
    patchStencil2D r h (centeredCrossEmbed2D r hr m) = centeredCrossStencil 2 h m := by
  fin_cases m <;> ext k <;> fin_cases k <;> dsimp only [centeredCrossEmbed2D]
  · simp [centeredCrossStencil]
  · simp [centeredCrossStencil]
  · erw [patchStencil2D_ofLp_zero]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_one]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_zero]; rw [Nat.cast_sub hr]
    simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_one]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_zero]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_one]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_zero]; simp [centeredCrossStencil, EuclideanSpace.single]
  · erw [patchStencil2D_ofLp_one]; rw [Nat.cast_sub hr]
    simp [centeredCrossStencil, EuclideanSpace.single]

/-- Lifting `finiteDiffPatchDON 2 χ ε h` onto `patchStencil2D r h` (`r ≥ 1`) recovers
`downscalingOperator χ ε u₀` with **zero error** on every `2D` quadratic polynomial. -/
theorem patchDONEval_finiteDiffPatchDON2D_quadratic_eq (r : ℕ) (hr : 1 ≤ r)
    (χ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (ε h : ℝ) (hh : h ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      (∑ p : Fin 2, ∑ q : Fin 2, A p q * z.ofLp p * z.ofLp q) +
        (∑ p : Fin 2, b p * z.ofLp p) + c
    patchDONEval ((finiteDiffPatchDON 2 χ ε h).liftPatch (centeredCrossEmbed2D r hr))
        (patchStencil2D r h) u₀ x = downscalingOperator χ ε u₀ x := by
  intro u₀
  rw [patchDONEval_liftPatch _ (centeredCrossEmbed2D r hr)
    (patchStencil2D_comp_centeredCrossEmbed2D r hr h)]
  exact patchDONEval_finiteDiffPatchDON_quadratic_eq 2 χ ε h hh A b c x

/-- Test relative discrete `\ell^2` error (`NumericalAnalysis.relativeL2Error`) of a patch
`StackedDeepONet N d K` evaluated at query grid `x_test` against `u_ref`. -/
def patchTestRelL2Error {N d K M_t : ℕ} (D : StackedDeepONet N d K)
    (S : PatchStencil N d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin d)) (u_ref : Fin M_t → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error u_ref (fun m ↦ patchDONEval D S u₀ (x_test m))

theorem patchTestRelL2Error_def {N d K M_t : ℕ} (D : StackedDeepONet N d K)
    (S : PatchStencil N d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin d)) (u_ref : Fin M_t → ℝ) :
    patchTestRelL2Error D S u₀ x_test u_ref =
      NumericalAnalysis.relativeL2Error u_ref (fun m ↦ patchDONEval D S u₀ (x_test m)) := rfl

theorem patchTestRelL2Error_liftPatch {N₁ N₂ d K M_t : ℕ} (D : StackedDeepONet N₁ d K)
    {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d} (ι : Fin N₁ → Fin N₂)
    (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin d)) (u_ref : Fin M_t → ℝ) :
    patchTestRelL2Error (D.liftPatch ι) S₂ u₀ x_test u_ref =
      patchTestRelL2Error D S₁ u₀ x_test u_ref := by
  simp only [patchTestRelL2Error_def, patchDONEval_liftPatch D ι hι]

/-- Infimum empirical MSE training loss over all `StackedDeepONet N d K` models on stencil `S`. -/
def patchInfEmpiricalLoss (N d K N_p : ℕ) (S : PatchStencil N d)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) : ℝ :=
  sInf (Set.range fun D : StackedDeepONet N d K ↦
    patchSampledEmpiricalLoss (fun _ : Unit ↦ D) S u₀ x_obs u_obs ())

/-- Infimum test relative `\ell^2` error over all `StackedDeepONet N d K` models on stencil `S`. -/
def patchInfTestRelL2Error (N d K M_t : ℕ) (S : PatchStencil N d)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin d)) (u_ref : Fin M_t → ℝ) : ℝ :=
  sInf (Set.range fun D : StackedDeepONet N d K ↦ patchTestRelL2Error D S u₀ x_test u_ref)

/-- Canonical `1D` nested-patch index embedding `Fin (2 * r₁ + 1) → Fin (2 * r₂ + 1)` for
`r₁ ≤ r₂`. -/
def patchEmbed1D {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (m : Fin (2 * r₁ + 1)) : Fin (2 * r₂ + 1) :=
  ⟨m.1 + (r₂ - r₁), by omega⟩

/-- `patchEmbed1D` satisfies `S₂ ∘ ι = S₁`. -/
theorem patchStencil1D_comp_patchEmbed1D {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : ℝ)
    (m : Fin (2 * r₁ + 1)) : patchStencil1D r₂ h (patchEmbed1D hr m) = patchStencil1D r₁ h m := by
  ext k; fin_cases k
  change ((m.1 + (r₂ - r₁) : ℕ) - (r₂ : ℝ)) * h = ((m.1 : ℝ) - (r₁ : ℝ)) * h
  rw [Nat.cast_add, Nat.cast_sub hr]; ring

/-- Canonical `2D` nested-patch index embedding
`Fin ((2 * r₁ + 1) * (2 * r₁ + 1)) → Fin ((2 * r₂ + 1) * (2 * r₂ + 1))` for `r₁ ≤ r₂`. -/
def patchEmbed2D {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (idx : Fin ((2 * r₁ + 1) * (2 * r₁ + 1))) : Fin ((2 * r₂ + 1) * (2 * r₂ + 1)) :=
  let ij := finProdFinEquiv.symm idx
  finProdFinEquiv (patchEmbed1D hr ij.1, patchEmbed1D hr ij.2)

theorem patchStencil2D_comp_patchEmbed2D {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : ℝ)
    (idx : Fin ((2 * r₁ + 1) * (2 * r₁ + 1))) :
    patchStencil2D r₂ h (patchEmbed2D hr idx) = patchStencil2D r₁ h idx := by
  obtain ⟨ij, hij⟩ := finProdFinEquiv.surjective idx; subst hij; ext k
  have h20 := patchStencil2D_ofLp_zero r₂ h (patchEmbed1D hr ij.1) (patchEmbed1D hr ij.2)
  have h21 := patchStencil2D_ofLp_one r₂ h (patchEmbed1D hr ij.1) (patchEmbed1D hr ij.2)
  have h10 := patchStencil2D_ofLp_zero r₁ h ij.1 ij.2
  have h11 := patchStencil2D_ofLp_one r₁ h ij.1 ij.2
  simp only [patchEmbed2D, Equiv.symm_apply_apply]
  fin_cases k
  · erw [h20, h10]; simp only [patchEmbed1D, Nat.cast_add, Nat.cast_sub hr]; ring
  · erw [h21, h11]; simp only [patchEmbed1D, Nat.cast_add, Nat.cast_sub hr]; ring

private def zeroDON (N d K : ℕ) : StackedDeepONet N d K := ⟨fun _ _ ↦ 0, fun _ ↦ 0⟩

private lemma patchSampledEmpiricalLoss_nonneg {N d K N_p : ℕ} {Θ : Type*}
    (G_θ : Θ → StackedDeepONet N d K) (S : PatchStencil N d)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) (θ : Θ) :
    0 ≤ patchSampledEmpiricalLoss G_θ S u₀ x_obs u_obs θ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_p)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Monotone nested-patch infimum empirical loss**: whenever `S₁` embeds into `S₂` via `ι`
(`S₂ ∘ ι = S₁`), the infimum empirical MSE loss is non-increasing from `S₁` to `S₂`. -/
theorem patchInfEmpiricalLoss_antitone {N₁ N₂ d K N_p : ℕ}
    {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d} (ι : Fin N₁ → Fin N₂)
    (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j) (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) :
    patchInfEmpiricalLoss N₂ d K N_p S₂ u₀ x_obs u_obs ≤
      patchInfEmpiricalLoss N₁ d K N_p S₁ u₀ x_obs u_obs := by
  refine le_csInf ⟨_, ⟨zeroDON N₁ d K, rfl⟩⟩ ?_; rintro _ ⟨D, rfl⟩
  have hbd : BddBelow (Set.range fun D₂ : StackedDeepONet N₂ d K ↦
      patchSampledEmpiricalLoss (fun _ : Unit ↦ D₂) S₂ u₀ x_obs u_obs ()) :=
    ⟨0, by rintro _ ⟨D₂, rfl⟩; exact patchSampledEmpiricalLoss_nonneg _ _ _ _ _ ()⟩
  calc patchInfEmpiricalLoss N₂ d K N_p S₂ u₀ x_obs u_obs
      ≤ patchSampledEmpiricalLoss (fun _ : Unit ↦ D.liftPatch ι) S₂ u₀ x_obs u_obs () :=
        csInf_le hbd ⟨D.liftPatch ι, rfl⟩
    _ = patchSampledEmpiricalLoss (fun _ : Unit ↦ D) S₁ u₀ x_obs u_obs () :=
        patchSampledEmpiricalLoss_liftPatch D ι hι u₀ x_obs u_obs

/-- **Monotone nested-patch infimum test relative `\ell^2` error** under compatible patch
embeddings `S₂ ∘ ι = S₁`. -/
theorem patchInfTestRelL2Error_antitone {N₁ N₂ d K M_t : ℕ}
    {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d} (ι : Fin N₁ → Fin N₂)
    (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_test : Fin M_t → EuclideanSpace ℝ (Fin d)) (u_ref : Fin M_t → ℝ) :
    patchInfTestRelL2Error N₂ d K M_t S₂ u₀ x_test u_ref ≤
      patchInfTestRelL2Error N₁ d K M_t S₁ u₀ x_test u_ref := by
  refine le_csInf ⟨_, ⟨zeroDON N₁ d K, rfl⟩⟩ ?_; rintro _ ⟨D, rfl⟩
  have hbd : BddBelow (Set.range fun D₂ : StackedDeepONet N₂ d K ↦
      patchTestRelL2Error D₂ S₂ u₀ x_test u_ref) :=
    ⟨0, by rintro _ ⟨D₂, rfl⟩; exact NumericalAnalysis.relativeL2Error_nonneg _ _⟩
  calc patchInfTestRelL2Error N₂ d K M_t S₂ u₀ x_test u_ref
      ≤ patchTestRelL2Error (D.liftPatch ι) S₂ u₀ x_test u_ref :=
        csInf_le hbd ⟨D.liftPatch ι, rfl⟩
    _ = patchTestRelL2Error D S₁ u₀ x_test u_ref :=
        patchTestRelL2Error_liftPatch D ι hι u₀ x_test u_ref

/-- Specialization to nested centered `1D` and `2D` Cartesian patches `r₁ ≤ r₂`. -/
theorem patchInfError_antitone_cartesian {r₁ r₂ K N_p M_t : ℕ} (hr : r₁ ≤ r₂) (h : ℝ)
    (u₀_1d : Fin N_p → EuclideanSpace ℝ (Fin 1) → ℝ)
    (x_obs1 : Fin N_p → EuclideanSpace ℝ (Fin 1)) (u_obs1 : Fin N_p → ℝ)
    (u₀_2d : Fin N_p → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_obs2 : Fin N_p → EuclideanSpace ℝ (Fin 2)) (u_obs2 : Fin N_p → ℝ)
    (u_test2 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_test2 : Fin M_t → EuclideanSpace ℝ (Fin 2)) (u_ref2 : Fin M_t → ℝ) :
    patchInfEmpiricalLoss (2 * r₂ + 1) 1 K N_p (patchStencil1D r₂ h) u₀_1d x_obs1 u_obs1 ≤
        patchInfEmpiricalLoss (2 * r₁ + 1) 1 K N_p (patchStencil1D r₁ h) u₀_1d x_obs1 u_obs1 ∧
      patchInfEmpiricalLoss ((2 * r₂ + 1) * (2 * r₂ + 1)) 2 K N_p
          (patchStencil2D r₂ h) u₀_2d x_obs2 u_obs2 ≤
        patchInfEmpiricalLoss ((2 * r₁ + 1) * (2 * r₁ + 1)) 2 K N_p
          (patchStencil2D r₁ h) u₀_2d x_obs2 u_obs2 ∧
      patchInfTestRelL2Error ((2 * r₂ + 1) * (2 * r₂ + 1)) 2 K M_t
          (patchStencil2D r₂ h) u_test2 x_test2 u_ref2 ≤
        patchInfTestRelL2Error ((2 * r₁ + 1) * (2 * r₁ + 1)) 2 K M_t
          (patchStencil2D r₁ h) u_test2 x_test2 u_ref2 :=
  ⟨patchInfEmpiricalLoss_antitone (patchEmbed1D hr) (patchStencil1D_comp_patchEmbed1D hr h) _ _ _,
    patchInfEmpiricalLoss_antitone (patchEmbed2D hr) (patchStencil2D_comp_patchEmbed2D hr h) _ _ _,
    patchInfTestRelL2Error_antitone (patchEmbed2D hr)
      (patchStencil2D_comp_patchEmbed2D hr h) _ _ _⟩

/-- Lift of two-layer Chen–Chen parameters along an injective patch embedding `ι : Fin N₁ →
Fin N₂` by placing zero input weights on newly added sensor coordinates. -/
def liftChenChenEpsilonCoeff {N₁ N₂ M K : ℕ} (ι : Fin N₁ → Fin N₂)
    (εCoeff : Fin K → Fin M → Fin N₁ → ℝ) : Fin K → Fin M → Fin N₂ → ℝ :=
  fun k i n ↦ by classical exact if h : ∃ j : Fin N₁, ι j = n then εCoeff k i h.choose else 0

/-- Lifting two-layer Chen–Chen networks along any injective patch embedding `ι : Fin N₁ → Fin N₂`
with `S₂ ∘ ι = S₁` preserves `chenChenDONRealize` identically, so the infimum empirical loss over
width-`(M, K)` two-layer Chen–Chen networks is antitone under patch enlargement. -/
theorem patchInfChenChenEmpiricalLoss_antitone {N₁ N₂ d M K N_p : ℕ}
    {S₁ : PatchStencil N₁ d} {S₂ : PatchStencil N₂ d}
    (ι : Fin N₁ → Fin N₂) (hι_inj : Function.Injective ι)
    (hι : ∀ j : Fin N₁, S₂ (ι j) = S₁ j) (g : ℝ → ℝ)
    (u₀ : Fin N_p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_p → EuclideanSpace ℝ (Fin d)) (u_obs : Fin N_p → ℝ) :
    sInf (Set.range fun p :
        (Fin K → Fin M → ℝ) × (Fin K → ℝ) × (Fin K → Fin M → ℝ) ×
          (Fin K → Fin M → Fin N₂ → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
        (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
          (chenChenDONRealize g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
            (patchNode S₂ (x_obs i)) (u₀ i) (x_obs i) - u_obs i) ^ 2) ≤
      sInf (Set.range fun p :
          (Fin K → Fin M → ℝ) × (Fin K → ℝ) × (Fin K → Fin M → ℝ) ×
            (Fin K → Fin M → Fin N₁ → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
          (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
            (chenChenDONRealize g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
              (patchNode S₁ (x_obs i)) (u₀ i) (x_obs i) - u_obs i) ^ 2) := by
  classical
  refine le_csInf ⟨_, ⟨(0, 0, 0, 0, 0), rfl⟩⟩ ?_; rintro _ ⟨⟨c, ζ, θ, εCoeff, ω⟩, rfl⟩
  let εLift := liftChenChenEpsilonCoeff ι εCoeff
  have hsum : ∀ (k : Fin K) (i : Fin M) (m : Fin N_p),
      (∑ n : Fin N₂, εLift k i n * u₀ m (patchNode S₂ (x_obs m) n)) =
        ∑ j : Fin N₁, εCoeff k i j * u₀ m (patchNode S₁ (x_obs m) j) := fun k i m ↦ by
    have hbij : (∑ n : Fin N₂, εLift k i n * u₀ m (patchNode S₂ (x_obs m) n)) =
        ∑ n ∈ Finset.image ι Finset.univ, εLift k i n * u₀ m (patchNode S₂ (x_obs m) n) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_).symm
      have hno : ¬ ∃ j : Fin N₁, ι j = n := by
        rintro ⟨j, rfl⟩; exact hn (Finset.mem_image_of_mem ι (Finset.mem_univ j))
      simp [εLift, liftChenChenEpsilonCoeff, hno]
    rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ hι_inj hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : Fin N₁, ι j' = ι j := ⟨j, rfl⟩
    simp only [εLift, liftChenChenEpsilonCoeff, hex, ↓reduceDIte, hι_inj hex.choose_spec,
      patchNode_apply, hι j]
  have heq :
      (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
          (chenChenDONRealize g c ζ θ εLift ω (patchNode S₂ (x_obs i)) (u₀ i) (x_obs i) -
            u_obs i) ^ 2 =
        (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
          (chenChenDONRealize g c ζ θ εCoeff ω (patchNode S₁ (x_obs i)) (u₀ i) (x_obs i) -
            u_obs i) ^ 2 := by
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 2
    simp only [chenChenDONRealize_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hsum k i m]
  have hbd : BddBelow (Set.range fun p :
      (Fin K → Fin M → ℝ) × (Fin K → ℝ) × (Fin K → Fin M → ℝ) ×
        (Fin K → Fin M → Fin N₂ → ℝ) × (Fin K → EuclideanSpace ℝ (Fin d)) ↦
      (N_p : ℝ)⁻¹ * ∑ i : Fin N_p,
        (chenChenDONRealize g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
          (patchNode S₂ (x_obs i)) (u₀ i) (x_obs i) - u_obs i) ^ 2) :=
    ⟨(0 : ℝ), by
      rintro _ ⟨_, rfl⟩
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_p))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  dsimp only; rw [← heq]; exact csInf_le hbd ⟨(c, ζ, θ, εLift, ω), rfl⟩

private def padFiniteDiffDON1D (K : ℕ) (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) :
    StackedDeepONet 3 1 K :=
  let D0 := finiteDiffPatchDON1D 1 le_rfl χ ε h
  { branchSubnets := fun k uVec ↦ if hk : k.1 < 2 then D0.branchSubnets ⟨k.1, hk⟩ uVec else 0
    trunkNet := fun x ↦ WithLp.toLp 2 fun k : Fin K ↦
      if hk : k.1 < 2 then (D0.trunkNet x).ofLp ⟨k.1, hk⟩ else 0 }

private lemma patchDONEval_padFiniteDiffDON1D {K : ℕ} (hK : 2 ≤ K)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    patchDONEval (padFiniteDiffDON1D K χ ε h) (patchStencil1D 1 h) u x =
      patchDONEval (finiteDiffPatchDON1D 1 le_rfl χ ε h) (patchStencil1D 1 h) u x := by
  let D0 := finiteDiffPatchDON1D 1 le_rfl χ ε h
  rw [patchDONEval_eq_sum, patchDONEval_eq_sum]
  have hsub : ∀ k : Fin K,
      (padFiniteDiffDON1D K χ ε h).branchSubnets k (patchSample (patchStencil1D 1 h) u x) *
          ((padFiniteDiffDON1D K χ ε h).trunkNet x).ofLp k =
        if hk : k.1 < 2 then
          D0.branchSubnets ⟨k.1, hk⟩ (patchSample (patchStencil1D 1 h) u x) *
            (D0.trunkNet x).ofLp ⟨k.1, hk⟩
        else 0 := fun k ↦ by simp only [padFiniteDiffDON1D, D0]; split_ifs <;> simp
  simp_rw [hsub]
  have hfilt : (∑ k : Fin K, if hk : k.1 < 2 then
      D0.branchSubnets ⟨k.1, hk⟩ (patchSample (patchStencil1D 1 h) u x) *
        (D0.trunkNet x).ofLp ⟨k.1, hk⟩ else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < 2),
        if hk : k.1 < 2 then
          D0.branchSubnets ⟨k.1, hk⟩ (patchSample (patchStencil1D 1 h) u x) *
            (D0.trunkNet x).ofLp ⟨k.1, hk⟩ else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hnot : ¬ k.1 < 2 := by simpa using hk
    simp [hnot]
  rw [hfilt]
  refine Finset.sum_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin 2))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ by ext; simpa using congrArg Fin.val hab)
    (fun m _ ↦ ⟨⟨m.1, lt_of_lt_of_le m.2 hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, by ext; rfl⟩)
    (fun k hk ↦ by simp [D0, (Finset.mem_filter.mp hk).2])

private lemma padFiniteDiffDON1D_linear_eq {K : ℕ} (hK : 2 ≤ K)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h : ℝ) (hh : h ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin 1)) :
    patchDONEval (padFiniteDiffDON1D K χ ε h) (patchStencil1D 1 h)
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 - x₀.ofLp 0) x₀ =
      downscalingOperator χ ε (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 - x₀.ofLp 0) x₀ := by
  rw [patchDONEval_padFiniteDiffDON1D hK]
  have hu₂_q : (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 - x₀.ofLp 0) =
      fun z ↦ 0 * (z.ofLp 0) ^ 2 + 1 * z.ofLp 0 + (-x₀.ofLp 0) := by
    ext z; simp [sub_eq_add_neg]
  rw [hu₂_q]
  exact patchDONEval_finiteDiffPatchDON1D_quadratic_eq le_rfl χ ε h hh 0 1 (-x₀.ofLp 0) x₀

/-- **Strict empirical loss decay from `r = 0` (vanilla) to `r = 1` (3-point patch)**: for any
`ε ≠ 0`, `h ≠ 0`, and `K ≥ 2`, on the two-function dataset `(u₁, u₂)` from
`vanilla_single_point_obstruction_trig`, the `r = 0` infimum loss is strictly positive while the
`r = 1` (`3`-point) infimum loss is `0`. -/
theorem patchInfEmpiricalLoss_strict_decay_zero_one_1D {ε h : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0)
    (K : ℕ) (hK : 2 ≤ K) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 4)
    let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let u₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0 - x₀.ofLp 0
    let u₀_pair : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i ↦ if i = 0 then u₁ else u₂
    let x_obs : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
    let u_obs : Fin 2 → ℝ :=
      fun i ↦ downscalingOperator (patchTrigCorrector 1) ε (u₀_pair i) (x_obs i)
    0 < patchInfEmpiricalLoss 1 1 K 2 (patchStencil1D 0 h) u₀_pair x_obs u_obs ∧
      patchInfEmpiricalLoss 3 1 K 2 (patchStencil1D 1 h) u₀_pair x_obs u_obs = 0 ∧
      patchInfEmpiricalLoss 3 1 K 2 (patchStencil1D 1 h) u₀_pair x_obs u_obs <
        patchInfEmpiricalLoss 1 1 K 2 (patchStencil1D 0 h) u₀_pair x_obs u_obs := by
  intro x₀ u₁ u₂ u₀_pair x_obs u_obs
  have hχ : patchTrigCorrector 1 0 (ε⁻¹ • x₀) = (4 * Real.pi)⁻¹ :=
    patchTrigCorrector_quarter_eq 1 hε
  have hdu₂ : coordPartial u₂ 0 x₀ = 1 := by
    simpa [u₂] using coordPartial_linear_diff 1 (0 : Fin 1) 0 x₀ x₀
  have hp0 : u₀_pair 0 = u₁ := by simp [u₀_pair]
  have hp1 : u₀_pair 1 = u₂ := by simp [u₀_pair]
  have hgap : u_obs 1 - u_obs 0 = ε * (4 * Real.pi)⁻¹ := by
    have h0 : u_obs 0 = 0 := by simp [u_obs, hp0, x_obs, downscalingOperator_apply, u₁]
    have h1 : u_obs 1 = ε * (4 * Real.pi)⁻¹ := by
      dsimp only [u_obs, x_obs]; rw [hp1, downscalingOperator_apply]
      simp only [Fin.sum_univ_one, hdu₂, hχ, mul_one]; simp [u₂]
    linarith
  have hgap_sq_pos : 0 < (u_obs 1 - u_obs 0) ^ 2 := by
    rw [sq_pos_iff, hgap]
    exact mul_ne_zero hε (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hpos_r0 : 0 < patchInfEmpiricalLoss 1 1 K 2 (patchStencil1D 0 h) u₀_pair x_obs u_obs := by
    have hlb : (1 / 4 : ℝ) * (u_obs 1 - u_obs 0) ^ 2 ≤
        patchInfEmpiricalLoss 1 1 K 2 (patchStencil1D 0 h) u₀_pair x_obs u_obs := by
      refine le_csInf ⟨_, ⟨zeroDON 1 1 K, rfl⟩⟩ ?_; rintro _ ⟨D, rfl⟩
      have hpred : patchDONEval D (patchStencil1D 0 h) u₁ x₀ =
          patchDONEval D (patchStencil1D 0 h) u₂ x₀ := by
        rw [patchDONEval_patchStencil1D_zero, patchDONEval_patchStencil1D_zero]
        exact vanillaDONEval_eq_of_eq_at D (by simp [u₁, u₂])
      simp only [patchSampledEmpiricalLoss_def, Fin.sum_univ_two, hp0, hp1, x_obs]
      set p := patchDONEval D (patchStencil1D 0 h) u₁ x₀; rw [← hpred]
      have hsq : (1 / 2 : ℝ) * (u_obs 1 - u_obs 0) ^ 2 ≤ (p - u_obs 0) ^ 2 + (p - u_obs 1) ^ 2 := by
        linarith [sq_nonneg (2 * p - u_obs 0 - u_obs 1)]
      calc (1 / 4 : ℝ) * (u_obs 1 - u_obs 0) ^ 2
          = (2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * (u_obs 1 - u_obs 0) ^ 2) := by ring
        _ ≤ (2 : ℝ)⁻¹ * ((p - u_obs 0) ^ 2 + (p - u_obs 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact lt_of_lt_of_le (mul_pos (by norm_num) hgap_sq_pos) hlb
  have hzero_r1 : patchInfEmpiricalLoss 3 1 K 2 (patchStencil1D 1 h) u₀_pair x_obs u_obs = 0 := by
    let DK := padFiniteDiffDON1D K (patchTrigCorrector 1) ε h
    have hz0 : patchDONEval DK (patchStencil1D 1 h) (u₀_pair 0) (x_obs 0) = u_obs 0 := by
      dsimp only [u_obs, x_obs]; rw [hp0, patchDONEval_padFiniteDiffDON1D hK]
      have hu₁_q : u₁ = fun z : EuclideanSpace ℝ (Fin 1) ↦
          0 * (z.ofLp 0) ^ 2 + 0 * z.ofLp 0 + 0 := by ext z; simp [u₁]
      rw [hu₁_q]; exact patchDONEval_finiteDiffPatchDON1D_quadratic_eq le_rfl (patchTrigCorrector 1)
        ε h hh 0 0 0 x₀
    have hz1 : patchDONEval DK (patchStencil1D 1 h) (u₀_pair 1) (x_obs 1) = u_obs 1 := by
      dsimp only [u_obs, x_obs]; rw [hp1]
      exact padFiniteDiffDON1D_linear_eq hK (patchTrigCorrector 1) ε h hh x₀
    have hloss_zero : patchSampledEmpiricalLoss (fun _ : Unit ↦ DK)
        (patchStencil1D 1 h) u₀_pair x_obs u_obs () = 0 := by
      rw [patchSampledEmpiricalLoss_def, Fin.sum_univ_two, hz0, hz1]; simp
    have hbd : BddBelow (Set.range fun D : StackedDeepONet 3 1 K ↦
        patchSampledEmpiricalLoss (fun _ : Unit ↦ D) (patchStencil1D 1 h) u₀_pair x_obs u_obs ()) :=
      ⟨0, by rintro _ ⟨D, rfl⟩; exact patchSampledEmpiricalLoss_nonneg _ _ _ _ _ ()⟩
    exact le_antisymm (hloss_zero ▸ csInf_le hbd ⟨DK, rfl⟩)
      (le_csInf ⟨_, ⟨zeroDON 3 1 K, rfl⟩⟩ (by
        rintro _ ⟨D, rfl⟩; exact patchSampledEmpiricalLoss_nonneg _ _ _ _ _ ()))
  exact ⟨hpos_r0, hzero_r1, hzero_r1 ▸ hpos_r0⟩

/-- **Strict test relative `\ell^2` error decay from `r = 0` to `r = 1`** on `1D` downscaling:
every `r = 0` network matching `u₁ ≡ 0` at `x₀ = (ε / 4) • e₀` incurs `patchTestRelL2Error = 1`
on `u₂(z) = z_0 - x₀,₀`, whereas on `r = 1` (`patchStencil1D 1 h`) `patchInfTestRelL2Error = 0`
for any `K ≥ 2`. -/
theorem patchInfTestRelL2Error_strict_decay_zero_one_1D {ε h : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0)
    (K : ℕ) (hK : 2 ≤ K) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 4)
    let u₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0 - x₀.ofLp 0
    let x_test : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
    let u_ref : Fin 1 → ℝ := fun _ ↦ downscalingOperator (patchTrigCorrector 1) ε u₂ x₀
    (∀ D : StackedDeepONet 1 1 K,
      patchDONEval D (patchStencil1D 0 h) (fun _ ↦ 0) x₀ = 0 →
      patchTestRelL2Error D (patchStencil1D 0 h) u₂ x_test u_ref = 1) ∧
    patchInfTestRelL2Error 3 1 K 1 (patchStencil1D 1 h) u₂ x_test u_ref = 0 := by
  intro x₀ u₂ x_test u_ref
  have hχ : patchTrigCorrector 1 0 (ε⁻¹ • x₀) = (4 * Real.pi)⁻¹ :=
    patchTrigCorrector_quarter_eq 1 hε
  have hdu₂ : coordPartial u₂ 0 x₀ = 1 := by
    simpa [u₂] using coordPartial_linear_diff 1 (0 : Fin 1) 0 x₀ x₀
  have hG₂_ne : u_ref 0 ≠ 0 := by
    change downscalingOperator (patchTrigCorrector 1) ε u₂ x₀ ≠ 0
    rw [downscalingOperator_apply]; simp only [Fin.sum_univ_one, hdu₂, hχ, mul_one]
    simp only [u₂, sub_self, zero_add]
    exact mul_ne_zero hε (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  refine ⟨fun D hD0 ↦ ?_, ?_⟩
  · have hDu₂ : patchDONEval D (patchStencil1D 0 h) u₂ x₀ = 0 := by
      have heq : patchDONEval D (patchStencil1D 0 h) (fun _ ↦ 0) x₀ =
          patchDONEval D (patchStencil1D 0 h) u₂ x₀ := by
        rw [patchDONEval_patchStencil1D_zero, patchDONEval_patchStencil1D_zero]
        exact vanillaDONEval_eq_of_eq_at D (by simp [u₂])
      linarith
    rw [patchTestRelL2Error_def, NumericalAnalysis.relativeL2Error_def,
      NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
    simp only [Fin.sum_univ_one, Pi.sub_apply, x_test, hDu₂, sub_zero, Real.sqrt_sq_eq_abs]
    exact div_self (abs_ne_zero.mpr hG₂_ne)
  · let DK := padFiniteDiffDON1D K (patchTrigCorrector 1) ε h
    have hDK_rel : patchTestRelL2Error DK (patchStencil1D 1 h) u₂ x_test u_ref = 0 := by
      have heq : (fun m : Fin 1 ↦ patchDONEval DK (patchStencil1D 1 h) u₂ (x_test m)) = u_ref := by
        ext m; fin_cases m; exact padFiniteDiffDON1D_linear_eq hK (patchTrigCorrector 1) ε h hh x₀
      rw [patchTestRelL2Error_def, heq, NumericalAnalysis.relativeL2Error_self]
    have hbd : BddBelow (Set.range fun D : StackedDeepONet 3 1 K ↦
        patchTestRelL2Error D (patchStencil1D 1 h) u₂ x_test u_ref) :=
      ⟨0, by rintro _ ⟨D, rfl⟩; exact NumericalAnalysis.relativeL2Error_nonneg _ _⟩
    exact le_antisymm (hDK_rel ▸ csInf_le hbd ⟨DK, rfl⟩)
      (le_csInf ⟨_, ⟨zeroDON 3 1 K, rfl⟩⟩ (by
        rintro _ ⟨D, rfl⟩; exact NumericalAnalysis.relativeL2Error_nonneg _ _))

end FiniteDifferenceRecovery

/-! ### Part 5: Discretization Non-Invariance of Standard DON Patches (Remark 2(2)) -/

section DiscretizationNonInvariance

/-- **Architectural cardinality mismatch**: two patches of distinct sensor cardinalities `N₁ ≠ N₂`
produce branch input spaces `EuclideanSpace ℝ (Fin N₁)` and `EuclideanSpace ℝ (Fin N₂)` of
strictly different `ℝ`-vector-space dimensions (`finrank`). -/
theorem patchInput_finrank_ne_of_ne {N₁ N₂ : ℕ} (hne : N₁ ≠ N₂) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N₁)) ≠
      Module.finrank ℝ (EuclideanSpace ℝ (Fin N₂)) := by
  simpa [finrank_euclideanSpace_fin] using hne

/-- **Quantitative step-size sensitivity on a fixed sensor count (`r ≥ 1`)**: evaluating
`finiteDiffPatchDON1D` calibrated for step `h₁ ≠ 0` on a patch discretized with step `h₂` yields a
prediction discrepancy proportional to `(h₂ / h₁ - 1)` on `u_0(z) = a (z_0 - x_0)`. -/
theorem patchDONEval_finiteDiffPatchDON1D_step_mismatch_eq {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ε h₁ h₂ : ℝ) (hh₁ : h₁ ≠ 0) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ a * (z.ofLp 0 - x.ofLp 0)
    patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x -
        downscalingOperator χ ε u₀ x = ε * χ 0 (ε⁻¹ • x) * a * (h₂ / h₁ - 1) := by
  intro u₀; rw [patchDONEval_eq_sum, Fin.sum_univ_two]
  simp only [finiteDiffPatchDON1D, patchSample_ofLp, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, Fin.cons_zero, Fin.cons_one]
  have hr_off : patchStencil1D r h₂ ⟨r, by omega⟩ = 0 := by
    ext i; fin_cases i; simp [patchStencil1D]
  have hr_plus : patchStencil1D r h₂ ⟨r + 1, by omega⟩ = EuclideanSpace.single 0 h₂ := by
    ext i; fin_cases i; simp [patchStencil1D]
  have hr_minus : patchStencil1D r h₂ ⟨r - 1, by omega⟩ = -EuclideanSpace.single 0 h₂ := by
    ext i; fin_cases i; simp only [patchStencil1D, PiLp.neg_apply, EuclideanSpace.single,
      PiLp.single_apply]; rw [Nat.cast_sub hr]; push_cast; ring
  have hdu₀ : coordPartial u₀ 0 x = a := coordPartial_linear_diff a 0 0 x x
  rw [hr_off, add_zero, hr_plus, hr_minus, ← sub_eq_add_neg, downscalingOperator_apply,
    Fin.sum_univ_one, hdu₀]
  simp only [u₀, sub_self, mul_zero, PiLp.add_apply, PiLp.sub_apply, EuclideanSpace.single,
    PiLp.single_apply, ↓reduceIte]
  field_simp [hh₁]; ring

/-- **Strict step-size non-invariance witness**: whenever `ε ≠ 0`, `χ 0 (ε⁻¹ • x) ≠ 0`, `h₁ ≠ 0`,
and `h₂ ≠ h₁`, evaluating the `h₁`-calibrated `finiteDiffPatchDON1D` on a patch sampled at step
`h₂` incurs error `|ε * χ 0 (ε⁻¹ • x)| * |h₂ / h₁ - 1| > 0`, whereas at step `h₁` error is `0`. -/
theorem patchDONEval_finiteDiffPatchDON1D_step_mismatch_ne {r : ℕ} (hr : 1 ≤ r)
    (χ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) {ε h₁ h₂ : ℝ} (hε : ε ≠ 0) (hh₁ : h₁ ≠ 0)
    (hne : h₂ ≠ h₁) {x : EuclideanSpace ℝ (Fin 1)} (hχ : χ 0 (ε⁻¹ • x) ≠ 0) :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0 - x.ofLp 0
    patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₁) u₀ x =
        downscalingOperator χ ε u₀ x ∧
      patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x ≠
        downscalingOperator χ ε u₀ x ∧
      |patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x -
          downscalingOperator χ ε u₀ x| = |ε * χ 0 (ε⁻¹ • x)| * |h₂ / h₁ - 1| ∧
      0 < |patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x -
          downscalingOperator χ ε u₀ x| := by
  intro u₀
  have hmatch : patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₁) u₀ x =
      downscalingOperator χ ε u₀ x := by
    have hq : u₀ = fun z : EuclideanSpace ℝ (Fin 1) ↦
        0 * (z.ofLp 0) ^ 2 + 1 * z.ofLp 0 + (-x.ofLp 0) := by ext z; simp [u₀, sub_eq_add_neg]
    rw [hq]; exact patchDONEval_finiteDiffPatchDON1D_quadratic_eq hr χ ε h₁ hh₁ 0 1 (-x.ofLp 0) x
  have herr : patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x -
      downscalingOperator χ ε u₀ x = ε * χ 0 (ε⁻¹ • x) * (h₂ / h₁ - 1) := by
    simpa [u₀] using patchDONEval_finiteDiffPatchDON1D_step_mismatch_eq hr χ ε h₁ h₂ hh₁ 1 x
  have hfac : h₂ / h₁ - 1 ≠ 0 := fun h0 ↦ hne ((div_eq_one_iff_eq hh₁).mp (sub_eq_zero.mp h0))
  have herr_ne : patchDONEval (finiteDiffPatchDON1D r hr χ ε h₁) (patchStencil1D r h₂) u₀ x -
      downscalingOperator χ ε u₀ x ≠ 0 := by rw [herr]; exact mul_ne_zero (mul_ne_zero hε hχ) hfac
  refine ⟨hmatch, sub_ne_zero.mp herr_ne, by rw [herr, abs_mul], abs_pos.mpr herr_ne⟩

/-- Concrete trigonometric witness of step-size non-invariance for `r = 1` (`3`-point patch). -/
theorem patchSample_step_mismatch_ne_trig {ε h₁ h₂ : ℝ} (hε : ε ≠ 0) (hh₁ : h₁ ≠ 0)
    (hne : h₂ ≠ h₁) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 4)
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0 - x₀.ofLp 0
    patchDONEval (finiteDiffPatchDON1D 1 le_rfl (patchTrigCorrector 1) ε h₁)
        (patchStencil1D 1 h₁) u₀ x₀ = downscalingOperator (patchTrigCorrector 1) ε u₀ x₀ ∧
    |patchDONEval (finiteDiffPatchDON1D 1 le_rfl (patchTrigCorrector 1) ε h₁)
        (patchStencil1D 1 h₂) u₀ x₀ - downscalingOperator (patchTrigCorrector 1) ε u₀ x₀| =
      |ε| / (4 * Real.pi) * |h₂ / h₁ - 1| ∧
    0 < |patchDONEval (finiteDiffPatchDON1D 1 le_rfl (patchTrigCorrector 1) ε h₁)
        (patchStencil1D 1 h₂) u₀ x₀ - downscalingOperator (patchTrigCorrector 1) ε u₀ x₀| := by
  intro x₀ u₀
  have hχ : patchTrigCorrector 1 0 (ε⁻¹ • x₀) = (4 * Real.pi)⁻¹ :=
    patchTrigCorrector_quarter_eq 1 hε
  have hχ_ne : patchTrigCorrector 1 0 (ε⁻¹ • x₀) ≠ 0 := by
    rw [hχ]; exact inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  obtain ⟨hm, -, heq, hpos⟩ := patchDONEval_finiteDiffPatchDON1D_step_mismatch_ne le_rfl
    (patchTrigCorrector 1) hε hh₁ hne hχ_ne
  refine ⟨hm, ?_, hpos⟩
  rw [heq, hχ, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]; ring

end DiscretizationNonInvariance

end Papers.arxiv_2308_14188

end
