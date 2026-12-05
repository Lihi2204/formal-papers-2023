module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Finite element interpolated neural networks for solving forward and inverse problems",
   arXiv:2306.06304, https://arxiv.org/abs/2306.06304v2, DOI:
   https://doi.org/10.1016/j.cma.2023.116505. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2306_06304.Emulation
public import Papers.arxiv_2306_06304.InverseProblem
public import Papers.arxiv_2306_06304.ResidualNorms
public import Papers.arxiv_2306_06304.SobolevLagrange

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parameter-Space Differentiability, Source Counterexamples, and End-to-End FEINN Synthesis

Parameter-space regularity, Fréchet chain-rule differentiation, genuine-carrier counterexamples,
and end-to-end Sobolev $Q_1$ synthesis for finite element interpolated neural networks (FEINNs)
following Badia, Li, and Martín (`arXiv:2306.06304v2`):

1. **Repaired parameter-space smoothness, three-factor chain rule, and squared loss smoothness
   (§3, §6.2)**: smooth positive `NeuralNetwork.softplus` activation alongside `Real.tanh`;
   parameter-space `ContDiff` and `Differentiable` theorems for `NeuralNetwork.ANNChain.ofParams`,
   `NeuralNetwork.ANNChain.paramRealizeEuclid`, `NeuralNetwork.ANNChain.paramRealizeScalar`, and
   `FiniteElement.nodalDofMap`; global parameter continuity of `FiniteElement.feinnParamLoss` for
   arbitrary continuous activations; off-kink pointwise differentiability of
   `FiniteElement.nodalDofMap` for `NeuralNetwork.relu`; exact Fréchet derivative and three-factor
   chain rule `(dL / dr_h) ∘ (dr_h / du_h) ∘ (du_h / dθ)` for positive-definite Gram-weighted
   residual norms away from zero residual (specialized to `FiniteElement.dualEuclidNorm`,
   `FiniteElement.feinnMassL2Loss`, `FiniteElement.feinnRieszEnergyLoss`, and
   `FiniteElement.feinnRieszL2Loss`); and everywhere differentiability and $\mathcal{C}^k$
   smoothness of the squared residual loss `FiniteElement.feinnParamLossSq`.
2. **Genuine-carrier counterexamples on 2D Sobolev convection-diffusion-reaction (§3, §6.1.2)**:
   `FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_relu` (ReLU kink away from zero
   residual) and `FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_tanh_at_minimizer`
   (unsquared norm cone point at a `Real.tanh` global minimizer) on `unitOpenBox 2` in both
   `dualEuclidNorm` and `discreteRieszProj`.
3. **End-to-end 2D $Q_1$ joint synthesis (`m = 2`, `N = 4` interior degrees of freedom)**:
   `FiniteElement.cdrBenchmark_unitSquareQ1_twoByTwo_endToEnd` jointly establishes 4-DoF $Q_1$
   dimension and stiffness invertibility, unique continuous $H^1_0((0, 1)^2)$ and nonzero discrete
   $Q_1$ weak solutions, global minimization and converse uniqueness of the ReLU emulation network,
   Céa's optimal $H^1((0, 1)^2)$ error bound, $\mathcal{C}^\infty$ smoothness of the squared FEINN
   loss for `Real.tanh` and `NeuralNetwork.softplus`, Fréchet differentiability of the unsquared
   `Real.tanh` loss at `θ = 0`, and global optimality for `FiniteElement.feinnInverseStateLoss`.

## Main declarations

* `NeuralNetwork.softplus`, `NeuralNetwork.softplus_pos`, `NeuralNetwork.hasDerivAt_softplus`,
  `NeuralNetwork.differentiable_softplus`, `NeuralNetwork.contDiff_softplus`,
  `NeuralNetwork.differentiable_tanh`, `NeuralNetwork.differentiableAt_relu`,
  `NeuralNetwork.not_differentiableAt_relu_zero`
* `NeuralNetwork.ANNChain.contDiff_ofParams_realize`,
  `NeuralNetwork.ANNChain.differentiable_ofParams_realize`,
  `NeuralNetwork.ANNChain.contDiff_paramRealizeEuclid_left`,
  `NeuralNetwork.ANNChain.contDiff_paramRealizeScalar_left`,
  `NeuralNetwork.ANNChain.differentiable_paramRealizeScalar_left`,
  `NeuralNetwork.ANNChain.PreactNeZero`
* `FiniteElement.contDiff_nodalDofMap`, `FiniteElement.differentiable_nodalDofMap`,
  `FiniteElement.differentiableAt_nodalDofMap_relu_of_preact_ne_zero`,
  `FiniteElement.continuous_feinnParamLoss`
* `FiniteElement.dotProductCLM`, `FiniteElement.sqrtQuadFormDerivCLM`,
  `FiniteElement.hasFDerivAt_sqrt_quadForm_of_posDef`,
  `FiniteElement.hasFDerivAt_discreteResidualCoord_dof`,
  `FiniteElement.hasFDerivAt_feinnParamLoss_dualWeightedNorm`,
  `FiniteElement.differentiableAt_feinnParamLoss_dualWeightedNorm`,
  `FiniteElement.hasFDerivAt_feinnParamLoss_dualEuclidNorm`,
  `FiniteElement.differentiableAt_feinnParamLoss_dualEuclidNorm`,
  `FiniteElement.hasFDerivAt_feinnMassL2Loss_param`,
  `FiniteElement.differentiableAt_feinnMassL2Loss_param`,
  `FiniteElement.hasFDerivAt_feinnRieszEnergyLoss_param`,
  `FiniteElement.differentiableAt_feinnRieszEnergyLoss_param`,
  `FiniteElement.hasFDerivAt_feinnRieszL2Loss_param`,
  `FiniteElement.differentiableAt_feinnRieszL2Loss_param`
* `FiniteElement.feinnParamLossSq`, `FiniteElement.isMinOn_feinnParamLossSq_iff`,
  `FiniteElement.feinnParamLossSq_dualWeightedNorm_eq_dotProduct`,
  `FiniteElement.hasFDerivAt_feinnParamLossSq_dualWeightedNorm`,
  `FiniteElement.differentiable_feinnParamLossSq_dualWeightedNorm`,
  `FiniteElement.contDiff_feinnParamLossSq_dualWeightedNorm`,
  `FiniteElement.contDiff_feinnParamLossSq_dualWeightedNorm_tanh`,
  `FiniteElement.contDiff_feinnParamLossSq_dualWeightedNorm_softplus`
* `FiniteElement.twoLayerScalarChain`, `FiniteElement.cdrReluKinkParams`,
  `FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_relu`,
  `FiniteElement.cdrTanhMinParams`,
  `FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_tanh_at_minimizer`,
  `FiniteElement.cdrBenchmark_unitSquareQ1_twoByTwo_endToEnd`

All declarations below live inside `namespace Papers.arxiv_2306_06304`.

## Source correspondence

* `method-forward.tex`: `\label{sec:num-an}`, `\label{prop:differentiable}`
  (`method-forward.tex:112–126`), `\label{prop:error-est}`
* `method-inverse.tex`: `\label{sec:method_inverse}`, `\label{eq:inverse_loss}`
* `numexp.tex`: `\label{subsubsec:singular_cdr_eq_exp}`, `\label{sec:inverse}` (`numexp.tex:233`)

## Formalization Notes

In `method-forward.tex:112–124` (`\label{prop:differentiable}`, `arXiv:2306.06304v2`), the informal
statement asserts that the FEINN forward loss $\mathscr{L}$ is differentiable for $\mathcal{C}^0$
activation functions via
$\frac{\mathrm{d}\mathscr{L}}{\mathrm{d}\boldsymbol{\theta}} =
\frac{\mathrm{d}\mathscr{L}}{\mathrm{d}\mathbf{r}_h}
\frac{\mathrm{d}\mathbf{r}_h}{\mathrm{d}\mathbf{u}_h}
\frac{\mathrm{d}\mathbf{u}_h}{\mathrm{d}\boldsymbol{\theta}}$. Two statement discrepancies arise:
(i) everywhere differentiability of $\boldsymbol{\theta} \mapsto \mathbf{u}_h(\boldsymbol{\theta})$
requires a differentiable ($\mathcal{C}^1$ for continuous gradients) activation rather than merely
$\mathcal{C}^0$, as shown by $\rho = \mathrm{relu} \in \mathcal{C}^0(\mathbb{R})$ away from zero
residual (`FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_relu`), whereas
$\mathrm{relu}$ is pointwise differentiable off the zero-pre-activation kink locus
(`FiniteElement.differentiableAt_nodalDofMap_relu_of_preact_ne_zero`); and (ii) the unsquared
quadratic residual norm $\mathbf{r}_h \mapsto \sqrt{\mathbf{r}_h^\top \mathbf{G} \mathbf{r}_h}$ is
non-differentiable at $\mathbf{r}_h = \mathbf{0}$ even for $\rho = \tanh \in \mathcal{C}^\infty$
(`FiniteElement.not_differentiableAt_cdrBenchmark_feinnParamLoss_tanh_at_minimizer`), whereas it is
Fréchet differentiable away from $\mathbf{r}_h = \mathbf{0}$
(`FiniteElement.hasFDerivAt_feinnParamLoss_dualWeightedNorm`) and its square $\mathscr{L}^2$
(`FiniteElement.feinnParamLossSq`) is Fréchet differentiable everywhere for differentiable $\rho$
and $\mathcal{C}^k$ smooth for $\mathcal{C}^k$ activations
(`FiniteElement.differentiable_feinnParamLossSq_dualWeightedNorm`,
`FiniteElement.contDiff_feinnParamLossSq_dualWeightedNorm`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06304

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Smooth and Piecewise-Linear Activations and Parameter-Space Regularity -/

namespace NeuralNetwork

open _root_.NeuralNetwork

/-- Smooth positive softplus scalar activation `softplus(x) = ln(1 + exp(x))`. -/
def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

open Real in
theorem softplus_def (x : ℝ) : softplus x = log (1 + exp x) := rfl

open Real in
@[simp, grind =]
theorem softplus_zero : softplus 0 = log 2 := by rw [softplus_def, Real.exp_zero]; norm_num

/-- Strict positivity `0 < softplus x` for all `x : ℝ`. -/
theorem softplus_pos (x : ℝ) : 0 < softplus x := Real.log_pos (by linarith [Real.exp_pos x])

/-- Exact scalar derivative `softplus'(x) = exp(x) / (1 + exp(x))`. -/
theorem hasDerivAt_softplus (x : ℝ) :
    HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x :=
  ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)

/-- Global differentiability of `NeuralNetwork.softplus` on `ℝ`. -/
theorem differentiable_softplus : Differentiable ℝ softplus :=
  fun x ↦ (hasDerivAt_softplus x).differentiableAt

@[simp, grind =]
theorem deriv_softplus (x : ℝ) : deriv softplus x = Real.exp x / (1 + Real.exp x) :=
  (hasDerivAt_softplus x).deriv

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, including `⊤`) of `softplus`. -/
theorem contDiff_softplus {k : WithTop ℕ∞} : ContDiff ℝ k softplus :=
  (contDiff_const.add Real.contDiff_exp).log fun _ ↦ by positivity

/-- Global differentiability of `Real.tanh` on `ℝ`. -/
theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  (contDiff_tanh (k := (1 : ℕ∞))).differentiable one_ne_zero

/-- Off-kink pointwise differentiability of `NeuralNetwork.relu` at any `x ≠ 0`. -/
theorem differentiableAt_relu {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ relu x := by
  rcases hx.lt_or_gt with hneg | hpos
  · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Iio_mem_nhds hneg] with y hy using relu_eq_zero_of_nonpos hy.le
  · refine ((hasDerivAt_id x).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioi_mem_nhds hpos] with y hy using relu_eq_self_of_nonneg hy.le

/-- `NeuralNetwork.relu` is not differentiable at the origin `x = 0`. -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ relu 0 := by
  intro h
  have hd := h.hasDerivAt
  have hl : HasDerivWithinAt relu 0 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
      (fun x hx ↦ relu_eq_zero_of_nonpos hx) relu_zero
  have hr : HasDerivWithinAt relu 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr
      (fun x hx ↦ relu_eq_self_of_nonneg hx) relu_zero
  have hul := uniqueDiffOn_Iic (0 : ℝ) 0 (Set.mem_Iic.mpr le_rfl)
  have hur := uniqueDiffOn_Ici (0 : ℝ) 0 (Set.mem_Ici.mpr le_rfl)
  linarith [(hd.hasDerivWithinAt.derivWithin hul).symm.trans (hl.derivWithin hul),
    (hd.hasDerivWithinAt.derivWithin hur).symm.trans (hr.derivWithin hur)]

private lemma differentiable_multidimAct {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {d : ℕ} :
    Differentiable ℝ (multidimAct ρ (d := d)) :=
  differentiable_pi.mpr fun i ↦ hρ.comp (differentiable_apply i)

namespace ANNChain

open _root_.NeuralNetwork.ANNChain

private lemma contDiff_uncurry_eval_ofParams {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  rw [show (fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦ (AffineLayer.ofParams p.1).eval p.2 i) =
      fun p ↦ (∑ j : Fin m, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
        p.1 (finProdFinEquiv (i, Fin.last m)) from
    funext fun p ↦ AffineLayer.eval_ofParams_apply p.1 p.2 i]
  exact (ContDiff.sum fun j _ ↦
    ((contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ) _).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_snd)).add
    ((contDiff_apply ℝ (fun _ : Fin (n * (m + 1)) ↦ ℝ) _).comp contDiff_fst)

private lemma differentiable_uncurry_eval_ofParams {m n : ℕ} :
    Differentiable ℝ fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2 :=
  (contDiff_uncurry_eval_ofParams (k := (1 : ℕ∞))).differentiable one_ne_zero

private lemma contDiff_uncurry_realize_ofParams {m n : ℕ} (c₀ : ANNChain m n)
    {k : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k fun p : (Fin c₀.paramCount → ℝ) × (Fin m → ℝ) ↦
      (c₀.ofParams p.1).realize ρ p.2 := by
  induction c₀ with
  | single _ => exact contDiff_uncurry_eval_ofParams
  | @cons m r n head₀ tail₀ ih =>
    let P := Fin (cons head₀ tail₀).paramCount → ℝ
    have hθ_head : ContDiff ℝ k fun p : P × (Fin m → ℝ) ↦
        (fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q), p.2) :=
      (contDiff_pi.mpr fun q ↦
        (contDiff_apply ℝ (fun _ : Fin (cons head₀ tail₀).paramCount ↦ ℝ)
          (Fin.castAdd tail₀.paramCount q)).comp contDiff_fst).prodMk contDiff_snd
    have hθ_tail : ContDiff ℝ k fun p : P × (Fin m → ℝ) ↦
        fun q ↦ p.1 (Fin.natAdd (r * (m + 1)) q) :=
      contDiff_pi.mpr fun q ↦
        (contDiff_apply ℝ (fun _ : Fin (cons head₀ tail₀).paramCount ↦ ℝ)
          (Fin.natAdd (r * (m + 1)) q)).comp contDiff_fst
    exact ih.comp (hθ_tail.prodMk
      ((contDiff_multidimAct hρ).comp (contDiff_uncurry_eval_ofParams.comp hθ_head)))

private lemma differentiable_uncurry_realize_ofParams {m n : ℕ} (c₀ : ANNChain m n)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) :
    Differentiable ℝ fun p : (Fin c₀.paramCount → ℝ) × (Fin m → ℝ) ↦
      (c₀.ofParams p.1).realize ρ p.2 := by
  induction c₀ with
  | single _ => exact differentiable_uncurry_eval_ofParams
  | @cons m r n head₀ tail₀ ih =>
    let P := Fin (cons head₀ tail₀).paramCount → ℝ
    have hθ_head : Differentiable ℝ fun p : P × (Fin m → ℝ) ↦
        (fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q), p.2) :=
      ((contDiff_pi.mpr fun q ↦
        (contDiff_apply ℝ (fun _ : Fin (cons head₀ tail₀).paramCount ↦ ℝ)
          (Fin.castAdd tail₀.paramCount q)).comp contDiff_fst).prodMk
        (contDiff_snd (n := (1 : ℕ∞)))).differentiable one_ne_zero
    have hθ_tail : Differentiable ℝ fun p : P × (Fin m → ℝ) ↦
        fun q ↦ p.1 (Fin.natAdd (r * (m + 1)) q) :=
      (contDiff_pi.mpr fun q ↦
        (contDiff_apply ℝ (fun _ : Fin (cons head₀ tail₀).paramCount ↦ ℝ)
          (Fin.natAdd (r * (m + 1)) q)).comp (contDiff_fst (n := (1 : ℕ∞)))).differentiable
        one_ne_zero
    exact ih.comp (hθ_tail.prodMk
      ((differentiable_multidimAct hρ).comp (differentiable_uncurry_eval_ofParams.comp hθ_head)))

/-- Parameter-space $\mathcal{C}^k$ smoothness of `θ ↦ (c₀.ofParams θ).realize ρ x`. -/
theorem contDiff_ofParams_realize {m n : ℕ} (c₀ : ANNChain m n) {k : WithTop ℕ∞}
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) (x : Fin m → ℝ) :
    ContDiff ℝ k (fun θ : Fin c₀.paramCount → ℝ ↦ (c₀.ofParams θ).realize ρ x) :=
  (contDiff_uncurry_realize_ofParams c₀ hρ).comp (contDiff_id.prodMk contDiff_const)

/-- Parameter-space Fréchet differentiability of `θ ↦ (c₀.ofParams θ).realize ρ x`. -/
theorem differentiable_ofParams_realize {m n : ℕ} (c₀ : ANNChain m n)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (x : Fin m → ℝ) :
    Differentiable ℝ (fun θ : Fin c₀.paramCount → ℝ ↦ (c₀.ofParams θ).realize ρ x) :=
  (differentiable_uncurry_realize_ofParams c₀ hρ).comp
    (differentiable_id.prodMk (differentiable_const x))

/-- Parameter-space $\mathcal{C}^k$ smoothness of `θ ↦ ANNChain.paramRealizeEuclid c₀ ρ θ x`. -/
theorem contDiff_paramRealizeEuclid_left {d m : ℕ} (c₀ : ANNChain d m)
    {k : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ k (fun θ : EuclideanSpace ℝ (Fin c₀.paramCount) ↦
      ANNChain.paramRealizeEuclid c₀ ρ θ x) :=
  (PiLp.contDiff_toLp (p := 2)).comp ((ANNChain.contDiff_ofParams_realize c₀ hρ x.ofLp).comp
    (PiLp.contDiff_ofLp (p := 2)))

/-- Parameter-space $\mathcal{C}^k$ smoothness of `θ ↦ ANNChain.paramRealizeScalar c₀ ρ θ x`. -/
theorem contDiff_paramRealizeScalar_left {d : ℕ} (c₀ : ANNChain d 1)
    {k : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ k (fun θ : EuclideanSpace ℝ (Fin c₀.paramCount) ↦
      ANNChain.paramRealizeScalar c₀ ρ θ x) :=
  ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (PiLp.contDiff_ofLp (p := 2))).comp
    (ANNChain.contDiff_paramRealizeEuclid_left c₀ hρ x)

/-- Parameter-space Fréchet differentiability of `θ ↦ ANNChain.paramRealizeScalar c₀ ρ θ x`. -/
theorem differentiable_paramRealizeScalar_left {d : ℕ} (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (x : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun θ : EuclideanSpace ℝ (Fin c₀.paramCount) ↦
      ANNChain.paramRealizeScalar c₀ ρ θ x) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiable.comp
    ((ANNChain.differentiable_ofParams_realize c₀ hρ x.ofLp).comp
      (EuclideanSpace.equiv (Fin c₀.paramCount) ℝ).toContinuousLinearMap.differentiable)

@[simp, grind =]
theorem realize_ofParams_zero {m n : ℕ} (c₀ : ANNChain m n) (ρ : ℝ → ℝ) (x : Fin m → ℝ) :
    (c₀.ofParams 0).realize ρ x = 0 := by
  induction c₀ with
  | single _ =>
    ext i; change (AffineLayer.ofParams 0).eval x i = 0
    rw [AffineLayer.eval_ofParams_apply]; simp
  | cons _ tail₀ ih =>
    change (tail₀.ofParams 0).realize ρ _ = 0; exact ih _

@[simp, grind =]
theorem paramRealizeScalar_zero {d : ℕ} (c₀ : ANNChain d 1) (ρ : ℝ → ℝ) :
    ANNChain.paramRealizeScalar c₀ ρ 0 = 0 := by
  ext x; rw [paramRealizeScalar_apply, WithLp.ofLp_zero, ANNChain.realize_ofParams_zero c₀]; rfl

/-- Structural off-kink condition along an `ANNChain`: every hidden affine pre-activation coordinate
at input `x` under activation `ρ` is nonzero. -/
def PreactNeZero : {m n : ℕ} → ANNChain m n → (ℝ → ℝ) → (Fin m → ℝ) → Prop
  | _, _, single _, _, _ => True
  | _, _, cons head tail, ρ, x =>
      (∀ i, head.eval x i ≠ 0) ∧ ANNChain.PreactNeZero tail ρ (multidimAct ρ (head.eval x))

@[simp, grind =]
theorem preactNeZero_single {m n : ℕ} (L : AffineLayer m n) (ρ : ℝ → ℝ) (x : Fin m → ℝ) :
    ANNChain.PreactNeZero (single L) ρ x ↔ True := Iff.rfl

@[simp, grind =]
theorem preactNeZero_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (ρ : ℝ → ℝ) (x : Fin m → ℝ) :
    ANNChain.PreactNeZero (cons head tail) ρ x ↔
      (∀ i : Fin k, head.eval x i ≠ 0) ∧
        ANNChain.PreactNeZero tail ρ (multidimAct ρ (head.eval x)) := Iff.rfl

private lemma differentiableAt_realize_ofParams_relu_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ} (c₀ : ANNChain m n)
    {p : E → Fin c₀.paramCount → ℝ} {g : E → Fin m → ℝ} {z₀ : E}
    (hp : DifferentiableAt ℝ p z₀) (hg : DifferentiableAt ℝ g z₀)
    (hnz : PreactNeZero (c₀.ofParams (p z₀)) relu (g z₀)) :
    DifferentiableAt ℝ (fun z ↦ (c₀.ofParams (p z)).realize relu (g z)) z₀ := by
  induction c₀ with
  | single _ => exact (differentiable_uncurry_eval_ofParams _).comp z₀ (hp.prodMk hg)
  | @cons m k n head₀ tail₀ ih =>
    rcases (preactNeZero_cons _ _ relu (g z₀)).mp hnz with ⟨hhead_nz, htail_nz⟩
    let p_head : E → Fin (k * (m + 1)) → ℝ := fun z q ↦ p z (Fin.castAdd tail₀.paramCount q)
    let p_tail : E → Fin tail₀.paramCount → ℝ := fun z q ↦ p z (Fin.natAdd (k * (m + 1)) q)
    have hp_head : DifferentiableAt ℝ p_head z₀ :=
      differentiableAt_pi.mpr fun q ↦ (differentiableAt_pi.mp hp) _
    have hp_tail : DifferentiableAt ℝ p_tail z₀ :=
      differentiableAt_pi.mpr fun q ↦ (differentiableAt_pi.mp hp) _
    let preact : E → Fin k → ℝ := fun z ↦ (AffineLayer.ofParams (p_head z)).eval (g z)
    have hpreact : DifferentiableAt ℝ preact z₀ :=
      (differentiable_uncurry_eval_ofParams _).comp z₀ (hp_head.prodMk hg)
    have hact : DifferentiableAt ℝ (fun z ↦ multidimAct relu (preact z)) z₀ :=
      differentiableAt_pi.mpr fun i ↦
        (differentiableAt_relu (hhead_nz i)).comp z₀ ((differentiableAt_pi.mp hpreact) i)
    exact ih hp_tail hact htail_nz
private lemma differentiableAt_paramRealizeScalar_relu_of_preactNeZero {d : ℕ} (c₀ : ANNChain d 1)
    {θ : EuclideanSpace ℝ (Fin c₀.paramCount)} {x : EuclideanSpace ℝ (Fin d)}
    (hnz : ANNChain.PreactNeZero (c₀.ofParams θ.ofLp) relu x.ofLp) :
    DifferentiableAt ℝ
      (fun θ' : EuclideanSpace ℝ (Fin c₀.paramCount) ↦
        ANNChain.paramRealizeScalar c₀ relu θ' x) θ := by
  have h1 := (differentiableAt_realize_ofParams_relu_aux c₀ differentiableAt_id
    (differentiableAt_const x.ofLp) hnz).comp θ
    ((EuclideanSpace.equiv (Fin c₀.paramCount) ℝ).toContinuousLinearMap.differentiableAt)
  exact (differentiableAt_pi.mp h1) 0
end ANNChain
end NeuralNetwork
/-! ### 2. Nodal Map Regularity, Three-Factor Chain Rule, and Squared Loss Smoothness (§3) -/

namespace FiniteElement

open _root_.FiniteElement _root_.NeuralNetwork NeuralNetwork

section NodalMapRegularity
variable {d N : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
@[simp, grind =]
theorem nodalDofMap_zero (S : NodalLagrangeSpace d N U) (c₀ : ANNChain d 1) (ρ : ℝ → ℝ) :
    nodalDofMap S c₀ ρ 0 = 0 := by
  ext i; rw [nodalDofMap_apply, ANNChain.paramRealizeScalar_zero c₀]; rfl

/-- Parameter-space $\mathcal{C}^k$ smoothness of `nodalDofMap S c₀ ρ` when `ρ` is `ContDiff ℝ k`.
-/
theorem contDiff_nodalDofMap (S : NodalLagrangeSpace d N U) (c₀ : ANNChain d 1)
    {k : WithTop ℕ∞} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k (nodalDofMap S c₀ ρ) :=
  contDiff_pi.mpr fun i ↦ ANNChain.contDiff_paramRealizeScalar_left c₀ hρ (S.node i)

/-- Parameter-space Fréchet differentiability of `nodalDofMap S c₀ ρ` when `ρ` is differentiable. -/
theorem differentiable_nodalDofMap (S : NodalLagrangeSpace d N U) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) :
    Differentiable ℝ (nodalDofMap S c₀ ρ) :=
  differentiable_pi.mpr fun i ↦ ANNChain.differentiable_paramRealizeScalar_left c₀ hρ (S.node i)

/-- Off-kink pointwise Fréchet differentiability of `nodalDofMap S c₀ relu` at `θ` whenever all
hidden pre-activations at every node `S.node i` are nonzero. -/
theorem differentiableAt_nodalDofMap_relu_of_preact_ne_zero (S : NodalLagrangeSpace d N U)
    (c₀ : ANNChain d 1) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hpre : ∀ i : Fin N, ANNChain.PreactNeZero (c₀.ofParams θ.ofLp) relu (S.node i).ofLp) :
    DifferentiableAt ℝ (nodalDofMap S c₀ relu) θ :=
  differentiableAt_pi.mpr fun i ↦
    ANNChain.differentiableAt_paramRealizeScalar_relu_of_preactNeZero c₀ (hpre i)
end NodalMapRegularity
section GlobalContinuity
variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
  (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)

private lemma lipschitzWith_discreteResidual :
    LipschitzWith ‖a‖₊ (discreteResidual a ℓ u_bar_h V_h) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro w₁ w₂
  rw [dist_eq_norm, dist_eq_norm, discreteResidual_sub_discreteResidual, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg _))
    fun v_h ↦ ?_
  calc ‖((a (w₂ - w₁)).comp V_h.subtypeL) v_h‖ = ‖a (w₂ - w₁) v_h.1‖ := rfl
    _ ≤ ‖a‖ * ‖w₂ - w₁‖ * ‖v_h‖ := by
        simpa only [Submodule.norm_coe] using a.le_opNorm₂ (w₂ - w₁) v_h.1
    _ = ‖a‖ * ‖w₁ - w₂‖ * ‖v_h‖ := by rw [norm_sub_rev]

private lemma continuous_elemOfDofs : Continuous S_trial.elemOfDofs := by
  rw [show S_trial.elemOfDofs = fun c : Fin N → ℝ ↦ ∑ i : Fin N, c i • S_trial.shape i from
    funext S_trial.elemOfDofs_def]
  fun_prop

/-- Global parameter continuity of `feinnParamLoss` for any continuous activation `ρ` (including
`NeuralNetwork.relu`) and any continuous residual functional `normY` on `StrongDual ℝ V_h`. -/
theorem continuous_feinnParamLoss {normY : StrongDual ℝ V_h → ℝ} (hnorm : Continuous normY)
    (c₀ : ANNChain d 1) {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ) := by
  rw [show feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ =
      fun θ ↦ normY (discreteResidual a ℓ u_bar_h V_h
        (S_trial.elemOfDofs (nodalDofMap S_trial c₀ ρ θ))) from
    funext (feinnParamLoss_eq_normY_elemOfDofs a ℓ u_bar_h S_trial V_h normY c₀ ρ)]
  exact hnorm.comp (((lipschitzWith_discreteResidual a ℓ u_bar_h V_h).continuous).comp
    ((continuous_elemOfDofs S_trial).comp (continuous_nodalDofMap S_trial c₀ hρ)))
end GlobalContinuity
section ThreeFactorChainRule
/-- Continuous linear functional `v ↦ w ⬝ᵥ v` on `Fin N → ℝ`. -/
def dotProductCLM {N : ℕ} (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, w i • ContinuousLinearMap.proj (R := ℝ) i

theorem dotProductCLM_def {N : ℕ} (w : Fin N → ℝ) :
    dotProductCLM w = ∑ i : Fin N, w i • ContinuousLinearMap.proj (R := ℝ) i := rfl

@[simp, grind =]
theorem dotProductCLM_apply {N : ℕ} (w v : Fin N → ℝ) :
    dotProductCLM w v = dotProduct w v := by simp [dotProductCLM_def, dotProduct]

/-- Continuous linear functional `v ↦ (Real.sqrt (r ⬝ᵥ G *ᵥ r))⁻¹ * ((G *ᵥ r) ⬝ᵥ v)` giving the
Fréchet derivative $\frac{\mathrm{d}\mathscr{L}}{\mathrm{d}\mathbf{r}_h}$ of the `G`-weighted
residual norm at `r`. -/
def sqrtQuadFormDerivCLM {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  (Real.sqrt (dotProduct r (G *ᵥ r)))⁻¹ • dotProductCLM (G *ᵥ r)

theorem sqrtQuadFormDerivCLM_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (r : Fin N → ℝ) :
    sqrtQuadFormDerivCLM G r =
      (Real.sqrt (dotProduct r (G *ᵥ r)))⁻¹ • dotProductCLM (G *ᵥ r) := rfl

@[simp, grind =]
theorem sqrtQuadFormDerivCLM_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (r v : Fin N → ℝ) :
    sqrtQuadFormDerivCLM G r v =
      (Real.sqrt (dotProduct r (G *ᵥ r)))⁻¹ * dotProduct (G *ᵥ r) v := by
  simp [sqrtQuadFormDerivCLM_def]

private lemma hasFDerivAt_quadForm_of_isSymm {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (r : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ dotProduct y (G *ᵥ y))
      ((2 : ℝ) • dotProductCLM (G *ᵥ r)) r := by
  let π := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (π i).hasFDerivAt.mul ((π i).hasFDerivAt.comp r (hasFDerivAt_mulVec G r))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [π, dotProduct]
  · ext v
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      π, ContinuousLinearMap.proj_apply, matMulVecCLM_apply, smul_eq_mul, dotProductCLM_apply,
      Function.comp_apply]
    rw [Finset.sum_add_distrib]
    change dotProduct r (G *ᵥ v) + dotProduct (G *ᵥ r) v = 2 * dotProduct (G *ᵥ r) v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq]; ring

/-- Fréchet derivative of `y ↦ Real.sqrt (y ⬝ᵥ G *ᵥ y)` for `G.PosDef` at any `r ≠ 0`. -/
theorem hasFDerivAt_sqrt_quadForm_of_posDef {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) {r : Fin N → ℝ} (hr : r ≠ 0) :
    HasFDerivAt (fun y : Fin N → ℝ ↦ Real.sqrt (dotProduct y (G *ᵥ y)))
      (sqrtQuadFormDerivCLM G r) r := by
  have hsymm : G.IsSymm := by simpa using hG.isHermitian
  have hpos : 0 < dotProduct r (G *ᵥ r) := by simpa using hG.dotProduct_mulVec_pos hr
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt r
    (hasFDerivAt_quadForm_of_isSymm hsymm r)
  refine hcomp.congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, dotProductCLM_apply, sqrtQuadFormDerivCLM_apply]; ring

private lemma posDef_one_matrix (N : ℕ) : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun c hc ↦ ?_
  change 0 < dotProduct c ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ c)
  rw [Matrix.one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (c j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

section ResidualLossChainRule
variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
  (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) (b_test : Module.Basis (Fin N) ℝ V_h)

/-- Exact Fréchet derivative `-matMulVecCLM (feStiffnessMatrix a S_trial.shape φ_test)` of the
affine discrete residual coordinate map. -/
theorem hasFDerivAt_discreteResidualCoord_dof (φ_test : Fin N → U) (u_dof : Fin N → ℝ) :
    HasFDerivAt
      (fun c : Fin N → ℝ ↦ discreteResidualCoord a ℓ u_bar_h φ_test (S_trial.elemOfDofs c))
      (-matMulVecCLM (feStiffnessMatrix a S_trial.shape φ_test)) u_dof := by
  rw [show (fun c : Fin N → ℝ ↦
      discreteResidualCoord a ℓ u_bar_h φ_test (S_trial.elemOfDofs c)) =
      fun c ↦ feLoadVec a ℓ u_bar_h φ_test -
        (feStiffnessMatrix a S_trial.shape φ_test).mulVec c from
    funext (discreteResidualCoord_elemOfDofs a ℓ u_bar_h S_trial φ_test)]
  have hsub := (hasFDerivAt_const (feLoadVec a ℓ u_bar_h φ_test) u_dof).fun_sub
    (hasFDerivAt_mulVec (feStiffnessMatrix a S_trial.shape φ_test) u_dof)
  rwa [zero_sub] at hsub

/-- Repaired three-factor Fréchet derivative formula for `feinnParamLoss` under `dualWeightedNorm`:
for differentiable `ρ` and `θ` with nonzero discrete residual, the derivative equals
`(sqrtQuadFormDerivCLM G r_h) ∘ (-matMulVecCLM A) ∘ fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ`. -/
theorem hasFDerivAt_feinnParamLoss_dualWeightedNorm {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (c₀ : ANNChain d 1) {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ)
    {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    HasFDerivAt (feinnParamLoss a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ)
      ((sqrtQuadFormDerivCLM G
          (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM
            (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  let φ_test : Fin N → U := fun i ↦ (b_test i : U)
  let r_θ := discreteResidualCoord a ℓ u_bar_h φ_test
    (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ))
  have hr_nz : r_θ ≠ 0 := fun hr0 ↦ hres
    ((discreteResidual_eq_zero_iff_discreteResidualCoord_eq_zero a ℓ u_bar_h V_h b_test _).mpr hr0)
  have h3 : HasFDerivAt (fun y : Fin N → ℝ ↦ Real.sqrt (dotProduct y (G *ᵥ y)))
      (sqrtQuadFormDerivCLM G r_θ)
      (discreteResidualCoord a ℓ u_bar_h φ_test
        (S_trial.elemOfDofs (nodalDofMap S_trial c₀ ρ θ))) := by
    rw [← interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap]
    exact hasFDerivAt_sqrt_quadForm_of_posDef hG hr_nz
  have hcomp := h3.comp θ ((hasFDerivAt_discreteResidualCoord_dof a ℓ u_bar_h S_trial φ_test _).comp
    θ (differentiable_nodalDofMap S_trial c₀ hρ θ).hasFDerivAt)
  exact hcomp.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun θ' ↦ by
    rw [Function.comp_apply, Function.comp_apply, feinnParamLoss_eq_normY_elemOfDofs,
      dualWeightedNorm_def, dualCoordEquiv_discreteResidual]

/-- Fréchet differentiability of `feinnParamLoss` under `dualWeightedNorm` (`G.PosDef`) for
differentiable `ρ` away from zero discrete residual. -/
theorem differentiableAt_feinnParamLoss_dualWeightedNorm {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) (c₀ : ANNChain d 1) {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ)
    {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    DifferentiableAt ℝ
      (feinnParamLoss a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ) θ :=
  (hasFDerivAt_feinnParamLoss_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test hG c₀ hρ
    hres).differentiableAt

/-- Three-factor Fréchet derivative of `feinnParamLoss` under `dualEuclidNorm` (`G = 1`). -/
theorem hasFDerivAt_feinnParamLoss_dualEuclidNorm (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    HasFDerivAt (feinnParamLoss a ℓ u_bar_h S_trial V_h (dualEuclidNorm V_h b_test) c₀ ρ)
      ((sqrtQuadFormDerivCLM (1 : Matrix (Fin N) (Fin N) ℝ)
          (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM
            (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  rw [show dualEuclidNorm V_h b_test = dualWeightedNorm V_h b_test 1 from
    funext fun φ ↦ (dualWeightedNorm_one_eq_dualEuclidNorm V_h b_test φ).symm]
  exact hasFDerivAt_feinnParamLoss_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test
    (posDef_one_matrix N) c₀ hρ hres

/-- Fréchet differentiability of `feinnParamLoss` under `dualEuclidNorm` away from zero residual. -/
theorem differentiableAt_feinnParamLoss_dualEuclidNorm (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    DifferentiableAt ℝ
      (feinnParamLoss a ℓ u_bar_h S_trial V_h (dualEuclidNorm V_h b_test) c₀ ρ) θ :=
  (hasFDerivAt_feinnParamLoss_dualEuclidNorm a ℓ u_bar_h S_trial V_h b_test c₀ hρ
    hres).differentiableAt
end ResidualLossChainRule
section MassCorollary
variable {d N : ℕ} {U H_L2 : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
  (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U) [FiniteDimensional ℝ V_h]

/-- Three-factor Fréchet derivative of `θ ↦ feinnMassL2Loss ... (ANNChain.paramRealizeScalar
c₀ ρ θ)` away
from zero discrete residual. -/
theorem hasFDerivAt_feinnMassL2Loss_param (b_test : Module.Basis (Fin N) ℝ V_h)
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    HasFDerivAt
      (fun θ' ↦ feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj
        (ANNChain.paramRealizeScalar c₀ ρ θ'))
      ((sqrtQuadFormDerivCLM (feMassMatrix ι_L2 (fun i ↦ (b_test i : U)))⁻¹
          (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  rw [show (fun θ' ↦ feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj
      (ANNChain.paramRealizeScalar c₀ ρ θ')) = feinnParamLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test (feMassMatrix ι_L2 (fun i ↦ (b_test i : U)))⁻¹) c₀ ρ by
    ext θ'; rw [feinnMassL2Loss_eq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test ι_L2 h_inj,
      feinnParamLoss_def]]
  exact hasFDerivAt_feinnParamLoss_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test
    (posDef_feMassMatrix V_h b_test ι_L2 h_inj).inv c₀ hρ hres

/-- Fréchet differentiability of `θ ↦ feinnMassL2Loss ... (ANNChain.paramRealizeScalar c₀ ρ
θ)` away from
zero discrete residual. -/
theorem differentiableAt_feinnMassL2Loss_param (b_test : Module.Basis (Fin N) ℝ V_h)
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    DifferentiableAt ℝ
      (fun θ' ↦ feinnMassL2Loss a ℓ u_bar_h S_trial V_h ι_L2 h_inj
        (ANNChain.paramRealizeScalar c₀ ρ θ')) θ :=
  (hasFDerivAt_feinnMassL2Loss_param a ℓ u_bar_h S_trial V_h b_test ι_L2 h_inj c₀ hρ
    hres).differentiableAt
end MassCorollary
section RieszCorollaries
variable {d N : ℕ} {U H_L2 : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H_L2] [InnerProductSpace ℝ H_L2]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
  (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)

private lemma posDef_rieszL2GramMatrix (b_test : Module.Basis (Fin N) ℝ V_h)
    (ι_L2 : U →L[ℝ] H_L2) (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) :
    ((feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹ *
      feMassMatrix ι_L2 (fun i ↦ (b_test i : U)) *
      (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹).PosDef := by
  set B_h := feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U))
  set M_h := feMassMatrix ι_L2 (fun i ↦ (b_test i : U))
  have hB : B_h.PosDef := posDef_feMassMatrix V_h b_test (ContinuousLinearMap.id ℝ U) fun _ _ h ↦ h
  have hM : M_h.PosDef := posDef_feMassMatrix V_h b_test ι_L2 h_inj
  have hBsymm : B_h⁻¹.IsSymm := by simpa using hB.inv.isHermitian
  have hMsymm : M_h.IsSymm := by simpa using hM.isHermitian
  have hG_herm : (B_h⁻¹ * M_h * B_h⁻¹).IsHermitian := by
    change (B_h⁻¹ * M_h * B_h⁻¹)ᵀ = B_h⁻¹ * M_h * B_h⁻¹
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hBsymm.eq, hMsymm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_herm fun c hc ↦ ?_
  have hy_ne : B_h⁻¹ *ᵥ c ≠ 0 := fun hy0 ↦ hc <| by
    calc c = (B_h * B_h⁻¹) *ᵥ c := by
          rw [Matrix.mul_nonsing_inv _ (B_h.isUnit_iff_isUnit_det.mp hB.isUnit), Matrix.one_mulVec]
      _ = B_h *ᵥ (B_h⁻¹ *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  change 0 < dotProduct c ((B_h⁻¹ * M_h * B_h⁻¹) *ᵥ c)
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hBsymm.eq]
  simpa using hM.dotProduct_mulVec_pos hy_ne

/-- Three-factor Fréchet derivative of `θ ↦ feinnRieszEnergyLoss ...
(ANNChain.paramRealizeScalar c₀ ρ θ)`
away from zero discrete residual. -/
theorem hasFDerivAt_feinnRieszEnergyLoss_param [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    HasFDerivAt
      (fun θ' ↦ feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h (ANNChain.paramRealizeScalar c₀ ρ θ'))
      ((sqrtQuadFormDerivCLM
          (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹
          (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  rw [show (fun θ' ↦ feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h
      (ANNChain.paramRealizeScalar c₀ ρ θ')) =
      feinnParamLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test
          (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹) c₀ ρ by
    ext θ'; rw [feinnRieszEnergyLoss_eq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test,
      feinnParamLoss_def]]
  exact hasFDerivAt_feinnParamLoss_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test
    (posDef_feMassMatrix V_h b_test (ContinuousLinearMap.id ℝ U) (fun _ _ h ↦ h)).inv c₀ hρ hres

/-- Fréchet differentiability of `θ ↦ feinnRieszEnergyLoss ... (ANNChain.paramRealizeScalar c₀
ρ θ)` away
from zero discrete residual. -/
theorem differentiableAt_feinnRieszEnergyLoss_param [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    DifferentiableAt ℝ
      (fun θ' ↦ feinnRieszEnergyLoss a ℓ u_bar_h S_trial V_h
        (ANNChain.paramRealizeScalar c₀ ρ θ')) θ :=
  (hasFDerivAt_feinnRieszEnergyLoss_param a ℓ u_bar_h S_trial V_h b_test c₀ hρ
    hres).differentiableAt

/-- Three-factor Fréchet derivative of `θ ↦ feinnRieszL2Loss ... (ANNChain.paramRealizeScalar
c₀ ρ θ)` away
from zero discrete residual. -/
theorem hasFDerivAt_feinnRieszL2Loss_param [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    HasFDerivAt
      (fun θ' ↦ feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2 (ANNChain.paramRealizeScalar c₀ ρ θ'))
      ((sqrtQuadFormDerivCLM
          ((feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹ *
            feMassMatrix ι_L2 (fun i ↦ (b_test i : U)) *
            (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹)
          (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  rw [show (fun θ' ↦ feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2
      (ANNChain.paramRealizeScalar c₀ ρ θ')) =
      feinnParamLoss a ℓ u_bar_h S_trial V_h
        (dualWeightedNorm V_h b_test
          ((feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹ *
            feMassMatrix ι_L2 (fun i ↦ (b_test i : U)) *
            (feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (b_test i : U)))⁻¹)) c₀ ρ by
    ext θ'; rw [feinnRieszL2Loss_eq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test ι_L2,
      feinnParamLoss_def]]
  exact hasFDerivAt_feinnParamLoss_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test
    (posDef_rieszL2GramMatrix V_h b_test ι_L2 h_inj) c₀ hρ hres

/-- Fréchet differentiability of `θ ↦ feinnRieszL2Loss ... (ANNChain.paramRealizeScalar c₀ ρ
θ)` away from
zero discrete residual when `ι_L2` is injective on `V_h`. -/
theorem differentiableAt_feinnRieszL2Loss_param [CompleteSpace V_h]
    (b_test : Module.Basis (Fin N) ℝ V_h) (ι_L2 : U →L[ℝ] H_L2)
    (h_inj : ∀ v ∈ V_h, ι_L2 v = 0 → v = 0) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {θ : EuclideanSpace ℝ (Fin c₀.paramCount)}
    (hres : discreteResidual a ℓ u_bar_h V_h
      (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)) ≠ 0) :
    DifferentiableAt ℝ
      (fun θ' ↦ feinnRieszL2Loss a ℓ u_bar_h S_trial V_h ι_L2
        (ANNChain.paramRealizeScalar c₀ ρ θ')) θ :=
  (hasFDerivAt_feinnRieszL2Loss_param a ℓ u_bar_h S_trial V_h b_test ι_L2 h_inj c₀ hρ
    hres).differentiableAt
end RieszCorollaries
end ThreeFactorChainRule
section SquaredResidualLoss
variable {d N : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (u_bar_h : U)
  (S_trial : NodalLagrangeSpace d N U) (V_h : Submodule ℝ U)

/-- Squared parameter-space forward FEINN loss `feinnParamLossSq ... θ = (feinnParamLoss ... θ)^2`.
-/
def feinnParamLossSq (normY : StrongDual ℝ V_h → ℝ) (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) : ℝ :=
  (feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ θ) ^ 2

theorem feinnParamLossSq_def (normY : StrongDual ℝ V_h → ℝ) (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLossSq a ℓ u_bar_h S_trial V_h normY c₀ ρ θ =
      (feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ θ) ^ 2 := rfl

@[simp, grind =]
theorem feinnParamLossSq_apply (normY : StrongDual ℝ V_h → ℝ) (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLossSq a ℓ u_bar_h S_trial V_h normY c₀ ρ θ =
      (normY (discreteResidual a ℓ u_bar_h V_h
        (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))) ^ 2 := rfl

/-- When `normY` is nonnegative, `feinnParamLossSq` and `feinnParamLoss` share the same minimizers.
-/
theorem isMinOn_feinnParamLossSq_iff {normY : StrongDual ℝ V_h → ℝ} (hnn : ∀ φ, 0 ≤ normY φ)
    (c₀ : ANNChain d 1) (ρ : ℝ → ℝ) (s : Set (EuclideanSpace ℝ (Fin c₀.paramCount)))
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    IsMinOn (feinnParamLossSq a ℓ u_bar_h S_trial V_h normY c₀ ρ) s θ ↔
      IsMinOn (feinnParamLoss a ℓ u_bar_h S_trial V_h normY c₀ ρ) s θ := by
  simp only [isMinOn_iff, feinnParamLossSq_def]
  refine forall₂_congr fun θ' _ ↦
    ⟨fun h ↦ le_of_sq_le_sq h (by rw [feinnParamLoss_apply]; exact hnn _),
      fun h ↦ pow_le_pow_left₀ (by rw [feinnParamLoss_apply]; exact hnn _) h 2⟩

/-- Smooth quadratic representation `feinnParamLossSq ... = r(θ) ⬝ᵥ G *ᵥ r(θ)` for `G.PosDef`. -/
theorem feinnParamLossSq_dualWeightedNorm_eq_dotProduct (b_test : Module.Basis (Fin N) ℝ V_h)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (c₀ : ANNChain d 1) (ρ : ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ θ =
      dotProduct
        (discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
          (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))
        (G *ᵥ discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
          (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ))) := by
  rw [feinnParamLossSq_apply, dualWeightedNorm_sq_of_posSemidef V_h b_test hG.posSemidef,
    dualCoordEquiv_discreteResidual]

/-- Everywhere Fréchet derivative of `feinnParamLossSq` under `dualWeightedNorm` (`G.PosDef`) for
differentiable `ρ`, valid even at global minimizers where `discreteResidual = 0`. -/
theorem hasFDerivAt_feinnParamLossSq_dualWeightedNorm (b_test : Module.Basis (Fin N) ℝ V_h)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (θ : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    HasFDerivAt (feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ)
      (((2 : ℝ) • dotProductCLM (G *ᵥ
          discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
            (S_trial.interp (ANNChain.paramRealizeScalar c₀ ρ θ)))).comp
        ((-matMulVecCLM (feStiffnessMatrix a S_trial.shape (fun i ↦ (b_test i : U)))).comp
          (fderiv ℝ (nodalDofMap S_trial c₀ ρ) θ))) θ := by
  let φ_test : Fin N → U := fun i ↦ (b_test i : U)
  have hsymm : G.IsSymm := by simpa using hG.isHermitian
  have hcomp := (hasFDerivAt_quadForm_of_isSymm hsymm
    (discreteResidualCoord a ℓ u_bar_h φ_test
      (S_trial.elemOfDofs (nodalDofMap S_trial c₀ ρ θ)))).comp θ
    ((hasFDerivAt_discreteResidualCoord_dof a ℓ u_bar_h S_trial φ_test _).comp θ
      (differentiable_nodalDofMap S_trial c₀ hρ θ).hasFDerivAt)
  rw [← interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap] at hcomp
  exact hcomp.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun θ' ↦ by
    rw [Function.comp_apply, Function.comp_apply,
      feinnParamLossSq_dualWeightedNorm_eq_dotProduct a ℓ u_bar_h S_trial V_h b_test hG c₀ ρ θ',
      interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap]

/-- Everywhere Fréchet differentiability of `feinnParamLossSq` under `dualWeightedNorm` (`G.PosDef`)
whenever `ρ` is differentiable on `ℝ`. -/
theorem differentiable_feinnParamLossSq_dualWeightedNorm (b_test : Module.Basis (Fin N) ℝ V_h)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) (c₀ : ANNChain d 1)
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) :
    Differentiable ℝ
      (feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ) :=
  fun θ ↦ (hasFDerivAt_feinnParamLossSq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test hG c₀
    hρ θ).differentiableAt

private lemma contDiff_quadForm {k : WithTop ℕ∞} (G : Matrix (Fin N) (Fin N) ℝ) :
    ContDiff ℝ k (fun y : Fin N → ℝ ↦ dotProduct y (G *ᵥ y)) := by
  rw [show (fun y : Fin N → ℝ ↦ dotProduct y (G *ᵥ y)) =
      fun y ↦ ∑ i : Fin N, y i * ∑ j : Fin N, G i j * y j by
    ext y; simp [dotProduct, Matrix.mulVec]]
  exact ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) i).mul
    (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j))

private lemma contDiff_discreteResidualCoord_dof {k : WithTop ℕ∞} (φ_test : Fin N → U) :
    ContDiff ℝ k
      (fun c : Fin N → ℝ ↦ discreteResidualCoord a ℓ u_bar_h φ_test (S_trial.elemOfDofs c)) := by
  rw [show (fun c : Fin N → ℝ ↦
      discreteResidualCoord a ℓ u_bar_h φ_test (S_trial.elemOfDofs c)) =
      fun c ↦ feLoadVec a ℓ u_bar_h φ_test -
        (feStiffnessMatrix a S_trial.shape φ_test).mulVec c from
    funext (discreteResidualCoord_elemOfDofs a ℓ u_bar_h S_trial φ_test)]
  exact contDiff_const.sub (matMulVecCLM (feStiffnessMatrix a S_trial.shape φ_test)).contDiff
/-- Global $\mathcal{C}^k$ smoothness of `feinnParamLossSq` under `dualWeightedNorm` (`G.PosDef`)
whenever `ρ` is `ContDiff ℝ k`. -/
theorem contDiff_feinnParamLossSq_dualWeightedNorm {k : WithTop ℕ∞}
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (c₀ : ANNChain d 1) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k
      (feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ) := by
  rw [show feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ ρ =
      (fun y : Fin N → ℝ ↦ dotProduct y (G *ᵥ y)) ∘
        (fun c : Fin N → ℝ ↦ discreteResidualCoord a ℓ u_bar_h (fun i ↦ (b_test i : U))
          (S_trial.elemOfDofs c)) ∘ nodalDofMap S_trial c₀ ρ by
    ext θ; rw [Function.comp_apply, Function.comp_apply,
      feinnParamLossSq_dualWeightedNorm_eq_dotProduct a ℓ u_bar_h S_trial V_h b_test hG c₀ ρ θ,
      interp_paramRealizeScalar_eq_elemOfDofs_nodalDofMap]]
  exact (contDiff_quadForm G).comp ((contDiff_discreteResidualCoord_dof a ℓ u_bar_h S_trial _).comp
    (contDiff_nodalDofMap S_trial c₀ hρ))

/-- Global $\mathcal{C}^k$ smoothness of `feinnParamLossSq` for `Real.tanh`. -/
theorem contDiff_feinnParamLossSq_dualWeightedNorm_tanh {k : WithTop ℕ∞}
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (c₀ : ANNChain d 1) :
    ContDiff ℝ k
      (feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ Real.tanh) :=
  contDiff_feinnParamLossSq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test hG c₀ contDiff_tanh

/-- Global $\mathcal{C}^k$ smoothness of `feinnParamLossSq` for `NeuralNetwork.softplus`. -/
theorem contDiff_feinnParamLossSq_dualWeightedNorm_softplus {k : WithTop ℕ∞}
    (b_test : Module.Basis (Fin N) ℝ V_h) {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (c₀ : ANNChain d 1) :
    ContDiff ℝ k
      (feinnParamLossSq a ℓ u_bar_h S_trial V_h (dualWeightedNorm V_h b_test G) c₀ softplus) :=
  contDiff_feinnParamLossSq_dualWeightedNorm a ℓ u_bar_h S_trial V_h b_test hG c₀ contDiff_softplus
end SquaredResidualLoss
/-! ### 3. Genuine-Carrier Counterexamples and End-to-End 2D Sobolev Synthesis -/

section AbstractCounterexampleAndSynthesisHelpers
/-- Two-layer scalar-output architecture `ANNChain 2 1` (`dims = [2, 1, 1]`, `paramCount = 5`). -/
def twoLayerScalarChain : ANNChain 2 1 :=
  ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 1) (ANNChain.single (⟨0, 0⟩ : AffineLayer 1 1))

theorem twoLayerScalarChain_def :
    twoLayerScalarChain =
      ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 1) (ANNChain.single (⟨0, 0⟩ : AffineLayer 1 1)) := rfl

@[simp, grind =]
theorem dims_twoLayerScalarChain : twoLayerScalarChain.dims = [2, 1, 1] := rfl

@[simp, grind =]
theorem hiddenLength_twoLayerScalarChain : twoLayerScalarChain.hiddenLength = 1 := rfl

@[simp, grind =]
theorem hiddenDim_twoLayerScalarChain : twoLayerScalarChain.hiddenDim = [1] := rfl

/-- Explicit parameter vector `θ₀` for `twoLayerScalarChain` setting output weight (index `3`) to
`1` and all other weights/biases to `0`. -/
def cdrReluKinkParams : EuclideanSpace ℝ (Fin twoLayerScalarChain.paramCount) :=
  EuclideanSpace.single ⟨3, by decide⟩ 1

theorem cdrReluKinkParams_def :
    cdrReluKinkParams = EuclideanSpace.single ⟨3, by decide⟩ 1 := rfl

private lemma single_ofLp_paramCount (i j : Fin twoLayerScalarChain.paramCount) (c : ℝ) :
    (EuclideanSpace.single i c).ofLp j = if j.1 = i.1 then c else 0 := by
  simp [EuclideanSpace.single, Fin.ext_iff]

private lemma paramRealizeScalar_cdrReluKink_line (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ANNChain.paramRealizeScalar twoLayerScalarChain relu
      (cdrReluKinkParams +
        t • EuclideanSpace.single (⟨2, by decide⟩ : Fin twoLayerScalarChain.paramCount) 1) x =
      relu t := by
  let θ_raw : Fin twoLayerScalarChain.paramCount → ℝ :=
    (cdrReluKinkParams +
      t • EuclideanSpace.single (⟨2, by decide⟩ : Fin twoLayerScalarChain.paramCount) 1).ofLp
  change (AffineLayer.ofParams (fun q ↦ θ_raw (Fin.natAdd 3 q))).eval
    (multidimAct relu ((AffineLayer.ofParams (fun p ↦ θ_raw (Fin.castAdd 2 p))).eval x.ofLp)) 0 =
      relu t
  rw [AffineLayer.eval_ofParams_apply, Fin.sum_univ_one, multidimAct_apply,
    AffineLayer.eval_ofParams_apply, Fin.sum_univ_two]
  have hθ : ∀ k : Fin (1 * (2 + 1) + 1 * (1 + 1)),
      θ_raw k = (if k.1 = 3 then 1 else 0) + t * (if k.1 = 2 then 1 else 0) := fun k ↦ by
    let k' : Fin twoLayerScalarChain.paramCount := k
    change cdrReluKinkParams.ofLp k' +
      t * (EuclideanSpace.single (⟨2, by decide⟩ : Fin twoLayerScalarChain.paramCount)
        (1 : ℝ)).ofLp k' = _
    rw [cdrReluKinkParams_def, single_ofLp_paramCount, single_ofLp_paramCount]
  simp [hθ, finProdFinEquiv]

private lemma paramRealizeScalar_outBias_line (u₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ANNChain.paramRealizeScalar twoLayerScalarChain Real.tanh
      (EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount) u₀ +
        t • EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount) 1) x =
      u₀ + t := by
  let θ_raw : Fin twoLayerScalarChain.paramCount → ℝ :=
    (EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount) u₀ +
      t • EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount) 1).ofLp
  change (AffineLayer.ofParams (fun q ↦ θ_raw (Fin.natAdd 3 q))).eval
    (multidimAct Real.tanh
      ((AffineLayer.ofParams (fun p ↦ θ_raw (Fin.castAdd 2 p))).eval x.ofLp)) 0 = u₀ + t
  rw [AffineLayer.eval_ofParams_apply, Fin.sum_univ_one, multidimAct_apply,
    AffineLayer.eval_ofParams_apply, Fin.sum_univ_two]
  have hθ : ∀ k : Fin (1 * (2 + 1) + 1 * (1 + 1)),
      θ_raw k = (if k.1 = 4 then u₀ else 0) + t * (if k.1 = 4 then 1 else 0) := fun k ↦ by
    let k' : Fin twoLayerScalarChain.paramCount := k
    change (EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount) u₀).ofLp
      k' + t * (EuclideanSpace.single (⟨4, by decide⟩ : Fin twoLayerScalarChain.paramCount)
        (1 : ℝ)).ofLp k' = _
    rw [single_ofLp_paramCount, single_ofLp_paramCount]
  simp [hθ, finProdFinEquiv]

private lemma differentiableAt_line_comp {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} {θ v : EuclideanSpace ℝ (Fin n)}
    (hL : DifferentiableAt ℝ L θ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ L (θ + t • v)) 0 := by
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ θ + t • v) 0 :=
    (differentiableAt_const θ).add (differentiableAt_id.smul_const v)
  have hθ : θ + (0 : ℝ) • v = θ := by simp
  exact (hθ ▸ hL).comp 0 hline
private lemma not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ abs (0 : ℝ) := by
  intro habs
  have hrelu_eq : relu = fun t : ℝ ↦ (t + |t|) / 2 := by
    ext t; rw [relu_def]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring
  exact not_differentiableAt_relu_zero (hrelu_eq ▸ (differentiableAt_id.add habs).div_const 2)
section OneDofHilbertHelpers
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (S₁ : NodalLagrangeSpace 2 1 U)

private lemma discreteResidual_one_dof_eq_smul (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discreteResidual a ℓ 0 S₁.space (S₁.interp w) =
      (ℓ (S₁.shape 0) - w (S₁.node 0) * a (S₁.shape 0) (S₁.shape 0)) •
        (dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1) := by
  apply (dualCoordEquiv S₁.space S₁.basis).injective
  ext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [dualCoordEquiv_discreteResidual, discreteResidualCoord_apply, S₁.coe_basis_apply, zero_add,
    S₁.interp_eq_sum, Fin.sum_univ_one, map_smul, smul_apply, smul_eq_mul, map_smul,
    LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]

private lemma dualEuclidNorm_one_dof_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    dualEuclidNorm S₁.space S₁.basis (discreteResidual a ℓ 0 S₁.space (S₁.interp w)) =
      |ℓ (S₁.shape 0) - w (S₁.node 0) * a (S₁.shape 0) (S₁.shape 0)| := by
  rw [discreteResidual_one_dof_eq_smul a ℓ S₁ w, dualEuclidNorm_def, map_smul,
    LinearEquiv.apply_symm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have h1 : ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1)‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 1 ↦ ℝ) 0 1))]
  rw [h1, mul_one]

private lemma rieszNorm_one_dof_eq_const_mul (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ‖(discreteRieszProj S₁.space (discreteResidual a ℓ 0 S₁.space (S₁.interp w)) : U)‖ =
      ‖(discreteRieszProj S₁.space
          ((dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1)) : U)‖ *
        |ℓ (S₁.shape 0) - w (S₁.node 0) * a (S₁.shape 0) (S₁.shape 0)| := by
  rw [discreteResidual_one_dof_eq_smul a ℓ S₁ w, map_smul, Submodule.coe_smul_of_tower, norm_smul,
    Real.norm_eq_abs, mul_comm]

private lemma norm_one_dof_rieszBasis_pos :
    0 < ‖(discreteRieszProj S₁.space
      ((dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1)) : U)‖ := by
  rw [norm_pos_iff]; intro h0
  have hin := inner_discreteRieszProj_eq S₁.space
    ((dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1)) (S₁.basis 0)
  rw [h0, inner_zero_left, dualCoordEquiv_symm_apply_basis, Pi.single_eq_same] at hin
  exact zero_ne_one hin
private lemma not_differentiableAt_one_dof_relu (hf₀ : 0 < ℓ (S₁.shape 0))
    (ha₀ : 0 < a (S₁.shape 0) (S₁.shape 0)) :
    Continuous relu ∧
      discreteResidual a ℓ 0 S₁.space
        (S₁.interp (ANNChain.paramRealizeScalar twoLayerScalarChain relu cdrReluKinkParams)) ≠ 0 ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
          twoLayerScalarChain relu) cdrReluKinkParams ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss a ℓ 0 S₁ S₁.space (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖)
          twoLayerScalarChain relu) cdrReluKinkParams := by
  set f₀ := ℓ (S₁.shape 0); set a₀ := a (S₁.shape 0) (S₁.shape 0)
  let v : EuclideanSpace ℝ (Fin twoLayerScalarChain.paramCount) :=
    EuclideanSpace.single ⟨2, by decide⟩ 1
  have heval0 : ANNChain.paramRealizeScalar twoLayerScalarChain relu
      cdrReluKinkParams (S₁.node 0) = 0 := by
    simpa using paramRealizeScalar_cdrReluKink_line 0 (S₁.node 0)
  have hres_ne : discreteResidual a ℓ 0 S₁.space
      (S₁.interp (ANNChain.paramRealizeScalar twoLayerScalarChain relu cdrReluKinkParams)) ≠ 0 := by
    intro h0
    have hev := congrArg (fun φ : StrongDual ℝ S₁.space ↦ φ (S₁.basis 0)) h0
    rw [discreteResidual_one_dof_eq_smul a ℓ S₁, heval0, zero_mul, sub_zero, smul_apply,
      dualCoordEquiv_symm_apply_basis, Pi.single_eq_same, smul_eq_mul, mul_one, zero_apply] at hev
    exact hf₀.ne' hev
  have hpos_nhds : ∀ᶠ t : ℝ in nhds 0, 0 < f₀ - relu t * a₀ := by
    filter_upwards [Iio_mem_nhds (div_pos hf₀ ha₀)] with t ht
    linarith [(lt_div_iff₀ ha₀).mp (show relu t < f₀ / a₀ by
      rw [relu_def]; exact max_lt ht (div_pos hf₀ ha₀))]
  have hnot_scaled : ∀ {C : ℝ}, 0 < C →
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ C * |f₀ - relu t * a₀|) 0 := by
    intro C hC hg
    have hev : (fun t : ℝ ↦ (f₀ - (C * |f₀ - relu t * a₀|) / C) / a₀) =ᶠ[nhds 0] relu := by
      filter_upwards [hpos_nhds] with t ht
      rw [abs_of_pos ht, mul_div_cancel_left₀ _ hC.ne']
      have ha₀_ne : a₀ ≠ 0 := ha₀.ne'; field_simp; ring
    exact not_differentiableAt_relu_zero
      ((((differentiableAt_const f₀).sub (hg.div_const C)).div_const a₀).congr_of_eventuallyEq
        hev.symm)
  refine ⟨continuous_relu, hres_ne, fun hdiff_euc ↦ ?_, fun hdiff_riesz ↦ ?_⟩
  · have hline := differentiableAt_line_comp (v := v) hdiff_euc
    have hfun : (fun t : ℝ ↦ feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
        twoLayerScalarChain relu (cdrReluKinkParams + t • v)) =
        fun t : ℝ ↦ (1 : ℝ) * |f₀ - relu t * a₀| := by
      ext t; rw [one_mul, feinnParamLoss_apply, dualEuclidNorm_one_dof_apply a ℓ S₁,
        paramRealizeScalar_cdrReluKink_line]
    exact hnot_scaled zero_lt_one (hfun ▸ hline)
  · have hline := differentiableAt_line_comp (v := v) hdiff_riesz
    set C := ‖(discreteRieszProj S₁.space
      ((dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1)) : U)‖
    have hfun : (fun t : ℝ ↦ feinnParamLoss a ℓ 0 S₁ S₁.space
        (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖) twoLayerScalarChain relu
          (cdrReluKinkParams + t • v)) = fun t : ℝ ↦ C * |f₀ - relu t * a₀| := by
      ext t; rw [feinnParamLoss_apply, rieszNorm_one_dof_eq_const_mul a ℓ S₁,
        paramRealizeScalar_cdrReluKink_line]
    exact hnot_scaled (norm_one_dof_rieszBasis_pos S₁) (hfun ▸ hline)
private lemma not_differentiableAt_one_dof_tanh (ha₀ : 0 < a (S₁.shape 0) (S₁.shape 0)) :
    let θ_star : EuclideanSpace ℝ (Fin twoLayerScalarChain.paramCount) :=
      EuclideanSpace.single ⟨4, by decide⟩ (ℓ (S₁.shape 0) / a (S₁.shape 0) (S₁.shape 0))
    ContDiff ℝ (⊤ : ℕ∞) Real.tanh ∧
      discreteResidual a ℓ 0 S₁.space
        (S₁.interp (ANNChain.paramRealizeScalar twoLayerScalarChain Real.tanh θ_star)) = 0 ∧
      IsMinOn
        (feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
          twoLayerScalarChain Real.tanh) Set.univ θ_star ∧
      IsMinOn
        (feinnParamLoss a ℓ 0 S₁ S₁.space (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖)
          twoLayerScalarChain Real.tanh) Set.univ θ_star ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
          twoLayerScalarChain Real.tanh) θ_star ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss a ℓ 0 S₁ S₁.space (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖)
          twoLayerScalarChain Real.tanh) θ_star := by
  intro θ_star
  set f₀ := ℓ (S₁.shape 0); set a₀ := a (S₁.shape 0) (S₁.shape 0)
  let v : EuclideanSpace ℝ (Fin twoLayerScalarChain.paramCount) :=
    EuclideanSpace.single ⟨4, by decide⟩ 1
  have heval_line : ∀ t : ℝ,
      f₀ - ANNChain.paramRealizeScalar twoLayerScalarChain Real.tanh
        (θ_star + t • v) (S₁.node 0) * a₀ =
        -(t * a₀) := fun t ↦ by
    rw [paramRealizeScalar_outBias_line (f₀ / a₀) t]
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'; field_simp; ring
  have hres0 : discreteResidual a ℓ 0 S₁.space
      (S₁.interp (ANNChain.paramRealizeScalar twoLayerScalarChain Real.tanh θ_star)) = 0 := by
    have h0 := heval_line 0
    simp only [zero_smul, add_zero, zero_mul, neg_zero] at h0
    rw [discreteResidual_one_dof_eq_smul a ℓ S₁, h0, zero_smul]
  have hmin_euc : IsMinOn
      (feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
        twoLayerScalarChain Real.tanh) Set.univ θ_star := fun θ _ ↦ by
    change feinnParamLoss _ _ _ _ _ _ _ _ θ_star ≤ feinnParamLoss _ _ _ _ _ _ _ _ θ
    rw [feinnParamLoss_apply, hres0, dualEuclidNorm_zero, feinnParamLoss_apply]
    exact dualEuclidNorm_nonneg _ _ _
  have hmin_riesz : IsMinOn
      (feinnParamLoss a ℓ 0 S₁ S₁.space (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖)
        twoLayerScalarChain Real.tanh) Set.univ θ_star := fun θ _ ↦ by
    change feinnParamLoss _ _ _ _ _ _ _ _ θ_star ≤ feinnParamLoss _ _ _ _ _ _ _ _ θ
    rw [feinnParamLoss_apply, hres0, map_zero, Submodule.coe_zero, norm_zero, feinnParamLoss_apply]
    exact norm_nonneg _
  have hnot_abs_scaled : ∀ {K : ℝ}, 0 < K →
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ K * |t|) 0 := by
    intro K hK hg
    have habs : (fun t : ℝ ↦ (K * |t|) / K) = abs :=
      funext fun t ↦ mul_div_cancel_left₀ |t| hK.ne'
    exact not_differentiableAt_abs_zero_real (habs ▸ hg.div_const K)
  refine ⟨contDiff_tanh, hres0, hmin_euc, hmin_riesz, fun hdiff_euc ↦ ?_, fun hdiff_riesz ↦ ?_⟩
  · have hline := differentiableAt_line_comp (v := v) hdiff_euc
    have hfun : (fun t : ℝ ↦ feinnParamLoss a ℓ 0 S₁ S₁.space (dualEuclidNorm S₁.space S₁.basis)
        twoLayerScalarChain Real.tanh (θ_star + t • v)) = fun t : ℝ ↦ a₀ * |t| := by
      ext t; rw [feinnParamLoss_apply, dualEuclidNorm_one_dof_apply a ℓ S₁, heval_line t,
        abs_neg, abs_mul, abs_of_pos ha₀, mul_comm]
    exact hnot_abs_scaled ha₀ (hfun ▸ hline)
  · have hline := differentiableAt_line_comp (v := v) hdiff_riesz
    set C := ‖(discreteRieszProj S₁.space
      ((dualCoordEquiv S₁.space S₁.basis).symm (Pi.single 0 1)) : U)‖
    have hfun : (fun t : ℝ ↦ feinnParamLoss a ℓ 0 S₁ S₁.space
        (fun φ ↦ ‖(discreteRieszProj S₁.space φ : U)‖) twoLayerScalarChain Real.tanh
          (θ_star + t • v)) = fun t : ℝ ↦ (C * a₀) * |t| := by
      ext t; rw [feinnParamLoss_apply, rieszNorm_one_dof_eq_const_mul a ℓ S₁, heval_line t,
        abs_neg, abs_mul, abs_of_pos ha₀]; ring
    exact hnot_abs_scaled (mul_pos (norm_one_dof_rieszBasis_pos S₁) ha₀) (hfun ▸ hline)
end OneDofHilbertHelpers
open Module in
private lemma hilbert_four_dof_endToEnd {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : ℝ → StrongDual ℝ U}
    {U_tilde : Submodule ℝ U} [CompleteSpace U_tilde]
    (S₂ : NodalLagrangeSpace 2 4 U) (hconf : S₂.space ≤ U_tilde)
    {γ : ℝ} (hγ : 0 < γ) (hcoer : ∀ v : U, γ * ‖v‖ ^ 2 ≤ a v v)
    (ha_w1p0 : IsCoercive (a.bilinearComp U_tilde.subtypeL U_tilde.subtypeL))
    (hℓ_pos : 0 < ℓ 1 (S₂.shape 0)) :
    finrank ℝ S₂.space = 4 ∧
      IsUnit (feStiffnessMatrix a S₂.shape S₂.shape) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (feinnParamLossSq a (ℓ 1) 0 S₂ S₂.space
          (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖) (feinnEmulationChain 2 4) Real.tanh) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (feinnParamLossSq a (ℓ 1) 0 S₂ S₂.space
          (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖) (feinnEmulationChain 2 4) softplus) ∧
      DifferentiableAt ℝ
        (feinnParamLoss a (ℓ 1) 0 S₂ S₂.space
          (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖) (feinnEmulationChain 2 4) Real.tanh) 0 ∧
      ∃ (u_tilde : U_tilde) (u_tilde_h : U)
        (θ_star : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount)),
        (∀ v : U_tilde, IsWeakLiftedSolution a (ℓ 1) U_tilde 0 v ↔ v = u_tilde) ∧
        (∀ w_h : U, IsDiscreteWeakSolution a (ℓ 1) 0 S₂.space S₂.space w_h ↔ w_h = u_tilde_h) ∧
        u_tilde_h ≠ 0 ∧
        IsMinOn
          (feinnParamLoss a (ℓ 1) 0 S₂ S₂.space (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖)
            (feinnEmulationChain 2 4) relu) Set.univ θ_star ∧
        feinnParamLoss a (ℓ 1) 0 S₂ S₂.space (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖)
          (feinnEmulationChain 2 4) relu θ_star = 0 ∧
        (∀ θ : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount),
          IsMinOn
            (feinnParamLoss a (ℓ 1) 0 S₂ S₂.space (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖)
              (feinnEmulationChain 2 4) relu) Set.univ θ ↔
            S₂.interp (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ) = u_tilde_h) ∧
        (∀ w_h ∈ S₂.space,
          ‖u_tilde.1 - feinnFullState 0 S₂
              (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ_star)‖ ≤
            (‖a‖ / γ) * ‖u_tilde.1 - w_h‖) ∧
        (∀ {M : ℕ} (D_state : U → EuclideanSpace ℝ (Fin M)) {α : ℝ}, 0 < α →
          IsMinOn
            (fun p : ℝ × EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount) ↦
              feinnInverseStateLoss id 0 S₂ S₂.space
                (fun c w_h ↦ discreteResidual a (ℓ c) 0 S₂.space w_h)
                D_state (D_state u_tilde_h) (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖) α p.1
                (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu p.2))
            Set.univ ((1 : ℝ), θ_star) ∧
          ∀ (c : ℝ) (θ : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount)),
            feinnInverseStateLoss id 0 S₂ S₂.space
              (fun c' w_h ↦ discreteResidual a (ℓ c') 0 S₂.space w_h)
              D_state (D_state u_tilde_h) (fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖) α c
              (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ) = 0 ↔
              D_state (feinnFullState 0 S₂
                (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ)) =
                  D_state u_tilde_h ∧
                discreteResidual a (ℓ c) 0 S₂.space
                  (S₂.interp
                    (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ)) = 0) := by
  let normRiesz : StrongDual ℝ S₂.space → ℝ := fun φ ↦ ‖(discreteRieszProj S₂.space φ : U)‖
  have ha_full : IsCoercive a := ⟨γ, hγ, fun v ↦ by simpa only [sq, mul_assoc] using hcoer v⟩
  have ha_S₂ : IsCoercive (a.bilinearComp S₂.space.subtypeL S₂.space.subtypeL) :=
    ha_full.restrictSubmodule S₂.space
  set B_h := feMassMatrix (ContinuousLinearMap.id ℝ U) (fun i ↦ (S₂.basis i : U))
  have hB : B_h.PosDef :=
    posDef_feMassMatrix S₂.space S₂.basis (ContinuousLinearMap.id ℝ U) fun _ _ h ↦ h
  have hsq_eq : ∀ ρ : ℝ → ℝ,
      feinnParamLossSq a (ℓ 1) 0 S₂ S₂.space normRiesz (feinnEmulationChain 2 4) ρ =
      feinnParamLossSq a (ℓ 1) 0 S₂ S₂.space (dualWeightedNorm S₂.space S₂.basis B_h⁻¹)
        (feinnEmulationChain 2 4) ρ := fun ρ ↦ by
    ext θ; rw [feinnParamLossSq_def, feinnParamLossSq_def, feinnParamLoss_def, feinnParamLoss_def,
      ← feinnRieszEnergyLoss_def, feinnRieszEnergyLoss_eq_dualWeightedNorm a (ℓ 1) 0 S₂ S₂.space
        S₂.basis]
  have hres0_ne : discreteResidual a (ℓ 1) 0 S₂.space
      (S₂.interp (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) Real.tanh 0)) ≠ 0 := by
    rw [ANNChain.paramRealizeScalar_zero (feinnEmulationChain 2 4), S₂.interp_zero]
    intro h0
    have hev := congrArg (fun φ : StrongDual ℝ S₂.space ↦ φ (S₂.basis 0)) h0
    rw [discreteResidual_apply, S₂.coe_basis_apply, add_zero, map_zero, zero_apply, sub_zero,
      zero_apply] at hev
    exact hℓ_pos.ne' hev
  obtain ⟨u_tilde, hu_cont, hu_cont_uniq⟩ := existsUnique_isWeakLiftedSolution ha_w1p0 (ℓ 1) 0
  have hnorm0 : normRiesz 0 = 0 := by
    dsimp only [normRiesz]; rw [map_zero, Submodule.coe_zero, norm_zero]
  have hnorm_nn : ∀ φ, 0 ≤ normRiesz φ := fun φ ↦ norm_nonneg _
  have hnorm_zero_iff : ∀ φ, normRiesz φ = 0 ↔ φ = 0 := fun φ ↦ by
    dsimp only [normRiesz]
    refine ⟨fun h0 ↦ ?_, fun hφ ↦ by rw [hφ, map_zero, Submodule.coe_zero, norm_zero]⟩
    ext v_h
    rw [← inner_discreteRieszProj_eq S₂.space φ v_h, norm_eq_zero.mp h0, inner_zero_left,
      zero_apply]
  obtain ⟨u_tilde_h, θ_star, hu_disc_iff, hmin_star, hloss_star, hinterp_star⟩ :=
    exists_globalMin_feinnParamLoss_of_existsUnique a (ℓ 1) 0 S₂ S₂.space normRiesz hnorm0
      hnorm_nn (existsUnique_isDiscreteWeakSolution_of_coercive ha_S₂ (ℓ 1) 0)
  have hu_disc : IsDiscreteWeakSolution a (ℓ 1) 0 S₂.space S₂.space u_tilde_h :=
    (hu_disc_iff u_tilde_h).mpr rfl
  have hu_h_ne : u_tilde_h ≠ 0 := by
    intro h0
    have heq := (isDiscreteWeakSolution_iff.mp hu_disc).2 _ (S₂.shape_mem_space 0)
    rw [h0, map_zero, zero_apply, sub_zero] at heq
    exact hℓ_pos.ne heq
  have hdiff_tanh0 : DifferentiableAt ℝ
      (feinnParamLoss a (ℓ 1) 0 S₂ S₂.space normRiesz (feinnEmulationChain 2 4) Real.tanh) 0 := by
    have hfun : feinnParamLoss a (ℓ 1) 0 S₂ S₂.space normRiesz (feinnEmulationChain 2 4) Real.tanh =
        fun θ' ↦ feinnRieszEnergyLoss a (ℓ 1) 0 S₂ S₂.space
          (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) Real.tanh θ') := by
      ext θ'; rw [feinnParamLoss_def, feinnRieszEnergyLoss_def]
    rw [hfun]
    exact differentiableAt_feinnRieszEnergyLoss_param a (ℓ 1) 0 S₂ S₂.space S₂.basis
      (feinnEmulationChain 2 4) differentiable_tanh hres0_ne
  have hcea : ∀ w_h ∈ S₂.space,
      ‖u_tilde.1 - feinnFullState 0 S₂
          (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ_star)‖ ≤
        (‖a‖ / γ) * ‖u_tilde.1 - w_h‖ := fun w_h hw_h ↦ by
    simpa only [zero_add] using
      norm_sub_feinnFullState_le_cea a (ℓ 1) 0 hu_cont S₂ hconf hγ (fun v _ ↦ hcoer v)
        normRiesz hnorm0 hnorm_nn (fun φ h0 ↦ (hnorm_zero_iff φ).mp h0) hmin_star hw_h
  refine ⟨S₂.finrank_space, isUnit_feStiffnessMatrix_of_coercive ha_S₂,
    hsq_eq Real.tanh ▸ contDiff_feinnParamLossSq_dualWeightedNorm_tanh a (ℓ 1) 0 S₂ S₂.space
      S₂.basis hB.inv (feinnEmulationChain 2 4),
    hsq_eq softplus ▸ contDiff_feinnParamLossSq_dualWeightedNorm_softplus a (ℓ 1) 0 S₂ S₂.space
      S₂.basis hB.inv (feinnEmulationChain 2 4),
    hdiff_tanh0, u_tilde, u_tilde_h, θ_star,
    fun v ↦ ⟨hu_cont_uniq v, fun hv ↦ hv ▸ hu_cont⟩,
    hu_disc_iff, hu_h_ne, hmin_star, hloss_star,
    isMinOn_feinnParamLoss_iff_interp_eq a (ℓ 1) 0 S₂ S₂.space normRiesz hnorm0 hnorm_nn
      (fun φ h0 ↦ (hnorm_zero_iff φ).mp h0) hu_disc (fun w_h hw ↦ (hu_disc_iff w_h).mp hw),
    hcea, ?_⟩
  intro M D_state α hα
  have hres_star0 : discreteResidual a (ℓ 1) 0 S₂.space u_tilde_h = 0 :=
    ((isDiscreteWeakSolution_iff_discreteResidual_eq_zero a (ℓ 1) 0 S₂.space S₂.space
      u_tilde_h).mp hu_disc).2
  have hfull_star : feinnFullState 0 S₂
      (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ_star) = u_tilde_h := by
    rw [feinnFullState_eq, zero_add, hinterp_star]
  have hinv_zero : feinnInverseStateLoss id 0 S₂ S₂.space
      (fun c w_h ↦ discreteResidual a (ℓ c) 0 S₂.space w_h) D_state (D_state u_tilde_h) normRiesz
      α 1 (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ_star) = 0 :=
    (feinnInverseStateLoss_eq_zero_iff id 0 S₂ S₂.space _ D_state (D_state u_tilde_h)
      hα hnorm_nn hnorm_zero_iff 1 _).mpr
      ⟨by rw [hfull_star], by rw [id_eq, hinterp_star, hres_star0]⟩
  refine ⟨fun p _ ↦ ?_, fun c θ ↦ feinnInverseStateLoss_eq_zero_iff id 0 S₂ S₂.space _ D_state
    (D_state u_tilde_h) hα hnorm_nn hnorm_zero_iff c _⟩
  change feinnInverseStateLoss _ _ _ _ _ _ _ normRiesz _ 1 _ ≤
    feinnInverseStateLoss _ _ _ _ _ _ _ normRiesz _ p.1 _
  rw [hinv_zero]
  exact feinnInverseStateLoss_nonneg id 0 S₂ S₂.space _ D_state (D_state u_tilde_h) hα.le
    hnorm_nn p.1 _
end AbstractCounterexampleAndSynthesisHelpers
section ConcreteSobolevSpecialization
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Explicit global-minimizer parameter vector `θ_star` for `twoLayerScalarChain` on
`unitSquareQ1Space 1`, setting output bias (index `4`) to
`unitSquareConstForcing 1 φ_0 / cdrBenchmarkForm φ_0 φ_0`. -/
def cdrTanhMinParams : EuclideanSpace ℝ (Fin twoLayerScalarChain.paramCount) :=
  EuclideanSpace.single ⟨4, by decide⟩
    (unitSquareConstForcing 1 ((unitSquareQ1Space 1).shape 0) /
      cdrBenchmarkForm ((unitSquareQ1Space 1).shape 0) ((unitSquareQ1Space 1).shape 0))

theorem cdrTanhMinParams_def :
    cdrTanhMinParams =
      EuclideanSpace.single ⟨4, by decide⟩
        (unitSquareConstForcing 1 ((unitSquareQ1Space 1).shape 0) /
          cdrBenchmarkForm ((unitSquareQ1Space 1).shape 0) ((unitSquareQ1Space 1).shape 0)) := rfl

/-- Counterexample 1 on the genuine 2D Sobolev convection-diffusion-reaction problem (`unitOpenBox
2`, `cdrBenchmarkForm`, `unitSquareConstForcing 1`, `unitSquareQ1Space 1`): `relu` is continuous and
`cdrReluKinkParams` has strictly nonzero discrete residual, yet `feinnParamLoss` is not
differentiable at `cdrReluKinkParams` in either `dualEuclidNorm` or `discreteRieszProj`. -/
theorem not_differentiableAt_cdrBenchmark_feinnParamLoss_relu :
    Continuous relu ∧
      discreteResidual cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1).space
        ((unitSquareQ1Space 1).interp
          (ANNChain.paramRealizeScalar twoLayerScalarChain relu cdrReluKinkParams)) ≠ 0 ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (dualEuclidNorm (unitSquareQ1Space 1).space (unitSquareQ1Space 1).basis)
          twoLayerScalarChain relu) cdrReluKinkParams ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 1).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          twoLayerScalarChain relu) cdrReluKinkParams :=
  not_differentiableAt_one_dof_relu cdrBenchmarkForm (unitSquareConstForcing 1)
    (unitSquareQ1Space 1) unitSquareConstForcing_unitSquareQ1Space_one_pos
    cdrBenchmarkForm_unitSquareQ1Space_one_pos

/-- Counterexample 2 on the genuine 2D Sobolev convection-diffusion-reaction problem (`unitOpenBox
2`, `cdrBenchmarkForm`, `unitSquareConstForcing 1`, `unitSquareQ1Space 1`) with smooth activation
`Real.tanh`: `Real.tanh` is $\mathcal{C}^\infty$, and `cdrTanhMinParams` achieves zero discrete
residual and globally minimizes `feinnParamLoss` on `Set.univ`, yet the unsquared loss is not
differentiable at `cdrTanhMinParams` in either `dualEuclidNorm` or `discreteRieszProj`. -/
theorem not_differentiableAt_cdrBenchmark_feinnParamLoss_tanh_at_minimizer :
    ContDiff ℝ (⊤ : ℕ∞) Real.tanh ∧
      discreteResidual cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1).space
        ((unitSquareQ1Space 1).interp
          (ANNChain.paramRealizeScalar twoLayerScalarChain Real.tanh cdrTanhMinParams)) = 0 ∧
      IsMinOn
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (dualEuclidNorm (unitSquareQ1Space 1).space (unitSquareQ1Space 1).basis)
          twoLayerScalarChain Real.tanh)
        Set.univ cdrTanhMinParams ∧
      IsMinOn
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 1).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          twoLayerScalarChain Real.tanh)
        Set.univ cdrTanhMinParams ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (dualEuclidNorm (unitSquareQ1Space 1).space (unitSquareQ1Space 1).basis)
          twoLayerScalarChain Real.tanh) cdrTanhMinParams ∧
      ¬ DifferentiableAt ℝ
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 1)
          (unitSquareQ1Space 1).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 1).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          twoLayerScalarChain Real.tanh) cdrTanhMinParams :=
  not_differentiableAt_one_dof_tanh cdrBenchmarkForm (unitSquareConstForcing 1)
    (unitSquareQ1Space 1) cdrBenchmarkForm_unitSquareQ1Space_one_pos

open Module in
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p in
/-- Joint end-to-end verification on the 2D non-symmetric convection-diffusion-reaction problem
($\Omega = (0, 1)^2 \subset \mathbb{R}^2$, $\kappa = 1$, $\boldsymbol{\beta} = (2, 3)$,
$\sigma = 4$, `cdrBenchmarkForm`, `unitSquareConstForcing 1`) discretized on `unitSquareQ1Space 2`
(`N = 4` interior nodes):
1. `finrank ℝ (unitSquareQ1Space 2).space = 4` and the $4 \times 4$ stiffness matrix is `IsUnit`,
2. the squared Riesz $H^1$ FEINN loss on `feinnEmulationChain 2 4` is $\mathcal{C}^\infty$ smooth
   for `Real.tanh` and `NeuralNetwork.softplus`, and the unsquared `Real.tanh` loss is Fréchet
   differentiable at `θ = 0`,
3. there exist a unique continuous weak lifted solution `u_tilde : W1p0`, a unique nonzero discrete
   $Q_1$ Galerkin solution `u_tilde_h ∈ (unitSquareQ1Space 2).space`, and a global ReLU FEINN
   minimizer `θ_star` attaining zero Riesz $H^1$ loss, with converse uniqueness and Céa's optimal
   $H^1((0, 1)^2)$ error bound with coercivity constant `1 / 8`, and
4. for any observation map `D_state : W1p → ℝ^M` and penalty `0 < α`, `(1, θ_star)` globally
   minimizes `feinnInverseStateLoss` against `d_obs := D_state u_tilde_h`, with zero inverse loss
   characterizing simultaneous observation consistency and discrete PDE feasibility. -/
theorem cdrBenchmark_unitSquareQ1_twoByTwo_endToEnd :
    finrank ℝ (unitSquareQ1Space 2).space = 4 ∧
      IsUnit (feStiffnessMatrix cdrBenchmarkForm (unitSquareQ1Space 2).shape
        (unitSquareQ1Space 2).shape) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (feinnParamLossSq cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
          (unitSquareQ1Space 2).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          (feinnEmulationChain 2 4) Real.tanh) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (feinnParamLossSq cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
          (unitSquareQ1Space 2).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          (feinnEmulationChain 2 4) softplus) ∧
      DifferentiableAt ℝ
        (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
          (unitSquareQ1Space 2).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          (feinnEmulationChain 2 4) Real.tanh) 0 ∧
      ∃ (u_tilde : TauCeti.W1p0 volume (unitOpenBox 2) 2)
        (u_tilde_h : TauCeti.W1p volume (unitOpenBox 2) 2)
        (θ_star : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount)),
        (∀ v : TauCeti.W1p0 volume (unitOpenBox 2) 2,
          IsWeakLiftedSolution cdrBenchmarkForm (unitSquareConstForcing 1)
              (TauCeti.w1p0Submodule volume (unitOpenBox 2) 2).toSubmodule 0 v ↔
            v = u_tilde) ∧
        (∀ w_h : TauCeti.W1p volume (unitOpenBox 2) 2,
          IsDiscreteWeakSolution cdrBenchmarkForm (unitSquareConstForcing 1) 0
              (unitSquareQ1Space 2).space (unitSquareQ1Space 2).space w_h ↔ w_h = u_tilde_h) ∧
        u_tilde_h ≠ 0 ∧
        IsMinOn
          (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
            (unitSquareQ1Space 2).space
            (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
              TauCeti.W1p volume (unitOpenBox 2) 2)‖)
            (feinnEmulationChain 2 4) relu) Set.univ θ_star ∧
        feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
          (unitSquareQ1Space 2).space
          (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
            TauCeti.W1p volume (unitOpenBox 2) 2)‖)
          (feinnEmulationChain 2 4) relu θ_star = 0 ∧
        (∀ θ : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount),
          IsMinOn
            (feinnParamLoss cdrBenchmarkForm (unitSquareConstForcing 1) 0 (unitSquareQ1Space 2)
              (unitSquareQ1Space 2).space
              (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
                TauCeti.W1p volume (unitOpenBox 2) 2)‖)
              (feinnEmulationChain 2 4) relu) Set.univ θ ↔
            (unitSquareQ1Space 2).interp
              (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ) = u_tilde_h) ∧
        (∀ w_h ∈ (unitSquareQ1Space 2).space,
          ‖u_tilde.1 - feinnFullState 0 (unitSquareQ1Space 2)
              (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ_star)‖ ≤
            (‖cdrBenchmarkForm‖ / (1 / 8)) * ‖u_tilde.1 - w_h‖) ∧
        (∀ {M : ℕ}
          (D_state : TauCeti.W1p volume (unitOpenBox 2) 2 → EuclideanSpace ℝ (Fin M))
          {α : ℝ}, 0 < α →
          IsMinOn
            (fun p : ℝ × EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount) ↦
              feinnInverseStateLoss id 0 (unitSquareQ1Space 2) (unitSquareQ1Space 2).space
                (fun c w_h ↦ discreteResidual cdrBenchmarkForm (unitSquareConstForcing c) 0
                  (unitSquareQ1Space 2).space w_h)
                D_state (D_state u_tilde_h)
                (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
                  TauCeti.W1p volume (unitOpenBox 2) 2)‖)
                α p.1 (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu p.2))
            Set.univ ((1 : ℝ), θ_star) ∧
          ∀ (c : ℝ) (θ : EuclideanSpace ℝ (Fin (feinnEmulationChain 2 4).paramCount)),
            feinnInverseStateLoss id 0 (unitSquareQ1Space 2) (unitSquareQ1Space 2).space
              (fun c' w_h ↦ discreteResidual cdrBenchmarkForm (unitSquareConstForcing c') 0
                (unitSquareQ1Space 2).space w_h)
              D_state (D_state u_tilde_h)
              (fun φ ↦ ‖(discreteRieszProj (unitSquareQ1Space 2).space φ :
                TauCeti.W1p volume (unitOpenBox 2) 2)‖)
              α c (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ) = 0 ↔
              D_state (feinnFullState 0 (unitSquareQ1Space 2)
                (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ)) =
                  D_state u_tilde_h ∧
                discreteResidual cdrBenchmarkForm (unitSquareConstForcing c) 0
                  (unitSquareQ1Space 2).space
                  ((unitSquareQ1Space 2).interp
                    (ANNChain.paramRealizeScalar (feinnEmulationChain 2 4) relu θ)) = 0) :=
  hilbert_four_dof_endToEnd (unitSquareQ1Space 2) (unitSquareQ1Space_space_le_w1p0 2)
    (by norm_num : (0 : ℝ) < 1 / 8) one_eighth_mul_norm_sq_le_cdrBenchmarkForm_self
    isCoercive_cdrBenchmarkForm_w1p0 (unitSquareConstForcing_shape_pos (m := 2) 0)
end ConcreteSobolevSpecialization
end FiniteElement

end Papers.arxiv_2306_06304
