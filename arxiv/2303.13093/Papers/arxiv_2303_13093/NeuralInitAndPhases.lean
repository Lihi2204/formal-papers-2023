module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v4), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13093.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Neural Network Initialization at Type-II Saddles

This module formalizes Section 5.1, Section 5.3, Appendix A.1, and Appendix B.4 of Ziyin, Li,
Galanti, and Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v4`; Proposition 1 and the five bilinear learning phases are formalized in
`Papers.arxiv_2303_13093.BilinearPhases`):

- **Neural network initialization at Type-II saddles (Theorem 4, lines 357–365 & Appendix B.4
  lines 811–825)**:
  1. *Two-layer networks (`twoLayerNetEval`, `twoLayerNet_zero_isTypeIISaddle`,
     `exists_twoLayerNet_zero_isTypeIISaddle`)*: for any activation $\sigma : \mathbb{R} \to
     \mathbb{R}$ with $\sigma(0) = 0$ differentiable at $0$, the Fréchet derivative of
     $f_\theta(x) = \sum_{i=1}^m u_i \sigma(\langle w_i, x \rangle)$ at $\theta = 0$ vanishes for
     every $x$, so $\theta = 0$ is a Type-II saddle of $\ell(f_\theta(x), y)$ whenever it is not a
     local minimum of the expected loss.
  2. *Deep MLPs of depth $D \ge 2$ (`deepMLPEval`, `deepMLP_zero_isTypeIISaddle`,
     `exists_deepMLP_zero_isTypeIISaddle`)*: for any depth $D \ge 2$, arbitrary layer widths, and
     activation $\sigma$ with $\sigma(0) = 0$ differentiable at $0$, the Fréchet derivative of
     $f_\theta(x) = W^{(D)} \sigma(W^{(D-1)} \sigma(\dots \sigma(W^{(1)} x + b^{(1)})) +
     b^{(D-1)})$ at $\theta = 0$ vanishes for every $x$, so $\theta = 0$ is a Type-II saddle
     whenever it is not a local minimum.
- **Sparsity-inducing factorization (`spred`, Section 5.1) and single-neuron ReLU saddles
  (Appendix A.1)**: Type-II saddle property on coordinate-zero subspaces of `((u ⊙ w) · x - y)^2`
  (`spredLoss_isTypeIISaddle`, `spredLoss_zero_isTypeIISaddle`,
  `exists_spredLoss_zero_isTypeIISaddle`, `exists_spredLoss_nonzero_sparse_isTypeIISaddle`), and
  the contrast between $(0, 0)$ (Type-II saddle, zero gradient noise,
  `singleNeuronReLU_zero_isTypeIISaddle`, `exists_singleNeuronReLU_zero_isTypeIISaddle`) and
  $(0, w)$ with $w \ne 0$ (Type-I saddle, nonzero gradient noise
  $-2 \max(0, \langle w, x \rangle) y$ in $u$).

## Main declarations

- `Papers.arxiv_2303_13093.TwoLayerParams`, `twoLayerNetEval`, `twoLayerNet_zero_isTypeIISaddle`,
  `exists_twoLayerNet_zero_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.DeepMLPParams`, `deepMLPEval`, `deepMLP_zero_isTypeIISaddle`,
  `exists_deepMLP_zero_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.spredLoss`, `spredLoss_isTypeIISaddle`,
  `spredLoss_zero_isTypeIISaddle`, `exists_spredLoss_zero_isTypeIISaddle`,
  `exists_spredLoss_nonzero_sparse_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.reluLoss`, `singleNeuronReLU_zero_isTypeIISaddle`,
  `exists_singleNeuronReLU_zero_isTypeIISaddle`, `deriv_u_reluLoss_zero`.
- `Papers.arxiv_2303_13093.errata_deepMLP_depth_one_counterexample`.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v4`):
- Theorem 4 (`lines 357–365`, Appendix B.4 `lines 811–825`): `twoLayerNetEval`,
  `twoLayerNet_zero_fderiv_eq_zero`, `twoLayerNet_zero_isTypeIISaddle`,
  `exists_twoLayerNet_zero_isTypeIISaddle`, `deepMLPEval`, `deepMLP_zero_fderiv_eq_zero`,
  `deepMLP_zero_isTypeIISaddle`, `exists_deepMLP_zero_isTypeIISaddle`.
- Section 5.1 (`line 318`): `spredLoss`, `spredLoss_isTypeIISaddle`,
  `spredLoss_zero_isTypeIISaddle`, `exists_spredLoss_zero_isTypeIISaddle`,
  `exists_spredLoss_nonzero_sparse_isTypeIISaddle`.
- Appendix A.1 (`lines 465–543`): `reluLoss`, `singleNeuronReLU_zero_isTypeIISaddle`,
  `exists_singleNeuronReLU_zero_isTypeIISaddle`, `deriv_u_reluLoss_zero`,
  `deriv_u_reluLoss_zero_ne_zero`, `gradient_reluLoss_zero_fst_of_inner_pos`.

## Formalization Notes

- **Theorem 4 at depth $D = 1$ (`version5_arxiv.tex:363`, `arXiv:2303.13093v4`)**: Theorem 4 states
  that initialization at $\theta = 0$ is a Type-II saddle for any neural network of depth $D \ge 1$.
  At $D = 1$ (a linear map $f_\theta(x) = W^{(1)} x$ with no hidden layers), the sample gradient
  with respect to $W^{(1)}$ at $\theta = 0$ is $-2 y x^\top \ne 0$ whenever $x \ne 0$ and
  $y \ne 0$, failing the full-space vanishing-gradient condition
  (`errata_deepMLP_depth_one_sample_grad_ne_zero`), and for the negative-definite loss
  $-(W^{(1)} x - y)^2$ the expected Hessian forces $P = I$ and refutes Definition 1 for all
  projections $P$ (`errata_deepMLP_depth_one_counterexample`). The conclusion holds for all
  $D \ge 2$ (`deepMLP_zero_isTypeIISaddle`).
- **Single-neuron ReLU second derivative at $(0, 0)$ (Appendix A.1, Eq. (15))**: $\mathrm{ReLU}$
  is not twice differentiable at $w = 0$ when $\mathbb{E}[\mathbbm{1}_{w^\top x > 0} y x] \ne 0$
  (`singleNeuronReLU_zero_not_isTypeIISaddle_dirac`), whereas the first-order sample gradient at
  $(0, 0)$ still vanishes identically for every sample (`singleNeuronReLU_zero_gradient_eq_zero`),
  and Definition 1 holds rigorously whenever the expected loss admits a Hessian at $(0, 0)$
  (`singleNeuronReLU_zero_isTypeIISaddle`, `exists_singleNeuronReLU_zero_isTypeIISaddle`).
-/

public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

/-! ### 1. Theorem 4: Neural Network Initialization at Type-II Saddles -/

section NeuralInitTypeIISaddle

/-- Euclidean parameter space `ℝ^m × (ℝ^d)^m` for a two-layer neural network of width `m` and
input dimension `d`. -/
abbrev TwoLayerParams (m d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))

/-- **Two-layer neural network forward evaluation**:
`twoLayerNetEval σ θ x = ∑ i : Fin m, u i * σ ⟪w i, x⟫`. -/
@[expose] noncomputable def twoLayerNetEval {m d : ℕ} (σ : ℝ → ℝ) (θ : TwoLayerParams m d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫

/-- Definitional expansion of `twoLayerNetEval`. -/
lemma twoLayerNetEval_def {m d : ℕ} (σ : ℝ → ℝ) (θ : TwoLayerParams m d)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNetEval σ θ x = ∑ i : Fin m, (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫ := rfl

/-- At `θ = 0`, `twoLayerNetEval` evaluates to `0` whenever `σ 0 = 0`. -/
@[simp, grind =]
lemma twoLayerNetEval_zero {m d : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNetEval σ (0 : TwoLayerParams m d) x = 0 := by
  simp [twoLayerNetEval_def, hσ0]

private noncomputable def twoLayerOutCoord {m d : ℕ} (i : Fin m) :
    TwoLayerParams m d →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
      (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).toContinuousLinearMap)

private noncomputable def twoLayerInCoord {m d : ℕ} (i : Fin m) :
    TwoLayerParams m d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.proj 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) i).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
      (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
        (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).toContinuousLinearMap)

private lemma twoLayerInInner_differentiableAt {m d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin m) :
    DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
  have hcomm : (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) =
      (innerSL ℝ x).comp (twoLayerInCoord i) :=
    funext fun θ ↦ (real_inner_comm ((WithLp.ofLp θ).2 i) x).symm
  exact hcomm ▸ ((innerSL ℝ x).comp (twoLayerInCoord i)).differentiableAt

private lemma twoLayerTerm_differentiableAt_zero {m d : ℕ} {σ : ℝ → ℝ}
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦
      (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 :=
  (twoLayerOutCoord i).differentiableAt.mul <|
    DifferentiableAt.comp (0 : TwoLayerParams m d) (by simpa using hσ_diff)
      (twoLayerInInner_differentiableAt x i)

private lemma twoLayerTerm_fderiv_zero {m d : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    fderiv ℝ (fun θ : TwoLayerParams m d ↦
      (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 = 0 := by
  have hu : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ (WithLp.ofLp θ).1 i) 0 :=
    (twoLayerOutCoord i).differentiableAt
  have hσ_comp : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 :=
    DifferentiableAt.comp (0 : TwoLayerParams m d) (by simpa using hσ_diff)
      (twoLayerInInner_differentiableAt x i)
  change fderiv ℝ ((fun θ : TwoLayerParams m d ↦ (WithLp.ofLp θ).1 i) *
    fun θ : TwoLayerParams m d ↦ σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 = 0
  rw [fderiv_mul hu hσ_comp]; simp [hσ0]

/-- **Vanishing Jacobian at initialization for two-layer networks (Theorem 4)**: when `σ 0 = 0`
and `DifferentiableAt ℝ σ 0`, `fderiv ℝ (fun θ ↦ twoLayerNetEval σ θ x) 0 = 0` for every input
`x`. -/
theorem twoLayerNet_zero_fderiv_eq_zero {m d : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ x) 0 = 0 := by
  have hfun : (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ x) =
      ∑ i : Fin m, fun θ ↦ (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫ := by
    ext θ; simp [twoLayerNetEval_def]
  rw [hfun, fderiv_sum fun i _ ↦ twoLayerTerm_differentiableAt_zero hσ_diff x i]
  exact Finset.sum_eq_zero fun i _ ↦ twoLayerTerm_fderiv_zero hσ0 hσ_diff x i

/-- **Theorem 4 (Two-layer specialization)**: for any activation `σ` with `σ 0 = 0` differentiable
at `0`, any loss `lossFn : ℝ → γ → ℝ` differentiable at `0`, any data distribution `μ` with locally
integrable loss and locally differentiable stationary expected loss at `0`, and any projection `P`
onto the non-positive eigenspace of the expected Hessian at `0`, the origin `θ = 0` is a Type-II
saddle whenever it is not a local minimum of the expected loss. -/
theorem twoLayerNet_zero_isTypeIISaddle {m d : ℕ} {γ : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : ℝ → γ → ℝ} (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × γ))
    (P : TwoLayerParams m d →L[ℝ] TwoLayerParams m d)
    (hint : ∀ᶠ θ' in 𝓝 (0 : TwoLayerParams m d),
      Integrable (fun xy ↦ lossFn (twoLayerNetEval σ θ' xy.1) xy.2) μ)
    (hdiff_exp : ∀ᶠ θ' in 𝓝 (0 : TwoLayerParams m d), DifferentiableAt ℝ
      (fun θ'' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ'' xy.1) xy.2 ∂μ) θ')
    (hgrad_exp : gradient
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0 = 0)
    (hHess : ∃ H : TwoLayerParams m d →L[ℝ] TwoLayerParams m d,
      HasFDerivAt (gradient
        (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ)) H 0 ∧
      IsNonposEigenspaceProj H P)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0) :
    IsTypeIISaddle (fun θ' xy ↦ lossFn (twoLayerNetEval σ θ' xy.1) xy.2) μ P 0 := by
  rw [isTypeIISaddle_iff]
  refine ⟨hint, hdiff_exp, hgrad_exp, hHess, fun xy ↦ ?_, hnot_min⟩
  have hdiff : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ xy.1) 0 := by
    have hfun : (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ xy.1) =
        ∑ i : Fin m, fun θ ↦ (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, xy.1⟫ := by
      ext θ
      simp [twoLayerNetEval_def]
    rw [hfun]
    exact DifferentiableAt.sum fun i _ ↦ twoLayerTerm_differentiableAt_zero hσ_diff xy.1 i
  have hloss_comp :
      DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ lossFn (twoLayerNetEval σ θ xy.1) xy.2)
        0 := by
    change DifferentiableAt ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ twoLayerNetEval σ θ xy.1) 0
    exact (twoLayerNetEval_zero hσ0 xy.1 ▸ hloss xy.2).comp (0 : TwoLayerParams m d) hdiff
  have hcomp :
      fderiv ℝ (fun θ : TwoLayerParams m d ↦ lossFn (twoLayerNetEval σ θ xy.1) xy.2) 0 = 0 := by
    change fderiv ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ twoLayerNetEval σ θ xy.1) 0 = 0
    rw [fderiv_comp (0 : TwoLayerParams m d)
      (twoLayerNetEval_zero hσ0 xy.1 ▸ hloss xy.2) hdiff,
      twoLayerNet_zero_fderiv_eq_zero hσ0 hσ_diff xy.1, ContinuousLinearMap.comp_zero]
  refine ⟨hloss_comp, ?_⟩
  rw [gradient, hcomp, map_zero, map_zero]

/-- **Theorem 4 (Two-layer specialization, existential projection)**: when the per-sample loss is
locally integrable and the expected loss is twice continuously differentiable and stationary at `0`,
there exists the canonical non-positive eigenspace projection `P` such that `θ = 0` is a Type-II
saddle. -/
theorem twoLayerNet_zero_exists_isTypeIISaddle {m d : ℕ} {γ : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : ℝ → γ → ℝ} (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × γ))
    (hint : ∀ᶠ θ' in 𝓝 (0 : TwoLayerParams m d),
      Integrable (fun xy ↦ lossFn (twoLayerNetEval σ θ' xy.1) xy.2) μ)
    (hC2 : ContDiffAt ℝ 2
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0)
    (hgrad_exp : gradient
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0 = 0)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0) :
    ∃ P : TwoLayerParams m d →L[ℝ] TwoLayerParams m d,
      IsTypeIISaddle (fun θ' xy ↦ lossFn (twoLayerNetEval σ θ' xy.1) xy.2) μ P 0 := by
  have hdiff_exp := eventually_differentiableAt_of_contDiffAt hC2
  obtain ⟨hH, hsymm⟩ := hasFDerivAt_and_isSelfAdjoint_gradient_of_contDiffAt hC2
  obtain ⟨P, hP⟩ := exists_isNonposEigenspaceProj hsymm
  exact ⟨P, twoLayerNet_zero_isTypeIISaddle hσ0 hσ_diff hloss μ P hint hdiff_exp hgrad_exp
    ⟨_, hH, hP⟩ hnot_min⟩

/-- Euclidean parameter space `(W, b)` for a single hidden layer mapping `ℝ^n` to `ℝ^m`. -/
abbrev HiddenLayerParams (m n : ℕ) : Type :=
  WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin m))

/-- Restriction of layer dimensions `dims : Fin (D + 1) → ℕ` to the prefix `0, ..., k`. -/
abbrev prefixDims (D : ℕ) (dims : Fin (D + 1) → ℕ) (k : ℕ) (_hk : k ≤ D) :
    Fin (k + 1) → ℕ :=
  fun j ↦ dims ⟨j.1, by omega⟩

/-- Euclidean parameter space for a depth-`D` multilayer perceptron
`f(x) = W^{(D)} σ(W^{(D-1)} σ(... σ(W^{(1)} x + b^{(1)})) + b^{(D-1)})` with layer dimensions
`dims : Fin (D + 1) → ℕ` (`line 358`): `D - 1` hidden layers with weights and biases, and an
output linear layer `W^{(D)}`. -/
abbrev DeepMLPParams (D : ℕ) (dims : Fin (D + 1) → ℕ) : Type :=
  WithLp 2
    (PiLp 2 (fun l : Fin (D - 1) ↦
      HiddenLayerParams (dims ⟨l.1 + 1, by omega⟩) (dims ⟨l.1, by omega⟩)) ×
     PiLp 2 (fun _ : Fin (dims (Fin.last D)) ↦
      EuclideanSpace ℝ (Fin (dims ⟨D - 1, by omega⟩))))

/-- Recursive forward evaluation through `k` hidden layers `v ↦ σ(W^{(l)} v + b^{(l)})`. -/
@[expose] noncomputable def hiddenForward (σ : ℝ → ℝ) :
    (k : ℕ) → (hdims : Fin (k + 1) → ℕ) →
      PiLp 2 (fun l : Fin k ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc)) →
      EuclideanSpace ℝ (Fin (hdims 0)) → EuclideanSpace ℝ (Fin (hdims (Fin.last k)))
  | 0, _, _, x => x
  | k + 1, hdims, θ, x =>
      let prev := hiddenForward σ k (fun j ↦ hdims j.castSucc)
        (WithLp.toLp 2 fun l : Fin k ↦ θ l.castSucc) x
      let layer := θ (Fin.last k)
      WithLp.toLp 2 fun i : Fin (hdims (Fin.last (k + 1))) ↦
        σ (⟪(WithLp.ofLp layer).1 i, prev⟫ + (WithLp.ofLp layer).2 i)

/-- **Deep MLP forward evaluation (`line 358`)**:
`deepMLPEval D dims σ θ x = W^{(D)} σ(W^{(D-1)} σ(... σ(W^{(1)} x + b^{(1)})) + b^{(D-1)})`. -/
@[expose] noncomputable def deepMLPEval (D : ℕ) (dims : Fin (D + 1) → ℕ) (σ : ℝ → ℝ)
    (θ : DeepMLPParams D dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    EuclideanSpace ℝ (Fin (dims (Fin.last D))) :=
  let hid := hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) (WithLp.ofLp θ).1 x
  WithLp.toLp 2 fun i : Fin (dims (Fin.last D)) ↦ ⟪(WithLp.ofLp θ).2 i, hid⟫

/-- Definitional expansion of `deepMLPEval`. -/
lemma deepMLPEval_def (D : ℕ) (dims : Fin (D + 1) → ℕ) (σ : ℝ → ℝ)
    (θ : DeepMLPParams D dims) (x : EuclideanSpace ℝ (Fin (dims 0))) :
    deepMLPEval D dims σ θ x =
      WithLp.toLp 2 fun i : Fin (dims (Fin.last D)) ↦
        ⟪(WithLp.ofLp θ).2 i,
          hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
            (WithLp.ofLp θ).1 x⟫ := rfl

private lemma hiddenForward_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) :
    ∀ (k : ℕ) (_hk : 1 ≤ k) (hdims : Fin (k + 1) → ℕ)
      (x : EuclideanSpace ℝ (Fin (hdims 0))),
      hiddenForward σ k hdims 0 x = 0
  | 0, hk, _, _ => by omega
  | k + 1, _, hdims, x => by
      ext i
      simp [hiddenForward, hσ0]

private noncomputable def hiddenPrefixProj {k : ℕ} {hdims : Fin (k + 1 + 1) → ℕ} :
    PiLp 2 (fun l : Fin (k + 1) ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc)) →L[ℝ]
      PiLp 2 (fun l : Fin k ↦
        HiddenLayerParams ((fun j ↦ hdims j.castSucc) l.succ)
          ((fun j ↦ hdims j.castSucc) l.castSucc)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ WithLp.toLp 2 fun l : Fin k ↦ θ l.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def hiddenLastWeightEntry {k : ℕ} {hdims : Fin (k + 1 + 1) → ℕ}
    (i : Fin (hdims (Fin.last (k + 1)))) (j : Fin (hdims (Fin.last k).castSucc)) :
    PiLp 2 (fun l : Fin (k + 1) ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    ((PiLp.proj 2 (fun _ : Fin (hdims (Fin.last (k + 1))) ↦
        EuclideanSpace ℝ (Fin (hdims (Fin.last k).castSucc))) i).comp
      ((ContinuousLinearMap.fst ℝ
          (PiLp 2 (fun _ : Fin (hdims (Fin.last (k + 1))) ↦
            EuclideanSpace ℝ (Fin (hdims (Fin.last k).castSucc))))
          (EuclideanSpace ℝ (Fin (hdims (Fin.last (k + 1)))))).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          (PiLp.proj 2 (fun l' : Fin (k + 1) ↦
            HiddenLayerParams (hdims l'.succ) (hdims l'.castSucc)) (Fin.last k)))))

private noncomputable def hiddenLastBiasEntry {k : ℕ} {hdims : Fin (k + 1 + 1) → ℕ}
    (i : Fin (hdims (Fin.last (k + 1)))) :
    PiLp 2 (fun l : Fin (k + 1) ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ
        (PiLp 2 (fun _ : Fin (hdims (Fin.last (k + 1))) ↦
          EuclideanSpace ℝ (Fin (hdims (Fin.last k).castSucc))))
        (EuclideanSpace ℝ (Fin (hdims (Fin.last (k + 1)))))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
        (PiLp.proj 2 (fun l' : Fin (k + 1) ↦
          HiddenLayerParams (hdims l'.succ) (hdims l'.castSucc)) (Fin.last k))))

private lemma hiddenForward_differentiableAt_zero {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableAt ℝ σ 0) :
    ∀ (k : ℕ) (hdims : Fin (k + 1) → ℕ) (x : EuclideanSpace ℝ (Fin (hdims 0))),
      DifferentiableAt ℝ
        (fun θ : PiLp 2 (fun l : Fin k ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc)) ↦
          hiddenForward σ k hdims θ x) 0
  | 0, hdims, x => differentiableAt_const x
  | k + 1, hdims, x => by
      let H := PiLp 2 (fun l : Fin (k + 1) ↦ HiddenLayerParams (hdims l.succ) (hdims l.castSucc))
      let restr := hiddenPrefixProj (k := k) (hdims := hdims)
      have hprev_diff :
          DifferentiableAt ℝ (fun θ : H ↦
            hiddenForward σ k (fun j ↦ hdims j.castSucc) (restr θ) x) 0 := by
        have h0 : restr (0 : H) = 0 := map_zero restr
        exact DifferentiableAt.comp (0 : H)
          (h0 ▸ hiddenForward_differentiableAt_zero hσ0 hσ_diff k (fun j ↦ hdims j.castSucc) x)
          restr.differentiableAt
      have hcoord_diff : ∀ i : Fin (hdims (Fin.last (k + 1))),
          DifferentiableAt ℝ (fun θ : H ↦
            σ (⟪(WithLp.ofLp (θ (Fin.last k))).1 i,
                hiddenForward σ k (fun j ↦ hdims j.castSucc) (restr θ) x⟫ +
              (WithLp.ofLp (θ (Fin.last k))).2 i)) 0 := by
        intro i
        have hsum_eq :
            (fun θ : H ↦
              ⟪(WithLp.ofLp (θ (Fin.last k))).1 i,
                hiddenForward σ k (fun j ↦ hdims j.castSucc) (restr θ) x⟫ +
              (WithLp.ofLp (θ (Fin.last k))).2 i) =
              (∑ j : Fin (hdims (Fin.last k).castSucc), fun θ : H ↦
                hiddenLastWeightEntry i j θ *
                  hiddenForward σ k (fun j' ↦ hdims j'.castSucc) (restr θ) x j) +
                fun θ : H ↦ hiddenLastBiasEntry i θ := by
          ext θ
          simp [PiLp.inner_apply, hiddenLastWeightEntry, hiddenLastBiasEntry, mul_comm]
        have harg_diff :
            DifferentiableAt ℝ (fun θ : H ↦
              ⟪(WithLp.ofLp (θ (Fin.last k))).1 i,
                hiddenForward σ k (fun j ↦ hdims j.castSucc) (restr θ) x⟫ +
              (WithLp.ofLp (θ (Fin.last k))).2 i) 0 := by
          rw [hsum_eq]
          refine (DifferentiableAt.sum fun j _ ↦ ?_).add
            (hiddenLastBiasEntry i).differentiableAt
          have hvj : DifferentiableAt ℝ (fun θ : H ↦
              hiddenForward σ k (fun j' ↦ hdims j'.castSucc) (restr θ) x j) 0 :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (0 : H) hprev_diff
          exact (hiddenLastWeightEntry i j).differentiableAt.mul hvj
        have harg0 :
            ⟪(WithLp.ofLp ((0 : H) (Fin.last k))).1 i,
                hiddenForward σ k (fun j ↦ hdims j.castSucc) (restr 0) x⟫ +
              (WithLp.ofLp ((0 : H) (Fin.last k))).2 i = 0 := by
          simp
        exact DifferentiableAt.comp (0 : H) (harg0 ▸ hσ_diff) harg_diff
      exact (WithLp.linearEquiv 2 ℝ
        (Fin (hdims (Fin.last (k + 1))) → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
        (0 : H) (differentiableAt_pi.mpr hcoord_diff)

/-- At `θ = 0`, `deepMLPEval` vanishes for every input `x`. -/
@[simp, grind =]
lemma deepMLPEval_zero (D : ℕ) (dims : Fin (D + 1) → ℕ) (σ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    deepMLPEval D dims σ (0 : DeepMLPParams D dims) x = 0 := by
  ext i
  simp [deepMLPEval_def]

private noncomputable def deepMLPProjH {D : ℕ} {dims : Fin (D + 1) → ℕ} :
    DeepMLPParams D dims →L[ℝ]
      PiLp 2 (fun l : Fin (D - 1) ↦
        HiddenLayerParams ((prefixDims D dims (D - 1) (by omega)) l.succ)
          ((prefixDims D dims (D - 1) (by omega)) l.castSucc)) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private noncomputable def deepMLPOutEntry {D : ℕ} {dims : Fin (D + 1) → ℕ}
    (i : Fin (dims (Fin.last D))) (j : Fin (dims ⟨D - 1, by omega⟩)) :
    DeepMLPParams D dims →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    ((PiLp.proj 2 (fun _ : Fin (dims (Fin.last D)) ↦
        EuclideanSpace ℝ (Fin (dims ⟨D - 1, by omega⟩))) i).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

private lemma deepMLPCoord_diff_and_fderiv_zero {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (i : Fin (dims (Fin.last D))) :
    DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) 0 ∧
      fderiv ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) 0 = 0 := by
  have h0 : deepMLPProjH (0 : DeepMLPParams D dims) = 0 := map_zero deepMLPProjH
  have hhid_diff : DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦
      hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) (deepMLPProjH θ) x) 0 := by
    have hf : DifferentiableAt ℝ (fun p ↦
        hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) p x)
        (deepMLPProjH (0 : DeepMLPParams D dims)) := by
      rw [h0]
      exact hiddenForward_differentiableAt_zero hσ0 hσ_diff (D - 1)
        (prefixDims D dims (D - 1) (by omega)) x
    exact hf.comp (0 : DeepMLPParams D dims) deepMLPProjH.differentiableAt
  have hhid_zero : hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
      (deepMLPProjH (0 : DeepMLPParams D dims)) x = 0 :=
    h0 ▸ hiddenForward_zero hσ0 (D - 1) (by omega) (prefixDims D dims (D - 1) (by omega)) x
  have hsum : (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) =
      ∑ j : Fin (dims ⟨D - 1, by omega⟩), fun θ : DeepMLPParams D dims ↦
        deepMLPOutEntry i j θ *
          (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
            (deepMLPProjH θ) x) j := by
    ext θ; simp [deepMLPEval_def, PiLp.inner_apply, deepMLPOutEntry, deepMLPProjH, mul_comm]
  have hvj : ∀ j : Fin (dims ⟨D - 1, by omega⟩), DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦
      (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) (deepMLPProjH θ) x) j) 0 :=
    fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (0 : DeepMLPParams D dims) hhid_diff
  have hterm_diff : ∀ j : Fin (dims ⟨D - 1, by omega⟩),
      DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPOutEntry i j θ *
        (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
          (deepMLPProjH θ) x) j) 0 :=
    fun j ↦ (deepMLPOutEntry i j).differentiableAt.mul (hvj j)
  rw [hsum]
  refine ⟨DifferentiableAt.sum fun j _ ↦ hterm_diff j, ?_⟩
  rw [fderiv_sum fun j _ ↦ hterm_diff j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change fderiv ℝ ((⇑(deepMLPOutEntry i j)) * fun θ : DeepMLPParams D dims ↦
    (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) (deepMLPProjH θ) x) j) 0 = 0
  rw [fderiv_mul (deepMLPOutEntry i j).differentiableAt (hvj j)]
  have hv0 : (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
      (deepMLPProjH (0 : DeepMLPParams D dims)) x) j = 0 := by rw [hhid_zero]; simp
  rw [hv0, map_zero, zero_smul, zero_smul, add_zero]

/-- **Vanishing Jacobian at initialization for depth-`D` MLPs (`2 ≤ D`, Theorem 4)**:
when `2 ≤ D`, `σ 0 = 0`, and `DifferentiableAt ℝ σ 0`, the Fréchet derivative
`fderiv ℝ (fun θ ↦ deepMLPEval D dims σ θ x) 0` is identically zero for every input `x`. -/
theorem deepMLP_zero_fderiv_eq_zero {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    fderiv ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x) 0 = 0 := by
  have hcoord := deepMLPCoord_diff_and_fderiv_zero hD dims hσ0 hσ_diff x
  let outEquiv : (Fin (dims (Fin.last D)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (dims (Fin.last D))) :=
    (WithLp.linearEquiv 2 ℝ (Fin (dims (Fin.last D)) → ℝ)).symm.toContinuousLinearMap
  have hpi : (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x) =
      outEquiv ∘ fun θ i ↦ deepMLPEval D dims σ θ x i := rfl
  rw [hpi, fderiv_comp (0 : DeepMLPParams D dims) outEquiv.differentiableAt
    (differentiableAt_pi.mpr fun i ↦ (hcoord i).1), fderiv_pi fun i ↦ (hcoord i).1]
  have hpi_zero : (ContinuousLinearMap.pi fun i ↦
      fderiv ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) 0) = 0 := by
    ext v i; simp [(hcoord i).2]
  rw [hpi_zero, ContinuousLinearMap.comp_zero]

/-- **Theorem 4**: for any neural network of depth `2 ≤ D` with arbitrary layer dimensions
`dims : Fin (D + 1) → ℕ`, any activation `σ` with `σ 0 = 0` differentiable at `0`, any
differentiable per-sample loss `lossFn`, any data distribution `μ` with locally integrable loss
and locally differentiable stationary expected loss at `0`, and any projection `P` onto the
non-positive eigenspace of the expected Hessian at `0`, the origin `θ = 0` is a Type-II saddle
whenever it is not a local minimum of the expected loss. -/
theorem deepMLP_zero_isTypeIISaddle {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {γ : Type*} [MeasurableSpace (EuclideanSpace ℝ (Fin (dims 0)))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : EuclideanSpace ℝ (Fin (dims (Fin.last D))) → γ → ℝ}
    (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin (dims 0)) × γ))
    (P : DeepMLPParams D dims →L[ℝ] DeepMLPParams D dims)
    (hint : ∀ᶠ θ' in 𝓝 (0 : DeepMLPParams D dims),
      Integrable (fun xy ↦ lossFn (deepMLPEval D dims σ θ' xy.1) xy.2) μ)
    (hdiff_exp : ∀ᶠ θ' in 𝓝 (0 : DeepMLPParams D dims), DifferentiableAt ℝ
      (fun θ'' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ'' xy.1) xy.2 ∂μ) θ')
    (hgrad_exp : gradient
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0 = 0)
    (hHess : ∃ H : DeepMLPParams D dims →L[ℝ] DeepMLPParams D dims,
      HasFDerivAt (gradient
        (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ))
        H 0 ∧
      IsNonposEigenspaceProj H P)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0) :
    IsTypeIISaddle (fun θ' xy ↦ lossFn (deepMLPEval D dims σ θ' xy.1) xy.2) μ P 0 := by
  rw [isTypeIISaddle_iff]
  refine ⟨hint, hdiff_exp, hgrad_exp, hHess, fun xy ↦ ?_, hnot_min⟩
  have hdiff :
      DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ xy.1) 0 := by
    have hcoord := deepMLPCoord_diff_and_fderiv_zero hD dims hσ0 hσ_diff xy.1
    have hpi :
        (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ xy.1) =
          (WithLp.linearEquiv 2 ℝ (Fin (dims (Fin.last D)) → ℝ)).symm.toContinuousLinearMap ∘
            fun θ i ↦ deepMLPEval D dims σ θ xy.1 i := by
      ext θ i
      rfl
    rw [hpi]
    exact (WithLp.linearEquiv 2 ℝ
      (Fin (dims (Fin.last D)) → ℝ)).symm.toContinuousLinearMap.differentiableAt.comp
      (0 : DeepMLPParams D dims) (differentiableAt_pi.mpr fun i ↦ (hcoord i).1)
  have hloss_comp :
      DifferentiableAt ℝ
        (fun θ : DeepMLPParams D dims ↦ lossFn (deepMLPEval D dims σ θ xy.1) xy.2) 0 := by
    change DifferentiableAt ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ deepMLPEval D dims σ θ xy.1) 0
    exact (deepMLPEval_zero D dims σ xy.1 ▸ hloss xy.2).comp (0 : DeepMLPParams D dims) hdiff
  have hcomp : fderiv ℝ
      (fun θ : DeepMLPParams D dims ↦ lossFn (deepMLPEval D dims σ θ xy.1) xy.2) 0 = 0 := by
    change fderiv ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ deepMLPEval D dims σ θ xy.1) 0 = 0
    rw [fderiv_comp (0 : DeepMLPParams D dims)
      (deepMLPEval_zero D dims σ xy.1 ▸ hloss xy.2) hdiff,
      deepMLP_zero_fderiv_eq_zero hD dims hσ0 hσ_diff xy.1, ContinuousLinearMap.comp_zero]
  refine ⟨hloss_comp, ?_⟩
  rw [gradient, hcomp, map_zero, map_zero]

/-- **Theorem 4 (Existential projection)**: for `2 ≤ D`, when the per-sample loss is locally
integrable and the expected loss is twice continuously differentiable and stationary at `0`, there
exists the canonical non-positive eigenspace projection `P` such that `θ = 0` is a Type-II
saddle. -/
theorem deepMLP_zero_exists_isTypeIISaddle {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {γ : Type*} [MeasurableSpace (EuclideanSpace ℝ (Fin (dims 0)))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : EuclideanSpace ℝ (Fin (dims (Fin.last D))) → γ → ℝ}
    (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin (dims 0)) × γ))
    (hint : ∀ᶠ θ' in 𝓝 (0 : DeepMLPParams D dims),
      Integrable (fun xy ↦ lossFn (deepMLPEval D dims σ θ' xy.1) xy.2) μ)
    (hC2 : ContDiffAt ℝ 2
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0)
    (hgrad_exp : gradient
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0 = 0)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0) :
    ∃ P : DeepMLPParams D dims →L[ℝ] DeepMLPParams D dims,
      IsTypeIISaddle (fun θ' xy ↦ lossFn (deepMLPEval D dims σ θ' xy.1) xy.2) μ P 0 := by
  have hdiff_exp := eventually_differentiableAt_of_contDiffAt hC2
  obtain ⟨hH, hsymm⟩ := hasFDerivAt_and_isSelfAdjoint_gradient_of_contDiffAt hC2
  obtain ⟨P, hP⟩ := exists_isNonposEigenspaceProj hsymm
  exact ⟨P, deepMLP_zero_isTypeIISaddle hD dims hσ0 hσ_diff hloss μ P hint hdiff_exp hgrad_exp
    ⟨_, hH, hP⟩ hnot_min⟩

end NeuralInitTypeIISaddle

/-! ### 2. Section 5.1 (`spred` / Lasso) & Appendix A.1 (Single-Neuron ReLU Saddles) -/

section SpredAndSingleNeuronReLU

/-- Euclidean parameter space `(u, w) ∈ ℝ^d × ℝ^d` for the `spred` factorization model
`((u ⊙ w) · x - y)^2` (Section 5.1, line 318). -/
abbrev SpredParams (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- **Per-sample loss of `spred` (Section 5.1, line 318)**:
`spredLoss (u, w) (x, y) = ((∑ i, u i * w i * x i) - y) ^ 2`. -/
@[expose] noncomputable def spredLoss {d : ℕ} (θ : SpredParams d)
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2) ^ 2

/-- Definitional expansion of `spredLoss`. -/
lemma spredLoss_def {d : ℕ} (θ : SpredParams d) (xy : EuclideanSpace ℝ (Fin d) × ℝ) :
    spredLoss θ xy =
      ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2) ^ 2 := rfl

private noncomputable def spredUProj {d : ℕ} (i : Fin d) : SpredParams d →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)

private noncomputable def spredWProj {d : ℕ} (i : Fin d) : SpredParams d →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)

private lemma spredPred_hasFDerivAt {d : ℕ} (θ : SpredParams d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun θ' : SpredParams d ↦
      ∑ i : Fin d, (WithLp.ofLp θ').1 i * (WithLp.ofLp θ').2 i * x i)
      (∑ i : Fin d,
        (((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i).smulRight
          (x i))) θ := by
  have hsum :
      (fun θ' : SpredParams d ↦
        ∑ i : Fin d, (WithLp.ofLp θ').1 i * (WithLp.ofLp θ').2 i * x i) =
        ∑ i : Fin d, fun θ' : SpredParams d ↦
          (spredUProj i θ' * spredWProj i θ') * x i := by
    ext θ'
    simp [spredUProj, spredWProj]
  rw [hsum]
  refine HasFDerivAt.sum fun i _ ↦ ?_
  have hprod_diff :
      DifferentiableAt ℝ (fun θ' : SpredParams d ↦ spredUProj i θ' * spredWProj i θ') θ :=
    (spredUProj i).differentiableAt.mul (spredWProj i).differentiableAt
  have hprod_fderiv :
      fderiv ℝ (fun θ' : SpredParams d ↦ spredUProj i θ' * spredWProj i θ') θ =
        (WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i := by
    change fderiv ℝ ((⇑(spredUProj i)) * (⇑(spredWProj i))) θ = _
    rw [fderiv_mul (spredUProj i).differentiableAt (spredWProj i).differentiableAt]
    simp [spredUProj, spredWProj]
  have hprod :
      HasFDerivAt (fun θ' : SpredParams d ↦ spredUProj i θ' * spredWProj i θ')
        ((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i) θ := by
    rw [← hprod_fderiv]
    exact hprod_diff.hasFDerivAt
  have hc := hprod.mul_const (x i)
  have hlin :
      (x i • ((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i)) =
        ((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i).smulRight
          (x i) := by
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  rwa [hlin] at hc

/-- **Sparser saddle points of `spred` are Type-II saddles (Section 5.1, line 318)**:
at any point `θ = (u, w)` where `u i = 0` and `w i = 0` for all `i ∈ S`, if `P` is the
non-positive eigenspace projection of the expected Hessian `H` at `θ` and `im P` is orthogonal to
the active product-gradient directions `k ∉ S` (covering the zero-eigenvalue scaling symmetry
directions `(u_k, -w_k)`), then `P (gradient (spredLoss · (x, y)) θ) = 0` for every sample
`(x, y)`, so `θ` is a Type-II saddle whenever `spredLoss` is locally integrable, the expected
loss is locally differentiable and stationary at `θ`, and `θ` is not a local minimum. -/
theorem spredLoss_isTypeIISaddle {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (S : Set (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (P : SpredParams d →L[ℝ] SpredParams d) {θ : SpredParams d}
    (hu : ∀ i ∈ S, (WithLp.ofLp θ).1 i = 0)
    (hw : ∀ i ∈ S, (WithLp.ofLp θ).2 i = 0)
    (hint : ∀ᶠ θ' in 𝓝 θ, Integrable (fun xy ↦ spredLoss θ' xy) μ)
    (hdiff_exp : ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ
      (fun θ'' : SpredParams d ↦ ∫ xy, spredLoss θ'' xy ∂μ) θ')
    (hgrad_exp : gradient (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) θ = 0)
    (hHess : ∃ H : SpredParams d →L[ℝ] SpredParams d,
      HasFDerivAt (gradient (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ)) H θ ∧
      IsNonposEigenspaceProj H P)
    (hP_orth : ∀ v : SpredParams d, ∀ k ∉ S,
      (WithLp.ofLp θ).2 k * (WithLp.ofLp (P v)).1 k +
        (WithLp.ofLp θ).1 k * (WithLp.ofLp (P v)).2 k = 0)
    (hnot_min : ¬ IsLocalMin (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) θ) :
    IsTypeIISaddle spredLoss μ P θ := by
  rw [isTypeIISaddle_iff]
  refine ⟨hint, hdiff_exp, hgrad_exp, hHess, fun xy ↦ ?_, hnot_min⟩
  obtain ⟨H, _, _, hPsymm, _⟩ := hHess
  have hloss : HasFDerivAt (fun θ' : SpredParams d ↦ spredLoss θ' xy)
      ((2 * ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2)) •
        (∑ i : Fin d,
          (((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i).smulRight
            (xy.1 i)))) θ := by
    simpa [spredLoss_def, mul_smul, smul_eq_mul] using
      ((spredPred_hasFDerivAt θ xy.1).sub_const xy.2).pow 2
  refine ⟨hloss.differentiableAt, ext_inner_right ℝ fun v ↦ ?_⟩
  rw [inner_zero_left, hPsymm, ← InnerProductSpace.toDual_apply_apply, gradient,
    (InnerProductSpace.toDual ℝ (SpredParams d)).apply_symm_apply, hloss.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_eq_mul]
  have hsum_zero :
      (∑ i : Fin d, ((WithLp.ofLp θ).1 i * spredWProj i (P v) +
        (WithLp.ofLp θ).2 i * spredUProj i (P v)) * xy.1 i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [hu i hi, hw i hi]; ring
    · have h0 := hP_orth v i hi
      rw [show spredWProj i (P v) = (WithLp.ofLp (P v)).2 i from rfl,
        show spredUProj i (P v) = (WithLp.ofLp (P v)).1 i from rfl,
        add_comm ((WithLp.ofLp θ).1 i * _), h0, zero_mul]
  rw [hsum_zero, mul_zero]

/-- **Type-II saddle at `(0, 0)` for `spredLoss`**: at `0`, the sample gradient of `spredLoss`
vanishes identically for every sample `(x, y)`, so `(0, 0)` is a Type-II saddle with respect to
any projection `P` onto the non-positive eigenspace of the expected Hessian at `0` whenever
`spredLoss` is locally integrable, the expected loss is locally differentiable and stationary at
`0`, and `0` is not a local minimum of the expected loss. -/
theorem spredLoss_zero_isTypeIISaddle {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (P : SpredParams d →L[ℝ] SpredParams d)
    (hint : ∀ᶠ θ' in 𝓝 (0 : SpredParams d), Integrable (fun xy ↦ spredLoss θ' xy) μ)
    (hdiff_exp : ∀ᶠ θ' in 𝓝 (0 : SpredParams d), DifferentiableAt ℝ
      (fun θ'' : SpredParams d ↦ ∫ xy, spredLoss θ'' xy ∂μ) θ')
    (hgrad_exp : gradient (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0 = 0)
    (hHess : ∃ H : SpredParams d →L[ℝ] SpredParams d,
      HasFDerivAt (gradient (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ)) H 0 ∧
      IsNonposEigenspaceProj H P)
    (hnot_min : ¬ IsLocalMin (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0) :
    IsTypeIISaddle spredLoss μ P 0 :=
  spredLoss_isTypeIISaddle Set.univ μ P (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hint hdiff_exp hgrad_exp hHess (fun _ _ hk ↦ absurd (Set.mem_univ _) hk) hnot_min

/-- **Type-II saddle at `(0, 0)` for `spredLoss`**: whenever `spredLoss` is locally integrable, the
expected loss is twice continuously differentiable and stationary at `0`, and `0` is not a local
minimum, there exists the canonical non-positive eigenspace projection `P` such that `0` is a
Type-II saddle. -/
theorem spredLoss_zero_exists_isTypeIISaddle {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hint : ∀ᶠ θ' in 𝓝 (0 : SpredParams d), Integrable (fun xy ↦ spredLoss θ' xy) μ)
    (hC2 : ContDiffAt ℝ 2 (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0)
    (hgrad_exp : gradient (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0 = 0)
    (hnot_min : ¬ IsLocalMin (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0) :
    ∃ P : SpredParams d →L[ℝ] SpredParams d, IsTypeIISaddle spredLoss μ P 0 := by
  have hdiff_exp := eventually_differentiableAt_of_contDiffAt hC2
  obtain ⟨hH, hsymm⟩ := hasFDerivAt_and_isSelfAdjoint_gradient_of_contDiffAt hC2
  obtain ⟨P, hP⟩ := exists_isNonposEigenspaceProj hsymm
  exact ⟨P, spredLoss_zero_isTypeIISaddle μ P hint hdiff_exp hgrad_exp ⟨_, hH, hP⟩ hnot_min⟩

/-- Euclidean parameter space `(u, w) ∈ ℝ × ℝ^d` for a single ReLU neuron (Appendix A.1). -/
abbrev SingleNeuronParams (d : ℕ) : Type :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))

/-- **Single-neuron ReLU quadratic loss (Appendix A.1, Eq. (12))**:
`reluLoss (u, w) (x, y) = (u * max 0 ⟪w, x⟫ - y) ^ 2`. -/
@[expose] noncomputable def reluLoss {d : ℕ} (θ : SingleNeuronParams d)
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ((WithLp.ofLp θ).1 * max 0 ⟪(WithLp.ofLp θ).2, xy.1⟫ - xy.2) ^ 2

/-- Definitional expansion of `reluLoss`. -/
lemma reluLoss_def {d : ℕ} (θ : SingleNeuronParams d) (xy : EuclideanSpace ℝ (Fin d) × ℝ) :
    reluLoss θ xy = ((WithLp.ofLp θ).1 * max 0 ⟪(WithLp.ofLp θ).2, xy.1⟫ - xy.2) ^ 2 := rfl

private lemma reluProd_hasFDerivAt_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun θ : SingleNeuronParams d ↦
      (WithLp.ofLp θ).1 * max 0 ⟪(WithLp.ofLp θ).2, x⟫)
      (0 : SingleNeuronParams d →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ θ : SingleNeuronParams d,
      ‖(WithLp.ofLp θ).1 * max 0 ⟪(WithLp.ofLp θ).2, x⟫ -
        (WithLp.ofLp (0 : SingleNeuronParams d)).1 *
          max 0 ⟪(WithLp.ofLp (0 : SingleNeuronParams d)).2, x⟫ -
        (0 : SingleNeuronParams d →L[ℝ] ℝ) θ‖ ≤
        ‖x‖ * ‖θ‖ ^ 2 := by
    intro θ
    simp only [WithLp.ofLp_zero, Prod.fst_zero, zero_mul, sub_zero, zero_apply,
      Real.norm_eq_abs, abs_mul]
    have hnorm_sq : ‖θ‖ ^ 2 = |(WithLp.ofLp θ).1| ^ 2 + ‖(WithLp.ofLp θ).2‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using WithLp.prod_norm_sq_eq_of_L2 θ
    have hu : |(WithLp.ofLp θ).1| ≤ ‖θ‖ := by
      nlinarith [sq_nonneg ‖(WithLp.ofLp θ).2‖, abs_nonneg (WithLp.ofLp θ).1, norm_nonneg θ]
    have hw : ‖(WithLp.ofLp θ).2‖ ≤ ‖θ‖ := by
      nlinarith [sq_nonneg |(WithLp.ofLp θ).1|, norm_nonneg (WithLp.ofLp θ).2, norm_nonneg θ]
    have hmax : |max 0 ⟪(WithLp.ofLp θ).2, x⟫| ≤ ‖θ‖ * ‖x‖ := by
      rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le (by positivity)
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg x)))
    exact (mul_le_mul hu hmax (abs_nonneg _) (norm_nonneg θ)).trans_eq (by ring)
  rw [← Asymptotics.isLittleO_norm_right, Asymptotics.isLittleO_iff_tendsto' (𝕜 := ℝ) (by
    filter_upwards with θ h0; simp [norm_eq_zero.mp h0])]
  have hcont : Continuous (fun θ : SingleNeuronParams d ↦ ‖x‖ * ‖θ‖) :=
    continuous_const.mul continuous_norm
  have hlim : Tendsto (fun θ : SingleNeuronParams d ↦ ‖x‖ * ‖θ‖) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine squeeze_zero_norm' (Eventually.of_forall fun θ ↦ ?_) hlim
  by_cases hθ : θ = 0
  · subst hθ; simp
  · rw [norm_div, Real.norm_of_nonneg (norm_pos_iff.mpr hθ).le,
      div_le_iff₀ (norm_pos_iff.mpr hθ)]
    simpa only [zero_add] using (hbound θ).trans_eq (by ring)

private lemma singleNeuronReLU_zero_hasFDerivAt {d : ℕ}
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasFDerivAt (fun θ' : SingleNeuronParams d ↦ reluLoss θ' xy)
      (0 : SingleNeuronParams d →L[ℝ] ℝ) 0 := by
  have hprod := reluProd_hasFDerivAt_zero (d := d) xy.1
  have hout : HasDerivAt (fun z : ℝ ↦ (z - xy.2) ^ 2)
      (2 * (0 - xy.2) ^ (2 - 1) * (1 - 0)) 0 :=
    (HasDerivAt.sub (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) xy.2)).pow 2
  have h0_val : (WithLp.ofLp (0 : SingleNeuronParams d)).1 *
      max 0 ⟪(WithLp.ofLp (0 : SingleNeuronParams d)).2, xy.1⟫ = 0 := by simp
  have hcomp := HasFDerivAt.comp (0 : SingleNeuronParams d) (h0_val ▸ hout.hasFDerivAt) hprod
  simpa [reluLoss_def, Function.comp_def] using hcomp

/-- **Vanishing sample gradient at `(0, 0)` for a single ReLU neuron (Appendix A.1, Eq. (22))**:
`gradient (fun θ' ↦ reluLoss θ' xy) 0 = 0` for every sample `xy`. -/
theorem singleNeuronReLU_zero_gradient_eq_zero {d : ℕ}
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) :
    gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' xy) 0 = 0 := by
  rw [gradient, (singleNeuronReLU_zero_hasFDerivAt xy).fderiv, map_zero]

/-- **Type-II saddle at `(0, 0)` for a single ReLU neuron (Appendix A.1, Eq. (22))**:
at `(0, 0)`, the Fréchet derivative and gradient of `reluLoss · xy` vanish for every sample `xy`,
so `(0, 0)` is a Type-II saddle with respect to the non-positive eigenspace projection `P`
whenever `reluLoss` is locally integrable, the expected loss is locally differentiable and
stationary at `0` and admits a Hessian at `0` with `IsNonposEigenspaceProj H P`, and `0` is not
a local minimum of the expected loss. -/
theorem singleNeuronReLU_zero_isTypeIISaddle {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (P : SingleNeuronParams d →L[ℝ] SingleNeuronParams d)
    (hint : ∀ᶠ θ' in 𝓝 (0 : SingleNeuronParams d), Integrable (fun xy ↦ reluLoss θ' xy) μ)
    (hdiff_exp : ∀ᶠ θ' in 𝓝 (0 : SingleNeuronParams d), DifferentiableAt ℝ
      (fun θ'' : SingleNeuronParams d ↦ ∫ xy, reluLoss θ'' xy ∂μ) θ')
    (hgrad_exp : gradient (fun θ' : SingleNeuronParams d ↦ ∫ xy, reluLoss θ' xy ∂μ) 0 = 0)
    (hHess : ∃ H : SingleNeuronParams d →L[ℝ] SingleNeuronParams d,
      HasFDerivAt (gradient (fun θ' : SingleNeuronParams d ↦ ∫ xy, reluLoss θ' xy ∂μ)) H 0 ∧
      IsNonposEigenspaceProj H P)
    (hnot_min : ¬ IsLocalMin (fun θ' : SingleNeuronParams d ↦ ∫ xy, reluLoss θ' xy ∂μ) 0) :
    IsTypeIISaddle reluLoss μ P 0 := by
  rw [isTypeIISaddle_iff]
  refine ⟨hint, hdiff_exp, hgrad_exp, hHess, fun xy ↦ ?_, hnot_min⟩
  refine ⟨(singleNeuronReLU_zero_hasFDerivAt xy).differentiableAt, ?_⟩
  rw [singleNeuronReLU_zero_gradient_eq_zero, map_zero]

/-- **Type-I saddle gradient formula along `u` at `(0, w)` (Appendix A.1, Eqs. (13), (21))**:
for any `w`, the derivative of `u' ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)` at `u' = 0` equals
`-2 * max 0 ⟪w, x⟫ * y`. -/
theorem deriv_u_reluLoss_zero {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    deriv (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) 0 =
      -2 * max 0 ⟪w, x⟫ * y := by
  have hfun : (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) =
      fun u' : ℝ ↦ (u' * max 0 ⟪w, x⟫ - y) ^ 2 := by
    ext u'
    simp [reluLoss_def]
  rw [hfun]
  have hlin : HasDerivAt (fun u' : ℝ ↦ u' * max 0 ⟪w, x⟫ - y) (1 * max 0 ⟪w, x⟫ - 0) 0 :=
    HasDerivAt.sub (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (max 0 ⟪w, x⟫))
      (hasDerivAt_const (0 : ℝ) y)
  have hd : HasDerivAt (fun u' : ℝ ↦ (u' * max 0 ⟪w, x⟫ - y) ^ 2)
      (2 * (0 * max 0 ⟪w, x⟫ - y) ^ (2 - 1) * (1 * max 0 ⟪w, x⟫ - 0)) 0 :=
    hlin.pow 2
  rw [hd.deriv]
  ring

/-- **Non-vanishing sample gradient noise at a Type-I saddle `(0, w)` with `w ≠ 0`
(Appendix A.1, Eq. (23))**: whenever `0 < ⟪w, x⟫` and `y ≠ 0`, the derivative with respect
to `u` at `(0, w)` is nonzero. -/
theorem deriv_u_reluLoss_zero_ne_zero {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hwx : 0 < ⟪w, x⟫) (hy : y ≠ 0) :
    deriv (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) 0 ≠ 0 := by
  rw [deriv_u_reluLoss_zero, max_eq_right hwx.le]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hwx.ne') hy

/-- **Full gradient component along `u` at `(0, w)` on the active half-space `0 < ⟪w, x⟫`**:
`(WithLp.ofLp (gradient (fun θ' ↦ reluLoss θ' (x, y)) (WithLp.toLp 2 (0, w)))).1 =
  -2 * ⟪w, x⟫ * y`. -/
theorem gradient_reluLoss_zero_fst_of_inner_pos {d : ℕ}
    {w x : EuclideanSpace ℝ (Fin d)} (hwx : 0 < ⟪w, x⟫) (y : ℝ) :
    (WithLp.ofLp (gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
      (WithLp.toLp 2 (0, w)))).1 = -2 * ⟪w, x⟫ * y := by
  let toL2 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] SingleNeuronParams d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hline : HasDerivAt (fun u' : ℝ ↦ WithLp.toLp 2 (u', w))
      (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) 0 :=
    toL2.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 w))
  have hdiff_at : DifferentiableAt ℝ (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
      (WithLp.toLp 2 (0, w)) := by
    let uL : SingleNeuronParams d →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    let wL : SingleNeuronParams d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.snd ℝ ℝ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    let ipL : SingleNeuronParams d →L[ℝ] ℝ := (innerSL ℝ x).comp wL
    have hev : (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) =ᶠ[𝓝 (WithLp.toLp 2 (0, w))]
        fun θ' ↦ (uL θ' * ipL θ' - y) ^ 2 := by
      have hmem : WithLp.toLp 2 (0, w) ∈ {θ' : SingleNeuronParams d | 0 < ipL θ'} := by
        simpa [ipL, wL, real_inner_comm] using hwx
      filter_upwards [(isOpen_lt continuous_const ipL.continuous).mem_nhds hmem] with θ' hθ'
      have hpos : 0 < ⟪(WithLp.ofLp θ').2, x⟫ := by simpa [ipL, wL, real_inner_comm] using hθ'
      rw [reluLoss_def, max_eq_right hpos.le]
      change ((WithLp.ofLp θ').1 * ⟪(WithLp.ofLp θ').2, x⟫ - y) ^ 2 =
        ((WithLp.ofLp θ').1 * ⟪x, (WithLp.ofLp θ').2⟫ - y) ^ 2
      rw [real_inner_comm]
    exact (((uL.differentiableAt.mul ipL.differentiableAt).sub_const y).pow 2).congr_of_eventuallyEq
      hev
  have hderiv_eq : deriv (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) 0 =
      fderiv ℝ (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
        (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) := by
    change deriv ((fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) ∘
      fun u' : ℝ ↦ WithLp.toLp 2 (u', w)) 0 = _
    exact (hdiff_at.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  rw [deriv_u_reluLoss_zero, max_eq_right hwx.le] at hderiv_eq
  have hinner_grad :
      ⟪gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) (WithLp.toLp 2 (0, w)),
        WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))⟫ =
        (WithLp.ofLp (gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
          (WithLp.toLp 2 (0, w)))).1 := by
    rw [WithLp.prod_inner_apply]; simp
  rw [← hinner_grad, gradient, InnerProductSpace.toDual_symm_apply]
  exact hderiv_eq.symm

end SpredAndSingleNeuronReLU

/-! ### 3. Depth-One Counterexample (`README.md#formalization-notes`) and Non-Degenerate Saddle
Witnesses -/

section CounterexampleAndWitnesses

private lemma not_isLocalMin_of_curve {E : Type*} [TopologicalSpace E] [Zero E] {g : E → ℝ}
    {γ : ℝ → E} (hγ0 : γ 0 = 0) (hγ_cont : Continuous γ)
    (hlt : ∀ t : ℝ, 0 < t → t < 1 → g (γ t) < g 0) : ¬ IsLocalMin g 0 := fun hmin ↦ by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g (γ t) := (hγ0 ▸ hγ_cont.tendsto 0).eventually hmin
  obtain ⟨t, hle, ht0, ht1⟩ := (Eventually.and (nhdsWithin_le_nhds hev)
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact not_lt_of_ge hle (hlt t ht0 ht1)

private lemma sq_sub_one_sq_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : (t * t - 1) ^ 2 < 1 := by
  have : 0 < t * t := mul_pos ht0 ht0
  have : t * t < 1 := by nlinarith
  nlinarith

private noncomputable def depth1W00 : DeepMLPParams 1 ![1, 1] →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((PiLp.proj 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

private lemma depth1_eval (θ' : DeepMLPParams 1 ![1, 1]) :
    deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) = depth1W00 θ' := by
  let hw : EuclideanSpace ℝ (Fin 1) :=
    WithLp.toLp 2 fun i : Fin 1 ↦ ((WithLp.snd θ').ofLp ⟨0, by decide⟩).ofLp ⟨i.1, i.isLt⟩
  change ⟪hw, (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))⟫ = depth1W00 θ'
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
    Matrix.cons_val_zero, one_mul, hw]; rfl

/-- **Sample-gradient failure of Theorem 4 at depth `D = 1` (`version5_arxiv.tex:363`)**:
for a depth-`1` linear network `f_θ(x) = W^{(1)} x` with `dims = ![1, 1]`, `σ = id`, quadratic loss
`(z 0 - y)^2`, and Dirac sample `(1, 1)`, the sample gradient at `θ = 0` has directional derivative
`-2 ≠ 0` along `e`, so `0` is not a full-space (`P = id`) Type-II saddle. -/
theorem errata_deepMLP_depth_one_sample_grad_ne_zero :
    gradient (fun θ' : DeepMLPParams 1 ![1, 1] ↦
      (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) 0 ≠ 0 := by
  let f : DeepMLPParams 1 ![1, 1] → ℝ := fun θ' ↦
    (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2
  intro hgrad
  have hfderiv0 : fderiv ℝ f 0 = 0 := (LinearIsometryEquiv.map_eq_zero_iff _).mp hgrad
  have heq_w : f = fun θ' ↦ (depth1W00 θ' - 1) ^ 2 :=
    funext fun θ' ↦ congrArg (fun z ↦ (z - 1) ^ 2) (depth1_eval θ')
  have hdiff : DifferentiableAt ℝ f 0 := heq_w ▸ (depth1W00.differentiableAt.sub_const 1).pow 2
  let e : DeepMLPParams 1 ![1, 1] := WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1])
  let line : ℝ →L[ℝ] DeepMLPParams 1 ![1, 1] := LinearMap.toContinuousLinearMap
    { toFun := fun t : ℝ ↦ t • e, map_add' := fun a b ↦ add_smul a b e
      map_smul' := fun c a ↦ by simp [smul_smul] }
  have hline_eq : (⇑line) = fun t : ℝ ↦ t • e := rfl
  have hline : HasDerivAt (fun t : ℝ ↦ t • e) e 0 :=
    hline_eq ▸ (one_smul ℝ e) ▸ line.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id 0)
  have hcomp := ((zero_smul ℝ e) ▸ hfderiv0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
  have hline_eval : (f ∘ fun t : ℝ ↦ t • e) = fun t : ℝ ↦ (t - 1) ^ 2 := by
    rw [heq_w]; ext t; simp [map_smul, show depth1W00 e = 1 from rfl]
  rw [hline_eval, zero_apply] at hcomp
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) (1 - 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).sub (hasDerivAt_const (0 : ℝ) 1)
  have hquad : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (-2) 0 := by convert h1.pow 2 using 1; ring
  have hEq : (-2 : ℝ) = 0 := hquad.unique hcomp
  norm_num at hEq

/-- **Refutation of Theorem 4 (`version5_arxiv.tex:363`) at depth `D = 1`
(`README.md#formalization-notes`)**:
for a depth-`1` linear network `f_θ(x) = W^{(1)} x` with `dims = ![1, 1]`, `σ = id`, smooth
loss `-(z 0 - y)^2`, and symmetric label mixture `μ = (1/2) δ_{(1, 1)} + (1/2) δ_{(1, -1)}`,
the origin `θ = 0` is a genuine stationary point (`gradient L 0 = 0`) and not a local minimum
(`¬ IsLocalMin L 0`), with expected Hessian `-2 • id` (forcing `P = id`), yet for sample
`(1, 1)` we have `P (gradient ℓ 0) = gradient ℓ 0 ≠ 0`, so no projection `P` makes `0` a
Type-II saddle. -/
theorem errata_deepMLP_depth_one_counterexample :
    let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1], (-1 : ℝ))
    let ℓ : DeepMLPParams 1 ![1, 1] → EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
      fun θ' xy ↦ -(deepMLPEval 1 ![1, 1] id θ' xy.1 (0 : Fin 1) - xy.2) ^ 2
    gradient (fun θ' ↦ ∫ xy, ℓ θ' xy ∂μ) 0 = 0 ∧
      ¬ IsLocalMin (fun θ' ↦ ∫ xy, ℓ θ' xy ∂μ) 0 ∧
      ∀ P : DeepMLPParams 1 ![1, 1] →L[ℝ] DeepMLPParams 1 ![1, 1],
        ¬ IsTypeIISaddle ℓ μ P 0 := by
  intro μ ℓ
  let w00 := depth1W00
  let e : DeepMLPParams 1 ![1, 1] :=
    WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  let L : DeepMLPParams 1 ![1, 1] → ℝ := fun θ' ↦ ∫ xy, ℓ θ' xy ∂μ
  have hθ_eq : ∀ θ' : DeepMLPParams 1 ![1, 1], θ' = w00 θ' • e := fun θ' ↦ by
    apply WithLp.ofLp_injective; refine Prod.ext (by ext ⟨i, hi⟩; omega) ?_
    ext i j; fin_cases i; fin_cases j
    change (WithLp.ofLp θ').2 ⟨0, by decide⟩ ⟨0, by decide⟩ = w00 θ' * 1
    rw [mul_one]; rfl
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, show WithLp.fst e = 0 from rfl, norm_zero,
        zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2]
      refine (Fintype.sum_eq_single ⟨0, by decide⟩ fun i hi ↦
        absurd (Fin.ext (by have h := i.isLt; simp at h; omega)) hi).trans ?_
      rw [show (WithLp.snd e).ofLp ⟨0, by decide⟩ = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) from rfl,
        PiLp.norm_sq_eq_of_L2]
      refine (Fintype.sum_eq_single ⟨0, by decide⟩ fun i hi ↦
        absurd (Fin.ext (by have h := i.isLt; simp at h; omega)) hi).trans (by norm_num)
    nlinarith [norm_nonneg e]
  have hw00_inner : ∀ θ' : DeepMLPParams 1 ![1, 1], w00 θ' = ⟪e, θ'⟫ := fun θ' ↦ by
    nth_rw 2 [hθ_eq θ']
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
  have heq_w : (fun θ' : DeepMLPParams 1 ![1, 1] ↦ ℓ θ' (WithLp.toLp 2 ![1], (1 : ℝ))) =
      fun θ' ↦ -(w00 θ' - 1) ^ 2 := funext fun θ' ↦ congrArg (fun z ↦ -(z - 1) ^ 2) (depth1_eval θ')
  have hgrad_formula : ∀ θ' : DeepMLPParams 1 ![1, 1],
      gradient (fun θ : DeepMLPParams 1 ![1, 1] ↦ ℓ θ (WithLp.toLp 2 ![1], (1 : ℝ))) θ' =
        (-2 * (w00 θ' - 1)) • e := fun θ' ↦ by
    have hder : HasFDerivAt (fun θ : DeepMLPParams 1 ![1, 1] ↦ -(w00 θ - 1) ^ 2)
        ((-2 * (w00 θ' - 1)) • w00) θ' := by
      convert (((w00.hasFDerivAt (x := θ')).sub_const (1 : ℝ)).pow 2).neg using 1
      ext v; simp [smul_eq_mul]
    rw [heq_w, gradient, hder.fderiv]
    exact ext_inner_right ℝ fun v ↦ by
      rw [InnerProductSpace.toDual_symm_apply, inner_smul_left, RCLike.conj_to_real,
        ← hw00_inner v, smul_apply, smul_eq_mul]
  have hL_eq : L = fun θ' ↦ -((w00 θ') ^ 2 + 1) := by
    ext θ'; dsimp only [L, μ, ℓ]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    erw [depth1_eval θ']
    change (1 / 2 : ℝ) * -((w00 θ' - 1) ^ 2) + (1 / 2 : ℝ) * -((w00 θ' - (-1)) ^ 2) =
      -((w00 θ') ^ 2 + 1)
    ring
  have hL_grad_eq : ∀ θ' : DeepMLPParams 1 ![1, 1], gradient L θ' = (-2 : ℝ) • θ' := fun θ' ↦ by
    have hder : HasFDerivAt (fun θ : DeepMLPParams 1 ![1, 1] ↦ -((w00 θ) ^ 2 + 1))
        ((-2 * w00 θ') • w00) θ' := by
      convert (((w00.hasFDerivAt (x := θ')).pow 2).add_const (1 : ℝ)).neg using 1
      ext v; simp [smul_eq_mul]
    rw [hL_eq, gradient, hder.fderiv]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul, hw00_inner v]
    nth_rw 2 [hθ_eq θ']
    rw [inner_smul_left, RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real]; ring
  refine ⟨by rw [show gradient (fun θ' ↦ ∫ xy, ℓ θ' xy ∂μ) 0 = gradient L 0 from rfl,
      hL_grad_eq 0, smul_zero], ?_, ?_⟩
  · refine not_isLocalMin_of_curve (γ := fun t : ℝ ↦ t • e) (zero_smul ℝ e)
        (continuous_id.smul continuous_const) fun t ht0 _ ↦ ?_
    change L (t • e) < L 0
    rw [congrFun hL_eq (t • e), congrFun hL_eq 0, map_zero w00, map_smul,
      show w00 e = 1 from rfl, smul_eq_mul, mul_one]
    nlinarith [sq_pos_of_pos ht0]
  · intro P h
    rw [isTypeIISaddle_iff] at h
    rcases h with ⟨_, _, _, ⟨H, hH, hP⟩, hgrad, _⟩
    have hH_eq : H = (-2 : ℝ) • ContinuousLinearMap.id ℝ (DeepMLPParams 1 ![1, 1]) :=
      ((funext hL_grad_eq : gradient L = _) ▸ hH).unique
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (DeepMLPParams 1 ![1, 1])).hasFDerivAt
    have hid_proj :
        IsNonposEigenspaceProj H (ContinuousLinearMap.id ℝ (DeepMLPParams 1 ![1, 1])) := by
      rw [hH_eq, isNonposEigenspaceProj_id_iff]
      intro v; rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
      nlinarith [real_inner_self_nonneg (x := v)]
    have hH_symm : ∀ u v : DeepMLPParams 1 ![1, 1], ⟪H u, v⟫ = ⟪u, H v⟫ := fun u v ↦ by
      rw [hH_eq]; simp [inner_smul_left, inner_smul_right]
    have hP_eq := unique_isNonposEigenspaceProj hH_symm hP hid_proj
    have hgrad0 := (hgrad (WithLp.toLp 2 ![1], (1 : ℝ))).2
    rw [hP_eq, ContinuousLinearMap.id_apply, hgrad_formula 0, map_zero w00] at hgrad0
    have hnorm0 := congrArg norm hgrad0
    simp only [zero_sub, mul_neg, mul_one, neg_neg, norm_smul, Real.norm_eq_abs, he_norm,
      norm_zero] at hnorm0
    norm_num at hnorm0

private noncomputable def singleNeuronU : SingleNeuronParams 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap

private noncomputable def singleNeuronW0 : SingleNeuronParams 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap)

private lemma gradient_mul_sub_one_sq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (uL wL : E →L[ℝ] ℝ) :
    gradient (fun θ : E ↦ (uL θ * wL θ - 1) ^ 2) 0 = 0 := by
  have h := (((uL.hasFDerivAt (x := 0)).mul (wL.hasFDerivAt (x := 0))).sub_const 1).pow 2
  rw [gradient, show fderiv ℝ (fun θ : E ↦ (uL θ * wL θ - 1) ^ 2) 0 = _ from h.fderiv]; simp

/-- **Non-differentiability of single-neuron ReLU gradient at `(0, 0)` on Dirac `(1, 1)`**:
`gradient` fails to be Fréchet differentiable at `(0, 0)` (different left and right directional
derivatives along `(0, 1)` vs `(0, -1)`), so no projection `P` makes `(0, 0)` a Type-II saddle
under Definition 1's expected-Hessian requirement on this asymmetric sample. -/
theorem singleNeuronReLU_zero_not_isTypeIISaddle_dirac :
    ∀ P : SingleNeuronParams 1 →L[ℝ] SingleNeuronParams 1,
      ¬ IsTypeIISaddle (reluLoss (d := 1))
        (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) P 0 := by
  intro P h
  rw [isTypeIISaddle_iff] at h
  rcases h with ⟨_, _, _, ⟨H, hH, _⟩, _, _⟩
  let u₀ : SingleNeuronParams 1 := WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))
  let e : SingleNeuronParams 1 := WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ![1])
  let uL := singleNeuronU; let wL := singleNeuronW0
  let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))
  let L : SingleNeuronParams 1 → ℝ := fun θ' ↦ ∫ xy, reluLoss (d := 1) θ' xy ∂μ
  have he_u : uL e = 0 := rfl
  have he_w : wL e = 1 := rfl
  have hL_eq : L = fun θ' ↦ reluLoss (d := 1) θ' (WithLp.toLp 2 ![1], (1 : ℝ)) := by
    ext θ'; simp [L, μ]
  have hpoly : (fun θ' : SingleNeuronParams 1 ↦
      reluLoss (d := 1) θ' (WithLp.toLp 2 ![1], (1 : ℝ))) =
      fun θ' ↦ (uL θ' * max 0 (wL θ') - 1) ^ 2 := by
    ext θ'; simp [reluLoss_def, PiLp.inner_apply, uL, wL, singleNeuronU, singleNeuronW0]
  have hline : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hcomp : HasDerivAt (fun t : ℝ ↦ ⟪u₀, gradient L (t • e)⟫) ⟪u₀, H e⟫ 0 := by
    have h1 : HasFDerivAt ((innerSL ℝ u₀) ∘ gradient L) ((innerSL ℝ u₀).comp H) ((0 : ℝ) • e) :=
      by rw [zero_smul]; exact (innerSL ℝ u₀).hasFDerivAt.comp 0 hH
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      h1.comp_hasDerivAt 0 hline
  have hgrad0 : ⟪u₀, gradient L ((0 : ℝ) • e)⟫ = 0 := by
    rw [zero_smul, hL_eq, singleNeuronReLU_zero_gradient_eq_zero, inner_zero_right]
  have hpos_vals : ∀ t : ℝ, 0 < t → ⟪u₀, gradient L (t • e)⟫ = -2 * t := fun t ht ↦ by
    have hmem : t • e ∈ {θ' : SingleNeuronParams 1 | 0 < wL θ'} := by simpa [wL, he_w] using ht
    have hev : (fun θ' : SingleNeuronParams 1 ↦ (uL θ' * max 0 (wL θ') - 1) ^ 2) =ᶠ[𝓝 (t • e)]
        fun θ' ↦ (uL θ' * wL θ' - 1) ^ 2 := by
      filter_upwards [(isOpen_lt continuous_const wL.continuous).mem_nhds hmem] with θ' hθ'
      rw [max_eq_right (le_of_lt hθ')]
    have hpow := (((uL.hasFDerivAt (x := t • e)).mul (wL.hasFDerivAt (x := t • e))).sub_const
      1).pow 2
    have hderiv_at : HasFDerivAt (fun θ' : SingleNeuronParams 1 ↦ (uL θ' * max 0 (wL θ') - 1) ^ 2)
        ((2 * (uL (t • e) * wL (t • e) - 1)) • (uL (t • e) • wL + wL (t • e) • uL)) (t • e) :=
      (hpow.congr_of_eventuallyEq hev).congr_fderiv (by ext v; simp [smul_eq_mul])
    rw [hL_eq, hpoly, gradient, hderiv_at.fderiv, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
    simp [uL, wL, he_u, he_w, show uL u₀ = 1 from rfl]
  have hneg_vals : ∀ t : ℝ, t < 0 → ⟪u₀, gradient L (t • e)⟫ = 0 := fun t ht ↦ by
    have hmem : t • e ∈ {θ' : SingleNeuronParams 1 | wL θ' < 0} := by simpa [wL, he_w] using ht
    have hev : (fun θ' : SingleNeuronParams 1 ↦ (uL θ' * max 0 (wL θ') - 1) ^ 2) =ᶠ[𝓝 (t • e)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt wL.continuous continuous_const).mem_nhds hmem] with θ' hθ'
      rw [max_eq_left (le_of_lt hθ')]; ring
    have hderiv_at : HasFDerivAt
        (fun θ' : SingleNeuronParams 1 ↦ (uL θ' * max 0 (wL θ') - 1) ^ 2) 0 (t • e) :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (t • e)).congr_of_eventuallyEq hev
    rw [hL_eq, hpoly, gradient, hderiv_at.fderiv, map_zero, inner_zero_right]
  have hr : HasDerivWithinAt (fun t : ℝ ↦ (-2 : ℝ) * t) ⟪u₀, H e⟫ (Ioi 0) 0 :=
    hcomp.hasDerivWithinAt.congr (fun t ht ↦ (hpos_vals t ht).symm) (by simpa using hgrad0.symm)
  have hl : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) ⟪u₀, H e⟫ (Iio 0) 0 :=
    hcomp.hasDerivWithinAt.congr (fun t ht ↦ (hneg_vals t ht).symm) (by simpa using hgrad0.symm)
  have h1 : ⟪u₀, H e⟫ = -2 := (hr.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    ((((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).congr_deriv (by ring)).hasDerivWithinAt
      |>.derivWithin (uniqueDiffWithinAt_Ioi 0))
  have h2 : ⟪u₀, H e⟫ = 0 := (hl.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0))
  linarith

/-- **Non-degenerate Type-II saddle witness for a two-layer network (`m = 1, d = 1`)**:
at `θ = 0`, there exists the canonical non-positive eigenspace projection `P` such that the origin
is a Type-II saddle of the expected quadratic loss under the Dirac measure at `(1, 1)`. -/
theorem exists_twoLayerNet_zero_isTypeIISaddle :
    ∃ P : TwoLayerParams 1 1 →L[ℝ] TwoLayerParams 1 1,
      IsTypeIISaddle
        (fun θ' xy ↦ (twoLayerNetEval (m := 1) (d := 1) id θ' xy.1 - xy.2) ^ 2)
        (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) P 0 := by
  let uL : TwoLayerParams 1 1 →L[ℝ] ℝ := twoLayerOutCoord (m := 1) (d := 1) 0
  let wL : TwoLayerParams 1 1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (twoLayerInCoord (m := 1) (d := 1) 0)
  have hL_eq : (fun θ' : TwoLayerParams 1 1 ↦
      ∫ xy, (twoLayerNetEval (m := 1) (d := 1) id θ' xy.1 - xy.2) ^ 2
        ∂Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) =
      fun θ' ↦ (uL θ' * wL θ' - 1) ^ 2 := by
    ext θ'; simp [twoLayerNetEval_def, PiLp.inner_apply, uL, wL, twoLayerOutCoord, twoLayerInCoord]
  refine twoLayerNet_zero_exists_isTypeIISaddle (lossFn := fun z y : ℝ ↦ (z - y) ^ 2)
    (by simp) differentiableAt_id (fun y ↦ (differentiableAt_id.sub_const y).pow 2) _
    (Eventually.of_forall fun _ ↦ integrable_dirac (by simp)) ?_ ?_ ?_
  · rw [hL_eq]; exact (((uL.contDiff.mul wL.contDiff).sub contDiff_const).pow 2).contDiffAt
  · rw [hL_eq]; exact gradient_mul_sub_one_sq_zero uL wL
  · let e : TwoLayerParams 1 1 :=
      WithLp.toLp 2 (WithLp.toLp 2 ![1], WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1])
    refine not_isLocalMin_of_curve (γ := fun t : ℝ ↦ t • e) (zero_smul ℝ e)
        (continuous_id.smul continuous_const) fun t ht0 ht1 ↦ ?_
    simp only [integral_dirac, twoLayerNetEval_def, PiLp.inner_apply, e]
    simpa using sq_sub_one_sq_lt_one ht0 ht1

private lemma sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ x : Fin n, f x = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

/-- **Non-degenerate Type-II saddle witness for a depth-`2` MLP (`dims = ![1, 1, 1]`)**:
at `θ = 0`, there exists the canonical non-positive eigenspace projection `P` such that the origin
is a Type-II saddle of the expected quadratic loss under the Dirac measure at `(1, 1)`. -/
theorem exists_deepMLP_zero_isTypeIISaddle :
    ∃ P : DeepMLPParams 2 ![1, 1, 1] →L[ℝ] DeepMLPParams 2 ![1, 1, 1],
      IsTypeIISaddle
        (fun θ' xy ↦ (deepMLPEval 2 ![1, 1, 1] id θ' xy.1 (0 : Fin 1) - xy.2) ^ 2)
        (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) P 0 := by
  let w₁L : DeepMLPParams 2 ![1, 1, 1] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ' ↦
        ((WithLp.ofLp ((WithLp.ofLp θ').1 ⟨0, by decide⟩)).1 ⟨0, by decide⟩) ⟨0, by decide⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let b₁L : DeepMLPParams 2 ![1, 1, 1] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ' ↦ (WithLp.ofLp ((WithLp.ofLp θ').1 ⟨0, by decide⟩)).2 ⟨0, by decide⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let w₂L : DeepMLPParams 2 ![1, 1, 1] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ' ↦ ((WithLp.ofLp θ').2 ⟨0, by decide⟩) ⟨0, by decide⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : DeepMLPParams 2 ![1, 1, 1] → ℝ := fun θ' ↦ (w₂L θ' * (w₁L θ' + b₁L θ') - 1) ^ 2
  have hL_eq : (fun θ' : DeepMLPParams 2 ![1, 1, 1] ↦
      ∫ xy, (deepMLPEval 2 ![1, 1, 1] id θ' xy.1 (0 : Fin 1) - xy.2) ^ 2
        ∂Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) = L := by
    ext θ'; simp only [integral_dirac]
    have hval : deepMLPEval 2 ![1, 1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) =
        w₂L θ' * (w₁L θ' + b₁L θ') := by
      change deepMLPEval 2 ![1, 1, 1] id θ' (WithLp.toLp 2 ![1]) ⟨0, by decide⟩ = _
      rw [deepMLPEval_def]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [sum_fin_eq_one (by decide)]
      simp only [Nat.reduceSub, hiddenForward, id_eq, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      erw [sum_fin_eq_one (by decide), Matrix.cons_val_fin_one]
      change (1 * w₁L θ' + b₁L θ') * w₂L θ' = w₂L θ' * (w₁L θ' + b₁L θ'); ring
    exact congrArg (fun z ↦ (z - 1) ^ 2) hval
  have hC2 : ContDiffAt ℝ 2 L 0 :=
    (((w₂L.contDiff.mul (w₁L.contDiff.add b₁L.contDiff)).sub contDiff_const).pow 2).contDiffAt
  have hgrad0 : gradient L 0 = 0 := gradient_mul_sub_one_sq_zero w₂L (w₁L + b₁L)
  have hnot_min : ¬ IsLocalMin L 0 := by
    let e : DeepMLPParams 2 ![1, 1, 1] := WithLp.toLp 2
      (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1), 0),
       WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1))
    refine not_isLocalMin_of_curve (γ := fun t : ℝ ↦ t • e) (zero_smul ℝ e)
        (continuous_id.smul continuous_const) fun t ht0 ht1 ↦ ?_
    simp only [L, map_smul, map_zero, smul_eq_mul,
      show w₁L e = 1 from rfl, show b₁L e = 0 from rfl, show w₂L e = 1 from rfl]
    simpa using sq_sub_one_sq_lt_one ht0 ht1
  rw [← hL_eq] at hC2 hgrad0 hnot_min
  exact deepMLP_zero_exists_isTypeIISaddle
    (D := 2) (lossFn := fun (z : EuclideanSpace ℝ (Fin (![1, 1, 1] (Fin.last 2)))) (y : ℝ) ↦
      (z ⟨0, by decide⟩ - y) ^ 2)
    (by norm_num) ![1, 1, 1] (by simp) differentiableAt_id
    (fun y ↦ (((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by decide⟩ : Fin (![1, 1, 1] (Fin.last 2))))
      |>.differentiableAt (x := 0)).sub_const y).pow 2)
    (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
    (Eventually.of_forall fun _ ↦ integrable_dirac (by simp)) hC2 hgrad0 hnot_min

/-- **Non-degenerate Type-II saddle witness for `spredLoss` (`d = 1`)**:
at `(0, 0)`, there exists the canonical non-positive eigenspace projection `P` such that the origin
is a Type-II saddle of the expected `spred` loss under the Dirac measure at `(1, 1)`. -/
theorem exists_spredLoss_zero_isTypeIISaddle :
    ∃ P : SpredParams 1 →L[ℝ] SpredParams 1,
      IsTypeIISaddle (spredLoss (d := 1))
        (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) P 0 := by
  let uL := spredUProj (d := 1) 0; let wL := spredWProj (d := 1) 0
  have hL_eq : (fun θ' : SpredParams 1 ↦
      ∫ xy, spredLoss (d := 1) θ' xy ∂Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) =
      fun θ' ↦ (uL θ' * wL θ' - 1) ^ 2 := by
    ext θ'; simp [spredLoss_def, uL, wL, spredUProj, spredWProj]
  refine spredLoss_zero_exists_isTypeIISaddle _
    (Eventually.of_forall fun _ ↦ integrable_dirac (by simp)) ?_ ?_ ?_
  · rw [hL_eq]; exact (((uL.contDiff.mul wL.contDiff).sub contDiff_const).pow 2).contDiffAt
  · rw [hL_eq]; exact gradient_mul_sub_one_sq_zero uL wL
  · let e : SpredParams 1 := WithLp.toLp 2 (WithLp.toLp 2 ![1], WithLp.toLp 2 ![1])
    refine not_isLocalMin_of_curve (γ := fun t : ℝ ↦ t • e) (zero_smul ℝ e)
        (continuous_id.smul continuous_const) fun t ht0 ht1 ↦ ?_
    simp only [integral_dirac, spredLoss_def, e]; simpa using sq_sub_one_sq_lt_one ht0 ht1

/-- **Non-degenerate non-zero sparse Type-II saddle witness for `spredLoss` (`d = 2`, `S = {1}`)**:
at `θ = ((1, 0), (1, 0)) ≠ 0` under `μ = (1/2) δ_{((1, 0), 1)} + (1/2) δ_{((0, 1), 1)}`, the
unique non-positive eigenspace projection `P` of the expected Hessian maps `(δu₀, δu₁, δw₀, δw₁)`
to `((δu₀ - δw₀)/2, (δu₁ + δw₁)/2, (δw₀ - δu₀)/2, (δu₁ + δw₁)/2)`, annihilating active
product-gradient directions while retaining both the scaling nullspace `(1, 0, -1, 0)` and the
negative-curvature direction `(0, 1, 0, 1)`, so `θ` is a genuine Type-II saddle. -/
theorem exists_spredLoss_nonzero_sparse_isTypeIISaddle :
    let μ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1, 0], (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![0, 1], (1 : ℝ))
    let θ : SpredParams 2 := WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0])
    ∃ P : SpredParams 2 →L[ℝ] SpredParams 2,
      θ ≠ 0 ∧ (WithLp.ofLp θ).1 1 = 0 ∧ (WithLp.ofLp θ).2 1 = 0 ∧
      IsTypeIISaddle (spredLoss (d := 2)) μ P θ := by
  intro μ θ
  let u0 := spredUProj (d := 2) 0; let u1 := spredUProj (d := 2) 1
  let w0 := spredWProj (d := 2) 0; let w1 := spredWProj (d := 2) 1
  have h_ext : ∀ a b : SpredParams 2,
      u0 a = u0 b → u1 a = u1 b → w0 a = w0 b → w1 a = w1 b → a = b := fun a b h0 h1 h2 h3 ↦
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
      (PiLp.ext fun i ↦ by fin_cases i <;> assumption))
  let P : SpredParams 2 →L[ℝ] SpredParams 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        (WithLp.toLp 2 ![(u0 v - w0 v) / 2, (u1 v + w1 v) / 2],
         WithLp.toLp 2 ![(w0 v - u0 v) / 2, (u1 v + w1 v) / 2])
      map_add' := fun a b ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_add] <;> ring)
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_add] <;> ring))
      map_smul' := fun c a ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_smul] <;> ring)
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_smul] <;> ring)) }
  let H : SpredParams 2 →L[ℝ] SpredParams 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        (WithLp.toLp 2 ![u0 v + w0 v, -w1 v], WithLp.toLp 2 ![u0 v + w0 v, -u1 v])
      map_add' := fun a b ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_add] <;> ring)
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_add] <;> ring))
      map_smul' := fun c a ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_smul]; ring)
        (PiLp.ext fun i ↦ by fin_cases i <;> simp [map_smul]; ring)) }
  have hPu0 : ∀ v, u0 (P v) = (u0 v - w0 v) / 2 := fun _ ↦ rfl
  have hPu1 : ∀ v, u1 (P v) = (u1 v + w1 v) / 2 := fun _ ↦ rfl
  have hPw0 : ∀ v, w0 (P v) = (w0 v - u0 v) / 2 := fun _ ↦ rfl
  have hPw1 : ∀ v, w1 (P v) = (u1 v + w1 v) / 2 := fun _ ↦ rfl
  have hHu0 : ∀ v, u0 (H v) = u0 v + w0 v := fun _ ↦ rfl
  have hHu1 : ∀ v, u1 (H v) = -w1 v := fun _ ↦ rfl
  have hHw0 : ∀ v, w0 (H v) = u0 v + w0 v := fun _ ↦ rfl
  have hHw1 : ∀ v, w1 (H v) = -u1 v := fun _ ↦ rfl
  have h_inn : ∀ a b : SpredParams 2,
      ⟪a, b⟫ = u0 a * u0 b + u1 a * u1 b + w0 a * w0 b + w1 a * w1 b := fun a b ↦ by
    simp only [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    change (u0 b * u0 a + u1 b * u1 a) + (w0 b * w0 a + w1 b * w1 a) = _; ring
  let L : SpredParams 2 → ℝ := fun θ' ↦
    (1 / 2 : ℝ) * (u0 θ' * w0 θ' - 1) ^ 2 + (1 / 2 : ℝ) * (u1 θ' * w1 θ' - 1) ^ 2
  have hL_eq : (fun θ' : SpredParams 2 ↦ ∫ xy, spredLoss (d := 2) θ' xy ∂μ) = L := by
    ext θ'
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [spredLoss_def, Fin.sum_univ_two, u0, u1, w0, w1, spredUProj, spredWProj, L]
  let df : SpredParams 2 → (SpredParams 2 →L[ℝ] ℝ) := fun θ' ↦
    (u0 θ' * w0 θ' - 1) • (u0 θ' • w0 + w0 θ' • u0) +
      (u1 θ' * w1 θ' - 1) • (u1 θ' • w1 + w1 θ' • u1)
  have hdf : ∀ θ', HasFDerivAt L (df θ') θ' := fun θ' ↦ by
    have h0 := ((((u0.hasFDerivAt (x := θ')).mul (w0.hasFDerivAt (x := θ'))).sub_const 1).pow
      2).const_mul (1 / 2 : ℝ)
    have h1 := ((((u1.hasFDerivAt (x := θ')).mul (w1.hasFDerivAt (x := θ'))).sub_const 1).pow
      2).const_mul (1 / 2 : ℝ)
    convert h0.add h1 using 1; ext v; simp [df, smul_eq_mul]; ring
  have hgrad_eq : gradient L = fun θ' ↦ (InnerProductSpace.toDual ℝ (SpredParams 2)).symm (df θ') :=
    funext fun θ' ↦ by rw [gradient, (hdf θ').fderiv]
  have hθ_ne : θ ≠ 0 := fun h ↦ by have h0 := congrArg u0 h; simp [u0, spredUProj, θ] at h0
  refine ⟨P, hθ_ne, by simp [θ], by simp [θ], spredLoss_isTypeIISaddle {1} μ P
    (fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi]; simp [θ])
    (fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi]; simp [θ])
    (Eventually.of_forall fun _ ↦
      ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num)))
    (by rw [hL_eq]; exact Eventually.of_forall fun θ' ↦ (hdf θ').differentiableAt) ?_
    ⟨H, ?_, ?_⟩ ?_ ?_⟩
  · rw [hL_eq, hgrad_eq]; dsimp only
    rw [show df θ = 0 from by ext v; simp [df, u0, u1, w0, w1, spredUProj, spredWProj, θ], map_zero]
  · rw [hL_eq, hgrad_eq]
    have hd_lin : ∀ a b : SpredParams 2 →L[ℝ] ℝ,
        HasFDerivAt (fun θ' ↦ a θ' • b + b θ' • a) (a.smulRight b + b.smulRight a) θ :=
      fun a b ↦ (a.hasFDerivAt.smul_const b).add (b.hasFDerivAt.smul_const a)
    have h0' := (((u0.hasFDerivAt (x := θ)).mul (w0.hasFDerivAt (x := θ))).sub_const 1).smul
      (hd_lin u0 w0)
    have h1' := (((u1.hasFDerivAt (x := θ)).mul (w1.hasFDerivAt (x := θ))).sub_const 1).smul
      (hd_lin u1 w1)
    have hcomp := (InnerProductSpace.toDual ℝ (SpredParams 2)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp θ (h0'.add h1')
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_)
    rw [ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (SpredParams 2)).symm _, w⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      Pi.mul_apply]
    rw [h_inn (H v) w, hHu0, hHu1, hHw0, hHw1]
    simp only [show u0 θ = 1 from rfl, show u1 θ = 0 from rfl,
      show w0 θ = 1 from rfl, show w1 θ = 0 from rfl]; ring
  · refine ⟨ContinuousLinearMap.ext fun v ↦ h_ext _ _
        (by change u0 (P (P v)) = _; rw [hPu0, hPu0, hPw0]; ring)
        (by change u1 (P (P v)) = _; rw [hPu1, hPu1, hPw1]; ring)
        (by change w0 (P (P v)) = _; rw [hPw0, hPu0, hPw0]; ring)
        (by change w1 (P (P v)) = _; rw [hPw1, hPu1, hPw1]; ring),
      fun a b ↦ by rw [h_inn, h_inn, hPu0, hPu1, hPw0, hPw1, hPu0, hPu1, hPw0, hPw1]; ring,
      fun v ↦ h_ext _ _
        (by rw [hPu0, hHu0, hHw0, hHu0, hPu0, hPw0]; ring)
        (by rw [hPu1, hHu1, hHw1, hHu1, hPw1]; ring)
        (by rw [hPw0, hHu0, hHw0, hHw0, hPu0, hPw0]; ring)
        (by rw [hPw1, hHu1, hHw1, hHw1, hPu1]; ring),
      fun v ↦ by rw [h_inn, hHu0, hHu1, hHw0, hHw1, hPu0, hPu1, hPw0, hPw1]
                 nlinarith [sq_nonneg (u1 v + w1 v)],
      fun v hvP hv0 ↦ ?_⟩
    have h0 : (u0 v - w0 v) / 2 = 0 := by rw [← hPu0, hvP]; rfl
    have h1 : (u1 v + w1 v) / 2 = 0 := by rw [← hPu1, hvP]; rfl
    have hsub : w0 v = u0 v := by linarith
    have hadd : w1 v = -u1 v := by linarith
    have huv_ne : u0 v ≠ 0 ∨ u1 v ≠ 0 := by
      by_contra hcon
      have hu0 : u0 v = 0 := not_ne_iff.mp fun h ↦ hcon (Or.inl h)
      have hu1 : u1 v = 0 := not_ne_iff.mp fun h ↦ hcon (Or.inr h)
      exact hv0 (h_ext v 0 (by simpa using hu0) (by simpa using hu1)
        (by simp [hsub, hu0]) (by simp [hadd, hu1]))
    rw [h_inn, hHu0, hHu1, hHw0, hHw1, hsub, hadd]
    rcases huv_ne with hnz | hnz <;>
      nlinarith [sq_pos_of_ne_zero hnz, sq_nonneg (u0 v), sq_nonneg (u1 v)]
  · intro v k hk; fin_cases k
    · change 1 * ((u0 v - w0 v) / 2) + 1 * ((w0 v - u0 v) / 2) = 0; ring
    · exact absurd (Set.mem_singleton 1) hk
  · rw [hL_eq]
    let e₁ : SpredParams 2 := WithLp.toLp 2 (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1])
    let γ : ℝ → SpredParams 2 := fun t ↦ θ + t • e₁
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    intro hmin
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (((show γ 0 = θ by simp [γ]) ▸ hγc.continuousAt.tendsto).eventually hmin)
    let t := min (δ / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (half_pos hδ0) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hlt := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ0))
    have hval : L (γ t) < L θ := by
      simp only [L, γ, map_add, map_smul, smul_eq_mul,
        show u0 θ = 1 from rfl, show u1 θ = 0 from rfl, show w0 θ = 1 from rfl,
        show w1 θ = 0 from rfl, show u0 e₁ = 0 from rfl, show u1 e₁ = 1 from rfl,
        show w0 e₁ = 0 from rfl, show w1 e₁ = 1 from rfl]
      nlinarith [sq_sub_one_sq_lt_one ht0 ht1]
    linarith

/-- **Non-degenerate Type-II saddle witness for a single ReLU neuron (`d = 1`)**:
under the symmetric mixture `μ = (1/2) δ_{(1, 1)} + (1/2) δ_{(-1, -1)}`, the expected ReLU loss
simplifies everywhere to the smooth polynomial `(1/2) u^2 w^2 - u w + 1`, so `(0, 0)` is a
Type-II saddle with respect to the canonical non-positive eigenspace projection `P` of its
expected Hessian. -/
theorem exists_singleNeuronReLU_zero_isTypeIISaddle :
    let μ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![-1], (-1 : ℝ))
    ∃ P : SingleNeuronParams 1 →L[ℝ] SingleNeuronParams 1,
      IsTypeIISaddle (reluLoss (d := 1)) μ P 0 := by
  intro μ
  let uL := singleNeuronU; let wL := singleNeuronW0
  let L : SingleNeuronParams 1 → ℝ := fun θ' ↦ ∫ xy, reluLoss (d := 1) θ' xy ∂μ
  let Lpoly : SingleNeuronParams 1 → ℝ :=
    fun θ' ↦ (1 / 2 : ℝ) * (uL θ' ^ 2 * wL θ' ^ 2) - uL θ' * wL θ' + 1
  have hint : ∀ᶠ θ' in 𝓝 (0 : SingleNeuronParams 1),
      Integrable (fun xy ↦ reluLoss (d := 1) θ' xy) μ :=
    Eventually.of_forall fun _ ↦
      ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hL_eq : L = Lpoly := by
    ext θ'
    dsimp only [L]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
      reluLoss_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, sub_neg_eq_add, Lpoly]
    rw [show uL θ' = (WithLp.ofLp θ').1 from rfl, show wL θ' = (WithLp.ofLp θ').2 0 from rfl]
    rcases le_total 0 ((WithLp.ofLp θ').2 0) with hw0 | hw0
    · rw [max_eq_right (by simpa using hw0), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by simpa using hw0), max_eq_right (by linarith)]; ring
  have hC2 : ContDiffAt ℝ 2 L 0 := by
    rw [hL_eq]
    exact (((contDiff_const.mul ((uL.contDiff.pow 2).mul (wL.contDiff.pow 2))).sub
      (uL.contDiff.mul wL.contDiff)).add contDiff_const).contDiffAt
  have hgrad0 : gradient L 0 = 0 := by
    have hder := (((((uL.hasFDerivAt (x := 0)).pow 2).mul
      ((wL.hasFDerivAt (x := 0)).pow 2)).const_mul (1 / 2 : ℝ)).sub
      ((uL.hasFDerivAt (x := 0)).mul (wL.hasFDerivAt (x := 0)))).add_const 1
    rw [hL_eq, gradient, show fderiv ℝ Lpoly 0 = _ from hder.fderiv]; simp
  obtain ⟨hH, hsymm⟩ := hasFDerivAt_and_isSelfAdjoint_gradient_of_contDiffAt hC2
  obtain ⟨P, hP⟩ := exists_isNonposEigenspaceProj hsymm
  refine ⟨P, singleNeuronReLU_zero_isTypeIISaddle μ P hint
    (eventually_differentiableAt_of_contDiffAt hC2) hgrad0 ⟨_, hH, hP⟩ ?_⟩
  let e : SingleNeuronParams 1 := WithLp.toLp 2 ((1 : ℝ), WithLp.toLp 2 ![1])
  refine not_isLocalMin_of_curve (γ := fun t : ℝ ↦ t • e) (zero_smul ℝ e)
      (continuous_id.smul continuous_const) fun t ht0 ht1 ↦ ?_
  change L (t • e) < L 0
  rw [congrFun hL_eq (t • e), congrFun hL_eq 0]
  dsimp only [Lpoly]
  simp only [map_zero, map_smul, smul_eq_mul, show uL e = 1 from rfl, show wL e = 1 from rfl]
  nlinarith [sq_nonneg t, sq_pos_of_pos ht0, show t ^ 2 < 1 by nlinarith]

end CounterexampleAndWitnesses

end Papers.arxiv_2303_13093
