module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v1), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13093.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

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
(`arXiv:2303.13093v1`; Proposition 1 and the five bilinear learning phases are formalized in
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
  `exists_spredLoss_zero_isTypeIISaddle`), and the contrast between $(0, 0)$ (Type-II saddle,
  zero gradient noise, `singleNeuronReLU_zero_isTypeIISaddle`,
  `exists_singleNeuronReLU_zero_isTypeIISaddle`) and $(0, w)$ with $w \ne 0$ (Type-I saddle,
  nonzero gradient noise $-2 \max(0, \langle w, x \rangle) y$ in $u$).

## Main declarations

- `Papers.arxiv_2303_13093.TwoLayerParams`, `twoLayerNetEval`, `twoLayerNet_zero_isTypeIISaddle`,
  `exists_twoLayerNet_zero_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.DeepMLPParams`, `deepMLPEval`, `deepMLP_zero_isTypeIISaddle`,
  `exists_deepMLP_zero_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.spredLoss`, `spredLoss_isTypeIISaddle`,
  `spredLoss_zero_isTypeIISaddle`, `exists_spredLoss_zero_isTypeIISaddle`.
- `Papers.arxiv_2303_13093.reluLoss`, `singleNeuronReLU_zero_isTypeIISaddle`,
  `exists_singleNeuronReLU_zero_isTypeIISaddle`, `deriv_u_reluLoss_zero`.
- `Papers.arxiv_2303_13093.errata_deepMLP_depth_one_counterexample`.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v1`):
- Theorem 4 (`\label{theo: type II saddle at init}`, `lines 357–365`, Appendix B.4 `lines 811–825`):
  `twoLayerNetEval`, `twoLayerNet_zero_fderiv_eq_zero`, `twoLayerNet_zero_isTypeIISaddle`,
  `exists_twoLayerNet_zero_isTypeIISaddle`, `deepMLPEval`, `deepMLP_zero_fderiv_eq_zero`,
  `deepMLP_zero_isTypeIISaddle`, `exists_deepMLP_zero_isTypeIISaddle`.
- Section 5.1 (`line 318`): `spredLoss`, `spredLoss_isTypeIISaddle`,
  `spredLoss_zero_isTypeIISaddle`, `exists_spredLoss_zero_isTypeIISaddle`.
- Appendix A.1 (`lines 465–543`): `reluLoss`, `singleNeuronReLU_zero_isTypeIISaddle`,
  `exists_singleNeuronReLU_zero_isTypeIISaddle`, `deriv_u_reluLoss_zero`,
  `deriv_u_reluLoss_zero_ne_zero`, `gradient_reluLoss_zero_fst_of_inner_pos`.

## Formalization Notes

- **Theorem 4 at depth $D = 1$ (`version5_arxiv.tex:363`, `arXiv:2303.13093v1`)**: Theorem 4 states
  that initialization at $\theta = 0$ is a Type-II saddle for any neural network of depth $D \ge 1$.
  At $D = 1$ (a linear map $f_\theta(x) = W^{(1)} x$ with no hidden layers), the sample gradient
  with respect to $W^{(1)}$ at $\theta = 0$ is $-2 y x^\top \ne 0$ whenever $x \ne 0$ and
  $y \ne 0$, violating condition (1) of Definition 1 (`errata_deepMLP_depth_one_counterexample`).
  The conclusion holds for all $D \ge 2$ (`deepMLP_zero_isTypeIISaddle`).
-/

@[expose] public section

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
noncomputable def twoLayerNetEval {m d : ℕ} (σ : ℝ → ℝ) (θ : TwoLayerParams m d)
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

private lemma twoLayerTerm_differentiableAt_zero {m d : ℕ} {σ : ℝ → ℝ}
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦
      (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
  have hu : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ (WithLp.ofLp θ).1 i) 0 :=
    (twoLayerOutCoord i).differentiableAt
  have hw : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
    have hcomm :
        (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) =
          (innerSL ℝ x).comp (twoLayerInCoord i) := by
      ext θ
      exact (real_inner_comm ((WithLp.ofLp θ).2 i) x).symm
    rw [hcomm]
    exact ((innerSL ℝ x).comp (twoLayerInCoord i)).differentiableAt
  have hσ_comp :
      DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
    have h0 : ⟪(WithLp.ofLp (0 : TwoLayerParams m d)).2 i, x⟫ = 0 := by simp
    exact DifferentiableAt.comp (0 : TwoLayerParams m d) (h0 ▸ hσ_diff) hw
  exact hu.mul hσ_comp

private lemma twoLayerTerm_fderiv_zero {m d : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    fderiv ℝ (fun θ : TwoLayerParams m d ↦
      (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 = 0 := by
  have hu : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ (WithLp.ofLp θ).1 i) 0 :=
    (twoLayerOutCoord i).differentiableAt
  have hw : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
    have hcomm :
        (fun θ : TwoLayerParams m d ↦ ⟪(WithLp.ofLp θ).2 i, x⟫) =
          (innerSL ℝ x).comp (twoLayerInCoord i) := by
      ext θ
      exact (real_inner_comm ((WithLp.ofLp θ).2 i) x).symm
    rw [hcomm]
    exact ((innerSL ℝ x).comp (twoLayerInCoord i)).differentiableAt
  have hσ_comp :
      DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 := by
    have h0 : ⟪(WithLp.ofLp (0 : TwoLayerParams m d)).2 i, x⟫ = 0 := by simp
    exact DifferentiableAt.comp (0 : TwoLayerParams m d) (h0 ▸ hσ_diff) hw
  change fderiv ℝ ((fun θ : TwoLayerParams m d ↦ (WithLp.ofLp θ).1 i) *
    fun θ : TwoLayerParams m d ↦ σ ⟪(WithLp.ofLp θ).2 i, x⟫) 0 = 0
  rw [fderiv_mul hu hσ_comp]
  simp [hσ0]

/-- **Vanishing Jacobian at initialization for two-layer networks (Theorem 4)**: when `σ 0 = 0`
and `DifferentiableAt ℝ σ 0`, `fderiv ℝ (fun θ ↦ twoLayerNetEval σ θ x) 0 = 0` for every input
`x`. -/
theorem twoLayerNet_zero_fderiv_eq_zero {m d : ℕ} {σ : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hσ_diff : DifferentiableAt ℝ σ 0) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ x) 0 = 0 := by
  have hfun : (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ x) =
      ∑ i : Fin m, fun θ ↦ (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, x⟫ := by
    ext θ
    simp [twoLayerNetEval_def]
  rw [hfun, fderiv_sum fun i _ ↦ twoLayerTerm_differentiableAt_zero hσ_diff x i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact twoLayerTerm_fderiv_zero hσ0 hσ_diff x i

/-- **Theorem 4 (Two-layer specialization)**: for any
activation `σ` with `σ 0 = 0` differentiable at `0`, any loss `lossFn : ℝ → γ → ℝ` differentiable
at `0`, any data distribution `μ`, and any projection `P`, the origin `θ = 0` is a Type-II saddle
whenever it is not a local minimum of the expected loss. -/
theorem twoLayerNet_zero_isTypeIISaddle {m d : ℕ} {γ : Type*}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : ℝ → γ → ℝ} (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × γ))
    (P : TwoLayerParams m d →L[ℝ] TwoLayerParams m d)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : TwoLayerParams m d ↦ ∫ xy, lossFn (twoLayerNetEval σ θ' xy.1) xy.2 ∂μ) 0) :
    IsTypeIISaddle (fun θ' xy ↦ lossFn (twoLayerNetEval σ θ' xy.1) xy.2) μ P 0 := by
  rw [isTypeIISaddle_iff]
  refine ⟨fun xy ↦ ?_, hnot_min⟩
  have hdiff : DifferentiableAt ℝ (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ xy.1) 0 := by
    have hfun : (fun θ : TwoLayerParams m d ↦ twoLayerNetEval σ θ xy.1) =
        ∑ i : Fin m, fun θ ↦ (WithLp.ofLp θ).1 i * σ ⟪(WithLp.ofLp θ).2 i, xy.1⟫ := by
      ext θ
      simp [twoLayerNetEval_def]
    rw [hfun]
    exact DifferentiableAt.sum fun i _ ↦ twoLayerTerm_differentiableAt_zero hσ_diff xy.1 i
  have hcomp :
      fderiv ℝ (fun θ : TwoLayerParams m d ↦ lossFn (twoLayerNetEval σ θ xy.1) xy.2) 0 = 0 := by
    change fderiv ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ twoLayerNetEval σ θ xy.1) 0 = 0
    rw [fderiv_comp (0 : TwoLayerParams m d)
      (twoLayerNetEval_zero hσ0 xy.1 ▸ hloss xy.2) hdiff,
      twoLayerNet_zero_fderiv_eq_zero hσ0 hσ_diff xy.1, ContinuousLinearMap.comp_zero]
  rw [gradient, hcomp, map_zero, map_zero]

/-- Euclidean parameter space `(W, b)` for a single hidden layer mapping `ℝ^n` to `ℝ^m`. -/
abbrev HiddenLayerParams (m n : ℕ) : Type :=
  WithLp 2 (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin m))

/-- Restriction of layer dimensions `dims : Fin (D + 1) → ℕ` to the prefix `0, ..., k`. -/
abbrev prefixDims (D : ℕ) (dims : Fin (D + 1) → ℕ) (k : ℕ) (_hk : k ≤ D) :
    Fin (k + 1) → ℕ :=
  fun j ↦ dims ⟨j.1, by omega⟩

/-- Euclidean parameter space for a depth-`D` multilayer perceptron
`f(x) = W^{(D)} σ(W^{(D-1)} σ(... σ(W^{(1)} x + b^{(1)})) + b^{(D-1)})` with layer dimensions
`dims : Fin (D + 1) → ℕ` (Eq. (358)): `D - 1` hidden layers with weights and biases, and an
output linear layer `W^{(D)}`. -/
abbrev DeepMLPParams (D : ℕ) (dims : Fin (D + 1) → ℕ) : Type :=
  WithLp 2
    (PiLp 2 (fun l : Fin (D - 1) ↦
      HiddenLayerParams (dims ⟨l.1 + 1, by omega⟩) (dims ⟨l.1, by omega⟩)) ×
     PiLp 2 (fun _ : Fin (dims (Fin.last D)) ↦
      EuclideanSpace ℝ (Fin (dims ⟨D - 1, by omega⟩))))

/-- Recursive forward evaluation through `k` hidden layers `v ↦ σ(W^{(l)} v + b^{(l)})`. -/
noncomputable def hiddenForward (σ : ℝ → ℝ) :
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

/-- **Deep MLP forward evaluation (Eq. (358))**:
`deepMLPEval D dims σ θ x = W^{(D)} σ(W^{(D-1)} σ(... σ(W^{(1)} x + b^{(1)})) + b^{(D-1)})`. -/
noncomputable def deepMLPEval (D : ℕ) (dims : Fin (D + 1) → ℕ) (σ : ℝ → ℝ)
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
  have hhid_diff : DifferentiableAt ℝ
      (fun θ : DeepMLPParams D dims ↦
        hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega)) (deepMLPProjH θ) x) 0 := by
    have h0 : deepMLPProjH (0 : DeepMLPParams D dims) = 0 := map_zero deepMLPProjH
    exact DifferentiableAt.comp (0 : DeepMLPParams D dims)
      (h0 ▸ hiddenForward_differentiableAt_zero hσ0 hσ_diff (D - 1)
        (prefixDims D dims (D - 1) (by omega)) x)
      deepMLPProjH.differentiableAt
  have hhid_zero :
      hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
        (deepMLPProjH (0 : DeepMLPParams D dims)) x = 0 := by
    have h0 : deepMLPProjH (0 : DeepMLPParams D dims) = 0 := map_zero deepMLPProjH
    rw [h0]
    exact hiddenForward_zero hσ0 (D - 1) (by omega)
      (prefixDims D dims (D - 1) (by omega)) x
  have hsum :
      (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) =
        ∑ j : Fin (dims ⟨D - 1, by omega⟩), fun θ : DeepMLPParams D dims ↦
          deepMLPOutEntry i j θ *
            (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
              (deepMLPProjH θ) x) j := by
    ext θ
    simp [deepMLPEval_def, PiLp.inner_apply, deepMLPOutEntry, deepMLPProjH, mul_comm]
  have hterm_diff : ∀ j : Fin (dims ⟨D - 1, by omega⟩),
      DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦
        deepMLPOutEntry i j θ *
          (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
            (deepMLPProjH θ) x) j) 0 := by
    intro j
    have hvj : DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦
        (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
          (deepMLPProjH θ) x) j) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (0 : DeepMLPParams D dims) hhid_diff
    exact (deepMLPOutEntry i j).differentiableAt.mul hvj
  rw [hsum]
  refine ⟨DifferentiableAt.sum fun j _ ↦ hterm_diff j, ?_⟩
  rw [fderiv_sum fun j _ ↦ hterm_diff j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hvj : DifferentiableAt ℝ (fun θ : DeepMLPParams D dims ↦
      (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
        (deepMLPProjH θ) x) j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp (0 : DeepMLPParams D dims) hhid_diff
  change fderiv ℝ ((⇑(deepMLPOutEntry i j)) *
    fun θ : DeepMLPParams D dims ↦
      (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
        (deepMLPProjH θ) x) j) 0 = 0
  rw [fderiv_mul (deepMLPOutEntry i j).differentiableAt hvj]
  have hv0 :
      (hiddenForward σ (D - 1) (prefixDims D dims (D - 1) (by omega))
        (deepMLPProjH (0 : DeepMLPParams D dims)) x) j = 0 := by
    rw [hhid_zero]
    simp
  rw [hv0, map_zero, zero_smul, zero_smul, add_zero]

/-- **Vanishing Jacobian at initialization for depth-`D` MLPs (`2 ≤ D`, Theorem 4)**:
when `2 ≤ D`, `σ 0 = 0`, and `DifferentiableAt ℝ σ 0`, the Fréchet derivative
`fderiv ℝ (fun θ ↦ deepMLPEval D dims σ θ x) 0` is identically zero for every input `x`. -/
theorem deepMLP_zero_fderiv_eq_zero {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    fderiv ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x) 0 = 0 := by
  have hcoord := deepMLPCoord_diff_and_fderiv_zero hD dims hσ0 hσ_diff x
  let outEquiv :
      (Fin (dims (Fin.last D)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (dims (Fin.last D))) :=
    (WithLp.linearEquiv 2 ℝ (Fin (dims (Fin.last D)) → ℝ)).symm.toContinuousLinearMap
  have hpi :
      (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x) =
        outEquiv ∘ fun θ i ↦ deepMLPEval D dims σ θ x i := by
    ext θ i
    rfl
  rw [hpi, fderiv_comp (0 : DeepMLPParams D dims) outEquiv.differentiableAt
    (differentiableAt_pi.mpr fun i ↦ (hcoord i).1),
    fderiv_pi fun i ↦ (hcoord i).1]
  have hpi_zero : (ContinuousLinearMap.pi fun i ↦
      fderiv ℝ (fun θ : DeepMLPParams D dims ↦ deepMLPEval D dims σ θ x i) 0) = 0 := by
    ext v i
    simp [(hcoord i).2]
  rw [hpi_zero, ContinuousLinearMap.comp_zero]

/-- **Theorem 4**: for any neural network of depth
`2 ≤ D` with arbitrary layer dimensions `dims : Fin (D + 1) → ℕ`, any activation `σ` with `σ 0 = 0`
differentiable at `0`, any differentiable per-sample loss `lossFn`, any data distribution `μ`, and
any projection `P`, the origin `θ = 0` is a Type-II saddle whenever it is not a local minimum of
the expected loss. -/
theorem deepMLP_zero_isTypeIISaddle {D : ℕ} (hD : 2 ≤ D) (dims : Fin (D + 1) → ℕ)
    {γ : Type*} [MeasurableSpace (EuclideanSpace ℝ (Fin (dims 0)))] [MeasurableSpace γ]
    {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (hσ_diff : DifferentiableAt ℝ σ 0)
    {lossFn : EuclideanSpace ℝ (Fin (dims (Fin.last D))) → γ → ℝ}
    (hloss : ∀ y : γ, DifferentiableAt ℝ (fun z ↦ lossFn z y) 0)
    (μ : Measure (EuclideanSpace ℝ (Fin (dims 0)) × γ))
    (P : DeepMLPParams D dims →L[ℝ] DeepMLPParams D dims)
    (hnot_min : ¬ IsLocalMin
      (fun θ' : DeepMLPParams D dims ↦ ∫ xy, lossFn (deepMLPEval D dims σ θ' xy.1) xy.2 ∂μ) 0) :
    IsTypeIISaddle (fun θ' xy ↦ lossFn (deepMLPEval D dims σ θ' xy.1) xy.2) μ P 0 := by
  rw [isTypeIISaddle_iff]
  refine ⟨fun xy ↦ ?_, hnot_min⟩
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
  have hcomp : fderiv ℝ
      (fun θ : DeepMLPParams D dims ↦ lossFn (deepMLPEval D dims σ θ xy.1) xy.2) 0 = 0 := by
    change fderiv ℝ ((fun z ↦ lossFn z xy.2) ∘ fun θ ↦ deepMLPEval D dims σ θ xy.1) 0 = 0
    rw [fderiv_comp (0 : DeepMLPParams D dims)
      (deepMLPEval_zero D dims σ xy.1 ▸ hloss xy.2) hdiff,
      deepMLP_zero_fderiv_eq_zero hD dims hσ0 hσ_diff xy.1, ContinuousLinearMap.comp_zero]
  rw [gradient, hcomp, map_zero, map_zero]

end NeuralInitTypeIISaddle

/-! ### 2. Section 5.1 (`spred` / Lasso) & Appendix A.1 (Single-Neuron ReLU Saddles) -/

section SpredAndSingleNeuronReLU

/-- Euclidean parameter space `(u, w) ∈ ℝ^d × ℝ^d` for the `spred` factorization model
`((u ⊙ w) · x - y)^2` (Section 5.1, line 318). -/
abbrev SpredParams (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- **Per-sample loss of `spred` (Section 5.1, line 318)**:
`spredLoss (u, w) (x, y) = ((∑ i, u i * w i * x i) - y) ^ 2`. -/
noncomputable def spredLoss {d : ℕ} (θ : SpredParams d)
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2) ^ 2

/-- Definitional expansion of `spredLoss`. -/
lemma spredLoss_def {d : ℕ} (θ : SpredParams d) (xy : EuclideanSpace ℝ (Fin d) × ℝ) :
    spredLoss θ xy =
      ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2) ^ 2 := rfl

/-- Orthogonal coordinate projection onto the subspace supported on `S : Set (Fin d)`. -/
noncomputable def spredCoordProj {d : ℕ} (S : Set (Fin d)) [DecidablePred (· ∈ S)] :
    SpredParams d →L[ℝ] SpredParams d :=
  let projE : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin d ↦ if i ∈ S then v i else 0
        map_add' := fun u v ↦ by
          ext i
          by_cases hi : i ∈ S <;> simp [hi]
        map_smul' := fun c v ↦ by
          ext i
          by_cases hi : i ∈ S <;> simp [hi] }
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
    ((projE.prodMap projE).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)

private lemma spredCoordProj_apply_fst {d : ℕ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (θ : SpredParams d) (i : Fin d) :
    (WithLp.ofLp (spredCoordProj S θ)).1 i = if i ∈ S then (WithLp.ofLp θ).1 i else 0 := rfl

private lemma spredCoordProj_apply_snd {d : ℕ} (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (θ : SpredParams d) (i : Fin d) :
    (WithLp.ofLp (spredCoordProj S θ)).2 i = if i ∈ S then (WithLp.ofLp θ).2 i else 0 := rfl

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
at any point `θ = (u, w)` where `u i = 0` and `w i = 0` for all `i ∈ S`, the projected gradient
vanishes for every sample `(x, y)`, so `θ` is a Type-II saddle with respect to the coordinate
projection onto `S` whenever it is not a local minimum of the expected loss. -/
theorem spredLoss_isTypeIISaddle {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (S : Set (Fin d)) [DecidablePred (· ∈ S)]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {θ : SpredParams d}
    (hu : ∀ i ∈ S, (WithLp.ofLp θ).1 i = 0)
    (hw : ∀ i ∈ S, (WithLp.ofLp θ).2 i = 0)
    (hnot_min : ¬ IsLocalMin (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) θ) :
    IsTypeIISaddle spredLoss μ (spredCoordProj S) θ := by
  rw [isTypeIISaddle_iff]
  refine ⟨fun xy ↦ ?_, hnot_min⟩
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left]
  have hsymm :
      ⟪spredCoordProj S (gradient (fun θ' ↦ spredLoss θ' xy) θ), v⟫ =
        ⟪gradient (fun θ' ↦ spredLoss θ' xy) θ, spredCoordProj S v⟫ := by
    simp only [WithLp.prod_inner_apply, PiLp.inner_apply, spredCoordProj_apply_fst,
      spredCoordProj_apply_snd]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
      by_cases hi : i ∈ S <;> simp [hi]
  rw [hsymm, ← InnerProductSpace.toDual_apply_apply]
  have hpred := spredPred_hasFDerivAt θ xy.1
  have hloss :
      HasFDerivAt (fun θ' : SpredParams d ↦ spredLoss θ' xy)
        ((2 * ((∑ i : Fin d, (WithLp.ofLp θ).1 i * (WithLp.ofLp θ).2 i * xy.1 i) - xy.2)) •
          (∑ i : Fin d,
            (((WithLp.ofLp θ).1 i • spredWProj i + (WithLp.ofLp θ).2 i • spredUProj i).smulRight
              (xy.1 i)))) θ := by
    have hsub := hpred.sub_const xy.2
    have hpow := hsub.pow 2
    simpa [spredLoss_def, mul_smul, smul_eq_mul] using hpow
  rw [gradient, (InnerProductSpace.toDual ℝ (SpredParams d)).apply_symm_apply, hloss.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_eq_mul]
  have hsum_zero :
      (∑ i : Fin d,
        ((WithLp.ofLp θ).1 i * spredWProj i (spredCoordProj S v) +
          (WithLp.ofLp θ).2 i * spredUProj i (spredCoordProj S v)) * xy.1 i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · have h1 : (WithLp.ofLp θ).1 i = 0 := hu i hi
      have h2 : (WithLp.ofLp θ).2 i = 0 := hw i hi
      rw [h1, h2]
      ring
    · have hv1 : spredUProj i (spredCoordProj S v) = 0 := by
        change (WithLp.ofLp (spredCoordProj S v)).1 i = 0
        rw [spredCoordProj_apply_fst, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      have hv2 : spredWProj i (spredCoordProj S v) = 0 := by
        change (WithLp.ofLp (spredCoordProj S v)).2 i = 0
        rw [spredCoordProj_apply_snd, ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      rw [hv1, hv2]
      ring
  rw [hsum_zero, mul_zero]

/-- Full-space Type-II saddle at `(0, 0)` for `spredLoss`. -/
theorem spredLoss_zero_isTypeIISaddle {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hnot_min : ¬ IsLocalMin (fun θ' : SpredParams d ↦ ∫ xy, spredLoss θ' xy ∂μ) 0) :
    IsTypeIISaddle spredLoss μ (ContinuousLinearMap.id ℝ (SpredParams d)) 0 := by
  classical
  have h := spredLoss_isTypeIISaddle (Set.univ : Set (Fin d)) μ
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hnot_min
  have hproj :
      spredCoordProj (Set.univ : Set (Fin d)) = ContinuousLinearMap.id ℝ (SpredParams d) := by
    ext θ
    refine WithLp.ofLp_injective _ (Prod.ext ?_ ?_)
    · ext i
      exact spredCoordProj_apply_fst (Set.univ : Set (Fin d)) θ i
    · ext i
      exact spredCoordProj_apply_snd (Set.univ : Set (Fin d)) θ i
  rwa [hproj] at h

/-- Euclidean parameter space `(u, w) ∈ ℝ × ℝ^d` for a single ReLU neuron (Appendix A.1). -/
abbrev SingleNeuronParams (d : ℕ) : Type :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))

/-- **Single-neuron ReLU quadratic loss (Appendix A.1, Eq. (473))**:
`reluLoss (u, w) (x, y) = (u * max 0 ⟪w, x⟫ - y) ^ 2`. -/
noncomputable def reluLoss {d : ℕ} (θ : SingleNeuronParams d)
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
      have hsq : |(WithLp.ofLp θ).1| ^ 2 ≤ ‖θ‖ ^ 2 := by nlinarith [sq_nonneg ‖(WithLp.ofLp θ).2‖]
      nlinarith [abs_nonneg (WithLp.ofLp θ).1, norm_nonneg θ]
    have hw : ‖(WithLp.ofLp θ).2‖ ≤ ‖θ‖ := by
      have hsq : ‖(WithLp.ofLp θ).2‖ ^ 2 ≤ ‖θ‖ ^ 2 := by nlinarith [sq_nonneg |(WithLp.ofLp θ).1|]
      nlinarith [norm_nonneg (WithLp.ofLp θ).2, norm_nonneg θ]
    have hmax : |max 0 ⟪(WithLp.ofLp θ).2, x⟫| ≤ ‖θ‖ * ‖x‖ := by
      have hnonneg : 0 ≤ max 0 ⟪(WithLp.ofLp θ).2, x⟫ := le_max_left 0 _
      rw [abs_of_nonneg hnonneg]
      refine max_le (by positivity) ?_
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg x))
    calc
      |(WithLp.ofLp θ).1| * |max 0 ⟪(WithLp.ofLp θ).2, x⟫|
          ≤ ‖θ‖ * (‖θ‖ * ‖x‖) := mul_le_mul hu hmax (abs_nonneg _) (norm_nonneg θ)
      _ = ‖x‖ * ‖θ‖ ^ 2 := by ring
  rw [← Asymptotics.isLittleO_norm_right, Asymptotics.isLittleO_iff_tendsto' (𝕜 := ℝ) (by
    filter_upwards with θ h0
    simp [norm_eq_zero.mp h0])]
  have hcont : Continuous (fun θ : SingleNeuronParams d ↦ ‖x‖ * ‖θ‖) :=
    continuous_const.mul continuous_norm
  have hlim : Tendsto (fun θ : SingleNeuronParams d ↦ ‖x‖ * ‖θ‖) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  refine squeeze_zero_norm' (Eventually.of_forall fun θ ↦ ?_) hlim
  by_cases hθ : θ = 0
  · subst hθ
    simp
  · rw [norm_div, Real.norm_of_nonneg (norm_nonneg θ), div_le_iff₀ (norm_pos_iff.mpr hθ)]
    have hb := hbound θ
    simp only [zero_add]
    calc
      ‖(WithLp.ofLp θ).1 * max 0 ⟪(WithLp.ofLp θ).2, x⟫ -
          (WithLp.ofLp (0 : SingleNeuronParams d)).1 *
            max 0 ⟪(WithLp.ofLp (0 : SingleNeuronParams d)).2, x⟫ -
          (0 : SingleNeuronParams d →L[ℝ] ℝ) θ‖
          ≤ ‖x‖ * ‖θ‖ ^ 2 := hb
      _ = ‖x‖ * ‖θ‖ * ‖θ‖ := by ring

/-- **Type-II saddle at `(0, 0)` for a single ReLU neuron (Appendix A.1, Eq. (531))**:
at `(0, 0)`, the Fréchet derivative and gradient of `reluLoss · xy` vanish for every sample `xy`,
so `(0, 0)` is a Type-II saddle whenever it is not a local minimum of the expected loss. -/
theorem singleNeuronReLU_zero_isTypeIISaddle {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hnot_min : ¬ IsLocalMin (fun θ' : SingleNeuronParams d ↦ ∫ xy, reluLoss θ' xy ∂μ) 0) :
    IsTypeIISaddle reluLoss μ (ContinuousLinearMap.id ℝ (SingleNeuronParams d)) 0 := by
  rw [isTypeIISaddle_id_iff]
  refine ⟨fun xy ↦ ?_, hnot_min⟩
  have hprod := reluProd_hasFDerivAt_zero (d := d) xy.1
  have hout : HasDerivAt (fun z : ℝ ↦ (z - xy.2) ^ 2)
      (2 * (0 - xy.2) ^ (2 - 1) * (1 - 0)) 0 :=
    (HasDerivAt.sub (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) xy.2)).pow 2
  have h0_val : (WithLp.ofLp (0 : SingleNeuronParams d)).1 *
      max 0 ⟪(WithLp.ofLp (0 : SingleNeuronParams d)).2, xy.1⟫ = 0 := by simp
  have hloss : HasFDerivAt (fun θ' : SingleNeuronParams d ↦ reluLoss θ' xy)
      (0 : SingleNeuronParams d →L[ℝ] ℝ) 0 := by
    have hcomp := HasFDerivAt.comp (0 : SingleNeuronParams d) (h0_val ▸ hout.hasFDerivAt) hprod
    simpa [reluLoss_def, Function.comp_def] using hcomp
  rw [gradient, hloss.fderiv, map_zero]

/-- **Type-I saddle gradient formula along `u` at `(0, w)` (Appendix A.1, Eqs. (477), (525))**:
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
(Appendix A.1, Eq. (537))**: whenever `0 < ⟪w, x⟫` and `y ≠ 0`, the derivative with respect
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
  have heq :
      (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) =
        (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) ∘
          fun u' : ℝ ↦ WithLp.toLp 2 (u', w) := rfl
  let toL2 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] SingleNeuronParams d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hline : HasDerivAt (fun u' : ℝ ↦ WithLp.toLp 2 (u', w))
      (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) 0 := by
    have h1 : HasDerivAt (fun u' : ℝ ↦ (u', w)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 w)
    exact toL2.hasFDerivAt.comp_hasDerivAt 0 h1
  have hdiff_at : DifferentiableAt ℝ (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
      (WithLp.toLp 2 (0, w)) := by
    let uL : SingleNeuronParams d →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    let wL : SingleNeuronParams d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
    let ipL : SingleNeuronParams d →L[ℝ] ℝ := (innerSL ℝ x).comp wL
    have hev : (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) =ᶠ[𝓝 (WithLp.toLp 2 (0, w))]
        fun θ' : SingleNeuronParams d ↦ (uL θ' * ipL θ' - y) ^ 2 := by
      have hopen : IsOpen {θ' : SingleNeuronParams d | 0 < ipL θ'} :=
        isOpen_lt continuous_const ipL.continuous
      have hmem : WithLp.toLp 2 (0, w) ∈ {θ' : SingleNeuronParams d | 0 < ipL θ'} := by
        simpa [ipL, wL, real_inner_comm] using hwx
      filter_upwards [hopen.mem_nhds hmem] with θ' hθ'
      have hpos : 0 < ⟪(WithLp.ofLp θ').2, x⟫ := by
        simpa [ipL, wL, real_inner_comm] using hθ'
      rw [reluLoss_def, max_eq_right hpos.le]
      change ((WithLp.ofLp θ').1 * ⟪(WithLp.ofLp θ').2, x⟫ - y) ^ 2 =
        ((WithLp.ofLp θ').1 * ⟪x, (WithLp.ofLp θ').2⟫ - y) ^ 2
      rw [real_inner_comm]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((uL.differentiableAt.mul ipL.differentiableAt).sub_const y).pow 2
  have hcomp := hdiff_at.hasFDerivAt.comp_hasDerivAt 0 hline
  have hderiv_eq : deriv (fun u' : ℝ ↦ reluLoss (WithLp.toLp 2 (u', w)) (x, y)) 0 =
      fderiv ℝ (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
        (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) := by
    rw [heq]
    exact hcomp.deriv
  rw [deriv_u_reluLoss_zero, max_eq_right hwx.le] at hderiv_eq
  have hinner_grad :
      ⟪gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y)) (WithLp.toLp 2 (0, w)),
        WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))⟫ =
        (WithLp.ofLp (gradient (fun θ' : SingleNeuronParams d ↦ reluLoss θ' (x, y))
          (WithLp.toLp 2 (0, w)))).1 := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [← hinner_grad, gradient, InnerProductSpace.toDual_symm_apply]
  exact hderiv_eq.symm

end SpredAndSingleNeuronReLU

/-! ### 3. Depth-One Counterexample (`README.md#formalization-notes`) and Non-Degenerate Saddle
Witnesses -/

section CounterexampleAndWitnesses

private lemma not_isLocalMin_of_curve {E : Type*} [TopologicalSpace E] [Zero E] {g : E → ℝ}
    {γ : ℝ → E} (hγ0 : γ 0 = 0) (hγ_cont : Continuous γ)
    (hlt : ∀ t : ℝ, 0 < t → t < 1 → g (γ t) < g 0) :
    ¬ IsLocalMin g 0 := by
  intro hmin
  have htend : Tendsto γ (𝓝 0) (𝓝 0) := hγ0 ▸ hγ_cont.tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 ≤ g (γ t) := htend.eventually hmin
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 ≤ g (γ t) ∧ t ∈ Set.Ioo (0 : ℝ) 1 :=
    Eventually.and (nhdsWithin_le_nhds hev) hmem
  obtain ⟨t, hle, ht0, ht1⟩ := hev'.exists
  exact not_lt_of_ge hle (hlt t ht0 ht1)

private lemma continuous_toLp_fin1 :
    Continuous (fun t : ℝ ↦ WithLp.toLp 2 (![t] : Fin 1 → ℝ)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

private lemma sq_sub_one_sq_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t * t - 1) ^ 2 < 1 := by
  have hprod0 : 0 < t * t := mul_pos ht0 ht0
  have hprod1 : t * t < 1 := by nlinarith
  nlinarith

/-- **Refutation of Theorem 4 (`version5_arxiv.tex:363`) at depth `D = 1`
(`README.md#formalization-notes`)**:
for a depth-`1` linear network `f_θ(x) = W^{(1)} x` with `dims = ![1, 1]`, `σ = id`, quadratic loss
`(z 0 - y)^2`, and Dirac sample `(1, 1)`, the sample gradient at `θ = 0` has directional derivative
`-2 ≠ 0` along `e`, so `0` is not a Type-II saddle. -/
theorem errata_deepMLP_depth_one_counterexample :
    ¬ IsTypeIISaddle
      (fun θ' xy ↦ (deepMLPEval 1 ![1, 1] id θ' xy.1 (0 : Fin 1) - xy.2) ^ 2)
      (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
      (ContinuousLinearMap.id ℝ (DeepMLPParams 1 ![1, 1])) 0 := by
  intro h
  rw [isTypeIISaddle_id_iff] at h
  have hgrad := h.1 (WithLp.toLp 2 ![1], (1 : ℝ))
  have hfderiv0 :
      fderiv ℝ (fun θ' : DeepMLPParams 1 ![1, 1] ↦
        (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) 0 = 0 := by
    have hsymm :
        (InnerProductSpace.toDual ℝ (DeepMLPParams 1 ![1, 1])).symm
          (fderiv ℝ (fun θ' : DeepMLPParams 1 ![1, 1] ↦
            (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) 0) =
          0 :=
      hgrad
    exact (LinearIsometryEquiv.map_eq_zero_iff _).mp hsymm
  let w00 : DeepMLPParams 1 ![1, 1] →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      ((PiLp.proj 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))
  have heq_w :
      (fun θ' : DeepMLPParams 1 ![1, 1] ↦
        (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) =
        fun θ' : DeepMLPParams 1 ![1, 1] ↦ (w00 θ' - 1) ^ 2 := by
    ext θ'
    have hval :
        deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) = w00 θ' := by
      let hw : EuclideanSpace ℝ (Fin 1) :=
        WithLp.toLp 2 fun i : Fin 1 ↦
          ((WithLp.snd θ').ofLp ⟨0, by decide⟩).ofLp ⟨i.1, i.isLt⟩
      change ⟪hw, (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))⟫ = w00 θ'
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, one_mul, hw]
      rfl
    rw [hval]
  have hdiff :
      DifferentiableAt ℝ (fun θ' : DeepMLPParams 1 ![1, 1] ↦
        (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) 0 := by
    rw [heq_w]
    exact (w00.differentiableAt.sub_const 1).pow 2
  let e : DeepMLPParams 1 ![1, 1] :=
    WithLp.toLp 2 (0, WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![1])
  let line : ℝ →L[ℝ] DeepMLPParams 1 ![1, 1] :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hline : HasDerivAt (fun t : ℝ ↦ t • e) e 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ line t) (line 1) 0 :=
      line.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_id (0 : ℝ))
    have h1' : line 1 = e := one_smul ℝ e
    rwa [h1'] at h1
  have h0_smul : (0 : ℝ) • e = 0 := zero_smul ℝ e
  have hcomp := (h0_smul ▸ hfderiv0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
  have hline_eval :
      ((fun θ' : DeepMLPParams 1 ![1, 1] ↦
        (deepMLPEval 1 ![1, 1] id θ' (WithLp.toLp 2 ![1]) (0 : Fin 1) - (1 : ℝ)) ^ 2) ∘
        fun t : ℝ ↦ t • e) = fun t : ℝ ↦ (t - 1) ^ 2 := by
    rw [heq_w]
    ext t
    have he_w : w00 e = 1 := rfl
    simp only [Function.comp_apply, map_smul, he_w, smul_eq_mul, mul_one]
  rw [hline_eval, zero_apply] at hcomp
  have hquad : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (-2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) (1 - 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).sub (hasDerivAt_const (0 : ℝ) 1)
    have h2 := h1.pow 2
    convert h2 using 1
    ring
  have hEq : (-2 : ℝ) = 0 := hquad.unique hcomp
  norm_num at hEq

/-- **Non-degenerate Type-II saddle witness for a two-layer network (`m = 1, d = 1`)**:
at `θ = 0`, the origin is a Type-II saddle of the expected quadratic loss under the Dirac
measure at `(1, 1)`. -/
theorem exists_twoLayerNet_zero_isTypeIISaddle :
    IsTypeIISaddle
      (fun θ' xy ↦ (twoLayerNetEval (m := 1) (d := 1) id θ' xy.1 - xy.2) ^ 2)
      (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
      (ContinuousLinearMap.id ℝ (TwoLayerParams 1 1)) 0 := by
  refine twoLayerNet_zero_isTypeIISaddle (lossFn := fun z y : ℝ ↦ (z - y) ^ 2)
    (by simp) differentiableAt_id
    (fun y ↦ (differentiableAt_id.sub_const y).pow 2) _ _ ?_
  let γ : ℝ → TwoLayerParams 1 1 :=
    fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 ![t], WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![t])
  have hγ0 : γ 0 = 0 := by
    apply WithLp.ofLp_injective
    ext <;> simp [γ, Fin.eq_zero]
  have hγ_cont : Continuous γ := by
    have hc2 : Continuous
        (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (![t] : Fin 1 → ℝ))) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 →
        EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun _ ↦ continuous_toLp_fin1)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.continuous.comp
      (continuous_toLp_fin1.prodMk hc2)
  refine not_isLocalMin_of_curve hγ0 hγ_cont fun t ht0 ht1 ↦ ?_
  simp only [integral_dirac, twoLayerNetEval_def, PiLp.inner_apply, γ]
  simpa using sq_sub_one_sq_lt_one ht0 ht1

/-- **Non-degenerate Type-II saddle witness for a depth-`2` MLP (`dims = ![1, 1, 1]`)**:
at `θ = 0`, the origin is a Type-II saddle of the expected quadratic loss under the Dirac
measure at `(1, 1)`. -/
theorem exists_deepMLP_zero_isTypeIISaddle :
    IsTypeIISaddle
      (fun θ' xy ↦ (deepMLPEval 2 ![1, 1, 1] id θ' xy.1 (0 : Fin 1) - xy.2) ^ 2)
      (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
      (ContinuousLinearMap.id ℝ (DeepMLPParams 2 ![1, 1, 1])) 0 := by
  refine deepMLP_zero_isTypeIISaddle
    (lossFn := fun (z : EuclideanSpace ℝ (Fin 1)) (y : ℝ) ↦ (z (0 : Fin 1) - y) ^ 2)
    (by norm_num) ![1, 1, 1] (by simp) differentiableAt_id
    (fun y ↦ by
      change DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) z - y) ^ 2)
        0
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.sub_const y).pow 2)
    _ _ ?_
  let γ : ℝ → DeepMLPParams 2 ![1, 1, 1] :=
    fun t ↦ WithLp.toLp 2
      (WithLp.toLp 2 (fun l : Fin (2 - 1) ↦
         match l with
         | ⟨0, _⟩ => WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![t]), 0)),
       WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![t]))
  have hγ0 : γ 0 = 0 := by
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · ext ⟨l, hl⟩
      interval_cases l
      apply WithLp.ofLp_injective
      refine Prod.ext ?_ ?_
      · ext i j
        fin_cases i; fin_cases j; simp [γ]; rfl
      · ext i
        fin_cases i; simp [γ]
    · ext i j
      fin_cases i; fin_cases j; simp [γ]; rfl
  have hγ_cont : Continuous γ := by
    have hc1 : Continuous
        (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (![t] : Fin 1 → ℝ))) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 →
        EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun _ ↦ continuous_toLp_fin1)
    have hhid : Continuous (fun t : ℝ ↦ (WithLp.ofLp (γ t)).1) := by
      refine (WithLp.linearEquiv 2 ℝ _).symm.toContinuousLinearMap.continuous.comp
        (continuous_pi fun l : Fin (2 - 1) ↦ ?_)
      match l with
      | ⟨0, _⟩ =>
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.continuous.comp
          (hc1.prodMk continuous_const)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.continuous.comp
      (hhid.prodMk hc1)
  refine not_isLocalMin_of_curve hγ0 hγ_cont fun t ht0 ht1 ↦ ?_
  change (∫ xy : EuclideanSpace ℝ (Fin 1) × ℝ,
      (deepMLPEval 2 ![1, 1, 1] id (γ t) xy.1 (0 : Fin 1) - xy.2) ^ 2
      ∂Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))) <
    ∫ xy : EuclideanSpace ℝ (Fin 1) × ℝ,
      (deepMLPEval 2 ![1, 1, 1] id 0 xy.1 (0 : Fin 1) - xy.2) ^ 2
      ∂Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ))
  simp only [integral_dirac]
  change
    ((deepMLPEval 2 ![1, 1, 1] id (γ t) (WithLp.toLp 2 ![1])).ofLp ⟨0, by decide⟩ - 1) ^ 2 <
    ((deepMLPEval 2 ![1, 1, 1] id 0 (WithLp.toLp 2 ![1])).ofLp ⟨0, by decide⟩ - 1) ^ 2
  rw [deepMLPEval_def, deepMLPEval_def]
  simp only [hiddenForward]
  change
    (⟪(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 fun _ : Fin 1 ↦
        id (⟪(WithLp.toLp 2 ![t] : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![1]⟫ + 0)⟫ - 1) ^ 2 <
    (⟪(0 : EuclideanSpace ℝ (Fin 1)),
      WithLp.toLp 2 fun _ : Fin 1 ↦
        id (⟪(0 : EuclideanSpace ℝ (Fin 1)), WithLp.toLp 2 ![1]⟫ + 0)⟫ - 1) ^ 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, add_zero, id_eq]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, PiLp.zero_apply, one_mul, mul_zero, zero_sub, even_two,
    Even.neg_pow, one_pow]
  exact sq_sub_one_sq_lt_one ht0 ht1

/-- **Non-degenerate Type-II saddle witness for `spredLoss` (`d = 1`)**:
at `(0, 0)`, the origin is a Type-II saddle of the expected `spred` loss under the Dirac
measure at `(1, 1)`. -/
theorem exists_spredLoss_zero_isTypeIISaddle :
    IsTypeIISaddle (spredLoss (d := 1))
      (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
      (ContinuousLinearMap.id ℝ (SpredParams 1)) 0 := by
  refine spredLoss_zero_isTypeIISaddle _ ?_
  let γ : ℝ → SpredParams 1 := fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 ![t], WithLp.toLp 2 ![t])
  have hγ0 : γ 0 = 0 := by
    apply WithLp.ofLp_injective
    ext <;> simp [γ, Fin.eq_zero]
  have hγ_cont : Continuous γ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.continuous.comp
      (continuous_toLp_fin1.prodMk continuous_toLp_fin1)
  refine not_isLocalMin_of_curve hγ0 hγ_cont fun t ht0 ht1 ↦ ?_
  simp only [integral_dirac, spredLoss_def, γ]
  simpa using sq_sub_one_sq_lt_one ht0 ht1

/-- **Non-degenerate Type-II saddle witness for a single ReLU neuron (`d = 1`)**:
at `(0, 0)`, the origin is a Type-II saddle of the expected ReLU quadratic loss under the Dirac
measure at `(1, 1)`. -/
theorem exists_singleNeuronReLU_zero_isTypeIISaddle :
    IsTypeIISaddle (reluLoss (d := 1))
      (Measure.dirac (WithLp.toLp 2 ![1], (1 : ℝ)))
      (ContinuousLinearMap.id ℝ (SingleNeuronParams 1)) 0 := by
  refine singleNeuronReLU_zero_isTypeIISaddle _ ?_
  let γ : ℝ → SingleNeuronParams 1 := fun t ↦ WithLp.toLp 2 (t, WithLp.toLp 2 ![t])
  have hγ0 : γ 0 = 0 := by
    apply WithLp.ofLp_injective
    ext <;> simp [γ, Fin.eq_zero]
  have hγ_cont : Continuous γ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.continuous.comp
      (continuous_id.prodMk continuous_toLp_fin1)
  refine not_isLocalMin_of_curve hγ0 hγ_cont fun t ht0 ht1 ↦ ?_
  simp only [integral_dirac, reluLoss_def, PiLp.inner_apply, γ]
  have hmax : max (0 : ℝ) t = t := max_eq_right ht0.le
  simpa [hmax] using sq_sub_one_sq_lt_one ht0 ht1

end CounterexampleAndWitnesses

end Papers.arxiv_2303_13093
