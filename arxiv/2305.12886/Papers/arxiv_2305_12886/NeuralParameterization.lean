module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionis Totsila, Konstantinos
   Chatzilygeroudis, Denis Hadjivelichkov, Valerio Modugno, Ioannis Hatzilygeroudis, Dimitrios
   Kanoulas, "End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies",
   arXiv:2305.12886 (v1), https://arxiv.org/abs/2305.12886. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2305_12886.LyapunovStability
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.ContDiff

/-!
# Neural Network Softmax Weights, Skew-Symmetric Decomposition, and Cholesky Reparameterization

This module formalizes Section 4.1 (*"ANDPs via Neural Networks"*) of Totsila et al.,
*"End-to-End Stable Imitation Learning via Autonomous Neural Dynamic Policies"*
(`arXiv:2305.12886v1`), showing how unconstrained neural and matrix parameters automatically
satisfy the repaired stability preconditions of `Papers/arxiv-2305.12886/LyapunovStability.lean`:

1. **Softmax weighting layer (`softmaxWeights`, `annLogits`, `annSoftmaxWeights`)**:
   normalizing neural network outputs `Ψ(x) ∈ ℝ^N` via `Finset.softmax` produces strictly
   positive weights `w_i(x) > 0` summing to `1`, preserving continuity and `C^r` smoothness.
2. **Symmetric-plus-skew decomposition and Cholesky bijection (`skewSymmMatrix`,
   `choleskyAndpMatrix`, `expDiagLowerTriangular`, `logDiagLowerTriangular`,
   `unconstrainedAndpMatrix`)**:
   parameterizing `A_i = L_i L_iᵀ + C_i - C_iᵀ` via positive-diagonal lower-triangular
   Cholesky factors `L_i = expDiagLowerTriangular θ_i` yields `A_i + A_iᵀ = 2 L_i L_iᵀ ≻ 0` with
   unique symmetric/Cholesky factor, bijective diagonal exponentiation, joint `C^r` smoothness in
   `(θ_i, C_i)`, and surjectivity onto `{A ∈ ℝ^{d_c × d_c} | (A + Aᵀ).PosDef}`.
3. **Joint parameter-space smoothness and trajectory existence (`TwoLayerMlpParams`,
   `FullNeuralAndpParams`, `neuralAndp_exponentially_stable`, `neuralAndp_exists_trajectory`)**:
   any unconstrained `NeuralAndpParams` (including demonstration terminal-mean attractors
   `demoMeanAttractor` and full parameter-state tuples `(cholParams, skewParams, weightParams,
   attractor, x)`) induces a jointly `C^r` (and `C^∞` / differentiable for `Real.tanh`) ANDP
   velocity field admitting global forward trajectories and global exponential/asymptotic
   stability.

## Main declarations

* `Papers.«arxiv-2305.12886».softmaxWeights`, `Papers.«arxiv-2305.12886».softmaxWeights_pos`,
  `Papers.«arxiv-2305.12886».sum_softmaxWeights`,
  `Papers.«arxiv-2305.12886».isSimplexWeightOn_softmaxWeights`,
  `Papers.«arxiv-2305.12886».continuous_softmaxWeights`,
  `Papers.«arxiv-2305.12886».contDiff_softmaxWeights`,
  `Papers.«arxiv-2305.12886».annLogits`, `Papers.«arxiv-2305.12886».contDiff_annLogits`,
  `Papers.«arxiv-2305.12886».annSoftmaxWeights`,
  `Papers.«arxiv-2305.12886».continuous_annSoftmaxWeights`,
  `Papers.«arxiv-2305.12886».contDiff_annSoftmaxWeights`.
* `Papers.«arxiv-2305.12886».skewSymmMatrix`,
  `Papers.«arxiv-2305.12886».skewSymmMatrix_add_transpose`,
  `Papers.«arxiv-2305.12886».skewSymmMatrix_symmPart_unique`,
  `Papers.«arxiv-2305.12886».posDef_skewSymmMatrix_add_transpose`,
  `Papers.«arxiv-2305.12886».dotProduct_mulVec_skewSymmMatrix`,
  `Papers.«arxiv-2305.12886».exists_skewSymmMatrix_of_posDef_add_transpose`.
* `Papers.«arxiv-2305.12886».choleskyAndpMatrix`,
  `Papers.«arxiv-2305.12886».choleskyAndpMatrix_factor_unique`,
  `Papers.«arxiv-2305.12886».posDef_choleskyAndpMatrix_add_transpose`,
  `Papers.«arxiv-2305.12886».exists_choleskyAndpMatrix_of_posDef_add_transpose`,
  `Papers.«arxiv-2305.12886».expDiagLowerCoordinates`,
  `Papers.«arxiv-2305.12886».expDiagLowerTriangular`,
  `Papers.«arxiv-2305.12886».logDiagLowerTriangular`,
  `Papers.«arxiv-2305.12886».expDiagLowerTriangular_bijective`,
  `Papers.«arxiv-2305.12886».unconstrainedAndpMatrix`,
  `Papers.«arxiv-2305.12886».posDef_unconstrainedAndpMatrix_add_transpose`,
  `Papers.«arxiv-2305.12886».exists_unconstrainedAndpMatrix_of_posDef_add_transpose`,
  `Papers.«arxiv-2305.12886».contDiff_unconstrainedAndpMatrix`.
* `Papers.«arxiv-2305.12886».demoMeanAttractor`,
  `Papers.«arxiv-2305.12886».demoMeanAttractor_eq_of_terminal_eq`,
  `Papers.«arxiv-2305.12886».NeuralAndpParams`,
  `Papers.«arxiv-2305.12886».TwoLayerMlpParams`,
  `Papers.«arxiv-2305.12886».contDiff_twoLayerMlpParams_eval`,
  `Papers.«arxiv-2305.12886».FullNeuralAndpParams`,
  `Papers.«arxiv-2305.12886».contDiff_fullNeuralAndp_field`,
  `Papers.«arxiv-2305.12886».neuralAndp_exponentially_stable`,
  `Papers.«arxiv-2305.12886».neuralAndp_ofDemos_asymptotically_stable`,
  `Papers.«arxiv-2305.12886».neuralAndp_exists_trajectory`,
  `Papers.«arxiv-2305.12886».ann_neuralAndp_exists_trajectory`.

## Source correspondence

* Section 4.1 (`ANDPs via Neural Networks`, lines 214–230 of `main.tex`): all declarations in
  this module.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_12886

open Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-! ### 1. Softmax Weight Normalization and Neural Network Weight Layer -/

section SoftmaxLayer

/-- Softmax weighting functions `w_i(x) = exp(logits x i) / ∑_j exp(logits x j)` generated from
state-dependent logits `logits : StateSplit d_c d_nc → Fin N → ℝ`. -/
noncomputable def softmaxWeights {N d_c d_nc : ℕ}
    (logits : StateSplit d_c d_nc → Fin N → ℝ) (i : Fin N) (x : StateSplit d_c d_nc) : ℝ :=
  (Finset.univ : Finset (Fin N)).softmax (logits x) i

lemma softmaxWeights_def {N d_c d_nc : ℕ}
    (logits : StateSplit d_c d_nc → Fin N → ℝ) (i : Fin N) (x : StateSplit d_c d_nc) :
    softmaxWeights logits i x = Real.exp (logits x i) / ∑ j : Fin N, Real.exp (logits x j) :=
  Finset.softmax_apply Finset.univ (logits x) i

/-- Every softmax weight is strictly positive when `0 < N`. -/
theorem softmaxWeights_pos {N d_c d_nc : ℕ} (hN : 0 < N)
    (logits : StateSplit d_c d_nc → Fin N → ℝ) (i : Fin N) (x : StateSplit d_c d_nc) :
    0 < softmaxWeights logits i x :=
  Finset.softmax_pos ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (logits x) i

/-- Softmax weights sum to `1` across `i : Fin N` when `0 < N`. -/
theorem sum_softmaxWeights {N d_c d_nc : ℕ} (hN : 0 < N)
    (logits : StateSplit d_c d_nc → Fin N → ℝ) (x : StateSplit d_c d_nc) :
    ∑ i : Fin N, softmaxWeights logits i x = 1 :=
  Finset.sum_softmax ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (logits x)

/-- Softmax weights form a probability simplex weight vector at every state `x` when `0 < N`. -/
theorem isSimplexWeightOn_softmaxWeights {N d_c d_nc : ℕ} (hN : 0 < N)
    (logits : StateSplit d_c d_nc → Fin N → ℝ) (x : StateSplit d_c d_nc) :
    Finset.univ.IsSimplexWeightOn (fun i ↦ softmaxWeights logits i x) :=
  Finset.isSimplexWeightOn_softmax ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (logits x)

private lemma continuous_sum_exp {N d_c d_nc : ℕ}
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (hlog : ∀ j : Fin N, Continuous (fun x ↦ logits x j)) :
    Continuous (fun x ↦ ∑ j : Fin N, Real.exp (logits x j)) := by
  classical
  have hsum : ∀ s : Finset (Fin N),
      Continuous (fun x ↦ ∑ j ∈ s, Real.exp (logits x j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (Real.continuous_exp.comp (hlog a)).add ih
  exact hsum Finset.univ

/-- Continuity of `softmaxWeights logits i` whenever all coordinate logits are continuous. -/
theorem continuous_softmaxWeights {N d_c d_nc : ℕ}
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (hlog : ∀ j : Fin N, Continuous (fun x ↦ logits x j)) (i : Fin N) :
    Continuous (softmaxWeights logits i) := by
  have hnum : Continuous (fun x ↦ Real.exp (logits x i)) := Real.continuous_exp.comp (hlog i)
  have hden : Continuous (fun x ↦ ∑ j : Fin N, Real.exp (logits x j)) :=
    continuous_sum_exp logits hlog
  have hne : ∀ x : StateSplit d_c d_nc, ∑ j : Fin N, Real.exp (logits x j) ≠ 0 := fun x ↦
    (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ (logits x)).ne'
  have hfun : softmaxWeights logits i =
      fun x ↦ Real.exp (logits x i) / ∑ j : Fin N, Real.exp (logits x j) :=
    funext fun x ↦ softmaxWeights_def logits i x
  rw [hfun]
  exact hnum.div hden hne

private lemma contDiff_softmax_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {r : WithTop ℕ∞} (f : E → Fin N → ℝ)
    (hf : ∀ j : Fin N, ContDiff ℝ r (fun x ↦ f x j)) (i : Fin N) :
    ContDiff ℝ r (fun x ↦ (Finset.univ : Finset (Fin N)).softmax (f x) i) := by
  have hnum : ContDiff ℝ r (fun x ↦ Real.exp (f x i)) := (hf i).exp
  have hden : ContDiff ℝ r (fun x ↦ ∑ j : Fin N, Real.exp (f x j)) :=
    ContDiff.sum fun j _ ↦ (hf j).exp
  have hne : ∀ x : E, ∑ j : Fin N, Real.exp (f x j) ≠ 0 := fun x ↦
    (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ (f x)).ne'
  have hfun : (fun x ↦ (Finset.univ : Finset (Fin N)).softmax (f x) i) =
      fun x ↦ Real.exp (f x i) / ∑ j : Fin N, Real.exp (f x j) :=
    funext fun x ↦ Finset.softmax_apply Finset.univ (f x) i
  rw [hfun]
  exact hnum.div hden hne

/-- `C^r` smoothness of `softmaxWeights logits i` whenever all coordinate logits are `C^r`. -/
theorem contDiff_softmaxWeights {N d_c d_nc : ℕ} {r : WithTop ℕ∞}
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (hlog : ∀ j : Fin N, ContDiff ℝ r (fun x ↦ logits x j)) (i : Fin N) :
    ContDiff ℝ r (softmaxWeights logits i) :=
  contDiff_softmax_comp logits hlog i

/-- Logit vector `Ψ(x) ∈ ℝ^N` computed by a feedforward artificial neural network
`net : NeuralNetwork.ANN` with scalar activation `act : ℝ → ℝ` on the stacked state
`stateSplitEquiv d_c d_nc x`. -/
noncomputable def annLogits {N d_c d_nc : ℕ} (net : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N)
    (x : StateSplit d_c d_nc) : Fin N → ℝ :=
  net.realizeAt act hin hout (stateSplitEquiv d_c d_nc x).ofLp

/-- Softmax weighting functions produced by applying a softmax output layer to a feedforward
neural network `net : NeuralNetwork.ANN`. -/
noncomputable def annSoftmaxWeights {N d_c d_nc : ℕ} (net : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N) :
    Fin N → StateSplit d_c d_nc → ℝ :=
  softmaxWeights (annLogits net act hin hout)

/-- Continuity of `annSoftmaxWeights` whenever the scalar activation `act` is continuous. -/
theorem continuous_annSoftmaxWeights {N d_c d_nc : ℕ} (net : NeuralNetwork.ANN)
    {act : ℝ → ℝ} (hact : Continuous act)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N) (i : Fin N) :
    Continuous (annSoftmaxWeights net act hin hout i) := by
  refine continuous_softmaxWeights (annLogits net act hin hout) (fun j ↦ ?_) i
  have hreal : Continuous (net.realizeAt act hin hout) :=
    net.continuous_realizeAt hact hin hout
  have hcomp : Continuous (fun x : StateSplit d_c d_nc ↦
      net.realizeAt act hin hout (stateSplitEquiv d_c d_nc x).ofLp) :=
    hreal.comp ((PiLp.continuous_ofLp 2 _).comp (continuous_stateSplitEquiv d_c d_nc))
  exact (continuous_apply j).comp hcomp

/-- `C^r` smoothness of each coordinate of `annLogits net act hin hout` whenever `act` is `C^r`.
-/
theorem contDiff_annLogits {N d_c d_nc : ℕ} (net : NeuralNetwork.ANN)
    {r : WithTop ℕ∞} {act : ℝ → ℝ} (hact : ContDiff ℝ r act)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N) (j : Fin N) :
    ContDiff ℝ r (fun x ↦ annLogits net act hin hout x j) := by
  have hreal : ContDiff ℝ r (net.realizeAt act hin hout) :=
    net.contDiff_realizeAt hact hin hout
  have hsplit : ContDiff ℝ r (stateSplitEquiv d_c d_nc) :=
    ((stateSplitEquiv d_c d_nc).toLinearMap.toContinuousLinearMap).contDiff
  have hcomp : ContDiff ℝ r (fun x : StateSplit d_c d_nc ↦
      net.realizeAt act hin hout (stateSplitEquiv d_c d_nc x).ofLp) :=
    hreal.comp ((PiLp.contDiff_ofLp (p := 2)).comp hsplit)
  exact (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).comp hcomp

/-- `C^r` smoothness of `annSoftmaxWeights` whenever the scalar activation `act` is `C^r`. -/
theorem contDiff_annSoftmaxWeights {N d_c d_nc : ℕ} (net : NeuralNetwork.ANN)
    {r : WithTop ℕ∞} {act : ℝ → ℝ} (hact : ContDiff ℝ r act)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N) (i : Fin N) :
    ContDiff ℝ r (annSoftmaxWeights net act hin hout i) :=
  contDiff_softmaxWeights (annLogits net act hin hout) (contDiff_annLogits net hact hin hout) i

end SoftmaxLayer

/-! ### 2. Symmetric-Plus-Skew Decomposition and Cholesky Reparameterization -/

section MatrixReparameterization

private lemma posDef_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  have hHerm : (c • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.1.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hc (hM.dotProduct_mulVec_pos hx)

/-- Symmetric-plus-skew matrix parameterization `A = B + C - Cᵀ`. When `B` is symmetric
positive definite and `C` is arbitrary, `A + Aᵀ = 2 • B` is positive definite. -/
def skewSymmMatrix {d_c : ℕ} (B C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    Matrix (Fin d_c) (Fin d_c) ℝ :=
  B + C - Cᵀ

lemma skewSymmMatrix_def {d_c : ℕ} (B C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    skewSymmMatrix B C = B + C - Cᵀ := rfl

/-- Exact symmetric-part cancellation identity `(B + C - Cᵀ) + (B + C - Cᵀ)ᵀ = 2 • B` whenever
`B` is symmetric (`B.IsSymm`). -/
@[simp, grind =]
theorem skewSymmMatrix_add_transpose {d_c : ℕ} {B : Matrix (Fin d_c) (Fin d_c) ℝ}
    (hB : B.IsSymm) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    skewSymmMatrix B C + (skewSymmMatrix B C)ᵀ = (2 : ℝ) • B := by
  rw [skewSymmMatrix_def, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_transpose, hB.eq]
  ext i j
  simp [two_mul]
  ring

/-- Recovering the symmetric component `B` from `A = B + C - Cᵀ` via `(1/2) • (A + Aᵀ) = B`
whenever `B.IsSymm`. -/
theorem symmPart_skewSymmMatrix {d_c : ℕ} {B : Matrix (Fin d_c) (Fin d_c) ℝ}
    (hB : B.IsSymm) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    (1 / 2 : ℝ) • (skewSymmMatrix B C + (skewSymmMatrix B C)ᵀ) = B := by
  rw [skewSymmMatrix_add_transpose hB C, smul_smul]
  norm_num

/-- Uniqueness of the symmetric component in `skewSymmMatrix B C`: if `B₁` and `B₂` are symmetric
and `skewSymmMatrix B₁ C₁ = skewSymmMatrix B₂ C₂`, then `B₁ = B₂`. -/
theorem skewSymmMatrix_symmPart_unique {d_c : ℕ} {B₁ B₂ : Matrix (Fin d_c) (Fin d_c) ℝ}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) (C₁ C₂ : Matrix (Fin d_c) (Fin d_c) ℝ)
    (h : skewSymmMatrix B₁ C₁ = skewSymmMatrix B₂ C₂) :
    B₁ = B₂ := by
  have h2 : (2 : ℝ) • B₁ = (2 : ℝ) • B₂ := by
    rw [← skewSymmMatrix_add_transpose hB₁ C₁, ← skewSymmMatrix_add_transpose hB₂ C₂, h]
  ext i j
  have hij := congr_fun (congr_fun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  linarith

/-- If `B` is positive definite (`B.PosDef`), then `skewSymmMatrix B C` has positive-definite
symmetric part `(skewSymmMatrix B C + (skewSymmMatrix B C)ᵀ).PosDef` for every `C`. -/
theorem posDef_skewSymmMatrix_add_transpose {d_c : ℕ} {B : Matrix (Fin d_c) (Fin d_c) ℝ}
    (hB : B.PosDef) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    (skewSymmMatrix B C + (skewSymmMatrix B C)ᵀ).PosDef := by
  rw [skewSymmMatrix_add_transpose hB.1.isSymm C]
  exact posDef_smul_real hB zero_lt_two

/-- The skew-symmetric component `C - Cᵀ` is energy-neutral: `v ⬝ᵥ (skewSymmMatrix B C *ᵥ v) =
v ⬝ᵥ (B *ᵥ v)` for all vectors `v`. -/
theorem dotProduct_mulVec_skewSymmMatrix {d_c : ℕ}
    (B C : Matrix (Fin d_c) (Fin d_c) ℝ) (v : Fin d_c → ℝ) :
    v ⬝ᵥ (skewSymmMatrix B C *ᵥ v) = v ⬝ᵥ (B *ᵥ v) := by
  have hskew : v ⬝ᵥ (Cᵀ *ᵥ v) = v ⬝ᵥ (C *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [skewSymmMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
    dotProduct_add, hskew, add_sub_cancel_right]

/-- Completeness of the symmetric-plus-skew parameterization: every matrix `A` with `(A +
Aᵀ).PosDef` can be written as `skewSymmMatrix B C` with `B = (1/2) • (A + Aᵀ)` positive definite
and `C = (1/2) • A`. -/
theorem exists_skewSymmMatrix_of_posDef_add_transpose {d_c : ℕ}
    {A : Matrix (Fin d_c) (Fin d_c) ℝ} (hA : (A + Aᵀ).PosDef) :
    ∃ B C : Matrix (Fin d_c) (Fin d_c) ℝ, B.PosDef ∧ skewSymmMatrix B C = A := by
  refine ⟨(1 / 2 : ℝ) • (A + Aᵀ), (1 / 2 : ℝ) • A, posDef_smul_real hA (by norm_num), ?_⟩
  ext i j
  simp [skewSymmMatrix_def]
  ring

/-- Cholesky-backed ANDP matrix parameterization `A = L * Lᵀ + C - Cᵀ`, combining a
positive-diagonal lower-triangular factor `L : TauCeti.PosDiagLowerTriangular d_c` with an
unconstrained matrix `C : Matrix (Fin d_c) (Fin d_c) ℝ`. -/
def choleskyAndpMatrix {d_c : ℕ} (L : TauCeti.PosDiagLowerTriangular d_c)
    (C : Matrix (Fin d_c) (Fin d_c) ℝ) : Matrix (Fin d_c) (Fin d_c) ℝ :=
  L.1 * L.1ᵀ + C - Cᵀ

lemma choleskyAndpMatrix_def {d_c : ℕ} (L : TauCeti.PosDiagLowerTriangular d_c)
    (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    choleskyAndpMatrix L C = L.1 * L.1ᵀ + C - Cᵀ := rfl

lemma choleskyAndpMatrix_eq_skewSymmMatrix {d_c : ℕ} (L : TauCeti.PosDiagLowerTriangular d_c)
    (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    choleskyAndpMatrix L C = skewSymmMatrix (TauCeti.choleskyReconstruction L).1 C := by
  rw [choleskyAndpMatrix, skewSymmMatrix, TauCeti.choleskyReconstruction_coe]

/-- Uniqueness of the positive-diagonal lower-triangular Cholesky factor `L` in
`choleskyAndpMatrix L C = L * Lᵀ + C - Cᵀ`. -/
theorem choleskyAndpMatrix_factor_unique {d_c : ℕ}
    (L₁ L₂ : TauCeti.PosDiagLowerTriangular d_c) (C₁ C₂ : Matrix (Fin d_c) (Fin d_c) ℝ)
    (h : choleskyAndpMatrix L₁ C₁ = choleskyAndpMatrix L₂ C₂) :
    L₁ = L₂ := by
  rw [choleskyAndpMatrix_eq_skewSymmMatrix, choleskyAndpMatrix_eq_skewSymmMatrix] at h
  have hB := skewSymmMatrix_symmPart_unique
    (TauCeti.choleskyReconstruction L₁).2.1.isSymm
    (TauCeti.choleskyReconstruction L₂).2.1.isSymm C₁ C₂ h
  rw [TauCeti.choleskyReconstruction_coe] at hB
  exact (TauCeti.eq_cholesky_of_mul_transpose_self_eq
    (TauCeti.choleskyReconstruction L₂) L₁ hB).trans
    (TauCeti.cholesky_choleskyReconstruction L₂)

/-- Every matrix constructed via `choleskyAndpMatrix L C` has positive-definite symmetric part.
-/
theorem posDef_choleskyAndpMatrix_add_transpose {d_c : ℕ}
    (L : TauCeti.PosDiagLowerTriangular d_c) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    (choleskyAndpMatrix L C + (choleskyAndpMatrix L C)ᵀ).PosDef := by
  rw [choleskyAndpMatrix_eq_skewSymmMatrix]
  exact posDef_skewSymmMatrix_add_transpose (TauCeti.choleskyReconstruction L).2 C

/-- Surjectivity of `choleskyAndpMatrix`: every matrix `A` satisfying `(A + Aᵀ).PosDef` arises
from a Cholesky factor `L : TauCeti.PosDiagLowerTriangular d_c` and matrix `C`. -/
theorem exists_choleskyAndpMatrix_of_posDef_add_transpose {d_c : ℕ}
    {A : Matrix (Fin d_c) (Fin d_c) ℝ} (hA : (A + Aᵀ).PosDef) :
    ∃ (L : TauCeti.PosDiagLowerTriangular d_c) (C : Matrix (Fin d_c) (Fin d_c) ℝ),
      choleskyAndpMatrix L C = A := by
  have hB : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef := posDef_smul_real hA (by norm_num)
  let Bmat : TauCeti.PosDefMatrix d_c :=
    ⟨⟨(1 / 2 : ℝ) • (A + Aᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp hB.1⟩, hB⟩
  refine ⟨TauCeti.cholesky Bmat, (1 / 2 : ℝ) • A, ?_⟩
  rw [choleskyAndpMatrix, TauCeti.cholesky_mul_transpose Bmat]
  ext i j
  simp [Bmat]
  ring

/-- Exponentiating diagonal coordinates turns an unconstrained coordinate vector
`θ : TauCeti.lowerTriangle d_c → ℝ` into positive-diagonal lower-triangular coordinates. -/
noncomputable def expDiagLowerCoordinates {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) (ij : TauCeti.lowerTriangle d_c) : ℝ :=
  if ij.1.1 = ij.1.2 then Real.exp (θ ij) else θ ij

lemma expDiagLowerCoordinates_def {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) (ij : TauCeti.lowerTriangle d_c) :
    expDiagLowerCoordinates θ ij = if ij.1.1 = ij.1.2 then Real.exp (θ ij) else θ ij := rfl

/-- Unconstrained Euclidean parameterization of `TauCeti.PosDiagLowerTriangular d_c` via
diagonal exponentiation. -/
noncomputable def expDiagLowerTriangular {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) : TauCeti.PosDiagLowerTriangular d_c :=
  ⟨TauCeti.lowerTriangleMatrix d_c (expDiagLowerCoordinates θ),
    TauCeti.isLowerTriangular_lowerTriangleMatrix _,
    fun i ↦ by simp [expDiagLowerCoordinates, Real.exp_pos]⟩

@[simp, grind =]
lemma expDiagLowerTriangular_coe {d_c : ℕ} (θ : TauCeti.lowerTriangle d_c → ℝ) :
    (expDiagLowerTriangular θ).1 = TauCeti.lowerTriangleMatrix d_c (expDiagLowerCoordinates θ) :=
  rfl

/-- Inverse of `expDiagLowerTriangular` on `TauCeti.PosDiagLowerTriangular d_c`, taking the
natural logarithm of the strictly positive diagonal entries and keeping strictly lower entries
unchanged. -/
noncomputable def logDiagLowerTriangular {d_c : ℕ}
    (L : TauCeti.PosDiagLowerTriangular d_c) (ij : TauCeti.lowerTriangle d_c) : ℝ :=
  if ij.1.1 = ij.1.2 then Real.log (L.1 ij.1.1 ij.1.2) else L.1 ij.1.1 ij.1.2

lemma logDiagLowerTriangular_def {d_c : ℕ}
    (L : TauCeti.PosDiagLowerTriangular d_c) (ij : TauCeti.lowerTriangle d_c) :
    logDiagLowerTriangular L ij =
      if ij.1.1 = ij.1.2 then Real.log (L.1 ij.1.1 ij.1.2) else L.1 ij.1.1 ij.1.2 := rfl

/-- Exponentiating the logarithmic lower-triangular coordinates of `L` recovers `L`. -/
@[simp]
theorem expDiagLowerTriangular_logDiagLowerTriangular {d_c : ℕ}
    (L : TauCeti.PosDiagLowerTriangular d_c) :
    expDiagLowerTriangular (logDiagLowerTriangular L) = L := by
  apply Subtype.ext
  have hcoord : expDiagLowerCoordinates (logDiagLowerTriangular L) =
      fun ij : TauCeti.lowerTriangle d_c ↦ L.1 ij.1.1 ij.1.2 := by
    ext ij
    dsimp only [expDiagLowerCoordinates, logDiagLowerTriangular]
    split_ifs with h
    · have hij : ij.1.1 = ij.1.2 := h
      rw [hij, Real.exp_log (L.2.2 ij.1.2)]
    · rfl
  change TauCeti.lowerTriangleMatrix d_c (expDiagLowerCoordinates (logDiagLowerTriangular L)) = L.1
  rw [hcoord, TauCeti.lowerTriangleMatrix_entries L.2.1]

/-- Taking logarithmic lower-triangular coordinates after diagonal exponentiation recovers `θ`. -/
@[simp]
theorem logDiagLowerTriangular_expDiagLowerTriangular {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) :
    logDiagLowerTriangular (expDiagLowerTriangular θ) = θ := by
  ext ij
  dsimp only [logDiagLowerTriangular, expDiagLowerTriangular]
  rw [TauCeti.lowerTriangleMatrix_apply_of_le _ ij.2]
  dsimp only [expDiagLowerCoordinates]
  by_cases h : ij.1.1 = ij.1.2
  · rw [ite_eq_left h, ite_eq_left h, Real.log_exp]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Diagonal exponentiation `expDiagLowerTriangular` is a bijection between unconstrained
lower-triangular coordinates `TauCeti.lowerTriangle d_c → ℝ` and
`TauCeti.PosDiagLowerTriangular d_c`. -/
theorem expDiagLowerTriangular_bijective (d_c : ℕ) :
    Function.Bijective (expDiagLowerTriangular (d_c := d_c)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨logDiagLowerTriangular,
      logDiagLowerTriangular_expDiagLowerTriangular,
      expDiagLowerTriangular_logDiagLowerTriangular⟩

/-- Fully unconstrained Euclidean parameterization of ANDP elementary matrices
`A(θ, C) = L(θ) * L(θ)ᵀ + C - Cᵀ` from `θ : TauCeti.lowerTriangle d_c → ℝ` and
`C : Matrix (Fin d_c) (Fin d_c) ℝ`. -/
noncomputable def unconstrainedAndpMatrix {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    Matrix (Fin d_c) (Fin d_c) ℝ :=
  choleskyAndpMatrix (expDiagLowerTriangular θ) C

lemma unconstrainedAndpMatrix_def {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    unconstrainedAndpMatrix θ C = choleskyAndpMatrix (expDiagLowerTriangular θ) C := rfl

/-- For **every** unconstrained parameter pair `(θ, C)`, the symmetric part
`unconstrainedAndpMatrix θ C + (unconstrainedAndpMatrix θ C)ᵀ` is strictly positive definite. -/
theorem posDef_unconstrainedAndpMatrix_add_transpose {d_c : ℕ}
    (θ : TauCeti.lowerTriangle d_c → ℝ) (C : Matrix (Fin d_c) (Fin d_c) ℝ) :
    (unconstrainedAndpMatrix θ C + (unconstrainedAndpMatrix θ C)ᵀ).PosDef :=
  posDef_choleskyAndpMatrix_add_transpose (expDiagLowerTriangular θ) C

/-- Surjectivity of `unconstrainedAndpMatrix`: every matrix `A` with `(A + Aᵀ).PosDef` is
realized by unconstrained Euclidean parameters `(θ, C)`. -/
theorem exists_unconstrainedAndpMatrix_of_posDef_add_transpose {d_c : ℕ}
    {A : Matrix (Fin d_c) (Fin d_c) ℝ} (hA : (A + Aᵀ).PosDef) :
    ∃ (θ : TauCeti.lowerTriangle d_c → ℝ) (C : Matrix (Fin d_c) (Fin d_c) ℝ),
      unconstrainedAndpMatrix θ C = A := by
  obtain ⟨L, C, hLC⟩ := exists_choleskyAndpMatrix_of_posDef_add_transpose hA
  exact ⟨logDiagLowerTriangular L, C, by
    rw [unconstrainedAndpMatrix, expDiagLowerTriangular_logDiagLowerTriangular, hLC]⟩

/-- Joint `C^r` smoothness of `unconstrainedAndpMatrix` in both the lower-triangular Cholesky
parameters `θ` and the skew-generating matrix `C`. -/
theorem contDiff_unconstrainedAndpMatrix {d_c : ℕ} {r : WithTop ℕ∞} :
    ContDiff ℝ r
      (fun p : (TauCeti.lowerTriangle d_c → ℝ) × Matrix (Fin d_c) (Fin d_c) ℝ ↦
        unconstrainedAndpMatrix p.1 p.2) := by
  let P := (TauCeti.lowerTriangle d_c → ℝ) × Matrix (Fin d_c) (Fin d_c) ℝ
  have hexpCoord : ContDiff ℝ r (expDiagLowerCoordinates (d_c := d_c)) := by
    refine contDiff_pi.mpr fun ij ↦ ?_
    dsimp only [expDiagLowerCoordinates]
    split_ifs with h
    · exact (contDiff_apply ℝ (fun _ : TauCeti.lowerTriangle d_c ↦ ℝ) ij).exp
    · exact contDiff_apply ℝ (fun _ : TauCeti.lowerTriangle d_c ↦ ℝ) ij
  have hL : ContDiff ℝ r (fun p : P ↦ (expDiagLowerTriangular p.1).1) :=
    (TauCeti.lowerTriangleMatrix d_c).toContinuousLinearMap.contDiff.comp
      (hexpCoord.comp contDiff_fst)
  let transposeLM : Matrix (Fin d_c) (Fin d_c) ℝ →ₗ[ℝ] Matrix (Fin d_c) (Fin d_c) ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c M ↦ by simp }
  have hLT : ContDiff ℝ r (fun p : P ↦ (expDiagLowerTriangular p.1).1ᵀ) :=
    transposeLM.toContinuousLinearMap.contDiff.comp hL
  have hLLT : ContDiff ℝ r
      (fun p : P ↦ (expDiagLowerTriangular p.1).1 * (expDiagLowerTriangular p.1).1ᵀ) :=
    hL.matrix_mul hLT
  have hC : ContDiff ℝ r (fun p : P ↦ p.2) := contDiff_snd
  have hCT : ContDiff ℝ r (fun p : P ↦ p.2ᵀ) :=
    transposeLM.toContinuousLinearMap.contDiff.comp hC
  exact (hLLT.add hC).sub hCT

end MatrixReparameterization

/-! ### 3. Demonstration-Derived Attractor and End-to-End Unconstrained Stability -/

section NeuralAndp

/-- Fixed target attractor `x_c^* = (1 / K) ∑_{k=1}^K x_{c,k}^{M-1}` computed as the empirical
mean of the terminal controllable states across `K` demonstrated trajectories of length `M`. -/
noncomputable def demoMeanAttractor {K M d_c d_nc : ℕ}
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    EuclideanSpace ℝ (Fin d_c) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, (demos k ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).1

lemma demoMeanAttractor_def {K M d_c d_nc : ℕ}
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    demoMeanAttractor demos hM =
      (K : ℝ)⁻¹ • ∑ k : Fin K, (demos k ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).1 := rfl

/-- When `0 < K` and every demonstrated trajectory ends at the same controllable state `xStar`,
`demoMeanAttractor demos hM` equals `xStar`. -/
theorem demoMeanAttractor_eq_of_terminal_eq {K M d_c d_nc : ℕ} (hK : 0 < K)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M)
    (xStar : EuclideanSpace ℝ (Fin d_c))
    (hterm : ∀ k : Fin K, (demos k ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).1 = xStar) :
    demoMeanAttractor demos hM = xStar := by
  rw [demoMeanAttractor_def]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ K xStar,
    smul_smul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [inv_mul_cancel₀ hKne, one_smul]

/-- Unconstrained parameter bundle for an Autonomous Neural Dynamic Policy:
* `cholParams`: unconstrained lower-triangular Cholesky coordinates `θ_i` (with diagonal entries
  exponentiated),
* `skewParams`: unconstrained matrices `C_i ∈ ℝ^{d_c × d_c}` generating skew parts `C_i - C_iᵀ`,
* `logits`: state-dependent weight network `Ψ : ℝ^{d_c} × ℝ^{d_nc} → ℝ^N` before softmax,
* `attractor`: target controllable state `x_c^* ∈ ℝ^{d_c}`. -/
@[ext]
structure NeuralAndpParams (N d_c d_nc : ℕ) where
  /-- Unconstrained lower-triangular Cholesky coordinates for each elementary system `i`. -/
  cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ
  /-- Unconstrained matrices generating skew-symmetric components `C_i - C_iᵀ`. -/
  skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ
  /-- Weight-network logits `Ψ(x_c, x_nc) ∈ ℝ^N` prior to softmax normalization. -/
  logits : StateSplit d_c d_nc → Fin N → ℝ
  /-- Fixed target attractor `x_c^* ∈ ℝ^{d_c}`. -/
  attractor : EuclideanSpace ℝ (Fin d_c)

/-- Construct unconstrained ANDP parameters whose target attractor is the empirical mean of the
terminal controllable states of `K` demonstrated trajectories of length `M`. -/
noncomputable def NeuralAndpParams.ofDemos {N K M d_c d_nc : ℕ}
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    NeuralAndpParams N d_c d_nc where
  cholParams := cholParams
  skewParams := skewParams
  logits := logits
  attractor := demoMeanAttractor demos hM

@[simp, grind =]
lemma NeuralAndpParams.ofDemos_cholParams {N K M d_c d_nc : ℕ}
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM).cholParams =
      cholParams := rfl

@[simp, grind =]
lemma NeuralAndpParams.ofDemos_skewParams {N K M d_c d_nc : ℕ}
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM).skewParams =
      skewParams := rfl

@[simp, grind =]
lemma NeuralAndpParams.ofDemos_logits {N K M d_c d_nc : ℕ}
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM).logits = logits := rfl

@[simp, grind =]
lemma NeuralAndpParams.ofDemos_attractor {N K M d_c d_nc : ℕ}
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M) :
    (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM).attractor =
      demoMeanAttractor demos hM := rfl

/-- Induced `AndpPolicy` obtained by assembling `A_i = L(θ_i) L(θ_i)ᵀ + C_i - C_iᵀ` and
`w_i(x) = softmax(Ψ(x))_i`. -/
noncomputable def NeuralAndpParams.toAndpPolicy {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) : AndpPolicy N d_c d_nc where
  matrices i := unconstrainedAndpMatrix (params.cholParams i) (params.skewParams i)
  weights := softmaxWeights params.logits
  attractor := params.attractor

@[simp, grind =]
lemma NeuralAndpParams.toAndpPolicy_matrices {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) (i : Fin N) :
    params.toAndpPolicy.matrices i =
      unconstrainedAndpMatrix (params.cholParams i) (params.skewParams i) := rfl

@[simp, grind =]
lemma NeuralAndpParams.toAndpPolicy_weights {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) :
    params.toAndpPolicy.weights = softmaxWeights params.logits := rfl

@[simp, grind =]
lemma NeuralAndpParams.toAndpPolicy_attractor {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) :
    params.toAndpPolicy.attractor = params.attractor := rfl

/-- Unconstrained parameter tuple `(W₁, b₁, W₂, b₂)` for a two-layer feedforward neural network
`x ↦ W₂ *ᵥ σ(W₁ *ᵥ x + b₁) + b₂` mapping `ℝ^{d_in}` through `H` hidden units to `ℝ^N`. -/
abbrev TwoLayerMlpParams (d_in H N : ℕ) : Type :=
  Matrix (Fin H) (Fin d_in) ℝ × (Fin H → ℝ) × Matrix (Fin N) (Fin H) ℝ × (Fin N → ℝ)

/-- Assemble a two-layer `NeuralNetwork.ANN` from unconstrained weight/bias parameters
`(W₁, b₁, W₂, b₂)`. -/
def TwoLayerMlpParams.toANN {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N) :
    NeuralNetwork.ANN :=
  ⟨d_in, N,
    NeuralNetwork.ANNChain.cons ⟨p.1, p.2.1⟩
      (NeuralNetwork.ANNChain.single ⟨p.2.2.1, p.2.2.2⟩)⟩

@[simp, grind =]
lemma TwoLayerMlpParams.toANN_inDim {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N) :
    p.toANN.inDim = d_in := rfl

@[simp, grind =]
lemma TwoLayerMlpParams.toANN_outDim {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N) :
    p.toANN.outDim = N := rfl

/-- Forward evaluation `x ↦ W₂ *ᵥ σ(W₁ *ᵥ x + b₁) + b₂` of a two-layer MLP parameter tuple. -/
def TwoLayerMlpParams.eval {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N)
    (act : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin N → ℝ :=
  p.toANN.realize act x

lemma TwoLayerMlpParams.eval_def {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N)
    (act : ℝ → ℝ) (x : Fin d_in → ℝ) :
    p.eval act x = p.toANN.realize act x := rfl

/-- Coordinatewise expansion of `TwoLayerMlpParams.eval` as an explicit finite sum over hidden
units and input coordinates. -/
@[simp, grind =]
theorem TwoLayerMlpParams.eval_apply {d_in H N : ℕ} (p : TwoLayerMlpParams d_in H N)
    (act : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin N) :
    p.eval act x j =
      (∑ h : Fin H, p.2.2.1 j h * act ((∑ k : Fin d_in, p.1 h k * x k) + p.2.1 h)) +
        p.2.2.2 j := by
  simp [TwoLayerMlpParams.eval, TwoLayerMlpParams.toANN, Matrix.mulVec, dotProduct]

/-- Joint `C^r` smoothness of `TwoLayerMlpParams.eval` in all network weights, biases, and input
coordinates whenever `act : ℝ → ℝ` is `C^r`. -/
theorem contDiff_twoLayerMlpParams_eval {d_in H N : ℕ} {r : WithTop ℕ∞} {act : ℝ → ℝ}
    (hact : ContDiff ℝ r act) :
    ContDiff ℝ r (fun q : TwoLayerMlpParams d_in H N × (Fin d_in → ℝ) ↦ q.1.eval act q.2) := by
  let Q := TwoLayerMlpParams d_in H N × (Fin d_in → ℝ)
  refine contDiff_pi.mpr fun j ↦ ?_
  have hfun : (fun q : Q ↦ q.1.eval act q.2 j) =
      fun q : Q ↦
        (∑ h : Fin H, q.1.2.2.1 j h * act ((∑ k : Fin d_in, q.1.1 h k * q.2 k) + q.1.2.1 h)) +
          q.1.2.2.2 j :=
    funext fun q ↦ q.1.eval_apply act q.2 j
  rw [hfun]
  have hW1 : ∀ (h : Fin H) (k : Fin d_in), ContDiff ℝ r (fun q : Q ↦ q.1.1 h k) :=
    fun h k ↦
      (contDiff_apply ℝ (fun _ : Fin d_in ↦ ℝ) k).comp
        ((contDiff_apply ℝ (fun _ : Fin H ↦ Fin d_in → ℝ) h).comp
          (contDiff_fst.comp contDiff_fst))
  have hx : ∀ k : Fin d_in, ContDiff ℝ r (fun q : Q ↦ q.2 k) :=
    fun k ↦ (contDiff_apply ℝ (fun _ : Fin d_in ↦ ℝ) k).comp contDiff_snd
  have hb1 : ∀ h : Fin H, ContDiff ℝ r (fun q : Q ↦ q.1.2.1 h) :=
    fun h ↦
      (contDiff_apply ℝ (fun _ : Fin H ↦ ℝ) h).comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
  have hW2 : ∀ (j' : Fin N) (h : Fin H), ContDiff ℝ r (fun q : Q ↦ q.1.2.2.1 j' h) :=
    fun j' h ↦
      (contDiff_apply ℝ (fun _ : Fin H ↦ ℝ) h).comp
        ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin H → ℝ) j').comp
          (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  have hb2 : ∀ j' : Fin N, ContDiff ℝ r (fun q : Q ↦ q.1.2.2.2 j') :=
    fun j' ↦
      (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j').comp
        (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  refine (ContDiff.sum fun h _ ↦ (hW2 j h).mul ?_).add (hb2 j)
  exact hact.comp ((ContDiff.sum fun k _ ↦ (hW1 h k).mul (hx k)).add (hb1 h))

/-- Complete unconstrained parameter space `(cholParams, skewParams, weightParams, attractor)`
for a two-layer neural ANDP with `N` elementary systems, controllable dimension `d_c`,
non-controllable dimension `d_nc`, and `H` hidden units. -/
abbrev FullNeuralAndpParams (N d_c d_nc H : ℕ) : Type :=
  (Fin N → TauCeti.lowerTriangle d_c → ℝ) ×
    (Fin N → Matrix (Fin d_c) (Fin d_c) ℝ) ×
    TwoLayerMlpParams (d_c + d_nc) H N ×
    EuclideanSpace ℝ (Fin d_c)

/-- Assemble a `NeuralAndpParams N d_c d_nc` bundle from full unconstrained neural ANDP
parameters `p : FullNeuralAndpParams N d_c d_nc H` and scalar activation `act : ℝ → ℝ`. -/
noncomputable def FullNeuralAndpParams.toNeuralAndpParams {N d_c d_nc H : ℕ}
    (p : FullNeuralAndpParams N d_c d_nc H) (act : ℝ → ℝ) :
    NeuralAndpParams N d_c d_nc where
  cholParams := p.1
  skewParams := p.2.1
  logits x := p.2.2.1.eval act (stateSplitEquiv d_c d_nc x).ofLp
  attractor := p.2.2.2

@[simp, grind =]
lemma FullNeuralAndpParams.toNeuralAndpParams_cholParams {N d_c d_nc H : ℕ}
    (p : FullNeuralAndpParams N d_c d_nc H) (act : ℝ → ℝ) :
    (p.toNeuralAndpParams act).cholParams = p.1 := rfl

@[simp, grind =]
lemma FullNeuralAndpParams.toNeuralAndpParams_skewParams {N d_c d_nc H : ℕ}
    (p : FullNeuralAndpParams N d_c d_nc H) (act : ℝ → ℝ) :
    (p.toNeuralAndpParams act).skewParams = p.2.1 := rfl

@[simp, grind =]
lemma FullNeuralAndpParams.toNeuralAndpParams_logits {N d_c d_nc H : ℕ}
    (p : FullNeuralAndpParams N d_c d_nc H) (act : ℝ → ℝ) :
    (p.toNeuralAndpParams act).logits =
      fun x ↦ p.2.2.1.eval act (stateSplitEquiv d_c d_nc x).ofLp := rfl

@[simp, grind =]
lemma FullNeuralAndpParams.toNeuralAndpParams_attractor {N d_c d_nc H : ℕ}
    (p : FullNeuralAndpParams N d_c d_nc H) (act : ℝ → ℝ) :
    (p.toNeuralAndpParams act).attractor = p.2.2.2 := rfl

private lemma contDiff_fullNeuralAndp_logits {N d_c d_nc H : ℕ} {r : WithTop ℕ∞}
    {act : ℝ → ℝ} (hact : ContDiff ℝ r act) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        q.1.2.2.1.eval act (stateSplitEquiv d_c d_nc q.2).ofLp) := by
  let Q := FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc
  have hmlp : ContDiff ℝ r (fun q : Q ↦ q.1.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hstate : ContDiff ℝ r (fun q : Q ↦ (stateSplitEquiv d_c d_nc q.2).ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp
      (((stateSplitEquiv d_c d_nc).toLinearMap.toContinuousLinearMap).contDiff.comp contDiff_snd)
  exact (contDiff_twoLayerMlpParams_eval hact).comp (hmlp.prodMk hstate)

private lemma contDiff_fullNeuralAndp_weights {N d_c d_nc H : ℕ} {r : WithTop ℕ∞}
    {act : ℝ → ℝ} (hact : ContDiff ℝ r act) (i : Fin N) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        softmaxWeights (q.1.toNeuralAndpParams act).logits i q.2) := by
  let Q := FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc
  let f : Q → Fin N → ℝ := fun q ↦ q.1.2.2.1.eval act (stateSplitEquiv d_c d_nc q.2).ofLp
  have hf : ∀ j : Fin N, ContDiff ℝ r (fun q : Q ↦ f q j) :=
    fun j ↦ (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j).comp (contDiff_fullNeuralAndp_logits hact)
  exact contDiff_softmax_comp f hf i

private lemma contDiff_fullNeuralAndp_chol {N d_c d_nc H : ℕ} {r : WithTop ℕ∞} (i : Fin N) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦ q.1.1 i) :=
  (contDiff_apply ℝ (fun _ : Fin N ↦ TauCeti.lowerTriangle d_c → ℝ) i).comp
    (contDiff_fst.comp contDiff_fst)

private lemma contDiff_fullNeuralAndp_skew {N d_c d_nc H : ℕ} {r : WithTop ℕ∞} (i : Fin N) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦ q.1.2.1 i) := by
  let Q := FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc
  refine contDiff_pi' fun r_idx ↦ contDiff_pi' fun c_idx ↦ ?_
  exact (contDiff_apply ℝ (fun _ : Fin d_c ↦ ℝ) c_idx).comp
    ((contDiff_apply ℝ (fun _ : Fin d_c ↦ Fin d_c → ℝ) r_idx).comp
      ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin d_c → Fin d_c → ℝ) i).comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))

private lemma contDiff_fullNeuralAndp_matrix {N d_c d_nc H : ℕ} {r : WithTop ℕ∞} (i : Fin N) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        unconstrainedAndpMatrix (q.1.1 i) (q.1.2.1 i)) := by
  change ContDiff ℝ r
    ((fun p : (TauCeti.lowerTriangle d_c → ℝ) × Matrix (Fin d_c) (Fin d_c) ℝ ↦
        unconstrainedAndpMatrix p.1 p.2) ∘
      fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        (q.1.1 i, q.1.2.1 i))
  exact (contDiff_unconstrainedAndpMatrix (d_c := d_c) (r := r)).comp
    ((contDiff_fullNeuralAndp_chol i).prodMk (contDiff_fullNeuralAndp_skew i))

private lemma contDiff_fullNeuralAndp_action {N d_c d_nc H : ℕ} {r : WithTop ℕ∞} (i : Fin N) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ)
          (unconstrainedAndpMatrix (q.1.1 i) (q.1.2.1 i)) (q.1.2.2.2 - q.2.1)) := by
  let Q := FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc
  let toEuclidOp :=
    ((Matrix.toEuclideanCLM (n := Fin d_c) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).toContinuousLinearMap
  have hop : ContDiff ℝ r
      (fun q : Q ↦ toEuclidOp (unconstrainedAndpMatrix (q.1.1 i) (q.1.2.1 i))) :=
    toEuclidOp.contDiff.comp (contDiff_fullNeuralAndp_matrix i)
  have hdiff : ContDiff ℝ r (fun q : Q ↦ q.1.2.2.2 - q.2.1) :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).sub
      (contDiff_fst.comp contDiff_snd)
  exact hop.clm_apply hdiff

/-- Joint `C^r` smoothness of the ANDP velocity field
`(q.1.toNeuralAndpParams act).toAndpPolicy.field q.2` over all unconstrained Cholesky parameters,
skew parameters, two-layer MLP weights/biases, free target attractor `x_c^*`, and full state
`x = (x_c, x_nc)`. -/
theorem contDiff_fullNeuralAndp_field {N d_c d_nc H : ℕ} {r : WithTop ℕ∞} {act : ℝ → ℝ}
    (hact : ContDiff ℝ r act) :
    ContDiff ℝ r
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        (q.1.toNeuralAndpParams act).toAndpPolicy.field q.2) := by
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_fullNeuralAndp_weights hact i).smul (contDiff_fullNeuralAndp_action i)

/-- Joint `C^∞` smoothness of the full parameter-state ANDP velocity field for `Real.tanh`-activated
two-layer MLP weight networks. -/
theorem contDiff_fullNeuralAndp_field_tanh {N d_c d_nc H : ℕ} :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q : FullNeuralAndpParams N d_c d_nc H × StateSplit d_c d_nc ↦
        (q.1.toNeuralAndpParams Real.tanh).toAndpPolicy.field q.2) :=
  contDiff_fullNeuralAndp_field NeuralNetwork.contDiff_tanh

/-- Every elementary matrix of `params.toAndpPolicy` automatically satisfies
`(A_i + A_iᵀ).PosDef` without any constrained optimization side conditions. -/
theorem NeuralAndpParams.posDef_matrices_add_transpose {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) (i : Fin N) :
    (params.toAndpPolicy.matrices i + (params.toAndpPolicy.matrices i)ᵀ).PosDef :=
  posDef_unconstrainedAndpMatrix_add_transpose (params.cholParams i) (params.skewParams i)

/-- Continuity of the velocity field of `params.toAndpPolicy` whenever the weight logits are
continuous. -/
theorem NeuralAndpParams.continuous_field {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc)
    (hlog : ∀ j : Fin N, Continuous (fun x ↦ params.logits x j)) :
    Continuous params.toAndpPolicy.field :=
  params.toAndpPolicy.continuous_field (continuous_softmaxWeights params.logits hlog)

section FieldSmoothness

open scoped ContDiff

/-- `C^r` smoothness of the velocity field of `params.toAndpPolicy` whenever the weight logits
are `C^r`. -/
theorem NeuralAndpParams.contDiff_field {N d_c d_nc : ℕ}
    (params : NeuralAndpParams N d_c d_nc) {r : WithTop ℕ∞}
    (hlog : ∀ j : Fin N, ContDiff ℝ r (fun x ↦ params.logits x j)) :
    ContDiff ℝ r params.toAndpPolicy.field :=
  params.toAndpPolicy.contDiff_field (contDiff_softmaxWeights params.logits hlog)

end FieldSmoothness

/-- **End-to-End Unconstrained ANDP Global Exponential Stability**:
For **every** unconstrained parameter choice `params : NeuralAndpParams N d_c d_nc` with `0 < N`,
there exists a uniform decay rate `rate > 0` such that `params.toAndpPolicy` is globally
exponentially stable (and hence globally asymptotically stable) to `params.attractor` uniformly
over arbitrary non-controllable trajectories `xnc`. -/
theorem neuralAndp_exponentially_stable {N d_c d_nc : ℕ} (hN : 0 < N)
    (params : NeuralAndpParams N d_c d_nc) :
    ∃ rate > 0, ∀ xnc : ℝ → EuclideanSpace ℝ (Fin d_nc),
      IsExponentiallyStable params.attractor rate
        (IsAndpTrajectory params.toAndpPolicy · xnc) :=
  andp_exponentially_stable_of_weighted_sum_ge hN params.toAndpPolicy
    params.posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN params.logits i x).le)
    zero_lt_one
    (fun x ↦ (sum_softmaxWeights hN params.logits x).ge)

/-- **End-to-End Imitation Learning Asymptotic Stability**:
Given `K` demonstrated trajectories `demos` of length `M > 0`, the ANDP policy induced by
`NeuralAndpParams.ofDemos cholParams skewParams logits demos hM` is globally asymptotically
stable to the empirical demonstration terminal mean `demoMeanAttractor demos hM` for every
non-controllable trajectory `xnc`. -/
theorem neuralAndp_ofDemos_asymptotically_stable {N K M d_c d_nc : ℕ} (hN : 0 < N)
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (logits : StateSplit d_c d_nc → Fin N → ℝ)
    (demos : Fin K → Fin M → StateSplit d_c d_nc) (hM : 0 < M)
    (xnc : ℝ → EuclideanSpace ℝ (Fin d_nc)) :
    IsAsymptoticallyStable (demoMeanAttractor demos hM)
      (IsAndpTrajectory
        (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM).toAndpPolicy · xnc) := by
  obtain ⟨_, _, hrate⟩ :=
    neuralAndp_exponentially_stable hN
      (NeuralAndpParams.ofDemos cholParams skewParams logits demos hM)
  exact (hrate xnc).isAsymptoticallyStable

/-- **Global Forward Trajectory Existence for Unconstrained Neural ANDPs**:
for any `N > 0`, any `NeuralAndpParams` with `C^1` weight-network logits, any constant
non-controllable input `xnc₀`, and any initial controllable state `xc₀`, there exists a global
forward ANDP trajectory `xc` starting at `xc₀` that is classically differentiable (`HasDerivAt`)
at all `t > 0`. -/
theorem neuralAndp_exists_trajectory {N d_c d_nc : ℕ} (hN : 0 < N)
    (params : NeuralAndpParams N d_c d_nc)
    (hlog : ∀ j : Fin N, ContDiff ℝ 1 (fun x ↦ params.logits x j))
    (xnc₀ : EuclideanSpace ℝ (Fin d_nc)) (xc₀ : EuclideanSpace ℝ (Fin d_c)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin d_c),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc (params.toAndpPolicy.field (xc t, xnc₀)) t) ∧
      IsAndpTrajectory params.toAndpPolicy xc (fun _ ↦ xnc₀) :=
  exists_andpTrajectory_of_contDiff params.toAndpPolicy
    params.posDef_matrices_add_transpose
    (fun i x ↦ (softmaxWeights_pos hN params.logits i x).le)
    (contDiff_softmaxWeights params.logits hlog)
    xnc₀ xc₀

/-- **Global Forward Trajectory Existence for Feedforward ANN-Weighted ANDPs**:
when the weight logits are realized by a feedforward neural network `net : NeuralNetwork.ANN`
with a `C^1` scalar activation `act`, global forward trajectories exist from every initial
state `xc₀` and constant non-controllable input `xnc₀`. -/
theorem ann_neuralAndp_exists_trajectory {N d_c d_nc : ℕ} (hN : 0 < N)
    (cholParams : Fin N → TauCeti.lowerTriangle d_c → ℝ)
    (skewParams : Fin N → Matrix (Fin d_c) (Fin d_c) ℝ)
    (net : NeuralNetwork.ANN) {act : ℝ → ℝ} (hact : ContDiff ℝ 1 act)
    (hin : net.inDim = d_c + d_nc) (hout : net.outDim = N)
    (attractor : EuclideanSpace ℝ (Fin d_c))
    (xnc₀ : EuclideanSpace ℝ (Fin d_nc)) (xc₀ : EuclideanSpace ℝ (Fin d_c)) :
    ∃ xc : ℝ → EuclideanSpace ℝ (Fin d_c),
      xc 0 = xc₀ ∧
      (∀ t > 0, HasDerivAt xc
        (({ cholParams := cholParams
            skewParams := skewParams
            logits := annLogits net act hin hout
            attractor := attractor } : NeuralAndpParams N d_c d_nc).toAndpPolicy.field
          (xc t, xnc₀)) t) ∧
      IsAndpTrajectory
        ({ cholParams := cholParams
           skewParams := skewParams
           logits := annLogits net act hin hout
           attractor := attractor } : NeuralAndpParams N d_c d_nc).toAndpPolicy
        xc (fun _ ↦ xnc₀) :=
  neuralAndp_exists_trajectory hN
    { cholParams := cholParams
      skewParams := skewParams
      logits := annLogits net act hin hout
      attractor := attractor }
    (contDiff_annLogits net hact hin hout)
    xnc₀ xc₀

end NeuralAndp

end Papers.arxiv_2305_12886
