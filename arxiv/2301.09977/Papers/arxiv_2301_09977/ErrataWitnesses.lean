module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v1),
   https://arxiv.org/abs/2301.09977v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09977.ConvolutionToeplitz
public import Papers.arxiv_2301_09977.FeedforwardDefs

/-!
# Concrete Counterexample Witnesses for Compiled Source Discrepancies

This module provides compiling formal counterexamples on genuine carriers (`oneLayerNet`,
`twoLayerNet`, `threeLayerNet`, `NeuralNetwork.ANNChain.paramBlockDim`, `Matrix.conv2dValid`,
and `Matrix.toep2d`) for each of the five compiled source discrepancies documented in
`Papers/arxiv_2301_09977/README.md` (`## Formalization Notes`):

1. `erratum_oneLayer_jacobian_dim`: Subsection 3.1 (`IJCNN2023_conference.tex:443`) writes
   `J_θ z(θ) ∈ ℝ^{3 × 18}` for `W ∈ ℝ^{4 × 3}, b ∈ ℝ^3`, whereas
   `NeuralNetwork.ANNChain.paramBlockDim` on `oneLayerNet` is `3 * 4 + 3 = 15 ≠ 18`.
2. `erratum_alg_backprop_layer_index`: Algorithm 1 (`backprop_alg.tex:65-82`) evaluates the
   last-layer parameter Jacobian block with `a^[L]` (`z^[L]`) instead of the penultimate
   activation `a^[L-1]`; on a concrete `twoLayerNet` (`1 → 1 → 1`), `a^[1] = 2 ≠ 6 = z^[2]`.
3. `erratum_lenet_layer_order`: Subsection 3.3 (`IJCNN2023_conference.tex:771, 864-916`) names
   the network `LeNet-100-300-10` with widths `(100, 300, 10)` in layers `1, 2, 3` (`111,810`
   parameters from `784` inputs via `threeLayerNet` and `NeuralNetwork.ANNChain.paramBlockDim`),
   whereas the displayed bias identities `I_{300}, I_{100}, I_{10}` correspond to
   `784 → 300 → 100 → 10` (`266,610` parameters).
4. `erratum_toep2d_3x3_rows34`: Subsection 3.5 (`IJCNN2023_conference.tex:1034-1035`) shifts rows
   3 and 4 of the `4 × 9` Toeplitz matrix by one column instead of two, producing
   `Matrix.conv2dValid` entry `(X * K)_{2,1} = 1` instead of `0` on `X_{1,3} = 1, K_{1,1} = 1`.
5. `erratum_conv_bias_vec_transpose`: Subsection 3.5 Lemma 2 (`IJCNN2023_conference.tex:1053`)
   writes `b_i = Vec(B_i)` alongside `x = Vec(Xᵀ)`, which disagrees at index `1` (`1 ≠ 0`) with
   row-major vectorization `Matrix.vecFin (X * K + B)ᵀ` on non-symmetric `B = !![0, 1; 0, 0]`.
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Gradient Matrix
open PaperLib

/-- **Discrepancy 1 Witness (`IJCNN2023_conference.tex:443`)**: for `W ∈ ℝ^{4 × 3}` and `b ∈ ℝ^3`,
`oneLayerNet W b` has `paramBlockDim = 15` (`3 × 15` Jacobian), not `18` (`3 × 18`). -/
theorem erratum_oneLayer_jacobian_dim :
    (oneLayerNet (0 : Matrix (Fin 4) (Fin 3) ℝ) 0).paramBlockDim = 15 ∧
      (oneLayerNet (0 : Matrix (Fin 4) (Fin 3) ℝ) 0).paramBlockDim ≠ 18 := by
  simp only [oneLayerNet_paramBlockDim]
  constructor <;> decide

/-- **Discrepancy 2 Witness (`backprop_alg.tex:65-82`)**: on the two-layer linear network
`1 → 1 → 1` with `W₁ = !![2]`, `b₁ = ![0]`, `act₁ = id`, `W₂ = !![3]`, `b₂ = ![0]`, input
`x = ![1]`, and linear loss `loss(z) = z₀`, the true partial derivative with respect to `W₂`
(parameter index `2`) equals `a^[1]₀ = 2`, whereas the final pre-activation / output
`z^[2]₀ = 6 ≠ 2`. -/
theorem erratum_alg_backprop_layer_index :
    let W₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let W₂ : Matrix (Fin 1) (Fin 1) ℝ := !![3]
    let net := twoLayerNet W₁ ![0] W₂ ![0]
    let σ := twoLayerActSchedule W₁ ![0] id W₂ ![0]
    let x : Fin 1 → ℝ := ![1]
    let loss : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z.ofLp 0;
    (∇ (fun θ ↦ loss (net.evalPreAct σ x θ)) net.packParams).ofLp (2 : Fin 4) = 2 ∧
      (net.evalPreAct σ x net.packParams).ofLp 0 = 6 ∧
      (2 : ℝ) ≠ 6 := by
  dsimp only
  let W₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let W₂ : Matrix (Fin 1) (Fin 1) ℝ := !![3]
  let net := twoLayerNet W₁ ![0] W₂ ![0]
  let σ := twoLayerActSchedule W₁ ![0] id W₂ ![0]
  let x : Fin 1 → ℝ := ![1]
  have hdiff : net.DifferentiableAtInput σ x :=
    (twoLayerNet_differentiableAtInput W₁ ![0] id W₂ ![0] x).mpr differentiableAt_id
  have hloss :
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (net.evalPreAct σ x net.packParams) := by
    have hf :
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
    rw [hf]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
  have hbp := NeuralNetwork.ANNChain.backpropParamGrad_eq_gradient net σ hdiff hloss
  have hgrad_loss : ∀ y : EuclideanSpace ℝ (Fin 1),
      (∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) y).ofLp 0 = 1 := by
    intro y
    rw [gradient_apply_eq_fderiv]
    have hf :
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := rfl
    rw [hf, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.fderiv,
      EuclideanSpace.proj, PiLp.proj_apply]
    simp [EuclideanSpace.single]
  have hgrad2 :
      (∇ (fun θ ↦ (net.evalPreAct σ x θ).ofLp 0) net.packParams).ofLp (2 : Fin 4) = 2 := by
    have hbp2 := congrFun hbp (2 : Fin 4)
    rw [← hbp2]
    have hcons := congrFun
      (NeuralNetwork.ANNChain.backpropParamGrad_cons ⟨W₁ᵀ, ![0]⟩
        (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, ![0]⟩) σ x
        (∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (net.evalPreAct σ x net.packParams)).ofLp)
      (Fin.natAdd (1 * 1 + 1)
        (⟨0, by simp⟩ : Fin (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, ![0]⟩).paramBlockDim))
    rw [Fin.append_right] at hcons
    have hsingle := congrFun
      (NeuralNetwork.ANNChain.backpropParamGrad_single ⟨W₂ᵀ, ![0]⟩ (fun j ↦ σ (j + 1))
        (σ 0 (CalculusMatrix.euclidOfFun (({ weight := W₁ᵀ, bias := ![0] } :
          NeuralNetwork.AffineLayer 1 1).eval x))).ofLp
        (∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) (net.evalPreAct σ x net.packParams)).ofLp)
      (0 : Fin (1 * 1 + 1))
    refine hcons.trans (hsingle.trans ?_)
    change ((NeuralNetwork.oneLayerParamJacobian 1 1
      (({ weight := W₁ᵀ, bias := ![0] } : NeuralNetwork.AffineLayer 1 1).eval x))ᵀ.mulVec
      (∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0)
        (net.evalPreAct σ x net.packParams)).ofLp) (0 : Fin (1 * 1 + 1)) = 2
    rw [NeuralNetwork.oneLayerParamJacobian_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, hgrad_loss,
      Fin.sum_univ_one, mul_one]
    have h0 : (0 : Fin (1 * 1 + 1)) = Fin.castAdd 1 (0 : Fin (1 * 1)) := rfl
    have hsymm0 : finProdFinEquiv.symm (0 : Fin (1 * 1)) = (0, 0) := by decide
    rw [h0, Fin.addCases_left]
    simp [hsymm0, W₁, x, Matrix.mulVec, dotProduct]
  have heval : (net.evalPreAct σ x net.packParams).ofLp 0 = 6 := by
    dsimp only [net, σ]
    rw [twoLayerNet_evalPreAct_packParams, euclidOfFun_ofLp]
    simp only [Pi.add_apply, id_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, euclidOfFun_ofLp, W₁, W₂, x]
    norm_num
  exact ⟨hgrad2, heval, by norm_num⟩

/-- **Discrepancy 3 Witness (`IJCNN2023_conference.tex:771, 864-916`)**: `784 → 300 → 100 → 10`
(`LeNet-300-100-10`, matching the paper's bias identities `I_{300}, I_{100}, I_{10}`) has
`paramBlockDim = 266,610`, whereas `784 → 100 → 300 → 10` (`LeNet-100-300-10` as written in the
text) has `paramBlockDim = 111,810`. -/
theorem erratum_lenet_layer_order :
    (threeLayerNet (0 : Matrix (Fin 784) (Fin 300) ℝ) 0
      (0 : Matrix (Fin 300) (Fin 100) ℝ) 0
      (0 : Matrix (Fin 100) (Fin 10) ℝ) 0).paramBlockDim = 266610 ∧
    (threeLayerNet (0 : Matrix (Fin 784) (Fin 100) ℝ) 0
      (0 : Matrix (Fin 100) (Fin 300) ℝ) 0
      (0 : Matrix (Fin 300) (Fin 10) ℝ) 0).paramBlockDim = 111810 ∧
    (266610 : ℕ) ≠ 111810 := by
  simp only [threeLayerNet_paramBlockDim]
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Discrepancy 4 Witness (`IJCNN2023_conference.tex:1034-1035`)**: on `X ∈ ℝ^{3 × 3}` with
`X_{0,2} = 1` (`x₃ = 1`) and `0` elsewhere, and `K ∈ ℝ^{2 × 2}` with `K_{0,0} = 1` (`k₁ = 1`)
and `0` elsewhere, the true `(1, 0)` entry of `conv2dValid` (and row `2` of
`toep2d_3x3_2x2 K *ᵥ Matrix.vecFin Xᵀ`) is `0`, whereas the paper's displayed row `3`
`![0, 0, 1, 0, 0, 0, 0, 0, 0]` gives dot product `1 ≠ 0`. -/
theorem erratum_toep2d_3x3_rows34 :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let paperRow3 : Fin 9 → ℝ := ![0, 0, 1, 0, 0, 0, 0, 0, 0]
    conv2dValid (hmK := by omega) (hnK := by omega) (hm := by omega) (hn := by omega) X K 1 0 = 0 ∧
      (toep2d_3x3_2x2 K).mulVec (Matrix.vecFin Xᵀ) 2 = 0 ∧
      dotProduct paperRow3 (Matrix.vecFin Xᵀ) = 1 ∧
      (0 : ℝ) ≠ 1 := by
  dsimp only
  have hidx2 : finProdFinEquiv.symm (2 : Fin (3 * 3)) = (0, 2) := by decide
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simp [Matrix.conv2dValid_apply, Fin.sum_univ_two]
  · rw [toep2d_3x3_2x2_mulVec_vecRow]
    simp
  · simp [dotProduct, Fin.sum_univ_succ, hidx2]

/-- **Discrepancy 5 Witness (`IJCNN2023_conference.tex:1053`)**: with row-major input vectorization
`x = Matrix.vecFin Xᵀ`, `X = 0 ∈ ℝ^{3 × 3}`, `K = 0 ∈ ℝ^{2 × 2}`, and non-symmetric bias
`B = !![0, 1; 0, 0] ∈ ℝ^{2 × 2}`, the true row-major vectorized output
`Matrix.vecFin (conv2dValid ... X K + B)ᵀ` equals
`(toep2d ... K).mulVec (Matrix.vecFin Xᵀ) + Matrix.vecFin Bᵀ`, whereas adding `Matrix.vecFin B`
(stacking columns of `B`) disagrees at index `1` (`1 ≠ 0`). -/
theorem erratum_conv_bias_vec_transpose :
    let X : Matrix (Fin 3) (Fin 3) ℝ := 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let conv :=
      conv2dValid (hmK := by omega) (hnK := by omega) (hm := by omega) (hn := by omega) X K
    let toep :=
      toep2d (hmK := by omega) (hnK := by omega) (hm := by omega) (hn := by omega) K
    Matrix.vecFin (conv + B)ᵀ = toep.mulVec (Matrix.vecFin Xᵀ) + Matrix.vecFin Bᵀ ∧
      (Matrix.vecFin (conv + B)ᵀ) 1 = 1 ∧
      (toep.mulVec (Matrix.vecFin Xᵀ) + Matrix.vecFin B) 1 = 0 ∧
      (1 : ℝ) ≠ 0 := by
  dsimp only
  have hidx1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := by decide
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [← vecRow_conv2dValid_eq_toep2d_mulVec, Matrix.transpose_add, Matrix.vecFin_add]
  · simp [Matrix.vecFin_apply, Matrix.conv2dValid_apply, hidx1]
  · rw [← vecRow_conv2dValid_eq_toep2d_mulVec]
    simp [Matrix.vecFin_apply, Matrix.conv2dValid_apply, hidx1]

end Papers.arxiv_2301_09977
