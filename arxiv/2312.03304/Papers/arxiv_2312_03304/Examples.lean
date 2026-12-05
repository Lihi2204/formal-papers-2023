module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Barreiro-Gomez, Jorge I. Poveda,
   "Recurrent Neural Network ODE Output for Classification Problems Follows the Replicator
   Dynamics", arXiv:2312.03304v1, https://arxiv.org/abs/2312.03304. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2312_03304.MainTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Architectural Instantiations, Joint Non-Vacuity Witnesses, and Counterexamples

This module formalizes the architectural instantiations of Section 4
(`\label{sec:numerical_examples}`) of Barreiro-Gomez and Poveda (`arXiv:2312.03304`), constructs
a concrete non-degenerate witness jointly satisfying all hypotheses of Theorem 1 (Items 1, 2,
and 3), and proves formal counterexamples supporting `README.md#formalization-notes`:

1. **Concrete non-degenerate joint witness for Theorem 1 (`twoClassSampleRNN`)**:
   A `2`-layer Class II RNN on `ℝ²` (`M = 2, d₀ = d_L = 2, N = 2`) with ReLU activations
   `t ↦ max 0 t`, non-diagonal invertible output matrix `W_y = [[2, 1], [1, 2]]`
   (`det W_y = 3 ≠ 0`), and nonzero bias `b_y = ![1, -1]`, proving `isRegular_twoClassSampleRNN`,
   `isUnit_twoClassSampleWY`, and `exists_joint_theorem_one_witness` (jointly inhabiting Items 1,
   2, and 3 of Theorem 1 on a non-trivial trajectory).
2. **Section 4 architectural instantiations (`Section 4.1` & `Section 4.2`)**:
   - `experiment_one_three_label_architecture`: `M = 2, d₀ = d_L = 3, N = 3` (`lcsys.tex:464`).
   - `mnist_ten_label_architecture`: `M = 784, d₀ = d_L = 784, N = 10` (`lcsys.tex:468-470`).
3. **Formal counterexamples for `README.md#formalization-notes`**:
   - `errata_softmax_not_scalar_layer_fin3`: for `N = 3`,
     `softmaxOutputLayer (1 : Matrix (Fin 3) (Fin 3) ℝ) 0` cannot be realized as
     `affineLayerEval σ W b` for any scalar activation `σ : ℝ → ℝ` and affine parameters `(W, b)`
     (`\label{eq:layers}` vs `\label{outputrepresentation}`).
   - `errata_logPartition_not_determined_by_output`: distinct hidden states `a₁ = 0` and
     `a₂ = fun _ ↦ 1` under `W_y = 1`, `b_y = 0` yield the identical simplex output
     `![1 / 2, 1 / 2]` while having distinct log-partition values `Real.log 2 ≠ 1 + Real.log 2`,
     confirming that `C(t)` in `\label{timevaryingpayoffs}` depends on the hidden trajectory `a(t)`
     rather than `y(t)` alone.

## Main declarations

- `twoClassSampleArch`, `twoClassSampleWY`, `twoClassSampleBY`, `twoClassSampleRNN`
- `isRegular_twoClassSampleRNN`, `isUnit_twoClassSampleWY`, `exists_joint_theorem_one_witness`
- `experiment_one_three_label_architecture`, `mnist_ten_label_architecture`
- `errata_softmax_not_scalar_layer_fin3`, `errata_logPartition_not_determined_by_output`

## Source correspondence

Anchored to `lcsys.tex` (`arXiv:2312.03304`):

- Section 4.1 (`lcsys.tex:447-465`, Experiments 1–3):
  `twoClassSampleRNN`, `exists_joint_theorem_one_witness`,
  `experiment_one_three_label_architecture`.
- Section 4.2 (`lcsys.tex:466-470`, MNIST 10-label classification):
  `mnist_ten_label_architecture`.
- Discrepancy notes for Theorem 1 (`\label{eq:layers}` vs `\label{outputrepresentation}`,
  `\label{timevaryingpayoffs}`):
  `errata_softmax_not_scalar_layer_fin3`, `errata_logPartition_not_determined_by_output`.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2312_03304

/-! ### Concrete non-degenerate joint witness for Theorem 1 (Items 1, 2, and 3) -/

section ConcreteWitness

private lemma lipschitzWith_max_zero : LipschitzWith 1 (fun t : ℝ ↦ max (0 : ℝ) t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [hx, hy] <;>
    constructor <;>
    linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]

/-- `2`-layer feedforward architecture on `ℝ²` with ReLU hidden activation `t ↦ max 0 t` and
`id` output activation inside the recurrent block. -/
@[expose] def twoClassSampleArch : FeedforwardArch 2 where
  widths _ := 2
  activations t := if t = 0 then fun s : ℝ ↦ max 0 s else id

/-- Invertible non-diagonal `2 × 2` output weight matrix `W_y = [[2, 1], [1, 2]]`. -/
@[expose] def twoClassSampleWY : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1

/-- Nonzero output bias `b_y = ![1, -1]`. -/
@[expose] def twoClassSampleBY : Fin 2 → ℝ :=
  ![1, -1]

/-- Concrete `2`-input, `2`-hidden, `2`-output Class II RNN (`M = 2, d₀ = d_L = 2, N = 2`) with
ReLU input activation and invertible output readout `(twoClassSampleWY, twoClassSampleBY)`. -/
@[expose] def twoClassSampleRNN : ClassIIRNNParams 2 2 2 twoClassSampleArch rfl where
  θ := ⟨fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 0⟩
  σIn := fun s : ℝ ↦ max 0 s
  σOut := fun s : ℝ ↦ max 0 s
  wX := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  bX := 0
  wY := twoClassSampleWY
  bY := twoClassSampleBY

/-- `twoClassSampleRNN` satisfies Assumption 1 (`IsRegular`). -/
theorem isRegular_twoClassSampleRNN : twoClassSampleRNN.IsRegular := by
  refine twoClassSampleRNN.isRegular_of_activations
    ⟨1, lipschitzWith_max_zero⟩ ⟨1, lipschitzWith_max_zero⟩ fun t ↦ ?_
  dsimp only [twoClassSampleArch]
  split_ifs
  · exact ⟨1, lipschitzWith_max_zero⟩
  · exact ⟨1, LipschitzWith.id⟩

/-- `twoClassSampleWY` is invertible (`IsUnit twoClassSampleWY`), with determinant `3 ≠ 0`. -/
theorem isUnit_twoClassSampleWY : IsUnit twoClassSampleWY := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : twoClassSampleWY.det = 3 := by
    rw [Matrix.det_fin_two]
    simp only [twoClassSampleWY, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- **Joint non-vacuity witness for Theorem 1 (Items 1, 2, and 3)**:
On `twoClassSampleRNN` with input `x = ![1, 2]` and horizon `T = 1`, there exists a global
solution `a : ℝ → Fin 2 → ℝ` of the RNN ODE with non-zero initial hidden state `a 0 = ![1, 2]`
such that all three conclusions of Theorem 1 hold simultaneously:
1. the one-step output lies in the probability simplex `Δ ⊂ ℝ²`;
2. `y(t) := softmaxOutputLayer twoClassSampleWY twoClassSampleBY (a t)` remains in `Δ` and
   solves the dynamic-payoff replicator ODE on `[0, 1]`;
3. `y(t)` solves the closed time-varying replicator ODE on `[0, 1]` via `twoClassSampleWY⁻¹`. -/
theorem exists_joint_theorem_one_witness :
    ∃ a : ℝ → Fin 2 → ℝ,
      let x : Fin 2 → ℝ := ![1, 2]
      let y : ℝ → Fin 2 → ℝ := fun t ↦ softmaxOutputLayer twoClassSampleWY twoClassSampleBY (a t)
      let C : ℝ → ℝ := logPartitionTraj twoClassSampleWY twoClassSampleBY a
      twoClassSampleRNN.IsODESolution 1 x 1 a ∧
      a 0 ≠ 0 ∧
      ProbabilityTheory.IsProbDist
        (softmaxOutputLayer twoClassSampleWY twoClassSampleBY
          (twoClassSampleRNN.hiddenMap (twoClassSampleRNN.inputLayer x))) ∧
      (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt y
          (GameTheory.replicatorParamField
            (fun u ↦ twoClassSampleWY *ᵥ twoClassSampleRNN.eulerVectorField 1 u) (a t) (y t))
          (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt y
          (GameTheory.replicatorTimeField
            (timeVaryingPayoff twoClassSampleRNN 1 rfl twoClassSampleWY twoClassSampleBY C)
            (y t) t)
          (Set.Icc 0 1) t) := by
  let x : Fin 2 → ℝ := ![1, 2]
  let a : ℝ → Fin 2 → ℝ := twoClassSampleRNN.globalODESolution isRegular_twoClassSampleRNN 1 x
  refine ⟨a, ?_⟩
  dsimp only
  have hglob :=
    twoClassSampleRNN.isGlobalODESolution_globalODESolution isRegular_twoClassSampleRNN 1 x
  have hode : twoClassSampleRNN.IsODESolution 1 x 1 a := hglob.isODESolution 1
  have ha0 : a 0 = ![1, 2] := by
    have h0 : a 0 = twoClassSampleRNN.inputLayer x := hglob.1
    rw [h0]
    ext i
    fin_cases i
    · change max (0 : ℝ) (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 2] + 0) 0) = 1
      simp only [Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_zero]
      norm_num
    · change max (0 : ℝ) (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 2] + 0) 1) = 2
      simp only [Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have ha0_ne : a 0 ≠ 0 := by
    intro h
    have h0 : a 0 0 = (0 : Fin 2 → ℝ) 0 := congrFun h 0
    rw [ha0] at h0
    norm_num at h0
  have h1 := (theorem_one_part_one twoClassSampleRNN x).1
  have h2 := theorem_one_part_two twoClassSampleRNN hode
  have h3 := theorem_one_part_three twoClassSampleRNN hode rfl isUnit_twoClassSampleWY rfl
  exact ⟨hode, ha0_ne, h1, h2.2.1, h2.2.2, h3.2.2⟩

end ConcreteWitness

/-! ### Section 4 architectural instantiations (`Experiment 1` and `MNIST`) -/

section NumericalExperimentArchitectures

/-- **Section 4.1, Experiment 1 architecture (`lcsys.tex:464`)**:
For `M = 2` input features lifted to `d₀ = d_L = 3` hidden coordinates and `N = 3` labels, any
trained Class II RNN satisfies Theorem 1 (Items 1 and 2) along any RNN ODE trajectory. -/
theorem experiment_one_three_label_architecture {L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0} (hDim : arch.widths 0 = 3)
    (p : ClassIIRNNParams 2 3 L arch hSquare) {τ : ℝ} {x : Fin 2 → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a) :
    let y : ℝ → Fin 3 → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    arch.widths 0 = 3 ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y
        (GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t) (y t))
        (Set.Icc 0 T) t :=
  ⟨hDim, (theorem_one_part_two p ha).2⟩

/-- **Section 4.2, MNIST 10-label digit classification architecture (`lcsys.tex:468-470`)**:
For `28 × 28 = 784` pixel inputs (`M = 784`), hidden dimension `d₀ = d_L = 784`, and `N = 10`
digit classes, any trained Class II RNN satisfies Theorem 1 (Items 1 and 2) along any RNN ODE
trajectory. -/
theorem mnist_ten_label_architecture {L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0} (hDim : arch.widths 0 = 784)
    (p : ClassIIRNNParams 784 10 L arch hSquare) {τ : ℝ} {x : Fin 784 → ℝ} {T : ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsODESolution τ x T a) :
    let y : ℝ → Fin 10 → ℝ := fun t ↦ softmaxOutputLayer p.wY p.bY (a t)
    arch.widths 0 = 784 ∧
    (∀ t : ℝ, ProbabilityTheory.IsProbDist (y t)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y
        (GameTheory.replicatorParamField (fun u ↦ p.wY *ᵥ p.eulerVectorField τ u) (a t) (y t))
        (Set.Icc 0 T) t :=
  ⟨hDim, (theorem_one_part_two p ha).2⟩

end NumericalExperimentArchitectures

/-! ### Counterexamples supporting `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Discrepancy witness 1 (`\label{eq:layers}` vs `\label{outputrepresentation}`)**:
For `N = 3` labels and `d_L = 3`, the softmax output layer `softmaxOutputLayer 1 0` does not belong
to `layerSet σ 3 3` (`\mathbb{L}^\sigma_{[3, 3]}`) for ANY scalar activation `σ : ℝ → ℝ`. -/
theorem errata_softmax_not_scalar_layer_fin3 (σ : ℝ → ℝ) :
    softmaxOutputLayer (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 ∉ layerSet σ 3 3 := by
  rintro ⟨W, b, hEq⟩
  apply Finset.not_exists_coordwise_affine_eq_softmax_fin_three
  refine ⟨σ, W, b, fun z i ↦ ?_⟩
  have hzi := congrFun (congrFun hEq z) i
  simpa only [softmaxOutputLayer_apply, Matrix.one_mulVec, add_zero, affineLayerEval_apply]
    using hzi.symm

/-- **Discrepancy witness 2 (`\label{timevaryingpayoffs}`, non-identifiability of `C(t)` from
`y(t)` alone)**: for `W_y = 1` and `b_y = 0` on `ℝ²`, the distinct hidden states `a₁ = 0` and
`a₂ = fun _ ↦ 1` yield the exact same softmax output `![1 / 2, 1 / 2]` while having distinct
log-partition values `Real.log 2 ≠ 1 + Real.log 2`. -/
theorem errata_logPartition_not_determined_by_output :
    let wY : Matrix (Fin 2) (Fin 2) ℝ := 1
    let bY : Fin 2 → ℝ := 0
    let a₁ : Fin 2 → ℝ := 0
    let a₂ : Fin 2 → ℝ := fun _ ↦ 1
    a₁ ≠ a₂ ∧
    softmaxOutputLayer wY bY a₁ = softmaxOutputLayer wY bY a₂ ∧
    (Finset.univ : Finset (Fin 2)).logSumExp (affineReadout wY bY a₁) ≠
      (Finset.univ : Finset (Fin 2)).logSumExp (affineReadout wY bY a₂) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrFun h 0)
  · simp only [softmaxOutputLayer_def, Matrix.one_mulVec, add_zero]
    have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = fun j : Fin 2 ↦ (0 : Fin 2 → ℝ) j + 1 := by
      ext j
      simp
    rw [h1, Finset.softmax_add_const]
  · simp only [affineReadout_def, Matrix.one_mulVec, add_zero]
    have h0 : (0 : Fin 2 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, Finset.logSumExp_const Finset.univ_nonempty (0 : ℝ),
      Finset.logSumExp_const Finset.univ_nonempty (1 : ℝ)]
    simp

end ErrataCounterexamples

end Papers.arxiv_2312_03304
