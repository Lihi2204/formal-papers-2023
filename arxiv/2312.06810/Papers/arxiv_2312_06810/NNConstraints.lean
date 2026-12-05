module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Yutong Li, Anouck Girard, Ilya
   Kolmanovsky, "System-level Safety Guard: Safe Tracking Control through Uncertain Neural
   Network Dynamics Models", arXiv:2312.06810 (v1), https://arxiv.org/abs/2312.06810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06810.Defs
import Mathlib.Tactic.Linarith

/-!
# Soundness of Neural Network Structural MILP Constraints

This module proves under standard Lean axioms that the mixed-integer linear programming (MILP)
structural constraints propagating input hypercube bounds through affine and ReLU layers of a
feedforward neural network soundly over-approximate the one-step nominal neural-network reachable
set.

## Main declarations

- `Papers.arxiv_2312_06810.affineIntervalBound_eq_sum`: Iverson-bracket sum expansion of the
  sign-switching matrix affine interval bound.
- `Papers.arxiv_2312_06810.affine_eval_mem_intervalBounds`: soundness of coordinatewise affine
  interval bound propagation.
- `Papers.arxiv_2312_06810.relu_mem_step_box`: three-regime binary partition soundness of the
  hidden-layer ReLU MILP relaxation.
- `Papers.arxiv_2312_06810.nnChainConstraints_sound`: inductive hypercube bound propagation
  across all hidden ReLU layers and the linear output layer of a `NeuralNetwork.ANNChain`.
- `Papers.arxiv_2312_06810.prop_constraint_nn_point`: pointwise soundness for concatenated
  state-control inputs.
- `Papers.arxiv_2312_06810.prop_constraint_nn`: set-level over-approximation
  `nnReachableSet net Xk Uk ⊆ box aOut bOut`.

## Source correspondence

From `arXiv:2312.06810v1`:

- `tex/method.tex`:
  `prop_constraint_nn_point`, `prop_constraint_nn`.
- `tex/proof.tex`:
  `affineIntervalBound_eq_sum`, `affine_eval_mem_intervalBounds`, `relu_mem_step_box`,
  `nnChainConstraints_sound`, `prop_constraint_nn_point`, `prop_constraint_nn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06810

open NeuralNetwork

/-! ### Affine Interval Bound Expansion and Layer Soundness -/

section AffineLayerBounds

/-- Iverson-bracket coordinate sum expansion of the sign-switching matrix affine interval bound
`w^{(i)}_j S_i((w^{(i)}_j)^T) [u^T, v^T]^T + b^{(i)}_j`.

Source correspondence: `tex/proof.tex`, `\label{subsec:safety_proof_nn}` (unnumbered display
preceding `\label{eq:proof_struct_linear}`). -/
theorem affineIntervalBound_eq_sum {m n : ℕ} (L : AffineLayer m n)
    (u v : Fin m → ℝ) (j : Fin n) :
    affineIntervalBound L u v j =
      (∑ q : Fin m, if 0 ≤ L.weight j q then L.weight j q * u q else L.weight j q * v q) +
        L.bias j := by
  rw [affineIntervalBound_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hrow :
      (∑ r : Fin (m + m), signSelectMatrix (L.weight j) q r * concatVec u v r) =
        if 0 ≤ L.weight j q then u q else v q := by
    rw [Fin.sum_univ_add]
    simp only [signSelectMatrix_apply, concatVec_castAdd, concatVec_natAdd]
    by_cases hw : 0 ≤ L.weight j q
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw))]
      have h1 :
          (∑ i : Fin m, signSelectCol (L.weight j q) q (Fin.castAdd m i) * u i) = u q := by
        simp [signSelectCol_of_nonneg hw, Fin.castAdd_inj]
      have h2 :
          (∑ i : Fin m, signSelectCol (L.weight j q) q (Fin.natAdd m i) * v i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : Fin.natAdd m i ≠ Fin.castAdd m q := by
          intro h
          have hval := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        rw [signSelectCol_of_nonneg hw, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
      rw [h1, h2, add_zero]
    · have hw' : L.weight j q < 0 := lt_of_not_ge hw
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hw h))]
      have h1 :
          (∑ i : Fin m, signSelectCol (L.weight j q) q (Fin.castAdd m i) * u i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : Fin.castAdd m i ≠ Fin.natAdd m q := by
          intro h
          have hval := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        rw [signSelectCol_of_neg hw', ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]
      have h2 :
          (∑ i : Fin m, signSelectCol (L.weight j q) q (Fin.natAdd m i) * v i) = v q := by
        simp [signSelectCol_of_neg hw']
      rw [h1, h2, zero_add]
  rw [hrow]
  split_ifs <;> rfl

/-- Soundness of coordinatewise interval bound propagation through a single affine layer:
if `z ∈ [a, b]` and `aHat`, `bHat` satisfy the sign-switching linear constraints, then
`L.eval z ∈ [aHat, bHat]`.

Source correspondence: `tex/proof.tex`, `\label{subsec:safety_proof_nn}`. -/
theorem affine_eval_mem_intervalBounds {m n : ℕ} (L : AffineLayer m n)
    {a b z : Fin m → ℝ} {aHat bHat : Fin n → ℝ}
    (hz : z ∈ box a b)
    (ha : ∀ j : Fin n, aHat j = affineIntervalBound L a b j)
    (hb : ∀ j : Fin n, bHat j = affineIntervalBound L b a j) :
    L.eval z ∈ box aHat bHat := by
  rcases mem_box_iff.mp hz with ⟨hza, hzb⟩
  refine mem_box_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [ha j, affineIntervalBound_eq_sum, AffineLayer.eval_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine add_le_add_left (Finset.sum_le_sum fun q _ ↦ ?_) _
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left (hza q) hw
    · exact mul_le_mul_of_nonpos_left (hzb q) (le_of_not_ge hw)
  · rw [hb j, affineIntervalBound_eq_sum, AffineLayer.eval_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine add_le_add_left (Finset.sum_le_sum fun q _ ↦ ?_) _
    split_ifs with hw
    · exact mul_le_mul_of_nonneg_left (hzb q) hw
    · exact mul_le_mul_of_nonpos_left (hza q) (le_of_not_ge hw)

end AffineLayerBounds

/-! ### Hidden ReLU Layer Soundness and Chain Induction -/

section ReLUAndChainSoundness

/-- Soundness of the single-layer ReLU MILP relaxation: given `zHat ∈ [step.aHat, step.bHat]`,
coordinatewise ReLU satisfies `multidimAct relu zHat ∈ [step.aNext, step.bNext]`, proved via the
three-way binary regime partition `(step.deltaMM j, step.deltaMP j, step.deltaPP j)`.

Source correspondence: `tex/proof.tex`, `\label{subsec:safety_proof_nn}`. -/
theorem relu_mem_step_box {m k : ℕ} {L : AffineLayer m k}
    {zHatLo zHatHi : Fin k → ℝ} {aPrev bPrev : Fin m → ℝ}
    (step : NNLayerStepConstraints L zHatLo zHatHi aPrev bPrev)
    {zHat : Fin k → ℝ} (hzHat : zHat ∈ box step.aHat step.bHat) :
    multidimAct relu zHat ∈ box step.aNext step.bNext := by
  rcases mem_box_iff.mp hzHat with ⟨ha_le, hb_le⟩
  refine mem_box_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [multidimAct_apply, relu_def]
    have ha1 := step.aNext_ge_aHat j
    have ha2 := step.aNext_le_shifted j
    have ha3 := step.aNext_le_upper j
    have hb1 := step.bNext_ge_bHat j
    have hb2 := step.bNext_le_shifted j
    have hb3 := step.bNext_le_upper j
    have ha0 := step.zero_le_aNext j
    have hab_next := step.aNext_le_bNext j
    have hsum := step.delta_sum_one j
    rcases step.deltaMM_binary j with hmm | hmm <;>
      rcases step.deltaMP_binary j with hmp | hmp <;>
      rcases step.deltaPP_binary j with hpp | hpp <;>
      simp only [hmm, hmp, hpp, mul_zero, mul_one, add_zero, zero_add] at ha2 ha3 hb2 hb3 hsum
    all_goals try linarith
    · have ha_eq : step.aNext j = step.aHat j := by linarith
      rw [ha_eq]
      exact le_trans (ha_le j) (le_max_left _ _)
    · have ha_eq : step.aNext j = 0 := by linarith
      rw [ha_eq]
      exact le_max_right _ _
    · have ha_eq : step.aNext j = 0 := by linarith
      rw [ha_eq]
      exact le_max_right _ _
  · simp only [multidimAct_apply, relu_def]
    have ha1 := step.aNext_ge_aHat j
    have ha2 := step.aNext_le_shifted j
    have ha3 := step.aNext_le_upper j
    have hb1 := step.bNext_ge_bHat j
    have hb2 := step.bNext_le_shifted j
    have hb3 := step.bNext_le_upper j
    have ha0 := step.zero_le_aNext j
    have hab_next := step.aNext_le_bNext j
    have hsum := step.delta_sum_one j
    rcases step.deltaMM_binary j with hmm | hmm <;>
      rcases step.deltaMP_binary j with hmp | hmp <;>
      rcases step.deltaPP_binary j with hpp | hpp <;>
      simp only [hmm, hmp, hpp, mul_zero, mul_one, add_zero, zero_add] at ha2 ha3 hb2 hb3 hsum
    all_goals try linarith
    · have hb_eq : step.bNext j = step.bHat j := by linarith
      rw [hb_eq]
      exact max_le (hb_le j) (by linarith)
    · have hb_eq : step.bNext j = step.bHat j := by linarith
      rw [hb_eq]
      exact max_le (hb_le j) (by linarith)
    · have hb_eq : step.bNext j = 0 := by linarith
      have hz_nonpos : zHat j ≤ 0 := by linarith [hb_le j]
      rw [hb_eq, max_eq_right hz_nonpos]

/-- Inductive soundness of `NNChainConstraints`: for any input `z0 ∈ [a0, b0]`, the realization
`net.realize relu z0` lies in the output hypercube `[aOut, bOut]`.

Source correspondence: `tex/proof.tex`, `\label{subsec:safety_proof_nn}`. -/
theorem nnChainConstraints_sound {m n : ℕ} {net : ANNChain m n}
    {zOutLo zOutHi : Fin n → ℝ} {a0 b0 : Fin m → ℝ} {aOut bOut : Fin n → ℝ}
    (hc : NNChainConstraints net zOutLo zOutHi a0 b0 aOut bOut)
    {z0 : Fin m → ℝ} (hz0 : z0 ∈ box a0 b0) :
    net.realize relu z0 ∈ box aOut bOut := by
  induction hc with
  | single L zOutLo zOutHi a0 b0 aOut bOut _ _ _ hAEq hBEq =>
    rw [ANNChain.realize_single]
    exact affine_eval_mem_intervalBounds L hz0 hAEq hBEq
  | cons head tail step rest ih =>
    rw [ANNChain.realize_cons]
    have hzHat : head.eval z0 ∈ box step.aHat step.bHat :=
      affine_eval_mem_intervalBounds head hz0 step.aHat_eq step.bHat_eq
    have hzNext : multidimAct relu (head.eval z0) ∈ box step.aNext step.bNext :=
      relu_mem_step_box step hzHat
    exact ih hzNext

/-- Pointwise soundness of the NN structural MILP constraints: if `concatVec x u ∈ [a0, b0]`,
then the network prediction `nnPredict net x u` lies in `[aOut, bOut]`.

Source correspondence: `tex/method.tex`, `\label{prop:constraint_nn}` and
`tex/proof.tex`, `\label{subsec:safety_proof_nn}`. -/
theorem prop_constraint_nn_point {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {zOutLo zOutHi : Fin nx → ℝ} {a0 b0 : Fin (nx + nu) → ℝ} {aOut bOut : Fin nx → ℝ}
    (hc : NNChainConstraints net zOutLo zOutHi a0 b0 aOut bOut)
    {x : Fin nx → ℝ} {u : Fin nu → ℝ}
    (hzu : concatVec x u ∈ box a0 b0) :
    nnPredict net x u ∈ box aOut bOut := by
  rw [nnPredict_def]
  exact nnChainConstraints_sound hc hzu

/-- Set-level soundness of the NN structural MILP constraints: if every pair `(x, u) ∈ Xk × Uk`
satisfies `concatVec x u ∈ [a0, b0]`, then the nominal one-step neural-network reachable set
satisfies `nnReachableSet net Xk Uk ⊆ [aOut, bOut]`.

Source correspondence: `tex/method.tex`, `\label{prop:constraint_nn}` and
`tex/proof.tex`, `\label{subsec:safety_proof_nn}`. -/
theorem prop_constraint_nn {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {zOutLo zOutHi : Fin nx → ℝ} {a0 b0 : Fin (nx + nu) → ℝ} {aOut bOut : Fin nx → ℝ}
    (hc : NNChainConstraints net zOutLo zOutHi a0 b0 aOut bOut)
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)}
    (hIn : ∀ x ∈ Xk, ∀ u ∈ Uk, concatVec x u ∈ box a0 b0) :
    nnReachableSet net Xk Uk ⊆ box aOut bOut := by
  intro xNext hxNext
  rcases mem_nnReachableSet_iff.mp hxNext with ⟨x, hx, u, hu, rfl⟩
  exact prop_constraint_nn_point hc (hIn x hx u hu)

end ReLUAndChainSoundness

end Papers.arxiv_2312_06810
