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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary-Contact Counterexamples for Propositions 3 and 4

This module constructs concrete one-dimensional (`n_x = 1`, `n_u = 1`) counterexamples on genuine
`NeuralNetwork.ANNChain` and `Set.Icc` carriers demonstrating that the non-strict MILP obstacle
avoidance inequalities in Propositions 3 (`prop:constraint_output`)
and 4 (`prop:safety`) of `arXiv:2312.06810v1` permit the output reachable hypercube
`[x̲_{k+1}, x̄_{k+1}]` to touch the boundary of a closed unsafe hypercube `𝒳_u = [x̲_u, x̄_u]`.

## Main declarations

- `Papers.arxiv_2312_06810.counterexampleNet`: 1-layer affine neural network realizing
  `f̃(x, u) = x + u` on `ℝ¹ × ℝ¹`.
- `Papers.arxiv_2312_06810.prop3_boundary_contact_counterexample`: concrete witness for
  Proposition 3 where `[x̲_{k+1}, x̄_{k+1}] = [2, 4]` satisfies all constraints of
  `OutputBoxSafetyConstraints` with `δ^u_1 = 1`, `δ^u_2 = 0`, yet `4 ∈ [2, 4] ∩ [4, 6]`, so
  `[x̲_{k+1}, x̄_{k+1}] ⊈ 𝒳_s`.
- `Papers.arxiv_2312_06810.prop4_boundary_contact_counterexample`: concrete witness for
  Proposition 4 where `ũ_k = u_k = 2 ∈ 𝒰` yields a feasible (and optimal) solution of
  `TrackingMILPConstraints` with `[x̲_{k+1}, x̄_{k+1}] = [4, 4]`, `δ^u_1 = 1`, `δ^u_2 = 0`,
  while the actual next state `x_{k+1} = f̃(x_k, u_k) = 4 ∈ 𝒳_u` violates `x_{k+1} ∈ 𝒳_s`.

## Source correspondence

From `arXiv:2312.06810v1`:

- `tex/method.tex` (`\label{prop:constraint_output}`, lines 227–254; `\label{eq:mip_out_unsafe}`,
  lines 236–252): `prop3_boundary_contact_counterexample`.
- `tex/method.tex` (`\label{prop:safety}`, lines 305–307) and `tex/proof.tex` (lines 142–149):
  `prop4_boundary_contact_counterexample`.
-/

public section

namespace Papers.arxiv_2312_06810

open NeuralNetwork

section CounterexampleSetup

/-- State-space lower bound `x̲ = [0]` for `𝒳 = [0, 10]`. -/
def counterexampleXLo : Fin 1 → ℝ := fun _ ↦ 0

/-- State-space upper bound `x̄ = [10]` for `𝒳 = [0, 10]`. -/
def counterexampleXHi : Fin 1 → ℝ := fun _ ↦ 10

/-- Control-space lower bound `u̲ = [-2]` for `𝒰 = [-2, 2]` (admitting both `u_k = 1` in
Proposition 3 and `u_k = 2` in Proposition 4). -/
def counterexampleULo : Fin 1 → ℝ := fun _ ↦ -2

/-- Control-space upper bound `ū = [2]` for `𝒰 = [-2, 2]`. -/
def counterexampleUHi : Fin 1 → ℝ := fun _ ↦ 2

/-- Closed unsafe hypercube lower bound `x̲_u = [4]` for `𝒳_u = [4, 6]`. -/
def counterexampleXuLo : Fin 1 → ℝ := fun _ ↦ 4

/-- Closed unsafe hypercube upper bound `x̄_u = [6]` for `𝒳_u = [4, 6]`. -/
def counterexampleXuHi : Fin 1 → ℝ := fun _ ↦ 6

/-- Zero disturbance bound `0 ∈ ℝ¹` used for `ε^x = ε^y = ε^u = 0`. -/
def counterexampleZeroVec : Fin 1 → ℝ := fun _ ↦ 0

/-- Single affine layer `ℝ² → ℝ¹` with weights `[1, 1]` and bias `0`. -/
def counterexampleLayer : AffineLayer (1 + 1) 1 where
  weight := fun _ _ ↦ 1
  bias := fun _ ↦ 0

/-- One-layer neural network `ANNChain.single counterexampleLayer` realizing `f̃(x, u) = x + u`. -/
def counterexampleNet : ANNChain (1 + 1) 1 :=
  ANNChain.single counterexampleLayer

/-- Actual safe state `x_k = [2] ∈ 𝒳_s = [0, 10] \ [4, 6]`. -/
def counterexampleXk : Fin 1 → ℝ := fun _ ↦ 2

/-- Exact state measurement `y_k = [2]` (`ε^y = 0`). -/
def counterexampleYk : Fin 1 → ℝ := fun _ ↦ 2

/-- Nominal and actual control `ũ_k = u_k = [1]` used in the Proposition 3 witness. -/
def counterexampleUk1 : Fin 1 → ℝ := fun _ ↦ 1

/-- Nominal and actual control `ũ_k = u_k = [2]` used in the Proposition 4 witness. -/
def counterexampleUk2 : Fin 1 → ℝ := fun _ ↦ 2

/-- Boundary contact state `[4] ∈ [4, 6] = 𝒳_u`. -/
def counterexampleBoundaryPt : Fin 1 → ℝ := fun _ ↦ 4

/-- Evaluating `counterexampleNet` on `(x, u)` yields `x + u`. -/
theorem counterexample_nnPredict_eq (x u : Fin 1 → ℝ) :
    nnPredict counterexampleNet x u = x + u := by
  ext i
  fin_cases i
  rw [nnPredict_def]
  change counterexampleLayer.eval (concatVec x u) 0 = (x + u) 0
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [h0, h1, concatVec_castAdd, concatVec_natAdd]
  change (1 : ℝ) * x 0 + (1 : ℝ) * u 0 + 0 = x 0 + u 0
  ring

/-- The state `x_k = [2]` lies in the safe set `𝒳_s = [0, 10] \ [4, 6]`. -/
theorem counterexampleXk_mem_safeSet :
    counterexampleXk ∈ safeSet counterexampleXLo counterexampleXHi
      (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi) := by
  rw [mem_safeSet_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_box_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · fin_cases i
        norm_num [counterexampleXLo, counterexampleXk, counterexampleXHi]
  · intro _ hmem
    rw [mem_box_iff] at hmem
    have hlo : (4 : ℝ) ≤ 2 := hmem.1 0
    linarith

/-- The boundary point `[4]` lies in the closed unsafe set `𝒳_u = [4, 6]` and hence is not in
`𝒳_s = [0, 10] \ [4, 6]`. -/
theorem counterexampleBoundaryPt_not_mem_safeSet :
    counterexampleBoundaryPt ∉ safeSet counterexampleXLo counterexampleXHi
      (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi) := by
  rw [mem_safeSet_iff]
  rintro ⟨_, hnot⟩
  apply hnot ()
  rw [mem_box_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · fin_cases i
      norm_num [counterexampleBoundaryPt, counterexampleXuLo, counterexampleXuHi]

/-- With `y_k = [2]` and `ε^y = 0`, `x_k = [2]` belongs to `𝒳_k`. -/
theorem counterexampleXk_mem_stateUncertaintySet :
    counterexampleXk ∈ stateUncertaintySet counterexampleYk counterexampleZeroVec
      counterexampleXLo counterexampleXHi
      (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi) := by
  rw [stateUncertaintySet_def]
  refine ⟨?_, counterexampleXk_mem_safeSet⟩
  rw [mem_minkowskiSum_iff]
  refine ⟨counterexampleYk, Set.mem_singleton _, 0, ?_, ?_⟩
  · refine ⟨0, ?_, neg_zero⟩
    rw [mem_errorBox_iff]
    intro i
    fin_cases i
    norm_num [counterexampleZeroVec]
  · ext i
    fin_cases i
    norm_num [counterexampleYk, counterexampleXk]

/-- With `ε^u = 0`, any admissible control `u ∈ [u̲, ū]` belongs to `𝒰_k(u)`. -/
private lemma mem_controlUncertaintySet_of_mem_box {u : Fin 1 → ℝ}
    (hu : u ∈ box counterexampleULo counterexampleUHi) :
    u ∈ controlUncertaintySet u counterexampleZeroVec counterexampleULo counterexampleUHi := by
  rw [controlUncertaintySet_def]
  refine ⟨?_, hu⟩
  rw [mem_minkowskiSum_iff]
  refine ⟨u, Set.mem_singleton _, 0, ?_, add_zero u⟩
  rw [mem_errorBox_iff]
  intro i
  fin_cases i
  norm_num [counterexampleZeroVec]

/-- With `ũ_k = [1]` and `ε^u = 0`, `u_k = [1]` belongs to `𝒰_k([1])`. -/
theorem counterexampleUk1_mem_controlUncertaintySet :
    counterexampleUk1 ∈ controlUncertaintySet counterexampleUk1 counterexampleZeroVec
      counterexampleULo counterexampleUHi := by
  apply mem_controlUncertaintySet_of_mem_box
  rw [mem_box_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · fin_cases i
      norm_num [counterexampleUk1, counterexampleULo, counterexampleUHi]

/-- With `ũ_k = [2]` and `ε^u = 0`, `u_k = [2]` belongs to `𝒰_k([2])`. -/
theorem counterexampleUk2_mem_controlUncertaintySet :
    counterexampleUk2 ∈ controlUncertaintySet counterexampleUk2 counterexampleZeroVec
      counterexampleULo counterexampleUHi := by
  apply mem_controlUncertaintySet_of_mem_box
  rw [mem_box_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · fin_cases i
      norm_num [counterexampleUk2, counterexampleULo, counterexampleUHi]

end CounterexampleSetup

section Proposition3Counterexample

/-- For `y_k = [2]`, `ũ_k = [1]`, and zero disturbances, the nominal reachable set `ℱ̃(𝒳_k, 𝒰_k)`
is contained in the over-approximating hypercube `[a_{k+1}, b_{k+1}] = [2, 4]`. -/
theorem counterexampleProp3_nnReachableSet_subset :
    nnReachableSet counterexampleNet
        (stateUncertaintySet counterexampleYk counterexampleZeroVec
          counterexampleXLo counterexampleXHi
          (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi))
        (controlUncertaintySet counterexampleUk1 counterexampleZeroVec
          counterexampleULo counterexampleUHi) ⊆
      box (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ : Fin 1 ↦ (4 : ℝ)) := by
  intro xNext hxNext
  rw [mem_nnReachableSet_iff] at hxNext
  rcases hxNext with ⟨x, hx, u, hu, rfl⟩
  rw [stateUncertaintySet_def] at hx
  rcases hx with ⟨hxMeas, _⟩
  rw [mem_minkowskiSum_iff] at hxMeas
  rcases hxMeas with ⟨y, hy, wNeg, ⟨wy, hwy, rfl⟩, hyx⟩
  rw [Set.mem_singleton_iff] at hy
  rw [mem_errorBox_iff] at hwy
  rw [controlUncertaintySet_def] at hu
  rcases hu with ⟨huAct, _⟩
  rw [mem_minkowskiSum_iff] at huAct
  rcases huAct with ⟨uT, huT, wu, hwu, huu⟩
  rw [Set.mem_singleton_iff] at huT
  rw [mem_errorBox_iff] at hwu
  rw [counterexample_nnPredict_eq, mem_box_iff]
  have hx0 : x 0 = 2 := by
    have h0 := congrFun hyx 0
    have hwy0 : |wy 0| ≤ 0 := by simpa [counterexampleZeroVec] using hwy 0
    have hwy_eq : wy 0 = 0 := abs_nonpos_iff.mp hwy0
    subst hy
    simp [counterexampleYk, hwy_eq] at h0
    linarith
  have hu0 : u 0 = 1 := by
    have h0 := congrFun huu 0
    have hwu0 : |wu 0| ≤ 0 := by simpa [counterexampleZeroVec] using hwu 0
    have hwu_eq : wu 0 = 0 := abs_nonpos_iff.mp hwu0
    subst huT
    simp [counterexampleUk1, hwu_eq] at h0
    linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    simp [hx0, hu0]
  · fin_cases i
    simp [hx0, hu0]
    linarith

/-- **Counterexample to Proposition 3 (`prop:constraint_output`)**:
With `𝒳 = [0, 10]`, `𝒳_u = [4, 6]`, `ε^x = 0`, `a_{k+1} = [2]`, and `b_{k+1} = [4]`, the
assignment `x̲_{k+1} = [2]`, `x̄_{k+1} = [4]`, `δ^u_1 = [1]`, `δ^u_2 = [0]` satisfies every
constraint of `OutputBoxSafetyConstraints` (`\label{eq:mip_actual_reachable}` and
`\label{eq:mip_out_unsafe}`), yet `[x̲_{k+1}, x̄_{k+1}] = [2, 4]` intersects `[4, 6]` at `[4]`
and therefore is not a subset of `𝒳_s = [0, 10] \ [4, 6]`. -/
theorem prop3_boundary_contact_counterexample :
    ∃ obs : OutputBoxSafetyConstraints counterexampleXLo counterexampleXHi
        counterexampleXuLo counterexampleXuHi counterexampleZeroVec
        (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ : Fin 1 ↦ (4 : ℝ)),
      obs.xNextLo = (fun _ ↦ 2) ∧
      obs.xNextHi = (fun _ ↦ 4) ∧
      obs.deltaU1 = (fun _ ↦ 1) ∧
      obs.deltaU2 = (fun _ ↦ 0) ∧
      ¬ (box obs.xNextLo obs.xNextHi ⊆
        safeSet counterexampleXLo counterexampleXHi
          (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi)) := by
  refine ⟨{
    xNextLo := fun _ ↦ 2
    xNextHi := fun _ ↦ 4
    deltaU1 := fun _ ↦ 1
    deltaU2 := fun _ ↦ 0
    xLo_le_xNextLo := fun j ↦ by fin_cases j; norm_num [counterexampleXLo]
    xNextLo_le_xNextHi := fun j ↦ by fin_cases j; norm_num
    xNextHi_le_xHi := fun j ↦ by fin_cases j; norm_num [counterexampleXHi]
    xNextLo_eq := fun j ↦ by fin_cases j; norm_num [counterexampleZeroVec]
    xNextHi_eq := fun j ↦ by fin_cases j; norm_num [counterexampleZeroVec]
    hi_le_below_obstacle := fun j ↦ by
      fin_cases j; norm_num [counterexampleXHi, counterexampleXuLo]
    hi_ge_below_obstacle := fun j ↦ by
      fin_cases j; norm_num [counterexampleXLo, counterexampleXuLo]
    lo_ge_above_obstacle := fun j ↦ by
      fin_cases j; norm_num [counterexampleXLo, counterexampleXuHi]
    lo_le_above_obstacle := fun j ↦ by
      fin_cases j; norm_num [counterexampleXHi, counterexampleXuHi]
    deltaU1_binary := fun _ ↦ Or.inr rfl
    deltaU2_binary := fun _ ↦ Or.inl rfl
    deltaU_sum_le_one := fun j ↦ by fin_cases j; norm_num
    deltaU_total_ge_one := by norm_num
  }, rfl, rfl, rfl, rfl, ?_⟩
  intro hsub
  apply counterexampleBoundaryPt_not_mem_safeSet
  apply hsub
  rw [mem_box_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    · fin_cases i
      norm_num [counterexampleBoundaryPt]

end Proposition3Counterexample

section Proposition4Counterexample

private lemma counterexample_affineIntervalBound_four :
    affineIntervalBound counterexampleLayer
      (concatVec counterexampleXk counterexampleUk2)
      (concatVec counterexampleXk counterexampleUk2) 0 = 4 := by
  rw [affineIntervalBound_def, dotProduct, Fin.sum_univ_two]
  have hnonneg : ∀ q : Fin (1 + 1), (0 : ℝ) ≤ counterexampleLayer.weight 0 q := by
    intro q
    fin_cases q <;> norm_num [counterexampleLayer]
  have hmul : ∀ q : Fin (1 + 1),
      ((signSelectMatrix (counterexampleLayer.weight 0)).mulVec
        (concatVec (concatVec counterexampleXk counterexampleUk2)
          (concatVec counterexampleXk counterexampleUk2))) q =
      (concatVec counterexampleXk counterexampleUk2) q := by
    intro q
    rw [Matrix.mulVec, dotProduct]
    have hrow : ∀ r : Fin ((1 + 1) + (1 + 1)),
        signSelectMatrix (counterexampleLayer.weight 0) q r *
          concatVec (concatVec counterexampleXk counterexampleUk2)
            (concatVec counterexampleXk counterexampleUk2) r =
        if r = Fin.castAdd (1 + 1) q then
          (concatVec counterexampleXk counterexampleUk2) q
        else 0 := by
      intro r
      rw [signSelectMatrix_apply, signSelectCol_of_nonneg (hnonneg q)]
      split_ifs with hr
      · subst hr
        rw [concatVec_castAdd, one_mul]
      · rw [zero_mul]
    simp_rw [hrow]
    rw [Finset.sum_ite_eq']
    simp
  rw [hmul 0, hmul 1]
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [h0, h1, concatVec_castAdd, concatVec_natAdd]
  norm_num [counterexampleLayer, counterexampleXk, counterexampleUk2]

/-- **Counterexample to Proposition 4 (`prop:safety`)**:
For `x_k = y_k = [2] ∈ 𝒳_s`, `𝒳 = [0, 10]`, `𝒰 = [-2, 2]`, `𝒳_u = [4, 6]`, `ε^x = ε^y = ε^u = 0`,
and `f̃(x, u) = x + u`, the control `ũ_k = u_k = [2] ∈ 𝒰` yields a feasible (and optimal)
solution of `TrackingMILPConstraints` with `x̲_{k+1} = x̄_{k+1} = [4]`,
`δ^u_1 = [1]`, and `δ^u_2 = [0]`, yet the resulting next state `x_{k+1} = f̃(x_k, u_k) = [4]`
lies on the boundary of `𝒳_u = [4, 6]` and violates `x_{k+1} ∈ 𝒳_s`. -/
theorem prop4_boundary_contact_counterexample :
    ∃ sol : TrackingMILPConstraints counterexampleNet counterexampleYk counterexampleZeroVec
        counterexampleXLo counterexampleXHi counterexampleBoundaryPt counterexampleZeroVec
        counterexampleXLo counterexampleXHi
        (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi)
        counterexampleULo counterexampleUHi counterexampleZeroVec,
      sol.input.uTilde = counterexampleUk2 ∧
      sol.input.uTilde ∈ box counterexampleULo counterexampleUHi ∧
      sol.output.xNextLo = (fun _ ↦ 4) ∧
      sol.output.xNextHi = (fun _ ↦ 4) ∧
      sol.output.deltaU1 = (fun _ _ ↦ 1) ∧
      sol.output.deltaU2 = (fun _ _ ↦ 0) ∧
      sol.objectiveValue = 0 ∧
      nnPredict counterexampleNet counterexampleXk counterexampleUk2 ∉
        safeSet counterexampleXLo counterexampleXHi
          (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi) := by
  let a0Vec : Fin (1 + 1) → ℝ := concatVec counterexampleXk counterexampleUk2
  let inp : InputFeasibilityConstraints counterexampleYk counterexampleZeroVec
      counterexampleXLo counterexampleXHi counterexampleULo counterexampleUHi
      counterexampleZeroVec := {
    uTilde := counterexampleUk2
    a0 := a0Vec
    b0 := a0Vec
    deltaA := fun _ ↦ 0
    deltaB := fun _ ↦ 0
    state_lower_eq := fun i ↦ by
      fin_cases i
      change concatVec counterexampleXk counterexampleUk2 (Fin.castAdd 1 0) = _
      rw [concatVec_castAdd]
      norm_num [counterexampleXk, counterexampleXLo, counterexampleYk, counterexampleZeroVec]
    state_upper_eq := fun i ↦ by
      fin_cases i
      change concatVec counterexampleXk counterexampleUk2 (Fin.castAdd 1 0) = _
      rw [concatVec_castAdd]
      norm_num [counterexampleXk, counterexampleXHi, counterexampleYk, counterexampleZeroVec]
    bounds_le := fun _ ↦ le_rfl
    uTilde_lower := fun j ↦ by
      fin_cases j; norm_num [counterexampleULo, counterexampleUk2]
    uTilde_upper := fun j ↦ by
      fin_cases j; norm_num [counterexampleUHi, counterexampleUk2]
    deltaA_binary := fun _ ↦ Or.inl rfl
    deltaB_binary := fun _ ↦ Or.inl rfl
    ctrl_lower_ge_uLo := fun j ↦ by
      fin_cases j
      change _ ≤ concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0)
      rw [concatVec_natAdd]
      norm_num [counterexampleULo, counterexampleUk2]
    ctrl_lower_ge_shifted := fun j ↦ by
      fin_cases j
      change _ ≤ concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0)
      rw [concatVec_natAdd]
      norm_num [counterexampleUk2, counterexampleZeroVec]
    ctrl_lower_le_uLo_bigM := fun j ↦ by
      fin_cases j
      change concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0) ≤ _
      rw [concatVec_natAdd, inputBigM_def]
      norm_num [counterexampleUk2, counterexampleULo, counterexampleUHi, counterexampleZeroVec]
    ctrl_lower_le_shifted_bigM := fun j ↦ by
      fin_cases j
      change concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0) ≤ _
      rw [concatVec_natAdd, inputBigM_def]
      norm_num [counterexampleUk2, counterexampleULo, counterexampleUHi, counterexampleZeroVec]
    ctrl_upper_le_uHi := fun j ↦ by
      fin_cases j
      change concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0) ≤ _
      rw [concatVec_natAdd]
      norm_num [counterexampleUHi, counterexampleUk2]
    ctrl_upper_le_shifted := fun j ↦ by
      fin_cases j
      change concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0) ≤ _
      rw [concatVec_natAdd]
      norm_num [counterexampleUk2, counterexampleZeroVec]
    ctrl_upper_ge_uHi_bigM := fun j ↦ by
      fin_cases j
      change _ ≤ concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0)
      rw [concatVec_natAdd, inputBigM_def]
      norm_num [counterexampleUk2, counterexampleULo, counterexampleUHi, counterexampleZeroVec]
    ctrl_upper_ge_shifted_bigM := fun j ↦ by
      fin_cases j
      change _ ≤ concatVec counterexampleXk counterexampleUk2 (Fin.natAdd 1 0)
      rw [concatVec_natAdd, inputBigM_def]
      norm_num [counterexampleUk2, counterexampleULo, counterexampleUHi, counterexampleZeroVec]
  }
  let nnCon : NNChainConstraints counterexampleNet counterexampleXLo counterexampleXHi
      inp.a0 inp.b0 (fun _ ↦ 4) (fun _ ↦ 4) :=
    NNChainConstraints.single counterexampleLayer counterexampleXLo counterexampleXHi
      inp.a0 inp.b0 (fun _ ↦ 4) (fun _ ↦ 4)
      (fun j ↦ by fin_cases j; norm_num [counterexampleXLo])
      (fun j ↦ by fin_cases j; norm_num)
      (fun j ↦ by fin_cases j; norm_num [counterexampleXHi])
      (fun j ↦ by fin_cases j; exact counterexample_affineIntervalBound_four.symm)
      (fun j ↦ by fin_cases j; exact counterexample_affineIntervalBound_four.symm)
  let outCon : OutputMultiSafetyConstraints counterexampleXLo counterexampleXHi
      counterexampleZeroVec (fun _ ↦ 4) (fun _ ↦ 4)
      (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi) := {
    xNextLo := fun _ ↦ 4
    xNextHi := fun _ ↦ 4
    deltaU1 := fun _ _ ↦ 1
    deltaU2 := fun _ _ ↦ 0
    xLo_le_xNextLo := fun j ↦ by fin_cases j; norm_num [counterexampleXLo]
    xNextLo_le_xNextHi := fun j ↦ by fin_cases j; norm_num
    xNextHi_le_xHi := fun j ↦ by fin_cases j; norm_num [counterexampleXHi]
    xNextLo_eq := fun j ↦ by fin_cases j; norm_num [counterexampleZeroVec]
    xNextHi_eq := fun j ↦ by fin_cases j; norm_num [counterexampleZeroVec]
    hi_le_below_obstacle := fun _ j ↦ by
      fin_cases j; norm_num [counterexampleXHi, counterexampleXuLo]
    hi_ge_below_obstacle := fun _ j ↦ by
      fin_cases j; norm_num [counterexampleXLo, counterexampleXuLo]
    lo_ge_above_obstacle := fun _ j ↦ by
      fin_cases j; norm_num [counterexampleXLo, counterexampleXuHi]
    lo_le_above_obstacle := fun _ j ↦ by
      fin_cases j; norm_num [counterexampleXHi, counterexampleXuHi]
    deltaU1_binary := fun _ _ ↦ Or.inr rfl
    deltaU2_binary := fun _ _ ↦ Or.inl rfl
    deltaU_sum_le_one := fun _ j ↦ by fin_cases j; norm_num
    deltaU_total_ge_one := fun _ ↦ by norm_num
  }
  let objCon : ObjectiveEpigraphConstraints outCon.xNextLo outCon.xNextHi
      counterexampleBoundaryPt := {
    slack := fun _ ↦ 0
    slack_nonneg := fun q ↦ by fin_cases q; norm_num
    lo_ge_neg_slack := fun q ↦ by fin_cases q; norm_num [outCon, counterexampleBoundaryPt]
    lo_le_slack := fun q ↦ by fin_cases q; norm_num [outCon, counterexampleBoundaryPt]
    hi_ge_neg_slack := fun q ↦ by fin_cases q; norm_num [outCon, counterexampleBoundaryPt]
    hi_le_slack := fun q ↦ by fin_cases q; norm_num [outCon, counterexampleBoundaryPt]
  }
  let sol : TrackingMILPConstraints counterexampleNet counterexampleYk counterexampleZeroVec
      counterexampleXLo counterexampleXHi counterexampleBoundaryPt counterexampleZeroVec
      counterexampleXLo counterexampleXHi
      (fun _ : Unit ↦ counterexampleXuLo) (fun _ : Unit ↦ counterexampleXuHi)
      counterexampleULo counterexampleUHi counterexampleZeroVec := {
    input := inp
    aOut := fun _ ↦ 4
    bOut := fun _ ↦ 4
    nn := nnCon
    output := outCon
    objective := objCon
  }
  refine ⟨sol, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [mem_box_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · fin_cases i
        norm_num [sol, inp, counterexampleUk2, counterexampleULo, counterexampleUHi]
  · rw [TrackingMILPConstraints.objectiveValue_def]
    simp [sol, objCon]
  · have hpred : nnPredict counterexampleNet counterexampleXk counterexampleUk2 =
        counterexampleBoundaryPt := by
      rw [counterexample_nnPredict_eq]
      ext i
      fin_cases i
      norm_num [counterexampleXk, counterexampleUk2, counterexampleBoundaryPt]
    rw [hpred]
    exact counterexampleBoundaryPt_not_mem_safeSet

end Proposition4Counterexample

end Papers.arxiv_2312_06810
