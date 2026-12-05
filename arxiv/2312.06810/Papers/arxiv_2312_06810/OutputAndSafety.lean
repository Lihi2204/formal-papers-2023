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
public import Papers.arxiv_2312_06810.InputConstraints
public import Papers.arxiv_2312_06810.NNConstraints

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Output Safety Constraints, Objective Linearization, and End-to-End Safety Guarantee

This module formalizes Sections 3.3 and 3.4 and Appendix A.3 of `arXiv:2312.06810v1`:
reachable-set Minkowski inflation, MILP obstacle avoidance (Proposition 3), $\ell_1$-tracking
objective epigraph equivalence, the end-to-end system-level safety guarantee for the MILP
tracking controller (Proposition 4), and a concrete two-layer ReLU network instantiation in `ℝ²`.

## Main declarations

- `Papers.arxiv_2312_06810.actual_state_mem_totalReachableSet`: shows `x_{k+1} ∈ ℱ(𝒳_k, 𝒰_k)`
  under bounded NN prediction error.
- `Papers.arxiv_2312_06810.totalReachableSet_subset_outputBox`: shows
  `ℱ(𝒳_k, 𝒰_k) ⊆ [x̲_{k+1}, x̄_{k+1}] ⊆ 𝒳` under `\label{eq:mip_actual_reachable}`.
- `Papers.arxiv_2312_06810.prop_constraint_output`: **Proposition 3**
  (`\label{prop:constraint_output}`, Appendix A.3), proving reachable-set containment and
  avoidance of the open obstacle interior under `\label{eq:mip_out_unsafe}`.
- `Papers.arxiv_2312_06810.prop_constraint_output_strict`: closed-box safety refinement of
  Proposition 3 under strict active-dimension separation.
- `Papers.arxiv_2312_06810.l1_box_max_bound`,
  `Papers.arxiv_2312_06810.objectiveEpigraph_exists_tight`: worst-case $\ell_1$-distance
  linearization.
- `Papers.arxiv_2312_06810.prop_safety`, `Papers.arxiv_2312_06810.prop_safety_strict`:
  **Proposition 4**, the end-to-end safety theorem combining
  Propositions 1, 2, and 3 across multi-obstacle MILP tracking problems.
- `Papers.arxiv_2312_06810.robotTwoLayerSafety_witness`: concrete 2D two-layer ReLU network
  and multi-obstacle MILP non-vacuity witness (`tex/resultRobot.tex`).

## Source correspondence

From `arXiv:2312.06810v1`:

- `tex/method.tex`: `prop_constraint_output`, `prop_constraint_output_strict`,
  `l1_box_max_bound`, `objectiveEpigraph_exists_tight`, `prop_safety`, `prop_safety_strict`.
- `tex/proof.tex`: `totalReachableSet_subset_outputBox`,
  `mip_out_unsafe_open_disjoint`.
- `tex/resultRobot.tex` (lines 9–42): `robotTwoLayerSafety_witness`.

## Formalization Notes

Under non-strict MILP inequalities and closed unsafe hypercubes
(`Set.Icc`), `[x̲_{k+1}, x̄_{k+1}]` may touch an obstacle boundary;
`prop_constraint_output` and `prop_safety` prove avoidance of open obstacle interiors (`openBox`),
while `prop_constraint_output_strict` and `prop_safety_strict` prove full closed-box safety
(`safeSet`) under strict active-dimension separation. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_06810

open NeuralNetwork

/-! ### Section 3.3 & Appendix A.3: Output Reachable Set and Obstacle Avoidance -/

section OutputConstraints

/-- If `x_k ∈ 𝒳_k`, `u_k ∈ 𝒰_k`, and `f̃(x_k, u_k) = x_{k+1} + w^x_k` with `w^x_k ∈ 𝒲_x`, then
`x_{k+1} ∈ ℱ(𝒳_k, 𝒰_k)`. -/
theorem actual_state_mem_totalReachableSet {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)}
    {xk xNext wx wxBound : Fin nx → ℝ} {uk : Fin nu → ℝ}
    (hxk : xk ∈ Xk) (huk : uk ∈ Uk)
    (hpred : nnPredict net xk uk = xNext + wx)
    (hwx : wx ∈ errorBox wxBound) :
    xNext ∈ totalReachableSet net Xk Uk wxBound := by
  rw [totalReachableSet_def, mem_minkowskiSum_iff]
  refine ⟨nnPredict net xk uk, ?_, -wx, ?_, ?_⟩
  · rw [mem_nnReachableSet_iff]
    exact ⟨xk, hxk, uk, huk, rfl⟩
  · rw [mem_errorBox_iff] at hwx ⊢
    intro i
    rw [Pi.neg_apply, abs_neg]
    exact hwx i
  · ext i
    have hi : nnPredict net xk uk i = xNext i + wx i := congr_fun hpred i
    simp [hi]

/-- Under `\label{eq:mip_actual_reachable}` and `ℱ̃(𝒳_k, 𝒰_k) ⊆ [a_{k+1}, b_{k+1}]`, the total
reachable set satisfies `ℱ(𝒳_k, 𝒰_k) ⊆ [x̲_{k+1}, x̄_{k+1}] ⊆ 𝒳`. -/
theorem totalReachableSet_subset_outputBox {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)}
    {xLo xHi wxBound aOut bOut xNextLo xNextHi : Fin nx → ℝ}
    (hNN : nnReachableSet net Xk Uk ⊆ box aOut bOut)
    (hLo : ∀ j : Fin nx, xLo j ≤ xNextLo j)
    (hHi : ∀ j : Fin nx, xNextHi j ≤ xHi j)
    (hLoEq : ∀ j : Fin nx, xNextLo j = aOut j - wxBound j)
    (hHiEq : ∀ j : Fin nx, xNextHi j = bOut j + wxBound j) :
    totalReachableSet net Xk Uk wxBound ⊆ box xNextLo xNextHi ∧
      box xNextLo xNextHi ⊆ box xLo xHi := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [totalReachableSet_def, mem_minkowskiSum_iff] at hx
    rcases hx with ⟨xTilde, hxTilde, wx, hwx, hsum⟩
    have hxTilde_box := mem_box_iff.mp (hNN hxTilde)
    rw [mem_errorBox_iff] at hwx
    rw [mem_box_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj : xTilde j + wx j = x j := congr_fun hsum j
      have hwx_j := abs_le.mp (hwx j)
      rw [hLoEq j]
      linarith [hxTilde_box.1 j, hwx_j.1]
    · have hj : xTilde j + wx j = x j := congr_fun hsum j
      have hwx_j := abs_le.mp (hwx j)
      rw [hHiEq j]
      linarith [hxTilde_box.2 j, hwx_j.2]
  · intro x hx
    rw [mem_box_iff] at hx ⊢
    exact ⟨fun j ↦ le_trans (hLo j) (hx.1 j), fun j ↦ le_trans (hx.2 j) (hHi j)⟩

private lemma exists_active_obstacle_binary {nx : ℕ} {d1 d2 : Fin nx → ℝ}
    (hd1 : ∀ j, d1 j = 0 ∨ d1 j = 1) (hd2 : ∀ j, d2 j = 0 ∨ d2 j = 1)
    (hsum : 1 ≤ ∑ j : Fin nx, (d1 j + d2 j)) :
    ∃ j : Fin nx, d1 j = 1 ∨ d2 j = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin nx)), d1 j + d2 j = 0 := by
    intro j _
    rcases hnone j with ⟨h1, h2⟩
    have h1' : d1 j = 0 := (hd1 j).resolve_right h1
    have h2' : d2 j = 0 := (hd2 j).resolve_right h2
    linarith
  have hsum0 : ∑ j : Fin nx, (d1 j + d2 j) = 0 := Finset.sum_eq_zero hzero
  linarith

/-- Under `\label{eq:mip_out_unsafe}`, `[x̲_{k+1}, x̄_{k+1}]` is disjoint from the open interior
`(x̲_u, x̄_u)` of the unsafe hypercube. -/
theorem mip_out_unsafe_open_disjoint {nx : ℕ}
    {xLo xHi xuLo xuHi xNextLo xNextHi d1 d2 : Fin nx → ℝ}
    (hHiLe : ∀ j : Fin nx, xNextHi j ≤ xHi j + (xuLo j - xHi j) * d1 j)
    (hLoGe : ∀ j : Fin nx, xLo j + (xuHi j - xLo j) * d2 j ≤ xNextLo j)
    (hd1 : ∀ j : Fin nx, d1 j = 0 ∨ d1 j = 1)
    (hd2 : ∀ j : Fin nx, d2 j = 0 ∨ d2 j = 1)
    (hsum : 1 ≤ ∑ j : Fin nx, (d1 j + d2 j)) :
    Disjoint (box xNextLo xNextHi) (openBox xuLo xuHi) := by
  rw [Set.disjoint_left]
  intro x hxBox hxOpen
  rw [mem_box_iff] at hxBox
  rw [mem_openBox_iff] at hxOpen
  rcases exists_active_obstacle_binary hd1 hd2 hsum with ⟨j, h1 | h2⟩
  · have hle := hHiLe j
    rw [h1] at hle
    have hx_le : x j ≤ xuLo j := by linarith [hxBox.2 j]
    linarith [(hxOpen j).1]
  · have hge := hLoGe j
    rw [h2] at hge
    have hx_ge : xuHi j ≤ x j := by linarith [hxBox.1 j]
    linarith [(hxOpen j).2]

/-- Under strict active-dimension separation, `[x̲_{k+1}, x̄_{k+1}]` is disjoint from the closed
unsafe hypercube `[x̲_u, x̄_u]`. -/
theorem mip_out_unsafe_closed_disjoint_of_strict {nx : ℕ}
    {xuLo xuHi xNextLo xNextHi d1 d2 : Fin nx → ℝ}
    (hd1 : ∀ j : Fin nx, d1 j = 0 ∨ d1 j = 1)
    (hd2 : ∀ j : Fin nx, d2 j = 0 ∨ d2 j = 1)
    (hsum : 1 ≤ ∑ j : Fin nx, (d1 j + d2 j))
    (hStrict1 : ∀ j : Fin nx, d1 j = 1 → xNextHi j < xuLo j)
    (hStrict2 : ∀ j : Fin nx, d2 j = 1 → xuHi j < xNextLo j) :
    Disjoint (box xNextLo xNextHi) (box xuLo xuHi) := by
  rw [Set.disjoint_left]
  intro x hxBox hxUnsafe
  rw [mem_box_iff] at hxBox hxUnsafe
  rcases exists_active_obstacle_binary hd1 hd2 hsum with ⟨j, h1 | h2⟩
  · have hlt := hStrict1 j h1
    linarith [hxBox.2 j, hxUnsafe.1 j]
  · have hlt := hStrict2 j h2
    linarith [hxBox.1 j, hxUnsafe.2 j]

/-- **Proposition 3** (`\label{prop:constraint_output}`, Appendix A.3): given
`ℱ̃(𝒳_k, 𝒰_k) ⊆ [a_{k+1}, b_{k+1}]`, bounded NN prediction error `f̃(x_k, u_k) = x_{k+1} + w^x_k`
with `w^x_k ∈ 𝒲_x`, and output constraints `\label{eq:mip_actual_reachable}` and
`\label{eq:mip_out_unsafe}`, we have
`x_{k+1} ∈ ℱ(𝒳_k, 𝒰_k) ⊆ [x̲_{k+1}, x̄_{k+1}] ⊆ 𝒳 \ (x̲_u, x̄_u)`. -/
theorem prop_constraint_output {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)}
    {xLo xHi xuLo xuHi wxBound aOut bOut : Fin nx → ℝ}
    {xk xNext wx : Fin nx → ℝ} {uk : Fin nu → ℝ}
    (hNN : nnReachableSet net Xk Uk ⊆ box aOut bOut)
    (hxk : xk ∈ Xk) (huk : uk ∈ Uk)
    (hpred : nnPredict net xk uk = xNext + wx)
    (hwx : wx ∈ errorBox wxBound)
    (obs : OutputBoxSafetyConstraints xLo xHi xuLo xuHi wxBound aOut bOut) :
    xNext ∈ totalReachableSet net Xk Uk wxBound ∧
      totalReachableSet net Xk Uk wxBound ⊆ box obs.xNextLo obs.xNextHi ∧
      box obs.xNextLo obs.xNextHi ⊆ box xLo xHi \ openBox xuLo xuHi := by
  have hx_mem := actual_state_mem_totalReachableSet hxk huk hpred hwx
  have hsub := totalReachableSet_subset_outputBox hNN obs.xLo_le_xNextLo obs.xNextHi_le_xHi
    obs.xNextLo_eq obs.xNextHi_eq
  have hdisj := mip_out_unsafe_open_disjoint obs.hi_le_below_obstacle obs.lo_ge_above_obstacle
    obs.deltaU1_binary obs.deltaU2_binary obs.deltaU_total_ge_one
  refine ⟨hx_mem, hsub.1, fun x hx ↦ ⟨hsub.2 hx, ?_⟩⟩
  exact Set.disjoint_left.mp hdisj hx

/-- Closed-box safety refinement of **Proposition 3** under strict active-dimension separation:
`[x̲_{k+1}, x̄_{k+1}] ⊆ 𝒳 \ [x̲_u, x̄_u]`. -/
theorem prop_constraint_output_strict {nx nu : ℕ} {net : ANNChain (nx + nu) nx}
    {Xk : Set (Fin nx → ℝ)} {Uk : Set (Fin nu → ℝ)}
    {xLo xHi xuLo xuHi wxBound aOut bOut : Fin nx → ℝ}
    {xk xNext wx : Fin nx → ℝ} {uk : Fin nu → ℝ}
    (hNN : nnReachableSet net Xk Uk ⊆ box aOut bOut)
    (hxk : xk ∈ Xk) (huk : uk ∈ Uk)
    (hpred : nnPredict net xk uk = xNext + wx)
    (hwx : wx ∈ errorBox wxBound)
    (obs : OutputBoxSafetyConstraints xLo xHi xuLo xuHi wxBound aOut bOut)
    (hStrict1 : ∀ j : Fin nx, obs.deltaU1 j = 1 → obs.xNextHi j < xuLo j)
    (hStrict2 : ∀ j : Fin nx, obs.deltaU2 j = 1 → xuHi j < obs.xNextLo j) :
    xNext ∈ totalReachableSet net Xk Uk wxBound ∧
      totalReachableSet net Xk Uk wxBound ⊆ box obs.xNextLo obs.xNextHi ∧
      box obs.xNextLo obs.xNextHi ⊆ box xLo xHi \ box xuLo xuHi := by
  have hx_mem := actual_state_mem_totalReachableSet hxk huk hpred hwx
  have hsub := totalReachableSet_subset_outputBox hNN obs.xLo_le_xNextLo obs.xNextHi_le_xHi
    obs.xNextLo_eq obs.xNextHi_eq
  have hdisj := mip_out_unsafe_closed_disjoint_of_strict obs.deltaU1_binary obs.deltaU2_binary
    obs.deltaU_total_ge_one hStrict1 hStrict2
  refine ⟨hx_mem, hsub.1, fun x hx ↦ ⟨hsub.2 hx, ?_⟩⟩
  exact Set.disjoint_left.mp hdisj hx

end OutputConstraints

/-! ### Section 3.4: Tracking Objective Linearization and Proposition 4 -/

section ObjectiveAndSafety

/-- Under `\label{eq:mip_objective}`, the slack sum `∑_q λ_q` upper-bounds the `ℓ_1` tracking
error `∑_q |x_q - x^r_q|` for every point `x ∈ [x̲_{k+1}, x̄_{k+1}]`
(`tex/method.tex` lines 273–287). -/
theorem l1_box_max_bound {nx : ℕ} {xNextLo xNextHi xRef : Fin nx → ℝ}
    (ep : ObjectiveEpigraphConstraints xNextLo xNextHi xRef)
    {x : Fin nx → ℝ} (hx : x ∈ box xNextLo xNextHi) :
    ∑ q : Fin nx, |x q - xRef q| ≤ ∑ q : Fin nx, ep.slack q := by
  rw [mem_box_iff] at hx
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [ep.lo_ge_neg_slack q, hx.1 q]
  · linarith [ep.hi_le_slack q, hx.2 q]

/-- Tight realization of `ObjectiveEpigraphConstraints`: setting
`λ_q = max(|x̲_{k+1, q} - x^r_q|, |x̄_{k+1, q} - x^r_q|)` satisfies `\label{eq:mip_objective}`
(`tex/method.tex` lines 279–287). -/
theorem objectiveEpigraph_exists_tight {nx : ℕ} (xNextLo xNextHi xRef : Fin nx → ℝ) :
    ∃ ep : ObjectiveEpigraphConstraints xNextLo xNextHi xRef,
      ∑ q : Fin nx, ep.slack q =
        ∑ q : Fin nx, max |xNextLo q - xRef q| |xNextHi q - xRef q| := by
  refine ⟨{
    slack := fun q ↦ max |xNextLo q - xRef q| |xNextHi q - xRef q|
    slack_nonneg := fun q ↦ le_trans (abs_nonneg _) (le_max_left _ _)
    lo_ge_neg_slack := fun q ↦ by
      have h1 : -|xNextLo q - xRef q| ≤ xNextLo q - xRef q := neg_abs_le _
      have h2 : |xNextLo q - xRef q| ≤ max |xNextLo q - xRef q| |xNextHi q - xRef q| :=
        le_max_left _ _
      linarith
    lo_le_slack := fun q ↦ le_trans (le_abs_self _) (le_max_left _ _)
    hi_ge_neg_slack := fun q ↦ by
      have h1 : -|xNextHi q - xRef q| ≤ xNextHi q - xRef q := neg_abs_le _
      have h2 : |xNextHi q - xRef q| ≤ max |xNextLo q - xRef q| |xNextHi q - xRef q| :=
        le_max_right _ _
      linarith
    hi_le_slack := fun q ↦ le_trans (le_abs_self _) (le_max_right _ _)
  }, rfl⟩

/-- **Proposition 4** (`\label{prop:safety}`, Appendix A): if `sol` is a feasible (in particular,
optimal) solution of the MILP `\label{eq:mip}` and `uk = ũ_k + w^u_k ∈ 𝒰` for any actuator
disturbance `w^u_k ∈ 𝒲_u`, then the actual next state `x_{k+1}` lies in `[x̲_{k+1}, x̄_{k+1}]`
and avoids the open interior of every obstacle hypercube `𝒳_u^{(i)}`. -/
theorem prop_safety {nx nu : ℕ} {ι : Type*} [Fintype ι]
    {net : ANNChain (nx + nu) nx}
    {yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    {xk xNext wy wx : Fin nx → ℝ}
    (hyk : yk = xk + wy) (hwy : wy ∈ errorBox wyBound)
    (hxk : xk ∈ safeSet xLo xHi xuLo xuHi)
    (hwx : wx ∈ errorBox wxBound)
    (sol : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound)
    {wu : Fin nu → ℝ} (hwu : wu ∈ errorBox wuBound)
    (huk_box : sol.input.uTilde + wu ∈ box uLo uHi)
    (hpred : nnPredict net xk (sol.input.uTilde + wu) = xNext + wx) :
    xNext ∈ box sol.output.xNextLo sol.output.xNextHi ∧
      box sol.output.xNextLo sol.output.xNextHi ⊆
        box xLo xHi \ ⋃ i, openBox (xuLo i) (xuHi i) := by
  let uk := sol.input.uTilde + wu
  have hXk_mem : xk ∈ stateUncertaintySet yk wyBound xLo xHi xuLo xuHi :=
    mem_stateUncertaintySet_of_measurement hyk hwy hxk
  have hUk_mem : uk ∈ controlUncertaintySet sol.input.uTilde wuBound uLo uHi :=
    mem_controlUncertaintySet_of_disturbance rfl hwu huk_box
  have hNN : nnReachableSet net
      (stateUncertaintySet yk wyBound xLo xHi xuLo xuHi)
      (controlUncertaintySet sol.input.uTilde wuBound uLo uHi) ⊆ box sol.aOut sol.bOut :=
    prop_constraint_nn sol.nn (fun x hx u hu ↦ prop_constraint_input_set sol.input hx hu)
  have hx_reach : xNext ∈ totalReachableSet net
      (stateUncertaintySet yk wyBound xLo xHi xuLo xuHi)
      (controlUncertaintySet sol.input.uTilde wuBound uLo uHi) wxBound :=
    actual_state_mem_totalReachableSet hXk_mem hUk_mem hpred hwx
  have hsub := totalReachableSet_subset_outputBox hNN sol.output.xLo_le_xNextLo
    sol.output.xNextHi_le_xHi sol.output.xNextLo_eq sol.output.xNextHi_eq
  refine ⟨hsub.1 hx_reach, fun x hx ↦ ⟨hsub.2 hx, ?_⟩⟩
  rw [Set.mem_iUnion]
  rintro ⟨i, hxi⟩
  have hdisj := mip_out_unsafe_open_disjoint (sol.output.hi_le_below_obstacle i)
    (sol.output.lo_ge_above_obstacle i) (sol.output.deltaU1_binary i)
    (sol.output.deltaU2_binary i) (sol.output.deltaU_total_ge_one i)
  exact Set.disjoint_left.mp hdisj hx hxi

/-- Closed-box safety refinement of **Proposition 4**: when the output
safety constraints satisfy `StrictOutputMultiSafetyConstraints`, the actual next state `x_{k+1}`
is guaranteed to lie strictly in the closed safe set `𝒳_s = 𝒳 \ ⋃_i [x̲_u^{(i)}, x̄_u^{(i)}]`. -/
theorem prop_safety_strict {nx nu : ℕ} {ι : Type*} [Fintype ι]
    {net : ANNChain (nx + nu) nx}
    {yk wyBound xLo xHi xRef wxBound zOutLo zOutHi : Fin nx → ℝ}
    {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    {xk xNext wy wx : Fin nx → ℝ}
    (hyk : yk = xk + wy) (hwy : wy ∈ errorBox wyBound)
    (hxk : xk ∈ safeSet xLo xHi xuLo xuHi)
    (hwx : wx ∈ errorBox wxBound)
    (sol : TrackingMILPConstraints net yk wyBound xLo xHi xRef wxBound zOutLo zOutHi
      xuLo xuHi uLo uHi wuBound)
    (hStrict1 : ∀ (i : ι) (j : Fin nx),
      sol.output.deltaU1 i j = 1 → sol.output.xNextHi j < xuLo i j)
    (hStrict2 : ∀ (i : ι) (j : Fin nx),
      sol.output.deltaU2 i j = 1 → xuHi i j < sol.output.xNextLo j)
    {wu : Fin nu → ℝ} (hwu : wu ∈ errorBox wuBound)
    (huk_box : sol.input.uTilde + wu ∈ box uLo uHi)
    (hpred : nnPredict net xk (sol.input.uTilde + wu) = xNext + wx) :
    xNext ∈ safeSet xLo xHi xuLo xuHi ∧
      box sol.output.xNextLo sol.output.xNextHi ⊆ safeSet xLo xHi xuLo xuHi := by
  have hbase := prop_safety hyk hwy hxk hwx sol hwu huk_box hpred
  have hbox_safe : box sol.output.xNextLo sol.output.xNextHi ⊆ safeSet xLo xHi xuLo xuHi := by
    intro x hx
    rw [mem_safeSet_iff]
    refine ⟨(hbase.2 hx).1, fun i hxi ↦ ?_⟩
    have hdisj := mip_out_unsafe_closed_disjoint_of_strict (sol.output.deltaU1_binary i)
      (sol.output.deltaU2_binary i) (sol.output.deltaU_total_ge_one i)
      (hStrict1 i) (hStrict2 i)
    exact Set.disjoint_left.mp hdisj hx hxi
  exact ⟨hbox_safe hbase.1, hbox_safe⟩

end ObjectiveAndSafety

/-! ### Section 4 Non-Vacuity Witness: Two-Layer ReLU Omnidirectional Robot Model -/

section RobotNonVacuityWitness

/-- First affine layer of the two-layer 2D omnidirectional robot ReLU network (`ℝ⁴ → ℝ⁴`). -/
def robotLayer1 : AffineLayer 4 4 where
  weight := 1
  bias := fun _ ↦ 50

/-- Second affine layer of the two-layer 2D omnidirectional robot ReLU network (`ℝ⁴ → ℝ²`). -/
def robotLayer2 : AffineLayer 4 2 where
  weight := Matrix.of fun i j ↦
    if i.val = j.val ∨ i.val + 2 = j.val then 1 else 0
  bias := fun _ ↦ -100

/-- Two-layer ReLU neural network (`ANNChain (2 + 2) 2`) for the 2D omnidirectional robot
tracking benchmark (`tex/resultRobot.tex` lines 10–41). -/
def robotNet : ANNChain (2 + 2) 2 :=
  ANNChain.cons robotLayer1 (ANNChain.single robotLayer2)

/-- Concrete non-vacuity witness instantiating the full two-layer ReLU MILP safety pipeline
(`TrackingMILPConstraints` and `prop_safety_strict`) on the 2D omnidirectional robot setup
(`𝒳 = [-1, 10]²`, `𝒰 = [-0.25, 0.25]²`, `ε^x = ε^y = ε^u = (0.05, 0.05)`, obstacle
`[2, 4] × [2, 4]`) from Section 4 (`tex/resultRobot.tex` lines 9–42). -/
theorem robotTwoLayerSafety_witness :
    ∃ (sol : TrackingMILPConstraints robotNet
      ![(0 : ℝ), 2.2] (fun _ ↦ (0.05 : ℝ))
      (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0.05 : ℝ))
      (fun _ ↦ (-10 : ℝ)) (fun _ ↦ (20 : ℝ))
      (fun _ : Unit ↦ fun _ ↦ (2 : ℝ)) (fun _ : Unit ↦ fun _ ↦ (4 : ℝ))
      (fun _ ↦ (-0.25 : ℝ)) (fun _ ↦ (0.25 : ℝ)) (fun _ ↦ (0.05 : ℝ))),
      (∀ (i : Unit) (j : Fin 2),
        sol.output.deltaU1 i j = 1 → sol.output.xNextHi j < (2 : ℝ)) ∧
      (∀ (i : Unit) (j : Fin 2),
        sol.output.deltaU2 i j = 1 → (4 : ℝ) < sol.output.xNextLo j) ∧
      (∀ (xNext wx wu : Fin 2 → ℝ),
        wx ∈ errorBox (fun _ ↦ (0.05 : ℝ)) →
        wu ∈ errorBox (fun _ ↦ (0.05 : ℝ)) →
        nnPredict robotNet ![(0 : ℝ), 2.2] (sol.input.uTilde + wu) = xNext + wx →
        xNext ∈ safeSet (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
          (fun _ : Unit ↦ fun _ ↦ (2 : ℝ)) (fun _ : Unit ↦ fun _ ↦ (4 : ℝ))) := by
  let uTilde : Fin 2 → ℝ := fun j ↦ if j = 0 then 0.2 else 0
  let a0 : Fin 4 → ℝ := ![(-0.05 : ℝ), 2.15, 0.15, -0.05]
  let b0 : Fin 4 → ℝ := ![(0.05 : ℝ), 2.25, 0.25, 0.05]
  let aHat1 : Fin 4 → ℝ := ![(49.95 : ℝ), 52.15, 50.15, 49.95]
  let bHat1 : Fin 4 → ℝ := ![(50.05 : ℝ), 52.25, 50.25, 50.05]
  let aOut : Fin 2 → ℝ := ![(0.1 : ℝ), 2.1]
  let bOut : Fin 2 → ℝ := ![(0.3 : ℝ), 2.3]
  let xNextLo : Fin 2 → ℝ := ![(0.05 : ℝ), 2.05]
  let xNextHi : Fin 2 → ℝ := ![(0.35 : ℝ), 2.35]
  let inp : InputFeasibilityConstraints ![(0 : ℝ), 2.2] (fun _ ↦ (0.05 : ℝ))
      (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
      (fun _ ↦ (-0.25 : ℝ)) (fun _ ↦ (0.25 : ℝ)) (fun _ ↦ (0.05 : ℝ)) := {
    uTilde := uTilde
    a0 := a0
    b0 := b0
    deltaA := fun _ ↦ 0
    deltaB := fun _ ↦ 0
    state_lower_eq := fun i ↦ by fin_cases i <;> norm_num [a0]
    state_upper_eq := fun i ↦ by fin_cases i <;> norm_num [b0]
    bounds_le := fun idx ↦ by fin_cases idx <;> norm_num [a0, b0]
    uTilde_lower := fun j ↦ by fin_cases j <;> norm_num [uTilde]
    uTilde_upper := fun j ↦ by fin_cases j <;> norm_num [uTilde]
    deltaA_binary := fun _ ↦ Or.inl rfl
    deltaB_binary := fun _ ↦ Or.inl rfl
    ctrl_lower_ge_uLo := fun j ↦ by fin_cases j <;> norm_num [a0]
    ctrl_lower_ge_shifted := fun j ↦ by fin_cases j <;> norm_num [a0, uTilde]
    ctrl_lower_le_uLo_bigM := fun j ↦ by fin_cases j <;> norm_num [a0, inputBigM_def]
    ctrl_lower_le_shifted_bigM := fun j ↦ by fin_cases j <;> norm_num [a0, uTilde, inputBigM_def]
    ctrl_upper_le_uHi := fun j ↦ by fin_cases j <;> norm_num [b0]
    ctrl_upper_le_shifted := fun j ↦ by fin_cases j <;> norm_num [b0, uTilde]
    ctrl_upper_ge_uHi_bigM := fun j ↦ by fin_cases j <;> norm_num [b0, inputBigM_def]
    ctrl_upper_ge_shifted_bigM := fun j ↦ by fin_cases j <;> norm_num [b0, uTilde, inputBigM_def]
  }
  let step1 : NNLayerStepConstraints robotLayer1
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (100 : ℝ)) a0 b0 := {
    aHat := aHat1
    bHat := bHat1
    aNext := aHat1
    bNext := bHat1
    deltaMM := fun _ ↦ 0
    deltaMP := fun _ ↦ 0
    deltaPP := fun _ ↦ 1
    aHat_eq := fun j ↦ by
      rw [affineIntervalBound_eq_sum]
      fin_cases j <;>
      · simp only [robotLayer1, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue]
        norm_num [aHat1, a0, b0]
    bHat_eq := fun j ↦ by
      rw [affineIntervalBound_eq_sum]
      fin_cases j <;>
      · simp only [robotLayer1, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue]
        norm_num [bHat1, a0, b0]
    zHatLo_le_aHat := fun j ↦ by fin_cases j <;> norm_num [aHat1]
    aHat_le_bHat := fun j ↦ by fin_cases j <;> norm_num [aHat1, bHat1]
    bHat_le_zHatHi := fun j ↦ by fin_cases j <;> norm_num [bHat1]
    aNext_ge_aHat := fun _ ↦ le_rfl
    aNext_le_shifted := fun j ↦ by fin_cases j <;> norm_num [aHat1]
    aNext_le_upper := fun j ↦ by fin_cases j <;> norm_num [aHat1]
    bNext_ge_bHat := fun _ ↦ le_rfl
    bNext_le_shifted := fun j ↦ by fin_cases j <;> norm_num [bHat1]
    bNext_le_upper := fun j ↦ by fin_cases j <;> norm_num [bHat1]
    zero_le_aNext := fun j ↦ by fin_cases j <;> norm_num [aHat1]
    aNext_le_bNext := fun j ↦ by fin_cases j <;> norm_num [aHat1, bHat1]
    deltaMM_binary := fun _ ↦ Or.inl rfl
    deltaMP_binary := fun _ ↦ Or.inl rfl
    deltaPP_binary := fun _ ↦ Or.inr rfl
    delta_sum_one := fun _ ↦ by norm_num
  }
  let nnC : NNChainConstraints robotNet
      (fun _ ↦ (-10 : ℝ)) (fun _ ↦ (20 : ℝ)) a0 b0 aOut bOut :=
    NNChainConstraints.cons robotLayer1 (ANNChain.single robotLayer2) step1
      (NNChainConstraints.single robotLayer2 _ _ _ _ aOut bOut
        (fun j ↦ by fin_cases j <;> norm_num [aOut])
        (fun j ↦ by fin_cases j <;> norm_num [aOut, bOut])
        (fun j ↦ by fin_cases j <;> norm_num [bOut])
        (fun j ↦ by
          rw [affineIntervalBound_eq_sum]
          fin_cases j <;>
          · simp only [robotLayer2, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
              Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              Nat.reduceEqDiff, zero_add]
            norm_num [step1, aOut, aHat1, bHat1])
        (fun j ↦ by
          rw [affineIntervalBound_eq_sum]
          fin_cases j <;>
          · simp only [robotLayer2, Fin.sum_univ_four, Matrix.of_apply, Fin.isValue,
              Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              Nat.reduceEqDiff, zero_add]
            norm_num [step1, bOut, aHat1, bHat1]))
  let outC : OutputMultiSafetyConstraints (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
      (fun _ ↦ (0.05 : ℝ)) aOut bOut
      (fun _ : Unit ↦ fun _ ↦ (2 : ℝ)) (fun _ : Unit ↦ fun _ ↦ (4 : ℝ)) := {
    xNextLo := xNextLo
    xNextHi := xNextHi
    deltaU1 := fun _ j ↦ if j = 0 then 1 else 0
    deltaU2 := fun _ _ ↦ 0
    xLo_le_xNextLo := fun j ↦ by fin_cases j <;> norm_num [xNextLo]
    xNextLo_le_xNextHi := fun j ↦ by fin_cases j <;> norm_num [xNextLo, xNextHi]
    xNextHi_le_xHi := fun j ↦ by fin_cases j <;> norm_num [xNextHi]
    xNextLo_eq := fun j ↦ by fin_cases j <;> norm_num [xNextLo, aOut]
    xNextHi_eq := fun j ↦ by fin_cases j <;> norm_num [xNextHi, bOut]
    hi_le_below_obstacle := fun _ j ↦ by fin_cases j <;> norm_num [xNextHi]
    hi_ge_below_obstacle := fun _ j ↦ by fin_cases j <;> norm_num [xNextHi]
    lo_ge_above_obstacle := fun _ j ↦ by fin_cases j <;> norm_num [xNextLo]
    lo_le_above_obstacle := fun _ j ↦ by fin_cases j <;> norm_num [xNextLo]
    deltaU1_binary := fun _ j ↦ by
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl rfl
    deltaU2_binary := fun _ _ ↦ Or.inl rfl
    deltaU_sum_le_one := fun _ j ↦ by fin_cases j <;> norm_num
    deltaU_total_ge_one := fun _ ↦ by simp
  }
  let objC : ObjectiveEpigraphConstraints xNextLo xNextHi (fun _ ↦ (1 : ℝ)) := {
    slack := ![(0.95 : ℝ), 1.35]
    slack_nonneg := fun q ↦ by fin_cases q <;> norm_num
    lo_ge_neg_slack := fun q ↦ by fin_cases q <;> norm_num [xNextLo]
    lo_le_slack := fun q ↦ by fin_cases q <;> norm_num [xNextLo]
    hi_ge_neg_slack := fun q ↦ by fin_cases q <;> norm_num [xNextHi]
    hi_le_slack := fun q ↦ by fin_cases q <;> norm_num [xNextHi]
  }
  let sol : TrackingMILPConstraints robotNet
      ![(0 : ℝ), 2.2] (fun _ ↦ (0.05 : ℝ))
      (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0.05 : ℝ))
      (fun _ ↦ (-10 : ℝ)) (fun _ ↦ (20 : ℝ))
      (fun _ : Unit ↦ fun _ ↦ (2 : ℝ)) (fun _ : Unit ↦ fun _ ↦ (4 : ℝ))
      (fun _ ↦ (-0.25 : ℝ)) (fun _ ↦ (0.25 : ℝ)) (fun _ ↦ (0.05 : ℝ)) :=
    ⟨inp, aOut, bOut, nnC, outC, objC⟩
  have hStrict1 : ∀ (i : Unit) (j : Fin 2),
      sol.output.deltaU1 i j = 1 → sol.output.xNextHi j < (2 : ℝ) := by
    intro _ j hj
    fin_cases j
    · norm_num [sol, outC, xNextHi]
    · dsimp only [sol, outC] at hj
      norm_num at hj
  have hStrict2 : ∀ (i : Unit) (j : Fin 2),
      sol.output.deltaU2 i j = 1 → (4 : ℝ) < sol.output.xNextLo j := by
    intro _ _ hj
    dsimp only [sol, outC] at hj
    norm_num at hj
  refine ⟨sol, hStrict1, hStrict2, ?_⟩
  intro xNext wx wu hwx hwu hpred
  have hxk_safe : ![(0 : ℝ), 2.2] ∈ safeSet (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (10 : ℝ))
      (fun _ : Unit ↦ fun _ ↦ (2 : ℝ)) (fun _ : Unit ↦ fun _ ↦ (4 : ℝ)) := by
    rw [mem_safeSet_iff, mem_box_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun _ hmem ↦ ?_⟩
    rw [mem_box_iff] at hmem
    have h0 := hmem.1 0
    norm_num at h0
  have huk_box : sol.input.uTilde + wu ∈ box (fun _ ↦ (-0.25 : ℝ)) (fun _ ↦ (0.25 : ℝ)) := by
    rw [mem_errorBox_iff] at hwu
    rw [mem_box_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j
      · have hj := abs_le.mp (hwu 0)
        dsimp only [sol, inp, uTilde, Pi.add_apply]
        norm_num at hj ⊢
        linarith [hj.1]
      · have hj := abs_le.mp (hwu 1)
        dsimp only [sol, inp, uTilde, Pi.add_apply]
        norm_num at hj ⊢
        linarith [hj.1]
    · fin_cases j
      · have hj := abs_le.mp (hwu 0)
        dsimp only [sol, inp, uTilde, Pi.add_apply]
        norm_num at hj ⊢
        linarith [hj.2]
      · have hj := abs_le.mp (hwu 1)
        dsimp only [sol, inp, uTilde, Pi.add_apply]
        norm_num at hj ⊢
        linarith [hj.2]
  have hyk0 : ![(0 : ℝ), 2.2] = ![(0 : ℝ), 2.2] + (0 : Fin 2 → ℝ) := by
    ext i; simp
  exact (prop_safety_strict hyk0 (by rw [mem_errorBox_iff]; intro i; norm_num) hxk_safe
    hwx sol hStrict1 hStrict2 hwu huk_box hpred).1

end RobotNonVacuityWitness

end Papers.arxiv_2312_06810
