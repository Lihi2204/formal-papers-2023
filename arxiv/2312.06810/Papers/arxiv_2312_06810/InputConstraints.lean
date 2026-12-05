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
# Input Feasibility MILP Constraints (Proposition 1)

This module formalizes Section 3.1 and Appendix A.1 of `arXiv:2312.06810v1`, proving that the
linear and
big-M mixed-integer constraints `\label{eq:mip_input_x}` and `\label{eq:mip_input_u}` enclose
the state uncertainty set `𝒳_k`, the control uncertainty set `𝒰_k(ũ_k)`, and the true
concatenated neural-network input `z_0 = [x_kᵀ, u_kᵀ]ᵀ` inside `[a_0, b_0]`.

## Main declarations

- `Papers.arxiv_2312_06810.mem_stateUncertaintySet_of_measurement`: membership `x_k ∈ 𝒳_k` from
  bounded measurement noise `y_k = x_k + w^y_k` and `x_k ∈ 𝒳_s`.
- `Papers.arxiv_2312_06810.mem_controlUncertaintySet_of_disturbance`: membership `u_k ∈ 𝒰_k(ũ_k)`
  from bounded actuator disturbance `u_k = ũ_k + w^u_k` and `u_k ∈ 𝒰`.
- `Papers.arxiv_2312_06810.stateUncertaintySet_subset_inputBox`: enclosure of `𝒳_k` in the
  state slice `[a_{0, 1:n_x}, b_{0, 1:n_x}]`.
- `Papers.arxiv_2312_06810.mip_input_u_lower_eq_max`,
  `Papers.arxiv_2312_06810.mip_input_u_upper_eq_min`: big-M linearization equivalence
  `a_{0, n_x+j} = max(u̲_j, ũ_{k,j} - ε^u_j)` and `b_{0, n_x+j} = min(ū_j, ũ_{k,j} + ε^u_j)`.
- `Papers.arxiv_2312_06810.controlUncertaintySet_subset_inputBox`: enclosure of `𝒰_k(ũ_k)` in
  the control slice `[a_{0, (n_x+1):(n_x+n_u)}, b_{0, (n_x+1):(n_x+n_u)}]`.
- `Papers.arxiv_2312_06810.prop_constraint_input_set`,
  `prop_constraint_input`: set-level enclosure and Proposition 1 showing `z_0 = [x_kᵀ, u_kᵀ]ᵀ ∈
  [a_0, b_0]`.

## Source correspondence

From `arXiv:2312.06810v1`:

- `tex/method.tex` Section 3.1 (`\label{subsec:constraint_input}`, lines 61–104):
  Proposition 1, and the set inclusions `𝒳_k ⊆ [a_{0, 1:n_x}, b_{0, 1:n_x}]` and
  `𝒰_k ⊆ [a_{0, (n_x+1):(n_x+n_u)}, b_{0, (n_x+1):(n_x+n_u)}]`.
- `tex/proof.tex` Appendix A.1 (`\label{subsec:safety_proof_input}`, lines 4–45):
  Proof of Proposition 1.
-/

public section

namespace Papers.arxiv_2312_06810

/-- If `y_k = x_k + w^y_k` with `w^y_k ∈ 𝒲_y` and
`x_k ∈ 𝒳_s`, then `x_k` lies in the state uncertainty set
`𝒳_k = (y_k ⊕ (-𝒲_y)) ∩ 𝒳_s` (`\label{eq:OP_input}`, Appendix A.1). -/
theorem mem_stateUncertaintySet_of_measurement {nx : ℕ} {ι : Type*}
    {xk yk wy wyBound xLo xHi : Fin nx → ℝ} {xuLo xuHi : ι → Fin nx → ℝ}
    (hyk : yk = xk + wy) (hwy : wy ∈ errorBox wyBound)
    (hxk : xk ∈ safeSet xLo xHi xuLo xuHi) :
    xk ∈ stateUncertaintySet yk wyBound xLo xHi xuLo xuHi := by
  rw [stateUncertaintySet_def]
  refine ⟨?_, hxk⟩
  rw [mem_minkowskiSum_iff]
  refine ⟨yk, Set.mem_singleton yk, -wy, ⟨wy, hwy, rfl⟩, ?_⟩
  ext i
  have hi : yk i = xk i + wy i := congr_fun hyk i
  simp [hi]

/-- If `u_k = ũ_k + w^u_k` with `w^u_k ∈ 𝒲_u` and
`u_k ∈ 𝒰`, then `u_k` lies in the control uncertainty set
`𝒰_k(ũ_k) = (ũ_k ⊕ 𝒲_u) ∩ 𝒰` (`\label{eq:OP_input}`, Appendix A.1). -/
theorem mem_controlUncertaintySet_of_disturbance {nu : ℕ}
    {uk uTilde wu uLo uHi wuBound : Fin nu → ℝ}
    (huk : uk = uTilde + wu) (hwu : wu ∈ errorBox wuBound)
    (huk_box : uk ∈ box uLo uHi) :
    uk ∈ controlUncertaintySet uTilde wuBound uLo uHi := by
  rw [controlUncertaintySet_def]
  refine ⟨?_, huk_box⟩
  rw [mem_minkowskiSum_iff]
  exact ⟨uTilde, Set.mem_singleton uTilde, wu, hwu, huk.symm⟩

/-- Under `\label{eq:mip_input_x}`, the state uncertainty set `𝒳_k` is contained in the state
slice `[a_{0, 1:n_x}, b_{0, 1:n_x}]` (`tex/method.tex` line 93, Appendix A.1). -/
theorem stateUncertaintySet_subset_inputBox {nx nu : ℕ} {ι : Type*}
    {yk wyBound xLo xHi : Fin nx → ℝ} {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound) :
    stateUncertaintySet yk wyBound xLo xHi xuLo xuHi ⊆
      box (fun i ↦ hc.a0 (Fin.castAdd nu i)) (fun i ↦ hc.b0 (Fin.castAdd nu i)) := by
  intro x hx
  rw [stateUncertaintySet_def] at hx
  rcases hx with ⟨hsum, hsafe⟩
  rw [mem_safeSet_iff, mem_box_iff] at hsafe
  rcases hsafe with ⟨⟨hx_lo, hx_hi⟩, _⟩
  rw [mem_minkowskiSum_iff] at hsum
  rcases hsum with ⟨y', hy', z, hz, hyz⟩
  rw [Set.mem_singleton_iff] at hy'
  rw [hy'] at hyz
  rcases hz with ⟨wy, hwy, rfl⟩
  rw [mem_errorBox_iff] at hwy
  rw [mem_box_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hxi : yk i + -wy i = x i := congr_fun hyz i
    have hwy_i := abs_le.mp (hwy i)
    rw [hc.state_lower_eq i]
    exact max_le (hx_lo i) (by linarith [hwy_i.2])
  · have hxi : yk i + -wy i = x i := congr_fun hyz i
    have hwy_i := abs_le.mp (hwy i)
    rw [hc.state_upper_eq i]
    exact le_min (hx_hi i) (by linarith [hwy_i.1])

/-- Under the big-M input constraints `\label{eq:mip_input_u}`, the control lower bound slice
equals `max(u̲_j, ũ_{k,j} - ε^u_j)` for every `j` (`tex/method.tex` line 95, Appendix A.1). -/
theorem mip_input_u_lower_eq_max {nx nu : ℕ}
    {yk wyBound xLo xHi : Fin nx → ℝ} {uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound) (j : Fin nu) :
    hc.a0 (Fin.natAdd nx j) = max (uLo j) (hc.uTilde j - wuBound j) := by
  have hge_lo := hc.ctrl_lower_ge_uLo j
  have hge_sh := hc.ctrl_lower_ge_shifted j
  have hle_lo := hc.ctrl_lower_le_uLo_bigM j
  have hle_sh := hc.ctrl_lower_le_shifted_bigM j
  rcases hc.deltaA_binary j with hd | hd
  · rw [hd] at hle_sh
    have ha_eq : hc.a0 (Fin.natAdd nx j) = hc.uTilde j - wuBound j := by linarith
    have hmax : max (uLo j) (hc.uTilde j - wuBound j) = hc.uTilde j - wuBound j :=
      max_eq_right (by linarith)
    rw [ha_eq, hmax]
  · rw [hd] at hle_lo
    have ha_eq : hc.a0 (Fin.natAdd nx j) = uLo j := by linarith
    have hmax : max (uLo j) (hc.uTilde j - wuBound j) = uLo j :=
      max_eq_left (by linarith)
    rw [ha_eq, hmax]

/-- Under the big-M input constraints `\label{eq:mip_input_u}`, the control upper bound slice
equals `min(ū_j, ũ_{k,j} + ε^u_j)` for every `j` (`tex/method.tex` line 99, Appendix A.1). -/
theorem mip_input_u_upper_eq_min {nx nu : ℕ}
    {yk wyBound xLo xHi : Fin nx → ℝ} {uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound) (j : Fin nu) :
    hc.b0 (Fin.natAdd nx j) = min (uHi j) (hc.uTilde j + wuBound j) := by
  have hle_hi := hc.ctrl_upper_le_uHi j
  have hle_sh := hc.ctrl_upper_le_shifted j
  have hge_hi := hc.ctrl_upper_ge_uHi_bigM j
  have hge_sh := hc.ctrl_upper_ge_shifted_bigM j
  rcases hc.deltaB_binary j with hd | hd
  · rw [hd] at hge_sh
    have hb_eq : hc.b0 (Fin.natAdd nx j) = hc.uTilde j + wuBound j := by linarith
    have hmin : min (uHi j) (hc.uTilde j + wuBound j) = hc.uTilde j + wuBound j :=
      min_eq_right (by linarith)
    rw [hb_eq, hmin]
  · rw [hd] at hge_hi
    have hb_eq : hc.b0 (Fin.natAdd nx j) = uHi j := by linarith
    have hmin : min (uHi j) (hc.uTilde j + wuBound j) = uHi j :=
      min_eq_left (by linarith)
    rw [hb_eq, hmin]

/-- Under the big-M input constraints `\label{eq:mip_input_u}`, the control uncertainty set
`𝒰_k(ũ_k)` is contained in the control slice `[a_{0, (n_x+1):(n_x+n_u)}, b_{0, (n_x+1):(n_x+n_u)}]`
(`tex/method.tex` line 101, Appendix A.1). -/
theorem controlUncertaintySet_subset_inputBox {nx nu : ℕ}
    {yk wyBound xLo xHi : Fin nx → ℝ} {uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound) :
    controlUncertaintySet hc.uTilde wuBound uLo uHi ⊆
      box (fun j ↦ hc.a0 (Fin.natAdd nx j)) (fun j ↦ hc.b0 (Fin.natAdd nx j)) := by
  intro u hu
  rw [controlUncertaintySet_def] at hu
  rcases hu with ⟨hsum, hbox⟩
  rw [mem_box_iff] at hbox
  rcases hbox with ⟨hu_lo, hu_hi⟩
  rw [mem_minkowskiSum_iff] at hsum
  rcases hsum with ⟨u', hu', wu, hwu, huw⟩
  rw [Set.mem_singleton_iff] at hu'
  rw [hu'] at huw
  rw [mem_errorBox_iff] at hwu
  rw [mem_box_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have huj : hc.uTilde j + wu j = u j := congr_fun huw j
    have hwu_j := abs_le.mp (hwu j)
    rw [mip_input_u_lower_eq_max hc j]
    exact max_le (hu_lo j) (by linarith [hwu_j.1])
  · have huj : hc.uTilde j + wu j = u j := congr_fun huw j
    have hwu_j := abs_le.mp (hwu j)
    rw [mip_input_u_upper_eq_min hc j]
    exact le_min (hu_hi j) (by linarith [hwu_j.2])

/-- Set-level input enclosure (`tex/method.tex` line 93): under `\label{eq:mip_input_x}` and
`\label{eq:mip_input_u}`, every pair `(x, u) ∈ 𝒳_k × 𝒰_k(ũ_k)` satisfies
`[xᵀ, uᵀ]ᵀ ∈ [a_0, b_0]`. -/
theorem prop_constraint_input_set {nx nu : ℕ} {ι : Type*}
    {yk wyBound xLo xHi : Fin nx → ℝ} {xuLo xuHi : ι → Fin nx → ℝ}
    {uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound)
    {x : Fin nx → ℝ} (hx : x ∈ stateUncertaintySet yk wyBound xLo xHi xuLo xuHi)
    {u : Fin nu → ℝ} (hu : u ∈ controlUncertaintySet hc.uTilde wuBound uLo uHi) :
    concatVec x u ∈ box hc.a0 hc.b0 := by
  have hx_box := (mem_box_iff.mp (stateUncertaintySet_subset_inputBox hc hx))
  have hu_box := (mem_box_iff.mp (controlUncertaintySet_subset_inputBox hc hu))
  rw [mem_box_iff]
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [concatVec_castAdd]
      exact hx_box.1 i
    · rw [concatVec_natAdd]
      exact hu_box.1 j
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [concatVec_castAdd]
      exact hx_box.2 i
    · rw [concatVec_natAdd]
      exact hu_box.2 j

/-- **Proposition 1** (`\label{prop:constraint_input}`, Appendix A.1): if `y_k = x_k + w^y_k` with
`w^y_k ∈ 𝒲_y`, `x_k ∈ 𝒳_s`, `u_k = ũ_k + w^u_k` with `w^u_k ∈ 𝒲_u`, `u_k ∈ 𝒰`, and the decision
variables satisfy `\label{eq:mip_input_x}` and `\label{eq:mip_input_u}`, then
`z_0 = [x_kᵀ, u_kᵀ]ᵀ ∈ [a_0, b_0]`. -/
theorem prop_constraint_input {nx nu : ℕ} {ι : Type*}
    {xk yk wy wyBound xLo xHi : Fin nx → ℝ} {xuLo xuHi : ι → Fin nx → ℝ}
    {uk wu uLo uHi wuBound : Fin nu → ℝ}
    (hc : InputFeasibilityConstraints yk wyBound xLo xHi uLo uHi wuBound)
    (hyk : yk = xk + wy) (hwy : wy ∈ errorBox wyBound)
    (hxk : xk ∈ safeSet xLo xHi xuLo xuHi)
    (huk : uk = hc.uTilde + wu) (hwu : wu ∈ errorBox wuBound)
    (huk_box : uk ∈ box uLo uHi) :
    concatVec xk uk ∈ box hc.a0 hc.b0 :=
  prop_constraint_input_set hc
    (mem_stateUncertaintySet_of_measurement hyk hwy hxk)
    (mem_controlUncertaintySet_of_disturbance huk hwu huk_box)

end Papers.arxiv_2312_06810
