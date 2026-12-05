module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2311_05181.Model

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Non-Dimensionalization, Motion Regimes, Battery Drain, and Optimal Control

Formalizes the dimensionless governing system and scaling coefficients of Section 6, the
time-averaged propulsion metrics and finite-grid constrained
optimization problem of Section 7, and the propeller battery-drain
proportionality of Appendix B from Dykhovychnyi and Panchenko
(`arXiv:2311.05181`), together with formal counterexamples to the Section 6 scaling discrepancies
and a joint non-vacuity witness for the Section 7 optimal control problem.

## Main declarations

- **Non-dimensionalization**:
  - `NondimParams`, `toNondimParams`, `nondimHGen`, `nondimGGen`,
    `nondimSelfPropulsionForce`, `IsNondimSolution`, `isNondimSolution_iff_isModelSolution`,
    `IsLiteralNondimSolution`.
  - `groupDensity`, `groupDensity_eq_ball_volume_ratio`, `bodyLengthSpeed`,
    `nondim_force_ratio`, `motionRegimeTable`.
- **Section 6 counterexamples**:
  - `counterexample_literal_nondim_wD_cutoff`, `counterexample_literal_nondim_pos_scale`,
    `counterexample_literal_nondim_vel_scale`, `counterexample_bodyLengthSpeed_ratio`.
- **Propeller drain and optimal control**:
  - `battery_drain_proportional_to_thrust`, `timeAvgBatteryDrain`,
    `timeAvgPosDev`, `timeAvgVelDev`, `nondimTaskBatteryDrain`,
    `feasibleControlRegion`, `exists_grid_optimal_control`, `exists_grid_optimal_control_witness`.

## Formalization notes

- **Literal dimensionless ODE (`\label{comp:dynamics-nondim}`, `06_computational.tex:23-48`)**:
  The source writes `w_D(r_D |q'_{ij}|)` instead of `w_D(r_C |q'_{ij}|)`, omits the activation
  deadzones `r_C |q'_{il}| > r_0` and `v_char |v'_{il}| > v_0`, and omits the denominators `r_C`
  and `v_char` in `-α' k(r_C |q'_{il}|) q'_{il}/|q'_{il}|` and
  `-β' p(v_char |v'_{il}|) v'_{il}/|v'_{il}|`. Counterexamples
  `counterexample_literal_nondim_wD_cutoff`, `counterexample_literal_nondim_pos_scale`, and
  `counterexample_literal_nondim_vel_scale` show that `IsLiteralNondimSolution` fails scaling
  equivalence with `IsModelSolution` even for `k(s) = p(s) = s` and `r_0 = v_0 = 0`, whereas
  `IsNondimSolution` formalizes the corrected rescaled equations using `w_D(r_C |q'_{ij}|)` and
  `nondimSelfPropulsionForce`.
- **Body-length speed `v_b` (`06_computational.tex:96, 99`)**: Line 96 writes `v_b = v_0 / r_C`,
  which violates `A' / B' = v_b⁻¹ (A / B)` whenever `v_0 ≠ v_char`
  (`counterexample_bodyLengthSpeed_ratio`); `bodyLengthSpeed` formalizes `v_b = v_char / r_C`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral

@[expose] public section

/-- Non-dimensional parameters for numerical simulations. -/
@[ext]
structure NondimParams where
  /-- Dimensionless conservative amplitude `A' > 0`. -/
  A' : ℝ
  /-- Positivity of `A'`. -/
  hA' : 0 < A'
  /-- Dimensionless dissipative amplitude `B' > 0`. -/
  B' : ℝ
  /-- Positivity of `B'`. -/
  hB' : 0 < B'
  /-- Dimensionless dissipative cut-off `rD' > 0`. -/
  rD' : ℝ
  /-- Positivity of `rD'`. -/
  hrD' : 0 < rD'
  /-- Dimensionless position alignment gain `α' ≥ 0`. -/
  α' : ℝ
  /-- Non-negativity of `α'`. -/
  hα' : 0 ≤ α'
  /-- Dimensionless position activation threshold `r0' ≥ 0`. -/
  r0' : ℝ
  /-- Non-negativity of `r0'`. -/
  hr0' : 0 ≤ r0'
  /-- Dimensionless velocity alignment gain `β' ≥ 0`. -/
  β' : ℝ
  /-- Non-negativity of `β'`. -/
  hβ' : 0 ≤ β'
  /-- Dimensionless velocity activation threshold `v0' ≥ 0`. -/
  v0' : ℝ
  /-- Non-negativity of `v0'`. -/
  hv0' : 0 ≤ v0'

end

public section

/-! ### 1. Non-dimensionalization and scaling equivalence -/

/-- Conversion from physical parameters `P` and characteristic speed `vChar > 0` to dimensionless
parameters. -/
noncomputable def toNondimParams (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    NondimParams where
  A' := P.rC ^ 2 / (P.M * vChar ^ 2) * P.A
  hA' := mul_pos (div_pos (pow_pos P.hrC 2) (mul_pos P.hM (pow_pos hvChar 2))) P.hA
  B' := P.rC / (P.M * vChar) * P.B
  hB' := mul_pos (div_pos P.hrC (mul_pos P.hM hvChar)) P.hB
  rD' := P.rD / P.rC
  hrD' := div_pos P.hrD P.hrC
  α' := P.rC ^ 2 / (P.M * vChar ^ 2) * P.α
  hα' := mul_nonneg (div_pos (pow_pos P.hrC 2) (mul_pos P.hM (pow_pos hvChar 2))).le P.hα
  r0' := P.r0 / P.rC
  hr0' := div_nonneg P.hr0 P.hrC.le
  β' := P.rC / (P.M * vChar) * P.β
  hβ' := mul_nonneg (div_pos P.hrC (mul_pos P.hM hvChar)).le P.hβ
  v0' := P.v0 / vChar
  hv0' := div_nonneg P.hv0 hvChar.le

@[simp]
lemma toNondimParams_A' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).A' = P.rC ^ 2 / (P.M * vChar ^ 2) * P.A := by
  rfl

@[simp]
lemma toNondimParams_B' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).B' = P.rC / (P.M * vChar) * P.B := by
  rfl

@[simp]
lemma toNondimParams_rD' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).rD' = P.rD / P.rC := by
  rfl

@[simp]
lemma toNondimParams_α' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).α' = P.rC ^ 2 / (P.M * vChar ^ 2) * P.α := by
  rfl

@[simp]
lemma toNondimParams_r0' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).r0' = P.r0 / P.rC := by
  rfl

@[simp]
lemma toNondimParams_β' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).β' = P.rC / (P.M * vChar) * P.β := by
  rfl

@[simp]
lemma toNondimParams_v0' (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).v0' = P.v0 / vChar := by
  rfl

/-- Corrected dimensionless position-alignment generating function `h'(s)` incorporating `α'`
and the deadzone threshold `r0' = r_0 / r_C`. -/
noncomputable def nondimHGen (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar)
    (s : ℝ) : ℝ :=
  let ND := toNondimParams P vChar hvChar
  if s ≤ ND.r0' then 0 else ND.α' * (P.k (P.rC * s) / (P.rC * s))

/-- Corrected dimensionless velocity-alignment generating function `g'(s)` incorporating `β'`
and the deadzone threshold `v0' = v_0 / v_char`. -/
noncomputable def nondimGGen (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar)
    (s : ℝ) : ℝ :=
  let ND := toNondimParams P vChar hvChar
  if s ≤ ND.v0' then 0 else ND.β' * (P.p (vChar * s) / (vChar * s))

lemma nondimHGen_def (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) (s : ℝ) :
    nondimHGen P vChar hvChar s =
      if s ≤ (toNondimParams P vChar hvChar).r0' then 0
      else (toNondimParams P vChar hvChar).α' * (P.k (P.rC * s) / (P.rC * s)) := by
  rfl

lemma nondimGGen_def (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar) (s : ℝ) :
    nondimGGen P vChar hvChar s =
      if s ≤ (toNondimParams P vChar hvChar).v0' then 0
      else (toNondimParams P vChar hvChar).β' * (P.p (vChar * s) / (vChar * s)) := by
  rfl

/-- Corrected dimensionless self-propulsion force `u'_i = (r_C / (M v_char^2)) u_i`, expressed
via the rescaled generating functions `nondimHGen` (with `α', r0'`) and `nondimGGen` (with
`β', v0'`) rather than the unguarded terms of `\label{comp:dynamics-nondim}` (see `README.md`,
`## Formalization Notes`). -/
noncomputable def nondimSelfPropulsionForce {d : ℕ} (P : FlockingParams) (vChar : ℝ)
    (hvChar : 0 < vChar) (qi' ql' vi' vl' : AgentVec d) : AgentVec d :=
  -(nondimHGen P vChar hvChar ‖qi' - ql'‖) • (qi' - ql') -
    (nondimGGen P vChar hvChar ‖vi' - vl'‖) • (vi' - vl')

lemma nondimSelfPropulsionForce_def {d : ℕ} (P : FlockingParams) (vChar : ℝ)
    (hvChar : 0 < vChar) (qi' ql' vi' vl' : AgentVec d) :
    nondimSelfPropulsionForce P vChar hvChar qi' ql' vi' vl' =
      -(nondimHGen P vChar hvChar ‖qi' - ql'‖) • (qi' - ql') -
        (nondimGGen P vChar hvChar ‖vi' - vl'‖) • (vi' - vl') := by
  rfl

/-- Exact scaling identity relating `nondimSelfPropulsionForce` to the physical
`selfPropulsionForce` (`u'_i = (r_C / (M v_char^2)) u_i`). -/
theorem nondimSelfPropulsionForce_eq_rescaled {d : ℕ} (P : FlockingParams) (vChar : ℝ)
    (hvChar : 0 < vChar) (qi' ql' vi' vl' : AgentVec d) :
    nondimSelfPropulsionForce P vChar hvChar qi' ql' vi' vl' =
      (P.rC / (P.M * vChar ^ 2)) •
        selfPropulsionForce P (P.rC • qi') (P.rC • ql') (vChar • vi') (vChar • vl') := by
  have hrC_pos : 0 < P.rC := P.hrC
  have hrC_ne : P.rC ≠ 0 := hrC_pos.ne'
  have hv_ne : vChar ≠ 0 := hvChar.ne'
  have hM_ne : P.M ≠ 0 := P.hM.ne'
  have hq_norm : ‖P.rC • qi' - P.rC • ql'‖ = P.rC * ‖qi' - ql'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hrC_pos.le]
  have hv_norm : ‖vChar • vi' - vChar • vl'‖ = vChar * ‖vi' - vl'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hvChar.le]
  have hq_le : ‖qi' - ql'‖ ≤ (toNondimParams P vChar hvChar).r0' ↔ P.rC * ‖qi' - ql'‖ ≤ P.r0 := by
    rw [toNondimParams_r0', le_div_iff₀ hrC_pos, mul_comm]
  have hv_le : ‖vi' - vl'‖ ≤ (toNondimParams P vChar hvChar).v0' ↔ vChar * ‖vi' - vl'‖ ≤ P.v0 := by
    rw [toNondimParams_v0', le_div_iff₀ hvChar, mul_comm]
  have hPos : -(nondimHGen P vChar hvChar ‖qi' - ql'‖) • (qi' - ql') =
      (P.rC / (P.M * vChar ^ 2)) • posAlignmentForce P (P.rC • qi' - P.rC • ql') := by
    rw [posAlignmentForce_def, hq_norm, ← smul_sub, smul_smul, smul_smul]
    congr 1
    simp only [nondimHGen, hGen_def]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 (hq_le.mp h1))
    · exact False.elim (h1 (hq_le.mpr h2))
    · rw [toNondimParams_α']; ring
  have hVel : -(nondimGGen P vChar hvChar ‖vi' - vl'‖ • (vi' - vl')) =
      (P.rC / (P.M * vChar ^ 2)) • velAlignmentForce P (vChar • vi' - vChar • vl') := by
    rw [← neg_smul, velAlignmentForce_def, hv_norm, ← smul_sub, smul_smul, smul_smul]
    congr 1
    simp only [nondimGGen, gGen_def]
    split_ifs with h1 h2 h2
    · ring
    · exact False.elim (h2 (hv_le.mp h1))
    · exact False.elim (h1 (hv_le.mpr h2))
    · rw [toNondimParams_β']; field_simp [hrC_ne, hv_ne, hM_ne]
  rw [nondimSelfPropulsionForce_def, selfPropulsionForce_def, smul_add, sub_eq_add_neg,
    hPos, hVel]

lemma nondim_wD_supp (P : FlockingParams) {vChar : ℝ} (hvChar : 0 < vChar) {s : ℝ}
    (hs : (toNondimParams P vChar hvChar).rD' ≤ s) :
    P.wD (P.rC * s) = 0 := by
  refine P.hwD_supp (P.rC * s) ?_
  rw [toNondimParams_rD', div_le_iff₀ P.hrC, mul_comm] at hs
  exact hs

/-- Solution `(Q', V')` of the corrected dimensionless governing equations corresponding to
`\label{model:dynamics}` under `q = r_C q'`, `v = v_char v'`, and `t = (r_C / v_char) t'`
(using the corrected `w_D(r_C ‖q'_{ij}‖)` argument and `nondimSelfPropulsionForce` incorporating
`α', r_0', β', v_0'` rather than the literal `\label{comp:dynamics-nondim}` scaling; see
`README.md`, `## Formalization Notes`). -/
def IsNondimSolution {N d : ℕ} (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar)
    (ql' vl' : ℝ → AgentVec d) (Q' V' : ℝ → AgentConfig N d) : Prop :=
  let ND := toNondimParams P vChar hvChar
  ∀ t' ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ' ↦ Q' τ' i) (V' t' i) t' ∧
    HasDerivAt (fun τ' ↦ V' τ' i)
      ((∑ j ∈ Finset.univ.erase i,
          (ND.A' * P.wC (P.rC * ‖Q' t' i - Q' t' j‖)) • (Q' t' i - Q' t' j)) -
        (∑ j ∈ Finset.univ.erase i,
          (ND.B' * P.wD (P.rC * ‖Q' t' i - Q' t' j‖)) • (V' t' i - V' t' j)) +
        nondimSelfPropulsionForce P vChar hvChar (Q' t' i) (ql' t') (V' t' i) (vl' t')) t'

lemma isNondimSolution_iff {N d : ℕ} (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar)
    (ql' vl' : ℝ → AgentVec d) (Q' V' : ℝ → AgentConfig N d) :
    IsNondimSolution P vChar hvChar ql' vl' Q' V' ↔
      ∀ t' ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun τ' ↦ Q' τ' i) (V' t' i) t' ∧
        HasDerivAt (fun τ' ↦ V' τ' i)
          ((∑ j ∈ Finset.univ.erase i,
              ((toNondimParams P vChar hvChar).A' *
                P.wC (P.rC * ‖Q' t' i - Q' t' j‖)) • (Q' t' i - Q' t' j)) -
            (∑ j ∈ Finset.univ.erase i,
              ((toNondimParams P vChar hvChar).B' *
                P.wD (P.rC * ‖Q' t' i - Q' t' j‖)) • (V' t' i - V' t' j)) +
            nondimSelfPropulsionForce P vChar hvChar (Q' t' i) (ql' t') (V' t' i) (vl' t')) t' := by
  rfl

/-- Scaling equivalence between physical solutions and corrected
dimensionless solutions (`IsNondimSolution`, correcting `\label{comp:dynamics-nondim}`) under
`t = (r_C / v_char) t'`, `q = r_C q'`, and `v = v_char v'`. -/
theorem isNondimSolution_iff_isModelSolution {N d : ℕ} (P : FlockingParams)
    {vChar : ℝ} (hvChar : 0 < vChar)
    (ql vl : ℝ → AgentVec d) (Q V : ℝ → AgentConfig N d) :
    let τScale := P.rC / vChar
    IsNondimSolution P vChar hvChar
      (fun t' ↦ P.rC⁻¹ • ql (τScale * t'))
      (fun t' ↦ vChar⁻¹ • vl (τScale * t'))
      (fun t' i ↦ P.rC⁻¹ • Q (τScale * t') i)
      (fun t' i ↦ vChar⁻¹ • V (τScale * t') i) ↔
    IsModelSolution P ql vl Q V := by
  intro τScale
  have hτ_pos : 0 < τScale := div_pos P.hrC hvChar
  have hrC_ne : P.rC ≠ 0 := P.hrC.ne'
  have hv_ne : vChar ≠ 0 := hvChar.ne'
  have hM_ne : P.M ≠ 0 := P.hM.ne'
  have hforce_eq : ∀ (t' : ℝ) (i : Fin N),
      (∑ j ∈ Finset.univ.erase i,
          ((toNondimParams P vChar hvChar).A' *
            P.wC (P.rC * ‖P.rC⁻¹ • Q (τScale * t') i - P.rC⁻¹ • Q (τScale * t') j‖)) •
            (P.rC⁻¹ • Q (τScale * t') i - P.rC⁻¹ • Q (τScale * t') j)) -
        (∑ j ∈ Finset.univ.erase i,
          ((toNondimParams P vChar hvChar).B' *
            P.wD (P.rC * ‖P.rC⁻¹ • Q (τScale * t') i - P.rC⁻¹ • Q (τScale * t') j‖)) •
            (vChar⁻¹ • V (τScale * t') i - vChar⁻¹ • V (τScale * t') j)) +
        nondimSelfPropulsionForce P vChar hvChar
          (P.rC⁻¹ • Q (τScale * t') i) (P.rC⁻¹ • ql (τScale * t'))
          (vChar⁻¹ • V (τScale * t') i) (vChar⁻¹ • vl (τScale * t')) =
      (P.rC / vChar ^ 2) • (P.M⁻¹ • (conservativeForce P (Q (τScale * t')) i +
        dissipativeForce P (Q (τScale * t')) (V (τScale * t')) i +
        selfPropulsionForce P (Q (τScale * t') i) (ql (τScale * t'))
          (V (τScale * t') i) (vl (τScale * t')))) := by
    intro t' i
    set t := τScale * t'
    have hnormQ : ∀ j : Fin N,
        P.rC * ‖P.rC⁻¹ • Q t i - P.rC⁻¹ • Q t j‖ = ‖Q t i - Q t j‖ := fun j ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hrC.le),
        ← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
    have hC : (∑ j ∈ Finset.univ.erase i,
        ((toNondimParams P vChar hvChar).A' *
          P.wC (P.rC * ‖P.rC⁻¹ • Q t i - P.rC⁻¹ • Q t j‖)) •
          (P.rC⁻¹ • Q t i - P.rC⁻¹ • Q t j)) =
        (P.rC / (P.M * vChar ^ 2)) • conservativeForce P (Q t) i := by
      rw [conservativeForce_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hnormQ j, ← smul_sub, smul_smul, pairConservativeForce_def, smul_smul]
      congr 1
      rw [toNondimParams_A']
      field_simp [hrC_ne, hv_ne, hM_ne]
    have hD : -(∑ j ∈ Finset.univ.erase i,
        ((toNondimParams P vChar hvChar).B' *
          P.wD (P.rC * ‖P.rC⁻¹ • Q t i - P.rC⁻¹ • Q t j‖)) •
          (vChar⁻¹ • V t i - vChar⁻¹ • V t j)) =
        (P.rC / (P.M * vChar ^ 2)) • dissipativeForce P (Q t) (V t) i := by
      rw [dissipativeForce_def, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hnormQ j, ← smul_sub, smul_smul, pairDissipativeForce_def, neg_smul, smul_neg, smul_smul]
      congr 2
      rw [toNondimParams_B']
      field_simp [hrC_ne, hv_ne, hM_ne]
    have hSP : nondimSelfPropulsionForce P vChar hvChar
        (P.rC⁻¹ • Q t i) (P.rC⁻¹ • ql t) (vChar⁻¹ • V t i) (vChar⁻¹ • vl t) =
        (P.rC / (P.M * vChar ^ 2)) •
          selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t) := by
      rw [nondimSelfPropulsionForce_eq_rescaled, smul_inv_smul₀ hrC_ne, smul_inv_smul₀ hrC_ne,
        smul_inv_smul₀ hv_ne, smul_inv_smul₀ hv_ne]
    rw [sub_eq_add_neg, hC, hD, hSP, ← smul_add, ← smul_add, smul_smul]
    congr 1
    field_simp [hrC_ne, hv_ne, hM_ne]
  rw [isNondimSolution_iff, isModelSolution_iff]
  constructor
  · intro hnd t ht i
    let t' := τScale⁻¹ * t
    have ht' : 0 ≤ t' := mul_nonneg (inv_nonneg.mpr hτ_pos.le) ht
    have hmul : τScale * t' = t := mul_inv_cancel_left₀ hτ_pos.ne' t
    obtain ⟨hq', hv'⟩ := hnd t' ht' i
    have hq'_clean : HasDerivAt (fun τ' ↦ P.rC⁻¹ • Q (τScale * τ') i) (vChar⁻¹ • V t i) t' := by
      simpa [hmul] using hq'
    have hv'_clean : HasDerivAt (fun τ' ↦ vChar⁻¹ • V (τScale * τ') i)
        ((P.rC / vChar ^ 2) • (P.M⁻¹ • (conservativeForce P (Q t) i +
          dissipativeForce P (Q t) (V t) i +
          selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t)))) t' := by
      rw [hforce_eq t' i, hmul] at hv'
      exact hv'
    have hlin : HasDerivAt (fun s ↦ τScale⁻¹ * s) τScale⁻¹ t := hasDerivAt_const_mul τScale⁻¹
    have hq_comp : HasDerivAt (fun s ↦ P.rC • (P.rC⁻¹ • Q (τScale * (τScale⁻¹ * s)) i))
        (P.rC • (τScale⁻¹ • (vChar⁻¹ • V t i))) t :=
      HasDerivAt.fun_const_smul P.rC (hq'_clean.scomp t hlin)
    have hq_eq : (fun s ↦ P.rC • (P.rC⁻¹ • Q (τScale * (τScale⁻¹ * s)) i)) = fun s ↦ Q s i := by
      ext s; simp [mul_inv_cancel_left₀ hτ_pos.ne', smul_inv_smul₀ hrC_ne]
    have hq_val : P.rC • (τScale⁻¹ • (vChar⁻¹ • V t i)) = V t i := by
      rw [smul_smul, smul_smul]
      have h1 : P.rC * τScale⁻¹ * vChar⁻¹ = 1 := by
        simp only [τScale]; field_simp [hrC_ne, hv_ne]
      rw [h1, one_smul]
    rw [hq_eq, hq_val] at hq_comp
    have hv_comp : HasDerivAt (fun s ↦ vChar • (vChar⁻¹ • V (τScale * (τScale⁻¹ * s)) i))
        (vChar • (τScale⁻¹ • ((P.rC / vChar ^ 2) •
          (P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
            selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t)))))) t :=
      HasDerivAt.fun_const_smul vChar (hv'_clean.scomp t hlin)
    have hv_eq : (fun s ↦ vChar • (vChar⁻¹ • V (τScale * (τScale⁻¹ * s)) i)) = fun s ↦ V s i := by
      ext s; simp [mul_inv_cancel_left₀ hτ_pos.ne', smul_inv_smul₀ hv_ne]
    have hv_val : vChar • (τScale⁻¹ • ((P.rC / vChar ^ 2) •
        (P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
          selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t))))) =
        P.M⁻¹ • (conservativeForce P (Q t) i + dissipativeForce P (Q t) (V t) i +
          selfPropulsionForce P (Q t i) (ql t) (V t i) (vl t)) := by
      rw [smul_smul, smul_smul]
      have h2 : vChar * τScale⁻¹ * (P.rC / vChar ^ 2) = 1 := by
        simp only [τScale]; field_simp [hrC_ne, hv_ne]
      rw [h2, one_smul]
    rw [hv_eq, hv_val] at hv_comp
    exact ⟨hq_comp, hv_comp⟩
  · intro hsol t' ht' i
    have ht : 0 ≤ τScale * t' := mul_nonneg hτ_pos.le ht'
    obtain ⟨hq, hv⟩ := hsol (τScale * t') ht i
    have hlin : HasDerivAt (fun s ↦ τScale * s) τScale t' := hasDerivAt_const_mul τScale
    refine ⟨?_, ?_⟩
    · have hq' : HasDerivAt (fun τ' ↦ P.rC⁻¹ • Q (τScale * τ') i)
          (P.rC⁻¹ • (τScale • V (τScale * t') i)) t' :=
        HasDerivAt.fun_const_smul P.rC⁻¹ (hq.scomp t' hlin)
      have hval : P.rC⁻¹ • (τScale • V (τScale * t') i) = vChar⁻¹ • V (τScale * t') i := by
        rw [smul_smul]
        congr 1
        simp only [τScale]; field_simp [hrC_ne, hv_ne]
      rwa [hval] at hq'
    · rw [hforce_eq t' i]
      have hv' : HasDerivAt (fun τ' ↦ vChar⁻¹ • V (τScale * τ') i)
          (vChar⁻¹ • (τScale • (P.M⁻¹ • (conservativeForce P (Q (τScale * t')) i +
            dissipativeForce P (Q (τScale * t')) (V (τScale * t')) i +
            selfPropulsionForce P (Q (τScale * t') i) (ql (τScale * t'))
              (V (τScale * t') i) (vl (τScale * t')))))) t' :=
        HasDerivAt.fun_const_smul vChar⁻¹ (hv.scomp t' hlin)
      have hval : vChar⁻¹ • (τScale •
          (P.M⁻¹ • (conservativeForce P (Q (τScale * t')) i +
            dissipativeForce P (Q (τScale * t')) (V (τScale * t')) i +
            selfPropulsionForce P (Q (τScale * t') i) (ql (τScale * t'))
              (V (τScale * t') i) (vl (τScale * t'))))) =
          (P.rC / vChar ^ 2) • (P.M⁻¹ • (conservativeForce P (Q (τScale * t')) i +
            dissipativeForce P (Q (τScale * t')) (V (τScale * t')) i +
            selfPropulsionForce P (Q (τScale * t') i) (ql (τScale * t'))
              (V (τScale * t') i) (vl (τScale * t')))) := by
        rw [smul_smul]
        congr 1
        simp only [τScale]; field_simp [hrC_ne, hv_ne]
      rwa [hval] at hv'

/-- Literal dimensionless ODE as printed in `\label{comp:dynamics-nondim}`
(`06_computational.tex:23-37`), using `w_D(r_D ‖q'_{ij}‖)` and unrescaled unit-vector quotients
with `k` and `p` instead of `nondimHGen` and `nondimGGen`. -/
def IsLiteralNondimSolution {N d : ℕ} (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar)
    (ql' vl' : ℝ → AgentVec d) (Q' V' : ℝ → AgentConfig N d) : Prop :=
  let ND := toNondimParams P vChar hvChar
  ∀ t' ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun τ' ↦ Q' τ' i) (V' t' i) t' ∧
    HasDerivAt (fun τ' ↦ V' τ' i)
      ((∑ j ∈ Finset.univ.erase i,
          (ND.A' * P.wC (P.rC * ‖Q' t' i - Q' t' j‖)) • (Q' t' i - Q' t' j)) -
        (∑ j ∈ Finset.univ.erase i,
          (ND.B' * P.wD (P.rD * ‖Q' t' i - Q' t' j‖)) • (V' t' i - V' t' j)) -
        ((ND.α' * P.k (P.rC * ‖Q' t' i - ql' t'‖) / ‖Q' t' i - ql' t'‖) •
          (Q' t' i - ql' t')) -
        ((ND.β' * P.p (vChar * ‖V' t' i - vl' t'‖) / ‖V' t' i - vl' t'‖) •
          (V' t' i - vl' t'))) t'

/-! ### 2. Smooth cutoff constructor and Section 6 counterexamples (`README.md`,
`## Formalization Notes`) -/

private noncomputable def wBumpUnit (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if 1 ≤ s then 0 else 1 - 3 * s ^ 2 + 2 * s ^ 3

private lemma wBumpUnit_spec :
    (∀ s, 0 ≤ wBumpUnit s) ∧ (∀ s, wBumpUnit s ≤ 1) ∧ AntitoneOn wBumpUnit (Set.Ici 0) ∧
    ContDiff ℝ 1 wBumpUnit ∧ (∀ s ≤ 0, wBumpUnit s = 1) ∧ (∀ s ≥ 1, wBumpUnit s = 0) ∧
    wBumpUnit (1 / 2) = 1 / 2 := by
  let p : ℝ → ℝ := fun s ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3
  let q : ℝ → ℝ := fun s ↦ 6 * max 0 (min s 1) * (max 0 (min s 1) - 1)
  have hp_d : ∀ s, HasDerivAt p (6 * s * (s - 1)) s := fun s ↦ by
    have hid := hasDerivAt_id' s
    convert ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hid.fun_pow 2).const_mul (3 : ℝ))).fun_add
      ((hid.fun_pow 3).const_mul (2 : ℝ)) using 1; ring
  have hd_all : ∀ s, HasDerivAt wBumpUnit (q s) s := fun s ↦ by
    rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
    · rw [show q s = 0 by simp [q, max_eq_left (le_trans (min_le_left s 1) hs0.le)]]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun u (hu : u < 0) ↦ by
          simp [wBumpUnit, hu.le])
    · rw [show q 0 = 0 by simp [q], ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt).congr
          (fun u (hu : u ≤ 0) ↦ by simp [wBumpUnit, hu]) (by simp [wBumpUnit])) ?_
      have hp0 : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa using (hp_d 0).hasDerivWithinAt (s := Set.Ici 0)
      refine hp0.congr_of_eventuallyEq ?_ (by simp [wBumpUnit, p])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with u (hu1 : u < 1) (hu0 : 0 ≤ u)
      rcases eq_or_lt_of_le hu0 with rfl | hpos <;> simp [wBumpUnit, p, *, not_le.mpr]
    · rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
      · rw [show q s = 6 * s * (s - 1) by simp [q, min_eq_left hs1.le, max_eq_right hs_pos.le]]
        refine (hp_d s).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs_pos hs1] with u ⟨hu0, hu1⟩
        simp [wBumpUnit, p, not_le.mpr hu0, not_le.mpr hu1]
      · rw [show q 1 = 0 by simp [q], ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
        refine HasDerivWithinAt.union ?_
          (((hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
            (fun u (hu : 1 ≤ u) ↦ by simp [wBumpUnit, not_le.mpr (by linarith : 0 < u), hu])
            (by norm_num [wBumpUnit]))
        have hp1 : HasDerivWithinAt p 0 (Set.Iic 1) 1 := by
          simpa using (hp_d 1).hasDerivWithinAt (s := Set.Iic 1)
        refine hp1.congr_of_eventuallyEq ?_ (by norm_num [wBumpUnit, p])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with u (hu0 : 0 < u) (hu1 : u ≤ 1)
        rcases eq_or_lt_of_le hu1 with rfl | hlt1
        · norm_num [wBumpUnit, p]
        · simp [wBumpUnit, p, not_le.mpr hu0, not_le.mpr hlt1]
      · have hm : max 0 (min s 1) = 1 := by simp [min_eq_right hs_gt1.le]
        rw [show q s = 0 by simp [q, hm]]
        refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hs_gt1] with u (hu1 : 1 < u)
        simp [wBumpUnit, not_le.mpr (by linarith : 0 < u), hu1.le]
  have hdiff : Differentiable ℝ wBumpUnit := fun s ↦ (hd_all s).differentiableAt
  have hderiv_eq : deriv wBumpUnit = q := funext fun s ↦ (hd_all s).deriv
  have hm_cont : Continuous fun s : ℝ ↦ max 0 (min s 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hq_cont : Continuous q := (continuous_const.mul hm_cont).mul (hm_cont.sub continuous_const)
  have hq_nonpos : ∀ s, deriv wBumpUnit s ≤ 0 := fun s ↦ by
    rw [hderiv_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (le_max_left 0 _))
      (sub_nonpos.mpr (max_le (by norm_num) (min_le_right s 1)))
  refine ⟨fun s ↦ ?_, fun s ↦ ?_,
    (antitone_of_deriv_nonpos hdiff hq_nonpos).antitoneOn (Set.Ici 0),
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ hq_cont⟩,
    fun s hs ↦ by simp [wBumpUnit, hs],
    fun s hs ↦ by simp [wBumpUnit, not_le.mpr (by linarith : 0 < s), hs], by norm_num [wBumpUnit]⟩
  · dsimp only [wBumpUnit]; split_ifs with h1 h2 <;> try norm_num
    rw [show 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · dsimp only [wBumpUnit]; split_ifs with h1 h2 <;> try norm_num
    have hnn : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [show 1 - (1 - 3 * s ^ 2 + 2 * s ^ 3) = s ^ 2 * (3 - 2 * s) by ring]

private noncomputable def e1Vec2 : AgentVec 2 :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma e1Vec2_ne_zero : e1Vec2 ≠ 0 := by
  intro h
  have h0 : e1Vec2 0 = 0 := by simp [h]
  simp [e1Vec2] at h0

private lemma norm_e1Vec2 : ‖e1Vec2‖ = 1 := by
  simp [e1Vec2]

private lemma isVirtualLeader_zero {d : ℕ} :
    IsVirtualLeader (fun _ : ℝ ↦ (0 : AgentVec d)) (fun _ ↦ 0) (fun _ ↦ 0) :=
  (isVirtualLeader_iff _ _ _).mpr
    ⟨contDiff_const, fun t _ ↦ ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩⟩

private noncomputable def mkLinearBumpParams (A rC B rD α r0 β v0 : ℝ)
    (hA : 0 < A) (hrC : 0 < rC) (hB : 0 < B) (hrD : 0 < rD)
    (hα : 0 ≤ α) (hr0 : 0 ≤ r0) (hβ : 0 ≤ β) (hv0 : 0 ≤ v0)
    (wC wD : ℝ → ℝ)
    (hwC_nn : ∀ s, 0 ≤ wC s) (hwC_le1 : ∀ s, wC s ≤ 1)
    (hwC_anti : AntitoneOn wC (Set.Ici 0)) (hwC_c1 : ContDiff ℝ 1 wC)
    (hwC_supp : ∀ s ≥ rC, wC s = 0)
    (hwD_nn : ∀ s, 0 ≤ wD s) (hwD_le1 : ∀ s, wD s ≤ 1)
    (hwD_anti : AntitoneOn wD (Set.Ici 0)) (hwD_c1 : ContDiff ℝ 1 wD)
    (hwD_supp : ∀ s ≥ rD, wD s = 0) : FlockingParams where
  M := 1
  hM := one_pos
  A := A
  hA := hA
  rC := rC
  hrC := hrC
  wC := wC
  hwC_nonneg := fun s _ ↦ hwC_nn s
  hwC_le_one := fun s _ ↦ hwC_le1 s
  hwC_anti := hwC_anti
  hwC_c1 := hwC_c1
  hwC_supp := hwC_supp
  B := B
  hB := hB
  rD := rD
  hrD := hrD
  wD := wD
  hwD_nonneg := fun s _ ↦ hwD_nn s
  hwD_le_one := fun s _ ↦ hwD_le1 s
  hwD_anti := hwD_anti
  hwD_c1 := hwD_c1
  hwD_supp := hwD_supp
  α := α
  hα := hα
  r0 := r0
  hr0 := hr0
  k := id
  hk_pos := fun _ hs ↦ lt_of_le_of_lt hr0 hs
  hk_mono := fun _ _ _ _ h ↦ h
  β := β
  hβ := hβ
  v0 := v0
  hv0 := hv0
  p := id
  hp_pos := fun _ hs ↦ lt_of_le_of_lt hv0 hs
  hp_mono := fun _ _ _ _ h ↦ h

private lemma wBumpUnit_sub_four_spec :
    (∀ s, 0 ≤ wBumpUnit (s - 4)) ∧ (∀ s, wBumpUnit (s - 4) ≤ 1) ∧
    AntitoneOn (fun s ↦ wBumpUnit (s - 4)) (Set.Ici 0) ∧
    ContDiff ℝ 1 (fun s ↦ wBumpUnit (s - 4)) ∧ (∀ s ≥ 5, wBumpUnit (s - 4) = 0) := by
  obtain ⟨hnn, hle1, hanti, hc1, hle0, hsupp, _⟩ := wBumpUnit_spec
  refine ⟨fun s ↦ hnn _, fun s ↦ hle1 _, fun a _ b _ hab ↦ ?_,
    hc1.comp (contDiff_id.sub contDiff_const), fun s hs ↦ hsupp (s - 4) (by linarith)⟩
  dsimp only
  by_cases ha : a ≤ 4
  · rw [hle0 (a - 4) (by linarith)]; exact hle1 _
  · push Not at ha
    exact hanti (by linarith : 0 ≤ a - 4) (by linarith : 0 ≤ b - 4) (by linarith)

private lemma wBumpUnit_div_two_spec :
    (∀ s, 0 ≤ wBumpUnit (s / 2)) ∧ (∀ s, wBumpUnit (s / 2) ≤ 1) ∧
    AntitoneOn (fun s ↦ wBumpUnit (s / 2)) (Set.Ici 0) ∧
    ContDiff ℝ 1 (fun s ↦ wBumpUnit (s / 2)) ∧ (∀ s ≥ 2, wBumpUnit (s / 2) = 0) := by
  obtain ⟨hnn, hle1, hanti, hc1, _, hsupp, _⟩ := wBumpUnit_spec
  exact ⟨fun s ↦ hnn _, fun s ↦ hle1 _,
    fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab ↦
      hanti (div_nonneg ha (by norm_num)) (div_nonneg hb (by norm_num)) (by linarith),
    hc1.comp (contDiff_id.div_const 2), fun s hs ↦ hsupp (s / 2) (by linarith)⟩

/-- Counterexample 1 to `\label{comp:dynamics-nondim}` (`06_computational.tex:29`): even when
`r_C = v_char = 1`, `r_0 = v_0 = 0`, `k(s) = p(s) = s`, and `HasSmoothGeneratingFuncs P` holds,
choosing `r_D = 5 ≠ 1 = r_C` makes `IsModelSolution` hold while `IsLiteralNondimSolution` fails
because `\label{comp:dynamics-nondim}` evaluates `w_D` at `r_D ‖q'_{ij}‖` instead of
`r_C ‖q'_{ij}‖`. -/
theorem counterexample_literal_nondim_wD_cutoff :
    ∃ (P : FlockingParams) (ql vl : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      HasSmoothGeneratingFuncs P ∧ P.rC = 1 ∧ P.rD = 5 ∧ P.r0 = 0 ∧ P.v0 = 0 ∧
      (∀ s, P.k s = s) ∧ (∀ s, P.p s = s) ∧ IsVirtualLeader ql vl (fun _ ↦ 0) ∧
      IsModelSolution P ql vl Q V ∧
      ¬ IsLiteralNondimSolution P 1 one_pos
        (fun t' ↦ P.rC⁻¹ • ql ((P.rC / 1) * t'))
        (fun t' ↦ (1 : ℝ)⁻¹ • vl ((P.rC / 1) * t'))
        (fun t' i ↦ P.rC⁻¹ • Q ((P.rC / 1) * t') i)
        (fun t' i ↦ (1 : ℝ)⁻¹ • V ((P.rC / 1) * t') i) := by
  obtain ⟨hwC_nn, hwC_le1, hwC_anti, hwC_c1, _, hwC_supp, _⟩ := wBumpUnit_spec
  obtain ⟨hwD_nn, hwD_le1, hwD_anti, hwD_c1, hwD_supp⟩ := wBumpUnit_sub_four_spec
  let P : FlockingParams := mkLinearBumpParams 1 1 (1 / 2) 5 0 0 0 0
    one_pos one_pos (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl
    wBumpUnit (fun s ↦ wBumpUnit (s - 4))
    hwC_nn hwC_le1 hwC_anti hwC_c1 hwC_supp
    hwD_nn hwD_le1 hwD_anti hwD_c1 hwD_supp
  let ql : ℝ → AgentVec 2 := fun _ ↦ 0
  let vl : ℝ → AgentVec 2 := fun _ ↦ 0
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then (1 + Real.exp (-t)) • e1Vec2 else (-(1 + Real.exp (-t))) • e1Vec2
  let V : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then (-Real.exp (-t)) • e1Vec2 else (Real.exp (-t)) • e1Vec2
  have hQ0 : ∀ t, Q t 0 = (1 + Real.exp (-t)) • e1Vec2 := fun _ ↦ rfl
  have hQ1 : ∀ t, Q t 1 = (-(1 + Real.exp (-t))) • e1Vec2 := fun _ ↦ rfl
  have hV0 : ∀ t, V t 0 = (-Real.exp (-t)) • e1Vec2 := fun _ ↦ rfl
  have hV1 : ∀ t, V t 1 = (Real.exp (-t)) • e1Vec2 := fun _ ↦ rfl
  have hsmooth : HasSmoothGeneratingFuncs P := by
    rw [hasSmoothGeneratingFuncs_iff]
    refine ⟨?_, ?_⟩
    · have : hGen P = fun _ ↦ 0 := funext fun s ↦ by simp [hGen_def, P, mkLinearBumpParams]
      rw [this]; exact contDiff_const.contDiffOn
    · have : gGen P = fun _ ↦ 0 := funext fun s ↦ by simp [gGen_def, P, mkLinearBumpParams]
      rw [this]; exact contDiff_const.contDiffOn
  have hderiv_exp : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rwa [mul_neg_one] at h
  have hdist : ∀ t ≥ 0, ‖Q t 0 - Q t 1‖ = 2 + 2 * Real.exp (-t) := fun t _ ↦ by
    have h01 : Q t 0 - Q t 1 = (2 + 2 * Real.exp (-t)) • e1Vec2 := by
      rw [hQ0, hQ1, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
    rw [h01, norm_smul, norm_e1Vec2, mul_one, Real.norm_of_nonneg (by positivity)]
  have hsol : IsModelSolution P ql vl Q V := by
    rw [isModelSolution_iff]
    intro t ht i
    have hnorm01 : ‖Q t 0 - Q t 1‖ = 2 + 2 * Real.exp (-t) := hdist t ht
    have hnorm10 : ‖Q t 1 - Q t 0‖ = 2 + 2 * Real.exp (-t) := by rw [norm_sub_rev]; exact hnorm01
    have hwC01 : P.wC ‖Q t 0 - Q t 1‖ = 0 :=
      hwC_supp _ (by rw [hnorm01]; linarith [Real.exp_pos (-t)])
    have hwC10 : P.wC ‖Q t 1 - Q t 0‖ = 0 :=
      hwC_supp _ (by rw [hnorm10]; linarith [Real.exp_pos (-t)])
    have hwD01 : P.wD ‖Q t 0 - Q t 1‖ = 1 :=
      wBumpUnit_spec.2.2.2.2.1 _
        (by rw [hnorm01]; linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
    have hwD10 : P.wD ‖Q t 1 - Q t 0‖ = 1 :=
      wBumpUnit_spec.2.2.2.2.1 _
        (by rw [hnorm10]; linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
    have hsp : ∀ x y : AgentVec 2, selfPropulsionForce P x 0 y 0 = 0 := fun x y ↦ by
      simp [selfPropulsionForce_def, posAlignmentForce_def, velAlignmentForce_def,
        hGen_def, gGen_def, P, mkLinearBumpParams]
    fin_cases i
    · change HasDerivAt (fun τ ↦ Q τ 0) (V t 0) t ∧
        HasDerivAt (fun τ ↦ V τ 0)
          (P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
            selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t))) t
      refine ⟨?_, ?_⟩
      · have hdq : HasDerivAt (fun τ ↦ (1 + Real.exp (-τ)) • e1Vec2)
            ((-Real.exp (-t)) • e1Vec2) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).add (hderiv_exp t)).smul_const e1Vec2
        simpa [Q, V] using hdq
      · have hdv : HasDerivAt (fun τ ↦ (-Real.exp (-τ)) • e1Vec2)
            ((Real.exp (-t)) • e1Vec2) t := by
          simpa using ((hderiv_exp t).neg).smul_const e1Vec2
        have hforce : P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
            selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t)) =
            (Real.exp (-t)) • e1Vec2 := by
          have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
            Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
            hwC01, hwD01, show ql t = 0 from rfl, show vl t = 0 from rfl, hsp, add_zero]
          simp only [P, mkLinearBumpParams, inv_one, one_smul, mul_zero, zero_smul, zero_add,
            mul_one, hV0, hV1]
          rw [sub_eq_add_neg, ← neg_smul, ← add_smul, smul_smul]
          congr 1; ring
        rw [hforce]
        simpa [V] using hdv
    · change HasDerivAt (fun τ ↦ Q τ 1) (V t 1) t ∧
        HasDerivAt (fun τ ↦ V τ 1)
          (P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
            selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t))) t
      refine ⟨?_, ?_⟩
      · have hdq : HasDerivAt (fun τ ↦ (-(1 + Real.exp (-τ))) • e1Vec2)
            ((Real.exp (-t)) • e1Vec2) t := by
          simpa using (((hasDerivAt_const t (1 : ℝ)).add (hderiv_exp t)).neg).smul_const e1Vec2
        simpa [Q, V] using hdq
      · have hdv : HasDerivAt (fun τ ↦ (Real.exp (-τ)) • e1Vec2)
            ((-Real.exp (-t)) • e1Vec2) t := by
          simpa using (hderiv_exp t).smul_const e1Vec2
        have hforce : P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
            selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t)) =
            (-Real.exp (-t)) • e1Vec2 := by
          have herr : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
            Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
            hwC10, hwD10, show ql t = 0 from rfl, show vl t = 0 from rfl, hsp, add_zero]
          simp only [P, mkLinearBumpParams, inv_one, one_smul, mul_zero, zero_smul, zero_add,
            mul_one, hV0, hV1, neg_smul, sub_neg_eq_add]
          rw [← add_smul, smul_smul]; congr 2; ring
        rw [hforce]
        simpa [V] using hdv
  refine ⟨P, ql, vl, Q, V, hsmooth, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    isVirtualLeader_zero, hsol, ?_⟩
  intro hlit
  obtain ⟨_, hdv0⟩ := hlit 0 le_rfl 0
  have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hQ01 : ‖Q 0 0 - Q 0 1‖ = 4 := by
    have := hdist 0 le_rfl; norm_num at this; exact this
  have hnorm_lit : ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) 1‖ = 4 := by
    simpa [P, mkLinearBumpParams] using hQ01
  have hwC_lit : P.wC (P.rC * 4) = 0 := by
    change wBumpUnit (1 * 4) = 0; rw [one_mul]; exact hwC_supp 4 (by norm_num)
  have hwD_lit : P.wD (P.rD * 4) = 0 := by
    change wBumpUnit (5 * 4 - 4) = 0
    rw [show (5 : ℝ) * 4 - 4 = 20 - 4 by norm_num]
    exact hwD_supp 20 (by norm_num)
  have hderiv_true : HasDerivAt (fun τ' ↦ (1 : ℝ)⁻¹ • V ((P.rC / 1) * τ') 0) e1Vec2 0 := by
    have h := (hderiv_exp 0).neg.smul_const e1Vec2
    simpa [P, mkLinearBumpParams, V] using h
  have hrhs_zero : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
      ((toNondimParams P 1 one_pos).A' *
        P.wC (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j‖)) •
        (P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j)) -
      (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ((toNondimParams P 1 one_pos).B' *
          P.wD (P.rD * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j‖)) •
          ((1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) j)) -
      (((toNondimParams P 1 one_pos).α' * P.k (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 -
          P.rC⁻¹ • ql ((P.rC / 1) * 0)‖) /
          ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0)‖) •
        (P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0))) -
      (((toNondimParams P 1 one_pos).β' * P.p (1 * ‖(1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 -
          (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0)‖) /
          ‖(1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0)‖) •
        ((1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0))) = 0 := by
    rw [herr, Finset.sum_singleton, Finset.sum_singleton, hnorm_lit, hwC_lit, hwD_lit]
    simp [P, mkLinearBumpParams]
  rw [hrhs_zero] at hdv0
  exact e1Vec2_ne_zero (hderiv_true.unique hdv0)

/-- Counterexample 2 to `\label{comp:dynamics-nondim}` (`06_computational.tex:32`): even when
`r_D = r_C = 2`, `v_char = 1`, `r_0 = v_0 = 0`, and `k(s) = p(s) = s`, a stationary
`IsModelSolution` violates `IsLiteralNondimSolution` because
`-α' k(r_C ‖q'_{il}‖) q'_{il}/‖q'_{il}‖` omits a factor of `r_C⁻¹`. -/
theorem counterexample_literal_nondim_pos_scale :
    ∃ (P : FlockingParams) (ql vl : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      P.rD = P.rC ∧ P.rC = 2 ∧ P.r0 = 0 ∧ P.v0 = 0 ∧
      (∀ s, P.k s = s) ∧ (∀ s, P.p s = s) ∧ IsVirtualLeader ql vl (fun _ ↦ 0) ∧
      IsModelSolution P ql vl Q V ∧
      ¬ IsLiteralNondimSolution P 1 one_pos
        (fun t' ↦ P.rC⁻¹ • ql ((P.rC / 1) * t'))
        (fun t' ↦ (1 : ℝ)⁻¹ • vl ((P.rC / 1) * t'))
        (fun t' i ↦ P.rC⁻¹ • Q ((P.rC / 1) * t') i)
        (fun t' i ↦ (1 : ℝ)⁻¹ • V ((P.rC / 1) * t') i) := by
  obtain ⟨hwC_nn, hwC_le1, hwC_anti, hwC_c1, hwC_supp⟩ := wBumpUnit_div_two_spec
  let P : FlockingParams := mkLinearBumpParams 1 2 1 2 1 0 0 0
    one_pos (by norm_num) one_pos (by norm_num) zero_le_one le_rfl le_rfl le_rfl
    (fun s ↦ wBumpUnit (s / 2)) (fun s ↦ wBumpUnit (s / 2))
    hwC_nn hwC_le1 hwC_anti hwC_c1 hwC_supp
    hwC_nn hwC_le1 hwC_anti hwC_c1 hwC_supp
  let ql : ℝ → AgentVec 2 := fun _ ↦ 0
  let vl : ℝ → AgentVec 2 := fun _ ↦ 0
  let Q : ℝ → AgentConfig 2 2 := fun _ i ↦
    if i = 0 then ((1 / 2 : ℝ)) • e1Vec2 else (-(1 / 2 : ℝ)) • e1Vec2
  let V : ℝ → AgentConfig 2 2 := fun _ _ ↦ 0
  have hQ0 : ∀ t, Q t 0 = (1 / 2 : ℝ) • e1Vec2 := fun _ ↦ rfl
  have hQ1 : ∀ t, Q t 1 = (-(1 / 2 : ℝ)) • e1Vec2 := fun _ ↦ rfl
  have hQ01 : Q 0 0 - Q 0 1 = e1Vec2 := by
    rw [hQ0 0, hQ1 0, neg_smul, sub_neg_eq_add, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hnormQ : ‖Q 0 0 - Q 0 1‖ = 1 := by rw [hQ01, norm_e1Vec2]
  have hwC1 : P.wC 1 = 1 / 2 := by
    change wBumpUnit ((1 : ℝ) / 2) = 1 / 2; exact wBumpUnit_spec.2.2.2.2.2.2
  have hsol : IsModelSolution P ql vl Q V := by
    rw [isModelSolution_iff]
    intro t _ i
    have hnorm0 : ‖Q t 0‖ = 1 / 2 := by
      rw [hQ0 t, norm_smul, Real.norm_of_nonneg (by norm_num), norm_e1Vec2, mul_one]
    have hnorm1 : ‖Q t 1‖ = 1 / 2 := by
      rw [hQ1 t, norm_smul, Real.norm_of_nonpos (by norm_num), norm_e1Vec2, mul_one, neg_neg]
    fin_cases i
    · change HasDerivAt (fun τ ↦ Q τ 0) (V t 0) t ∧
        HasDerivAt (fun τ ↦ V τ 0)
          (P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
            selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t))) t
      refine ⟨by simpa [Q, V] using hasDerivAt_const t ((1 / 2 : ℝ) • e1Vec2), ?_⟩
      have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      have hf : P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
          selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t)) = 0 := by
        rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
          Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
          selfPropulsionForce_def, posAlignmentForce_def, velAlignmentForce_def, hGen_def, gGen_def]
        have hQ01_t : Q t 0 - Q t 1 = e1Vec2 := hQ01
        have hnorm01_t : ‖Q t 0 - Q t 1‖ = 1 := hnormQ
        rw [hnorm01_t, hwC1, hQ01_t]
        simp only [ql, vl, V, sub_zero, smul_zero, add_zero, P, mkLinearBumpParams, inv_one,
          one_smul]
        rw [hnorm0]
        simp only [show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, ite_false, id_eq, hQ0 t]
        rw [smul_smul, ← add_smul,
          show (1 * (1 / 2) : ℝ) + -(1 * ((1 / 2) / (1 / 2))) * (1 / 2) = 0 by norm_num,
          zero_smul]
      rw [hf]
      exact hasDerivAt_const t (0 : AgentVec 2)
    · change HasDerivAt (fun τ ↦ Q τ 1) (V t 1) t ∧
        HasDerivAt (fun τ ↦ V τ 1)
          (P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
            selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t))) t
      refine ⟨by simpa [Q, V] using hasDerivAt_const t ((-(1 / 2 : ℝ)) • e1Vec2), ?_⟩
      have herr : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
      have hf : P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
          selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t)) = 0 := by
        rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
          Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
          selfPropulsionForce_def, posAlignmentForce_def, velAlignmentForce_def, hGen_def, gGen_def]
        have hQ10_t : Q t 1 - Q t 0 = -e1Vec2 := by rw [← neg_sub, hQ01]
        have hnorm10_t : ‖Q t 1 - Q t 0‖ = 1 := by rw [norm_sub_rev]; exact hnormQ
        rw [hnorm10_t, hwC1, hQ10_t]
        simp only [ql, vl, V, sub_zero, smul_zero, add_zero, P, mkLinearBumpParams, inv_one,
          one_smul]
        rw [hnorm1]
        simp only [show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, ite_false, id_eq, hQ1 t]
        rw [smul_neg, ← neg_smul, smul_smul, ← add_smul,
          show -(1 * (1 / 2) : ℝ) + -(1 * ((1 / 2) / (1 / 2))) * -(1 / 2) = 0 by norm_num,
          zero_smul]
      rw [hf]
      exact hasDerivAt_const t (0 : AgentVec 2)
  refine ⟨P, ql, vl, Q, V, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    isVirtualLeader_zero, hsol, ?_⟩
  intro hlit
  obtain ⟨_, hdv0⟩ := hlit 0 le_rfl 0
  have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hQ01' : ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) 1‖ = 1 / 2 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.hrC.le), hnormQ]
    norm_num [P, mkLinearBumpParams]
  have hQ0' : ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0)‖ = 1 / 4 := by
    rw [hQ0 ((P.rC / 1) * 0), show ql ((P.rC / 1) * 0) = 0 from rfl, smul_zero, sub_zero,
      smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num [P, mkLinearBumpParams]), norm_e1Vec2]
    norm_num [P, mkLinearBumpParams]
  have hrhs : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
      ((toNondimParams P 1 one_pos).A' *
        P.wC (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j‖)) •
        (P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j)) -
      (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ((toNondimParams P 1 one_pos).B' *
          P.wD (P.rD * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) j‖)) •
          ((1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) j)) -
      (((toNondimParams P 1 one_pos).α' * P.k (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 -
          P.rC⁻¹ • ql ((P.rC / 1) * 0)‖) /
          ‖P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0)‖) •
        (P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0))) -
      (((toNondimParams P 1 one_pos).β' * P.p (1 * ‖(1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 -
          (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0)‖) /
          ‖(1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0)‖) •
        ((1 : ℝ)⁻¹ • V ((P.rC / 1) * 0) 0 - (1 : ℝ)⁻¹ • vl ((P.rC / 1) * 0))) =
      (-(1 : ℝ)) • e1Vec2 := by
    rw [herr, Finset.sum_singleton, Finset.sum_singleton, hQ01', hQ0']
    have hdiff' : P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 1) * 0) 1 =
        (1 / 2 : ℝ) • e1Vec2 := by
      rw [← smul_sub, hQ01]; norm_num [P, mkLinearBumpParams]
    have hq0' : P.rC⁻¹ • Q ((P.rC / 1) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 1) * 0) =
        (1 / 4 : ℝ) • e1Vec2 := by
      rw [hQ0 ((P.rC / 1) * 0), show ql ((P.rC / 1) * 0) = 0 from rfl, smul_zero, sub_zero,
        smul_smul]
      congr 1; norm_num [P, mkLinearBumpParams]
    rw [hdiff', hq0']
    simp only [toNondimParams_A', toNondimParams_α', show P.rC = 2 from rfl,
      show P.A = 1 from rfl, show P.M = 1 from rfl, show P.α = 1 from rfl,
      show P.k = id from rfl, V, vl, smul_zero, sub_self, mul_zero,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, hwC1, id_eq]
    rw [sub_zero, sub_zero, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1
    norm_num
  have hdv_zero : HasDerivAt (fun τ' ↦ (1 : ℝ)⁻¹ • V ((P.rC / 1) * τ') 0) 0 0 := by
    simpa [V] using hasDerivAt_const (0 : ℝ) (0 : AgentVec 2)
  rw [hrhs] at hdv0
  have heq := hdv_zero.unique hdv0
  have h1 : ((-(1 : ℝ)) • e1Vec2) = 0 := heq.symm
  simp only [neg_smul, one_smul, neg_eq_zero] at h1
  exact e1Vec2_ne_zero h1

/-- Counterexample 3 to `\label{comp:dynamics-nondim}` (`06_computational.tex:33`): even when
`r_D = r_C = 1`, `r_0 = v_0 = 0`, and `k(s) = p(s) = s`, choosing `v_char = 2 ≠ 1` makes
`IsModelSolution` hold while `IsLiteralNondimSolution` fails because
`-β' p(v_char ‖v'_{il}‖) v'_{il}/‖v'_{il}‖` omits a factor of `v_char⁻¹`. -/
theorem counterexample_literal_nondim_vel_scale :
    ∃ (P : FlockingParams) (ql vl : ℝ → AgentVec 2) (Q V : ℝ → AgentConfig 2 2),
      P.rD = P.rC ∧ P.rC = 1 ∧ P.r0 = 0 ∧ P.v0 = 0 ∧
      (∀ s, P.k s = s) ∧ (∀ s, P.p s = s) ∧ IsVirtualLeader ql vl (fun _ ↦ 0) ∧
      IsModelSolution P ql vl Q V ∧
      ¬ IsLiteralNondimSolution P 2 two_pos
        (fun t' ↦ P.rC⁻¹ • ql ((P.rC / 2) * t'))
        (fun t' ↦ (2 : ℝ)⁻¹ • vl ((P.rC / 2) * t'))
        (fun t' i ↦ P.rC⁻¹ • Q ((P.rC / 2) * t') i)
        (fun t' i ↦ (2 : ℝ)⁻¹ • V ((P.rC / 2) * t') i) := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, _, hw_supp, _⟩ := wBumpUnit_spec
  let P : FlockingParams := mkLinearBumpParams 1 1 1 1 0 0 1 0
    one_pos one_pos one_pos one_pos le_rfl le_rfl zero_le_one le_rfl
    wBumpUnit wBumpUnit
    hw_nn hw_le1 hw_anti hw_c1 hw_supp
    hw_nn hw_le1 hw_anti hw_c1 hw_supp
  let ql : ℝ → AgentVec 2 := fun _ ↦ 0
  let vl : ℝ → AgentVec 2 := fun _ ↦ 0
  let Q : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then (-(Real.exp (-t) + 1)) • e1Vec2 else (Real.exp (-t) + 1) • e1Vec2
  let V : ℝ → AgentConfig 2 2 := fun t i ↦
    if i = 0 then (Real.exp (-t)) • e1Vec2 else (-Real.exp (-t)) • e1Vec2
  have hQ0 : ∀ t, Q t 0 = (-(Real.exp (-t) + 1)) • e1Vec2 := fun _ ↦ rfl
  have hQ1 : ∀ t, Q t 1 = (Real.exp (-t) + 1) • e1Vec2 := fun _ ↦ rfl
  have hV0 : ∀ t, V t 0 = (Real.exp (-t)) • e1Vec2 := fun _ ↦ rfl
  have hV1 : ∀ t, V t 1 = (-Real.exp (-t)) • e1Vec2 := fun _ ↦ rfl
  have hderiv_exp : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rwa [mul_neg_one] at h
  have hdist : ∀ t : ℝ, ‖Q t 0 - Q t 1‖ = 2 * Real.exp (-t) + 2 := fun t ↦ by
    have h01 : Q t 0 - Q t 1 = (-(2 * Real.exp (-t) + 2)) • e1Vec2 := by
      rw [hQ0, hQ1, neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul, neg_smul]
      congr 2; ring
    have hpos : 0 < 2 * Real.exp (-t) + 2 := by positivity
    rw [h01, norm_smul, norm_e1Vec2, mul_one, Real.norm_of_nonpos (by linarith)]
    ring
  have hsol : IsModelSolution P ql vl Q V := by
    rw [isModelSolution_iff]
    intro t _ i
    have hnorm01 : ‖Q t 0 - Q t 1‖ = 2 * Real.exp (-t) + 2 := hdist t
    have hnorm10 : ‖Q t 1 - Q t 0‖ = 2 * Real.exp (-t) + 2 := by rw [norm_sub_rev]; exact hnorm01
    have hwC01 : P.wC ‖Q t 0 - Q t 1‖ = 0 :=
      hw_supp _ (by rw [hnorm01]; linarith [Real.exp_pos (-t)])
    have hwC10 : P.wC ‖Q t 1 - Q t 0‖ = 0 :=
      hw_supp _ (by rw [hnorm10]; linarith [Real.exp_pos (-t)])
    have hwD01 : P.wD ‖Q t 0 - Q t 1‖ = 0 :=
      hw_supp _ (by rw [hnorm01]; linarith [Real.exp_pos (-t)])
    have hwD10 : P.wD ‖Q t 1 - Q t 0‖ = 0 :=
      hw_supp _ (by rw [hnorm10]; linarith [Real.exp_pos (-t)])
    fin_cases i
    · change HasDerivAt (fun τ ↦ Q τ 0) (V t 0) t ∧
        HasDerivAt (fun τ ↦ V τ 0)
          (P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
            selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t))) t
      refine ⟨?_, ?_⟩
      · have hdq : HasDerivAt (fun τ ↦ (-(Real.exp (-τ) + 1)) • e1Vec2)
            ((Real.exp (-t)) • e1Vec2) t := by
          simpa using (((hderiv_exp t).add_const (1 : ℝ)).neg).smul_const e1Vec2
        simpa [Q, V] using hdq
      · have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
        have hpos_v : 0 < ‖V t 0‖ := norm_pos_iff.mpr (by
          simp [hV0, (Real.exp_pos (-t)).ne', e1Vec2_ne_zero])
        have hf : P.M⁻¹ • (conservativeForce P (Q t) 0 + dissipativeForce P (Q t) (V t) 0 +
            selfPropulsionForce P (Q t 0) (ql t) (V t 0) (vl t)) = (-Real.exp (-t)) • e1Vec2 := by
          rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
            Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
            hwC01, hwD01, selfPropulsionForce_def, posAlignmentForce_def, velAlignmentForce_def,
            hGen_def, gGen_def]
          simp only [ql, vl, P, mkLinearBumpParams, mul_zero, zero_smul, zero_add,
            inv_one, one_smul, sub_zero, id_eq]
          split_ifs <;> first
            | exact False.elim (not_le.mpr hpos_v ‹_›)
            | (rw [div_self hpos_v.ne']; simp [hV0])
        rw [hf]
        simpa [V] using (hderiv_exp t).smul_const e1Vec2
    · change HasDerivAt (fun τ ↦ Q τ 1) (V t 1) t ∧
        HasDerivAt (fun τ ↦ V τ 1)
          (P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
            selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t))) t
      refine ⟨?_, ?_⟩
      · have hdq : HasDerivAt (fun τ ↦ (Real.exp (-τ) + 1) • e1Vec2)
            ((-Real.exp (-t)) • e1Vec2) t := by
          simpa using ((hderiv_exp t).add_const (1 : ℝ)).smul_const e1Vec2
        simpa [Q, V] using hdq
      · have herr : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
        have hpos_v : 0 < ‖V t 1‖ := norm_pos_iff.mpr (by
          simp [hV1, (Real.exp_pos (-t)).ne', e1Vec2_ne_zero])
        have hf : P.M⁻¹ • (conservativeForce P (Q t) 1 + dissipativeForce P (Q t) (V t) 1 +
            selfPropulsionForce P (Q t 1) (ql t) (V t 1) (vl t)) = (Real.exp (-t)) • e1Vec2 := by
          rw [conservativeForce_def, dissipativeForce_def, herr, Finset.sum_singleton,
            Finset.sum_singleton, pairConservativeForce_def, pairDissipativeForce_def,
            hwC10, hwD10, selfPropulsionForce_def, posAlignmentForce_def, velAlignmentForce_def,
            hGen_def, gGen_def]
          simp only [ql, vl, P, mkLinearBumpParams, mul_zero, zero_smul, zero_add,
            inv_one, one_smul, sub_zero, id_eq]
          split_ifs <;> first
            | exact False.elim (not_le.mpr hpos_v ‹_›)
            | (rw [div_self hpos_v.ne']; simp [hV1])
        rw [hf]
        simpa [V] using ((hderiv_exp t).neg).smul_const e1Vec2
  refine ⟨P, ql, vl, Q, V, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    isVirtualLeader_zero, hsol, ?_⟩
  intro hlit
  obtain ⟨_, hdv0⟩ := hlit 0 le_rfl 0
  have herr : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hderiv_true : HasDerivAt (fun τ' ↦ (2 : ℝ)⁻¹ • V ((P.rC / 2) * τ') 0)
      ((-(1 / 4 : ℝ)) • e1Vec2) 0 := by
    have hlin : HasDerivAt (fun τ' : ℝ ↦ (1 / 2 : ℝ) * τ') (1 / 2) 0 := hasDerivAt_const_mul _
    have hcomp := (hderiv_exp ((1 / 2 : ℝ) * 0)).scomp 0 hlin
    have hd := (hcomp.smul_const e1Vec2).const_smul (2 : ℝ)⁻¹
    convert hd using 1
    · ext τ'; simp [P, mkLinearBumpParams, V]
    · simp only [mul_zero, neg_zero, Real.exp_zero, smul_smul]; norm_num
  have hw01 : P.wC ‖Q 0 0 - Q 0 1‖ = 0 := by
    apply hw_supp; rw [hdist 0]; norm_num
  have hwD01 : P.wD ‖Q 0 0 - Q 0 1‖ = 0 := by
    apply hw_supp; rw [hdist 0]; norm_num
  have hrhs : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
      ((toNondimParams P 2 two_pos).A' *
        P.wC (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 2) * 0) j‖)) •
        (P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 2) * 0) j)) -
      (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ((toNondimParams P 2 two_pos).B' *
          P.wD (P.rD * ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 2) * 0) j‖)) •
          ((2 : ℝ)⁻¹ • V ((P.rC / 2) * 0) 0 - (2 : ℝ)⁻¹ • V ((P.rC / 2) * 0) j)) -
      (((toNondimParams P 2 two_pos).α' * P.k (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 -
          P.rC⁻¹ • ql ((P.rC / 2) * 0)‖) /
          ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 2) * 0)‖) •
        (P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • ql ((P.rC / 2) * 0))) -
      (((toNondimParams P 2 two_pos).β' * P.p (2 * ‖(2 : ℝ)⁻¹ • V ((P.rC / 2) * 0) 0 -
          (2 : ℝ)⁻¹ • vl ((P.rC / 2) * 0)‖) /
          ‖(2 : ℝ)⁻¹ • V ((P.rC / 2) * 0) 0 - (2 : ℝ)⁻¹ • vl ((P.rC / 2) * 0)‖) •
        ((2 : ℝ)⁻¹ • V ((P.rC / 2) * 0) 0 - (2 : ℝ)⁻¹ • vl ((P.rC / 2) * 0))) =
      (-(1 / 2 : ℝ)) • e1Vec2 := by
    rw [herr, Finset.sum_singleton, Finset.sum_singleton]
    have hwC' :
        P.wC (P.rC * ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 2) * 0) 1‖) = 0 := by
      simpa [P, mkLinearBumpParams] using hw01
    have hwD' :
        P.wD (P.rD * ‖P.rC⁻¹ • Q ((P.rC / 2) * 0) 0 - P.rC⁻¹ • Q ((P.rC / 2) * 0) 1‖) = 0 := by
      simpa [P, mkLinearBumpParams] using hwD01
    rw [hwC', hwD']
    simp only [toNondimParams_α', toNondimParams_β', P, mkLinearBumpParams, mul_zero, inv_one,
      one_smul, zero_mul, zero_div, zero_smul, sub_zero, hV0, show vl 0 = 0 from rfl,
      smul_zero, neg_zero, Real.exp_zero, id_eq]
    have hnorm_half : ‖(2 : ℝ)⁻¹ • e1Vec2‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_e1Vec2]; norm_num
    rw [hnorm_half, zero_sub, smul_smul, ← neg_smul]
    congr 1
    norm_num
  rw [hrhs] at hdv0
  have heq := hdv0.unique hderiv_true
  have hdiff : ((1 / 4 : ℝ) • e1Vec2) = 0 := by
    have hadd := congrArg (fun v : AgentVec 2 ↦ v + (1 / 2 : ℝ) • e1Vec2) heq
    rw [← add_smul, ← add_smul] at hadd
    norm_num at hadd
    exact hadd.symm
  simp only [smul_eq_zero] at hdiff
  rcases hdiff with h | h
  · norm_num at h
  · exact e1Vec2_ne_zero h

/-- Counterexample to `v_b = v_0 / r_C` (`06_computational.tex:96, 99`): whenever `v_0 ≠ v_char`,
the ratio identity `A' / B' = v_b⁻¹ (A / B)` fails for `v_0 / r_C`. -/
theorem counterexample_bodyLengthSpeed_ratio :
    ∃ (P : FlockingParams) (vChar : ℝ) (hvChar : 0 < vChar),
      0 < P.v0 ∧ P.v0 ≠ vChar ∧
      (toNondimParams P vChar hvChar).A' / (toNondimParams P vChar hvChar).B' ≠
        (P.v0 / P.rC)⁻¹ * (P.A / P.B) := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, _, hw_supp, _⟩ := wBumpUnit_spec
  let P : FlockingParams := mkLinearBumpParams 1 1 1 1 1 0 1 (1 / 2)
    one_pos one_pos one_pos one_pos zero_le_one le_rfl zero_le_one (by norm_num)
    wBumpUnit wBumpUnit
    hw_nn hw_le1 hw_anti hw_c1 hw_supp
    hw_nn hw_le1 hw_anti hw_c1 hw_supp
  refine ⟨P, 1, one_pos, by norm_num [P, mkLinearBumpParams],
    by norm_num [P, mkLinearBumpParams], ?_⟩
  rw [toNondimParams_A', toNondimParams_B']
  norm_num [P, mkLinearBumpParams]

/-! ### 3. Group density, body-length speed, motion regimes, and propeller drain -/

/-- Dimensionless group density `ρ = N (0.5 / r_0')^d` (Section 6.2). -/
noncomputable def groupDensity (N d : ℕ) (r0' : ℝ) : ℝ :=
  (N : ℝ) * ((1 / 2 : ℝ) / r0') ^ d

/-- Volume-ratio formula `ρ = N V_d(0.5) / V_d(r_0')` (`06_computational.tex:86-90`) for
`r_0' > 0`, where `V_d(r)` is the Lebesgue volume of the `d`-dimensional Euclidean ball of
radius `r`. -/
theorem groupDensity_eq_ball_volume_ratio (N d : ℕ) {r0' : ℝ} (hr0' : 0 < r0') :
    (N : ℝ) * (volume (Metric.ball (0 : AgentVec d) (1 / 2))).toReal /
      (volume (Metric.ball (0 : AgentVec d) r0')).toReal =
      groupDensity N d r0' := by
  by_cases hd : 0 < d
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball, Fintype.card_fin]
    have hpi : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal hr0'.le, ENNReal.toReal_ofReal hpi.le]
    rw [groupDensity, div_pow]
    field_simp [hpi.ne', hr0'.ne']
    rw [div_pow, one_pow]
    field_simp [hr0'.ne']
    ring
  · obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
    have h12 : Metric.ball (0 : AgentVec 0) (1 / 2) = {0} := by
      ext x; simp [Subsingleton.elim x 0]
    have hr : Metric.ball (0 : AgentVec 0) r0' = {0} := by
      ext x; simp [Subsingleton.elim x 0, hr0']
    rw [h12, hr, volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton 0)]
    simp [groupDensity]

/-- Corrected characteristic speed in body lengths per second `v_b = v_char / r_C`
(Section 6.2; correcting the `v_0 / r_C` expression in `06_computational.tex:96`, see
`README.md`, `## Formalization Notes`). -/
noncomputable def bodyLengthSpeed (vChar rC : ℝ) : ℝ :=
  vChar / rC

/-- Ratio identity `A' / B' = v_b⁻¹ (A / B)` from Section 6.2 with the
corrected `v_b = v_char / r_C` (`bodyLengthSpeed`). -/
theorem nondim_force_ratio (P : FlockingParams) {vChar : ℝ} (hvChar : 0 < vChar) :
    (toNondimParams P vChar hvChar).A' / (toNondimParams P vChar hvChar).B' =
      (bodyLengthSpeed vChar P.rC)⁻¹ * (P.A / P.B) := by
  have hrC_ne : P.rC ≠ 0 := P.hrC.ne'
  have hv_ne : vChar ≠ 0 := hvChar.ne'
  have hM_ne : P.M ≠ 0 := P.hM.ne'
  have hB_ne : P.B ≠ 0 := P.hB.ne'
  rw [toNondimParams_A', toNondimParams_B', bodyLengthSpeed]
  field_simp [hrC_ne, hv_ne, hM_ne, hB_ne]

/-- Five-tuple `(B', α', r_0', β', v_0')` for the nine simulation regimes in Table 1. -/
noncomputable def motionRegimeTable : Fin 9 → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (1, 1, 4.64, 1, 0.5)
  | 1 => (1, 1, 4.64, 0, 0)
  | 2 => (1, 1, 4.64, 1, 0)
  | 3 => (1, 0, 4.64, 1, 0)
  | 4 => (10, 1, 7.93, 1, 0.5)
  | 5 => (10, 1, 3.23, 1, 0.5)
  | 6 => (10, 1, 2.32, 1, 0.5)
  | 7 => (0.2, 1, 4.64, 0.2, 0.5)
  | 8 => (5, 1, 4.64, 5, 0.5)

/-- Propeller battery drain proportionality: with motor torque
`‖T‖ = I / k_T` and propeller thrust `‖u‖ = K_T ‖T‖ / (K_Q D)`, input current satisfies
`I = (k_T K_Q D / K_T) ‖u‖`. -/
theorem battery_drain_proportional_to_thrust {kT KT KQ D I torqueNorm thrustNorm : ℝ}
    (hkT : kT ≠ 0) (hKT : KT ≠ 0) (hKQ : KQ ≠ 0) (hD : D ≠ 0)
    (htorque : torqueNorm = I / kT)
    (hthrust : thrustNorm = KT * torqueNorm / (KQ * D)) :
    I = (kT * KQ * D / KT) * thrustNorm := by
  rw [hthrust, htorque]
  field_simp [hkT, hKT, hKQ, hD]

/-! ### 4. Time-averaged metrics and grid optimization -/

/-- Time- and agent-averaged battery drain `Ū`. -/
noncomputable def timeAvgBatteryDrain {N d : ℕ} (T' : ℝ)
    (u' : ℝ → Fin N → AgentVec d) : ℝ :=
  (1 / (T' * (N : ℝ))) * ∑ i : Fin N, ∫ τ in (0 : ℝ)..T', ‖u' τ i‖

/-- Time- and agent-averaged position deviation `Q̄_dev`. -/
noncomputable def timeAvgPosDev {N d : ℕ} (T' : ℝ)
    (ql' : ℝ → AgentVec d) (Q' : ℝ → AgentConfig N d) : ℝ :=
  (1 / (T' * (N : ℝ))) * ∑ i : Fin N, ∫ τ in (0 : ℝ)..T', ‖Q' τ i - ql' τ‖

/-- Time- and agent-averaged velocity deviation `V̄_dev`. -/
noncomputable def timeAvgVelDev {N d : ℕ} (T' : ℝ)
    (vl' : ℝ → AgentVec d) (V' : ℝ → AgentConfig N d) : ℝ :=
  (1 / (T' * (N : ℝ))) * ∑ i : Fin N, ∫ τ in (0 : ℝ)..T', ‖V' τ i - vl' τ‖

/-- Dimensionless task battery drain `Ū` evaluated on the dimensionless self-propulsion force
along `(Q', V')` relative to `(ql', vl')`. -/
noncomputable def nondimTaskBatteryDrain {N d : ℕ} (P : FlockingParams) (vChar : ℝ)
    (hvChar : 0 < vChar) (T' : ℝ)
    (ql' vl' : ℝ → AgentVec d) (Q' V' : ℝ → AgentConfig N d) : ℝ :=
  timeAvgBatteryDrain T' fun τ i ↦
    nondimSelfPropulsionForce P vChar hvChar (Q' τ i) (ql' τ) (V' τ i) (vl' τ)

lemma timeAvgBatteryDrain_nonneg {N d : ℕ} (hN : 0 < N) {T' : ℝ} (hT' : 0 < T')
    (u' : ℝ → Fin N → AgentVec d) :
    0 ≤ timeAvgBatteryDrain T' u' := by
  have hTN : 0 < T' * (N : ℝ) := mul_pos hT' (Nat.cast_pos.mpr hN)
  refine mul_nonneg (div_nonneg zero_le_one hTN.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact intervalIntegral.integral_nonneg hT'.le fun _ _ ↦ norm_nonneg _

lemma timeAvgPosDev_nonneg {N d : ℕ} (hN : 0 < N) {T' : ℝ} (hT' : 0 < T')
    (ql' : ℝ → AgentVec d) (Q' : ℝ → AgentConfig N d) :
    0 ≤ timeAvgPosDev T' ql' Q' := by
  have hTN : 0 < T' * (N : ℝ) := mul_pos hT' (Nat.cast_pos.mpr hN)
  refine mul_nonneg (div_nonneg zero_le_one hTN.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact intervalIntegral.integral_nonneg hT'.le fun _ _ ↦ norm_nonneg _

lemma timeAvgVelDev_nonneg {N d : ℕ} (hN : 0 < N) {T' : ℝ} (hT' : 0 < T')
    (vl' : ℝ → AgentVec d) (V' : ℝ → AgentConfig N d) :
    0 ≤ timeAvgVelDev T' vl' V' := by
  have hTN : 0 < T' * (N : ℝ) := mul_pos hT' (Nat.cast_pos.mpr hN)
  refine mul_nonneg (div_nonneg zero_le_one hTN.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact intervalIntegral.integral_nonneg hT'.le fun _ _ ↦ norm_nonneg _

/-- Control parameter vector `θ = (α', r_0', β', v_0') ∈ ℝ^4` and feasible region `Θ`. -/
def feasibleControlRegion : Set (ℝ × ℝ × ℝ × ℝ) :=
  {θ | 0 ≤ θ.1 ∧ θ.1 ≤ 5 ∧ 0 ≤ θ.2.1 ∧ θ.2.1 ≤ 20 ∧
    0 ≤ θ.2.2.1 ∧ θ.2.2.1 ≤ 5 ∧ 0 ≤ θ.2.2.2 ∧ θ.2.2.2 ≤ 2}

/-- Existence of a constrained minimizer on any finite parameter grid `Ξ ⊆ feasibleControlRegion`
for `\label{opt:eq:cosntr-opt-problem}` (`07_optimization.tex:90-100, 116`), where
`nondimTaskBatteryDrain`, `timeAvgPosDev`, and `timeAvgVelDev` are evaluated along dimensionless
ODE solutions `IsNondimSolution` matched to each `θ ∈ Ξ`. -/
theorem exists_grid_optimal_control {N d : ℕ} (hN : 0 < N) {T' vChar Qmax Vmax : ℝ}
    (hT' : 0 < T') (hvChar : 0 < vChar)
    (Ξ : Finset (ℝ × ℝ × ℝ × ℝ))
    (hΞ : (↑Ξ : Set (ℝ × ℝ × ℝ × ℝ)) ⊆ feasibleControlRegion)
    (Pθ : (ℝ × ℝ × ℝ × ℝ) → FlockingParams)
    (hparam : ∀ θ ∈ Ξ,
      let ND := toNondimParams (Pθ θ) vChar hvChar
      (ND.α', ND.r0', ND.β', ND.v0') = θ)
    (ql' vl' : ℝ → AgentVec d) (Q' V' : (ℝ × ℝ × ℝ × ℝ) → ℝ → AgentConfig N d)
    (hsol : ∀ θ ∈ Ξ, IsNondimSolution (Pθ θ) vChar hvChar ql' vl' (Q' θ) (V' θ))
    (hfeas : ∃ θ ∈ Ξ,
      timeAvgPosDev T' ql' (Q' θ) ≤ Qmax ∧
      timeAvgVelDev T' vl' (V' θ) ≤ Vmax) :
    ∃ θ_opt ∈ Ξ,
      θ_opt ∈ feasibleControlRegion ∧
      (let ND := toNondimParams (Pθ θ_opt) vChar hvChar
       (ND.α', ND.r0', ND.β', ND.v0') = θ_opt) ∧
      IsNondimSolution (Pθ θ_opt) vChar hvChar ql' vl' (Q' θ_opt) (V' θ_opt) ∧
      0 ≤ nondimTaskBatteryDrain (Pθ θ_opt) vChar hvChar T' ql' vl' (Q' θ_opt) (V' θ_opt) ∧
      timeAvgPosDev T' ql' (Q' θ_opt) ≤ Qmax ∧
      timeAvgVelDev T' vl' (V' θ_opt) ≤ Vmax ∧
      ∀ θ ∈ Ξ,
        timeAvgPosDev T' ql' (Q' θ) ≤ Qmax →
        timeAvgVelDev T' vl' (V' θ) ≤ Vmax →
        nondimTaskBatteryDrain (Pθ θ_opt) vChar hvChar T' ql' vl' (Q' θ_opt) (V' θ_opt) ≤
          nondimTaskBatteryDrain (Pθ θ) vChar hvChar T' ql' vl' (Q' θ) (V' θ) := by
  classical
  let Ubar : ℝ × ℝ × ℝ × ℝ → ℝ := fun θ ↦
    nondimTaskBatteryDrain (Pθ θ) vChar hvChar T' ql' vl' (Q' θ) (V' θ)
  let S := Ξ.filter fun θ ↦
    timeAvgPosDev T' ql' (Q' θ) ≤ Qmax ∧ timeAvgVelDev T' vl' (V' θ) ≤ Vmax
  obtain ⟨θ₀, hθ₀_mem, hθ₀_feas⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨θ₀, Finset.mem_filter.mpr ⟨hθ₀_mem, hθ₀_feas⟩⟩
  obtain ⟨θ_opt, hθ_opt_mem, hmin⟩ := S.exists_min_image Ubar hS_ne
  obtain ⟨hXi, hQ, hV⟩ := Finset.mem_filter.mp hθ_opt_mem
  have hU_nn : 0 ≤ Ubar θ_opt := timeAvgBatteryDrain_nonneg hN hT' _
  exact ⟨θ_opt, hXi, hΞ hXi, hparam θ_opt hXi, hsol θ_opt hXi, hU_nn, hQ, hV,
    fun θ hθ hQθ hVθ ↦ hmin θ (Finset.mem_filter.mpr ⟨hθ, hQθ, hVθ⟩)⟩

/-- Joint non-vacuity witness for `exists_grid_optimal_control` (`N = 2`, `d = 2`, `T' = 1`),
exhibiting two feasible configurations in `feasibleControlRegion` (`r0' = 1` vs. the linear O-S
setting `r0' = 0`) with genuine `IsNondimSolution` trajectories where `r0' = 1` strictly outperforms
`r0' = 0` in `nondimTaskBatteryDrain` (`0 < 1 / 4`). -/
theorem exists_grid_optimal_control_witness :
    ∃ (Ξ : Finset (ℝ × ℝ × ℝ × ℝ)) (Pθ : (ℝ × ℝ × ℝ × ℝ) → FlockingParams)
      (ql' vl' : ℝ → AgentVec 2) (Q' V' : (ℝ × ℝ × ℝ × ℝ) → ℝ → AgentConfig 2 2),
      (↑Ξ : Set (ℝ × ℝ × ℝ × ℝ)) ⊆ feasibleControlRegion ∧
      (∀ θ ∈ Ξ,
        let ND := toNondimParams (Pθ θ) 1 one_pos
        (ND.α', ND.r0', ND.β', ND.v0') = θ) ∧
      (∀ θ ∈ Ξ, IsNondimSolution (Pθ θ) 1 one_pos ql' vl' (Q' θ) (V' θ)) ∧
      (∃ θ ∈ Ξ,
        timeAvgPosDev 1 ql' (Q' θ) ≤ 1 ∧
        timeAvgVelDev 1 vl' (V' θ) ≤ 0) ∧
      let θ₁ : ℝ × ℝ × ℝ × ℝ := (1, 1, 1, 1 / 2)
      let θ₂ : ℝ × ℝ × ℝ × ℝ := (1, 0, 1, 1 / 2)
      θ₁ ∈ Ξ ∧ θ₂ ∈ Ξ ∧
      nondimTaskBatteryDrain (Pθ θ₁) 1 one_pos 1 ql' vl' (Q' θ₁) (V' θ₁) = 0 ∧
      nondimTaskBatteryDrain (Pθ θ₂) 1 one_pos 1 ql' vl' (Q' θ₂) (V' θ₂) = 1 / 4 := by
  obtain ⟨hw_nn, hw_le1, hw_anti, hw_c1, hw_supp⟩ := wBumpUnit_div_two_spec
  let mkP : (ℝ × ℝ × ℝ × ℝ) → FlockingParams := fun θ ↦
    mkLinearBumpParams (1 / 4) 2 1 2 (max 0 θ.1 / 4) (2 * max 0 θ.2.1)
      (max 0 θ.2.2.1 / 2) (max 0 θ.2.2.2)
      (by norm_num) (by norm_num) one_pos (by norm_num)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun s ↦ wBumpUnit (s / 2)) (fun s ↦ wBumpUnit (s / 2))
      hw_nn hw_le1 hw_anti hw_c1 hw_supp
      hw_nn hw_le1 hw_anti hw_c1 hw_supp
  let θ₁ : ℝ × ℝ × ℝ × ℝ := (1, 1, 1, 1 / 2)
  let θ₂ : ℝ × ℝ × ℝ × ℝ := (1, 0, 1, 1 / 2)
  let Ξ : Finset (ℝ × ℝ × ℝ × ℝ) := {θ₁, θ₂}
  let ql' : ℝ → AgentVec 2 := fun _ ↦ 0
  let vl' : ℝ → AgentVec 2 := fun _ ↦ 0
  let Q' : (ℝ × ℝ × ℝ × ℝ) → ℝ → AgentConfig 2 2 := fun θ _ i ↦
    if θ = θ₁ then
      (if i = 0 then ((1 / 2 : ℝ)) • e1Vec2 else (-(1 / 2 : ℝ)) • e1Vec2)
    else
      (if i = 0 then ((1 / 4 : ℝ)) • e1Vec2 else (-(1 / 4 : ℝ)) • e1Vec2)
  let V' : (ℝ × ℝ × ℝ × ℝ) → ℝ → AgentConfig 2 2 := fun _ _ _ ↦ 0
  have hθ₁_ne : θ₁ ≠ θ₂ := by simp [θ₁, θ₂]
  have hmem₁ : θ₁ ∈ Ξ := by simp [Ξ]
  have hmem₂ : θ₂ ∈ Ξ := by simp [Ξ]
  have hsub : (↑Ξ : Set (ℝ × ℝ × ℝ × ℝ)) ⊆ feasibleControlRegion := by
    intro θ hθ
    simp only [Finset.mem_coe, Ξ, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;> simp [feasibleControlRegion, θ₁, θ₂] <;> norm_num
  have hparam : ∀ θ ∈ Ξ,
      let ND := toNondimParams (mkP θ) 1 one_pos
      (ND.α', ND.r0', ND.β', ND.v0') = θ := by
    intro θ hθ
    simp only [Ξ, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl <;>
      simp [toNondimParams_α', toNondimParams_r0', toNondimParams_β', toNondimParams_v0',
        mkP, mkLinearBumpParams, θ₁, θ₂] <;> norm_num
  have hwC_1 : wBumpUnit ((1 : ℝ) / 2) = 1 / 2 := wBumpUnit_spec.2.2.2.2.2.2
  have hsol : ∀ θ ∈ Ξ, IsNondimSolution (mkP θ) 1 one_pos ql' vl' (Q' θ) (V' θ) := by
    simp_rw [isNondimSolution_iff]
    intro θ hθ t' _ i
    simp only [Ξ, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl
    · have hQ₁0 : Q' θ₁ t' 0 = (1 / 2 : ℝ) • e1Vec2 := by simp [Q']
      have hQ₁1 : Q' θ₁ t' 1 = (-(1 / 2 : ℝ)) • e1Vec2 := by simp [Q']
      refine ⟨by simpa [V'] using hasDerivAt_const t' (Q' θ₁ t' i), ?_⟩
      have hsp_zero : nondimSelfPropulsionForce (mkP θ₁) 1 one_pos (Q' θ₁ t' i) (ql' t')
          (V' θ₁ t' i) (vl' t') = 0 := by
        have hqnorm : ‖Q' θ₁ t' i - ql' t'‖ = 1 / 2 := by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · rw [hQ₁0, show ql' t' = 0 from rfl, sub_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num), norm_e1Vec2, mul_one]
          · rw [hQ₁1, show ql' t' = 0 from rfl, sub_zero, norm_smul,
              Real.norm_of_nonpos (by norm_num), norm_e1Vec2, mul_one, neg_neg]
        have hr0_le : ‖Q' θ₁ t' i - ql' t'‖ ≤ (toNondimParams (mkP θ₁) 1 one_pos).r0' := by
          rw [hqnorm, toNondimParams_r0']; simp [mkP, mkLinearBumpParams, θ₁]; norm_num
        have hv0_le : ‖V' θ₁ t' i - vl' t'‖ ≤ (toNondimParams (mkP θ₁) 1 one_pos).v0' := by
          rw [show ‖V' θ₁ t' i - vl' t'‖ = 0 by simp [V', vl']]
          exact (toNondimParams (mkP θ₁) 1 one_pos).hv0'
        rw [nondimSelfPropulsionForce_def, nondimHGen_def, nondimGGen_def]
        simp only [hr0_le, hv0_le, ite_true, zero_smul, neg_zero, sub_self]
      have herr : ∀ j ∈ Finset.univ.erase i,
          ((toNondimParams (mkP θ₁) 1 one_pos).A' *
            (mkP θ₁).wC ((mkP θ₁).rC * ‖Q' θ₁ t' i - Q' θ₁ t' j‖)) •
            (Q' θ₁ t' i - Q' θ₁ t' j) = 0 := fun j hj ↦ by
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hdist : ‖Q' θ₁ t' i - Q' θ₁ t' j‖ = 1 := by
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
            rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
          · exact False.elim (hij rfl)
          · have hsub : Q' θ₁ t' 0 - Q' θ₁ t' 1 = e1Vec2 := by
              rw [hQ₁0, hQ₁1, neg_smul, sub_neg_eq_add, ← add_smul,
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
            rw [hsub, norm_e1Vec2]
          · have hsub : Q' θ₁ t' 1 - Q' θ₁ t' 0 = -e1Vec2 := by
              rw [hQ₁1, hQ₁0, neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul,
                show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
            rw [hsub, norm_neg, norm_e1Vec2]
          · exact False.elim (hij rfl)
        have hw0 : (mkP θ₁).wC ((mkP θ₁).rC * ‖Q' θ₁ t' i - Q' θ₁ t' j‖) = 0 := by
          rw [hdist]
          change wBumpUnit ((2 * 1) / 2) = 0
          rw [mul_one]
          exact hw_supp 2 le_rfl
        simp [hw0]
      have hD_zero : (∑ j ∈ Finset.univ.erase i,
          ((toNondimParams (mkP θ₁) 1 one_pos).B' *
            (mkP θ₁).wD ((mkP θ₁).rC * ‖Q' θ₁ t' i - Q' θ₁ t' j‖)) •
            (V' θ₁ t' i - V' θ₁ t' j)) = 0 := by
        simp [V']
      rw [Finset.sum_eq_zero herr, hD_zero, hsp_zero, sub_zero, add_zero]
      exact hasDerivAt_const t' (0 : AgentVec 2)
    · have hQ₂0 : Q' θ₂ t' 0 = (1 / 4 : ℝ) • e1Vec2 := by simp [Q', hθ₁_ne.symm]
      have hQ₂1 : Q' θ₂ t' 1 = (-(1 / 4 : ℝ)) • e1Vec2 := by simp [Q', hθ₁_ne.symm]
      refine ⟨by simpa [V'] using hasDerivAt_const t' (Q' θ₂ t' i), ?_⟩
      have hD_zero : (∑ j ∈ Finset.univ.erase i,
          ((toNondimParams (mkP θ₂) 1 one_pos).B' *
            (mkP θ₂).wD ((mkP θ₂).rC * ‖Q' θ₂ t' i - Q' θ₂ t' j‖)) •
            (V' θ₂ t' i - V' θ₂ t' j)) = 0 := by simp [V']
      have hsum_zero : (∑ j ∈ Finset.univ.erase i,
          ((toNondimParams (mkP θ₂) 1 one_pos).A' *
            (mkP θ₂).wC ((mkP θ₂).rC * ‖Q' θ₂ t' i - Q' θ₂ t' j‖)) •
            (Q' θ₂ t' i - Q' θ₂ t' j)) - 0 +
          nondimSelfPropulsionForce (mkP θ₂) 1 one_pos (Q' θ₂ t' i) (ql' t')
            (V' θ₂ t' i) (vl' t') = 0 := by
        have hA' : (toNondimParams (mkP θ₂) 1 one_pos).A' = 1 := by
          rw [toNondimParams_A']; norm_num [mkP, mkLinearBumpParams]
        have hα' : (toNondimParams (mkP θ₂) 1 one_pos).α' = 1 := by
          rw [toNondimParams_α']; norm_num [mkP, mkLinearBumpParams, θ₂]
        have hr0' : (toNondimParams (mkP θ₂) 1 one_pos).r0' = 0 := by
          rw [toNondimParams_r0']; simp [mkP, mkLinearBumpParams, θ₂]
        have hwC_half : (mkP θ₂).wC ((mkP θ₂).rC * (1 / 2)) = 1 / 2 := by
          change wBumpUnit ((2 * (1 / 2)) / 2) = 1 / 2
          norm_num [hwC_1]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · have herr0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          have h01 : Q' θ₂ t' 0 - Q' θ₂ t' 1 = (1 / 2 : ℝ) • e1Vec2 := by
            rw [hQ₂0, hQ₂1, neg_smul, sub_neg_eq_add, ← add_smul]
            congr 1; norm_num
          have hdist : ‖Q' θ₂ t' 0 - Q' θ₂ t' 1‖ = 1 / 2 := by
            rw [h01, norm_smul, Real.norm_of_nonneg (by norm_num), norm_e1Vec2, mul_one]
          have hq0 : ‖Q' θ₂ t' 0 - ql' t'‖ = 1 / 4 := by
            rw [hQ₂0, show ql' t' = 0 from rfl, sub_zero, norm_smul,
              Real.norm_of_nonneg (by norm_num), norm_e1Vec2, mul_one]
          rw [herr0, Finset.sum_singleton, hdist, hA', hwC_half, h01, sub_zero,
            nondimSelfPropulsionForce_def, nondimHGen_def, nondimGGen_def, hq0]
          simp only [hr0', hα', show ¬ ((1 / 4 : ℝ) ≤ 0) by norm_num, ite_false, V', vl',
            sub_self, norm_zero, (toNondimParams (mkP θ₂) 1 one_pos).hv0', ite_true, zero_smul,
            sub_zero, show (mkP θ₂).rC = 2 from rfl, show (mkP θ₂).k = id from rfl, id_eq,
            hQ₂0, show ql' t' = 0 from rfl]
          rw [smul_smul, smul_smul, ← add_smul,
            show (1 * (1 / 2) * (1 / 2) : ℝ) + -(1 * (2 * (1 / 4) / (2 * (1 / 4)))) * (1 / 4) =
              0 by norm_num, zero_smul]
        · have herr1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          have h10 : Q' θ₂ t' 1 - Q' θ₂ t' 0 = (-(1 / 2 : ℝ)) • e1Vec2 := by
            rw [hQ₂1, hQ₂0, neg_smul, sub_eq_add_neg, ← neg_add, ← add_smul, neg_smul]
            congr 1; norm_num
          have hdist : ‖Q' θ₂ t' 1 - Q' θ₂ t' 0‖ = 1 / 2 := by
            rw [h10, norm_smul, Real.norm_of_nonpos (by norm_num), norm_e1Vec2, mul_one, neg_neg]
          have hq1 : ‖Q' θ₂ t' 1 - ql' t'‖ = 1 / 4 := by
            rw [hQ₂1, show ql' t' = 0 from rfl, sub_zero, norm_smul,
              Real.norm_of_nonpos (by norm_num), norm_e1Vec2, mul_one, neg_neg]
          rw [herr1, Finset.sum_singleton, hdist, hA', hwC_half, h10, sub_zero,
            nondimSelfPropulsionForce_def, nondimHGen_def, nondimGGen_def, hq1]
          simp only [hr0', hα', show ¬ ((1 / 4 : ℝ) ≤ 0) by norm_num, ite_false, V', vl',
            sub_self, norm_zero, (toNondimParams (mkP θ₂) 1 one_pos).hv0', ite_true, zero_smul,
            sub_zero, show (mkP θ₂).rC = 2 from rfl, show (mkP θ₂).k = id from rfl, id_eq,
            hQ₂1, show ql' t' = 0 from rfl]
          rw [smul_smul, smul_smul, ← add_smul,
            show (1 * (1 / 2) * (-(1 / 2)) : ℝ) +
              -(1 * (2 * (1 / 4) / (2 * (1 / 4)))) * (-(1 / 4)) = 0 by norm_num, zero_smul]
      rw [hD_zero, hsum_zero]
      exact hasDerivAt_const t' (0 : AgentVec 2)
  have hQdev₁ : timeAvgPosDev 1 ql' (Q' θ₁) ≤ 1 := by
    have hnorm : ∀ τ (i : Fin 2), ‖Q' θ₁ τ i - ql' τ‖ = 1 / 2 := fun τ i ↦ by
      fin_cases i <;> simp [Q', ql', norm_smul, norm_e1Vec2]
    simp [timeAvgPosDev, hnorm]
    norm_num
  have hVdev₁ : timeAvgVelDev 1 vl' (V' θ₁) ≤ 0 := by
    simp [timeAvgVelDev, V', vl']
  have hU₁ : nondimTaskBatteryDrain (mkP θ₁) 1 one_pos 1 ql' vl' (Q' θ₁) (V' θ₁) = 0 := by
    have hsp : ∀ τ (i : Fin 2),
        nondimSelfPropulsionForce (mkP θ₁) 1 one_pos (Q' θ₁ τ i) (ql' τ)
          (V' θ₁ τ i) (vl' τ) = 0 := fun τ i ↦ by
      have hqnorm : ‖Q' θ₁ τ i - ql' τ‖ = 1 / 2 := by
        fin_cases i <;> simp [Q', ql', norm_smul, norm_e1Vec2]
      have hr0_le : ‖Q' θ₁ τ i - ql' τ‖ ≤ (toNondimParams (mkP θ₁) 1 one_pos).r0' := by
        rw [hqnorm, toNondimParams_r0']; simp [mkP, mkLinearBumpParams, θ₁]; norm_num
      have hv0_le : ‖V' θ₁ τ i - vl' τ‖ ≤ (toNondimParams (mkP θ₁) 1 one_pos).v0' := by
        rw [show ‖V' θ₁ τ i - vl' τ‖ = 0 by simp [V', vl']]
        exact (toNondimParams (mkP θ₁) 1 one_pos).hv0'
      rw [nondimSelfPropulsionForce_def, nondimHGen_def, nondimGGen_def]
      simp only [hr0_le, hv0_le, ite_true, zero_smul, neg_zero, sub_self]
    simp [nondimTaskBatteryDrain, timeAvgBatteryDrain, hsp]
  have hU₂ : nondimTaskBatteryDrain (mkP θ₂) 1 one_pos 1 ql' vl' (Q' θ₂) (V' θ₂) = 1 / 4 := by
    have hsp : ∀ τ (i : Fin 2),
        ‖nondimSelfPropulsionForce (mkP θ₂) 1 one_pos (Q' θ₂ τ i) (ql' τ)
          (V' θ₂ τ i) (vl' τ)‖ = 1 / 4 := fun τ i ↦ by
      have hqnorm : ‖Q' θ₂ τ i - ql' τ‖ = 1 / 4 := by
        fin_cases i <;> simp [Q', hθ₁_ne.symm, ql', norm_smul, norm_e1Vec2]
      have hα' : (toNondimParams (mkP θ₂) 1 one_pos).α' = 1 := by
        rw [toNondimParams_α']; norm_num [mkP, mkLinearBumpParams, θ₂]
      have hr0' : (toNondimParams (mkP θ₂) 1 one_pos).r0' = 0 := by
        rw [toNondimParams_r0']; simp [mkP, mkLinearBumpParams, θ₂]
      rw [nondimSelfPropulsionForce_def, nondimHGen_def, nondimGGen_def]
      simp only [hqnorm, hr0', hα', show ¬ ((1 / 4 : ℝ) ≤ 0) by norm_num, ite_false, V', vl',
        sub_self, norm_zero, (toNondimParams (mkP θ₂) 1 one_pos).hv0', ite_true, zero_smul,
        sub_zero, show (mkP θ₂).rC = 2 from rfl, show (mkP θ₂).k = id from rfl, id_eq,
        neg_smul, norm_neg, norm_smul]
      norm_num
    simp only [nondimTaskBatteryDrain, timeAvgBatteryDrain, hsp, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    norm_num
  exact ⟨Ξ, mkP, ql', vl', Q', V', hsub, hparam, hsol, ⟨θ₁, hmem₁, hQdev₁, hVdev₁⟩,
    hmem₁, hmem₂, hU₁, hU₂⟩

end

end Papers.arxiv_2311_05181
