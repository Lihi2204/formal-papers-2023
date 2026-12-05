module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rasoul Narimani,
   Daniel K. Molzahn, Katherine R. Davis, and Mariesa L. Crow, "Tightening QC
   Relaxations of AC Optimal Power Flow through Improved Linear Convex Envelopes",
   arXiv:2310.14463, https://arxiv.org/abs/2310.14463. Original paper copyright (c)
   2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2310_14463.LRQCRelaxation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Statement Discrepancies and Compiling Counterexamples (`arXiv:2310.14463`)

This module collects compiling Lean 4 counterexamples on genuine, well-formed power network and
trigonometric-interval carriers for each statement discrepancy found in `arXiv:2310.14463`
(`main2.tex`, compiled with `\arxivtrue`):

- **E1 (Receiving-end rotation angle & `(2\delta_{lm} + \psi_l + \psi_m)` flow term)**:
  `erratum_literal_rotFlow_breaks_kcl` (`(9c)`–`(9d)` using `\psi_l` vs `\psi_m`) and
  `erratum_literal_rqcRecv_excludes_ac_even_zero_rot` (`(10l)`–`(10m)` / `(14e)`–`(14f)` omitting
  the `2\delta_{lm} + \psi_l + \psi_m` rotation of `(\tilde{c}_{lm}, \tilde{s}_{lm})`).
- **E2 (Nonconvexity from `V_l^2, V_m^2` in `\tilde{\ell}_{lm}`)**:
  `erratum_literal_ell_nonconvex` (`(10o)` and `(14h)` fail convexity on a well-formed 2-bus grid
  with varying voltage magnitude `V_1 ∈ [1, 2]`).
- **E3 (Outer circular-arc polytope extreme-point formulation `(11)` / `(14i)`)**:
  `erratum_omitted_arc_endpoints_miss_circle` (`4 N_{seg}` missing the two arc endpoints),
  `erratum_parallel_tangents_no_intersection` (missing step-size guard `(U - L) / N_{seg} < \pi`),
  `erratum_arcPolytope_angle_convex_combo_unsatisfiable` (unsatisfiability of
  `\theta_{lm} = \sum_k \lambda_k \eta_3^{(k)}`).
- **E4 (Curvature-aware trigonometric envelopes `(12)`, `(13)`, `(16)`–`(28)`, and Algorithm 2)**:
  `erratum_spurious_psi_in_F_nonvanishing_endpoint`, `erratum_rolle_vacuous_zero_root_branch`,
  `erratum_dG_root_inflection_not_valid_tangent_bound`,
  `erratum_identical_secant_chord_collapses_envelope`, and
  `erratum_inflection_endpoint_tangent_crosses_opposite_endpoint`.

## Main declarations

- `erratum_literal_rotFlow_breaks_kcl`, `erratum_literal_rqcRecv_excludes_ac_even_zero_rot`.
- `twoBusVarVoltageNet`, `erratum_literal_ell_nonconvex`.
- `erratum_omitted_arc_endpoints_miss_circle`, `erratum_parallel_tangents_no_intersection`,
  `erratum_arcPolytope_angle_convex_combo_unsatisfiable`.
- `erratum_spurious_psi_in_F_nonvanishing_endpoint`, `erratum_rolle_vacuous_zero_root_branch`,
  `erratum_dG_root_inflection_not_valid_tangent_bound`,
  `erratum_identical_secant_chord_collapses_envelope`,
  `erratum_inflection_endpoint_tangent_crosses_opposite_endpoint`.

## Source correspondence

- `main2.tex`, `arXiv:2310.14463` (lines 303, 386, 430–434,
  474–485, 587, 603–630, 757–815, 848–872, and Appendix lines 1835–2096).

## Formalization Notes

Each theorem below disproves the literal printed formula on genuine well-formed inputs; the sharp
repaired statements appear in `RotatedOPF.lean`, `RotatedQCRelaxation.lean`, `LRQCRelaxation.lean`,
and `PaperLib.Optimization.TrigEnvelope`.
-/

@[expose] public section

namespace Papers.arxiv_2310_14463

open PaperLib

/-! ### E1: Receiving-end rotation angle `\psi_l` vs `\psi_m` and `2\delta + \psi_l + \psi_m` -/

section E1ReceivingRotation

/-- **E1(a) Counterexample (`main2.tex` L386, L430–434 `(9c)`–`(9d)`)**: on the well-formed
AC-feasible 2-bus inductive network `exampleTwoBusInductiveNetwork` with distinct bus rotation
angles `ψ 0 = 0`, `ψ 1 = π / 2`, rotating receiving flow `(pRecv 0, qRecv 0)` by the sending angle
`ψ 0` violates nodal active power balance at receiving bus `1`. -/
theorem erratum_literal_rotFlow_breaks_kcl :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else Real.pi / 2
    exampleTwoBusInductiveNetwork.IsWellFormed ∧
    IsACOPFFeasible exampleTwoBusInductiveNetwork exampleTwoBusACPoint ∧
    (let pRecvLit := rotP (ψ 0) (exampleTwoBusACPoint.pRecv 0) (exampleTwoBusACPoint.qRecv 0)
     let pgBus1Rot := 0
     let pdBus1Rot := rotP (ψ 1) (exampleTwoBusInductiveNetwork.pd 1)
       (exampleTwoBusInductiveNetwork.qd 1)
     pgBus1Rot - pdBus1Rot ≠ pRecvLit) := by
  intro ψ
  refine ⟨exampleTwoBusInductiveNetwork_isWellFormed, exampleTwoBusACPoint_isACOPFFeasible, ?_⟩
  have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  rw [rotP_apply, rotP_apply,
    show exampleTwoBusInductiveNetwork.pd 1 = -(81 / 100 - 9 / 10 * Real.cos (Real.pi / 6) -
      Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6)) from rfl,
    show exampleTwoBusInductiveNetwork.qd 1 = -(-(-(Real.sqrt 3) + 1 / 10) * (81 / 100) -
      Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) + 9 / 10 * Real.sin (Real.pi / 6)) from rfl,
    show exampleTwoBusACPoint.pRecv 0 = 81 / 100 - 9 / 10 * Real.cos (Real.pi / 6) -
      Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6) from rfl,
    show exampleTwoBusACPoint.qRecv 0 = -(-(Real.sqrt 3) + 1 / 10) * (81 / 100) -
      Real.sqrt 3 * (9 / 10) * Real.cos (Real.pi / 6) + 9 / 10 * Real.sin (Real.pi / 6) from rfl]
  dsimp only [ψ]
  simp only [↓reduceIte, one_ne_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, hcos, hsin]
  have hrt3_lo : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro heq
  nlinarith

/-- **E1(b) Counterexample (`main2.tex` L474–479 `(10l)`–`(10m)`, L848–853 `(14e)`–`(14f)`)**:
even with zero rotation angles `ψ = 0`, the literal unrotated receiving flow equation `(10l)`
`-Y_{lm} \tilde{c}_{lm} + (Y_{lm}\cos(\delta_{lm}) - b_{c,lm}/2 \sin(0)) w_{mm} = \tilde{P}_{ml}`
is violated at the exact lift of `exampleTwoBusACPoint` on `exampleTwoBusInductiveNetwork`
(because `\delta_{01} = -\pi/3 ≠ 0`). -/
theorem erratum_literal_rqcRecv_excludes_ac_even_zero_rot :
    exampleTwoBusInductiveNetwork.IsWellFormed ∧
    IsACOPFFeasible exampleTwoBusInductiveNetwork exampleTwoBusACPoint ∧
    (let q := liftACToRQC exampleTwoBusInductiveNetwork 0 exampleTwoBusACPoint
     q.pRecv 0 ≠
       (exampleTwoBusInductiveNetwork.yMag 0 *
           Real.cos (exampleTwoBusInductiveNetwork.delta 0 + 0) -
         (exampleTwoBusInductiveNetwork.bcLine 0 / 2) * Real.sin 0) * q.w 1 -
         exampleTwoBusInductiveNetwork.yMag 0 * q.cTilde 0) := by
  refine ⟨exampleTwoBusInductiveNetwork_isWellFormed, exampleTwoBusACPoint_isACOPFFeasible, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only
  simp only [liftACToRQC_pRecv, liftACToRQC_w, liftACToRQC_cTilde, Pi.zero_apply, rotP_apply,
    Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_zero, acThetaDiff_apply]
  rw [show exampleTwoBusInductiveNetwork.toBus 0 = 1 from rfl,
    show exampleTwoBusInductiveNetwork.fromBus 0 = 0 from rfl,
    show exampleTwoBusInductiveNetwork.yMag 0 = 2 from rfl,
    show exampleTwoBusInductiveNetwork.delta 0 = -(Real.pi / 3) from rfl,
    show exampleTwoBusInductiveNetwork.bcLine 0 = 1 / 5 from rfl,
    show exampleTwoBusACPoint.pRecv 0 = 81 / 100 - 9 / 10 * Real.cos (Real.pi / 6) -
      Real.sqrt 3 * (9 / 10) * Real.sin (Real.pi / 6) from rfl,
    show exampleTwoBusACPoint.v 0 = 1 from rfl,
    show exampleTwoBusACPoint.v 1 = 9 / 10 from rfl,
    show exampleTwoBusACPoint.θ 0 = 0 from rfl,
    show exampleTwoBusACPoint.θ 1 = -(Real.pi / 6) from rfl]
  have hcos3 : Real.cos (-(Real.pi / 3)) = 1 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_three]
  have hcos6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hsin6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hpi2 : (0 : ℝ) - -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 2 := by ring
  rw [hcos3, hcos6, hsin6, hpi2, Real.cos_pi_div_two]
  have hrt3_pos : 0 < Real.sqrt 3 := by positivity
  intro heq
  linarith

end E1ReceivingRotation

/-! ### E2: Nonconvexity of literal `(10o)` / `(14h)` using `V_l^2, V_m^2` vs `w_{ll}, w_{mm}`
-/

section E2NonconvexCurrent

/-- Well-formed 2-bus power network with variable voltage magnitude `V_1 ∈ [1, 2]` and balanced
generation at both buses (`Y = 1, \delta = 0, b_c = 0`), witnessing nonconvexity of the literal
`V_l^2, V_m^2` expression in `(10o)` and `(14h)`. -/
noncomputable def twoBusVarVoltageNet : PowerNetwork (Fin 2) (Fin 2) (Fin 1) where
  refBuses := {0}
  pd := fun _ ↦ 0
  qd := fun _ ↦ 0
  gSh := fun _ ↦ 0
  bSh := fun _ ↦ 0
  vmin := fun _ ↦ 1
  vmax := fun i ↦ if i = 0 then 1 else 2
  genBus := id
  c2 := fun _ ↦ 0
  c1 := fun _ ↦ 1
  c0 := fun _ ↦ 0
  pgMin := fun _ ↦ -10
  pgMax := fun _ ↦ 10
  qgMin := fun _ ↦ -10
  qgMax := fun _ ↦ 10
  fromBus := fun _ ↦ 0
  toBus := fun _ ↦ 1
  gLine := fun _ ↦ 1 * Real.cos 0
  bLine := fun _ ↦ 1 * Real.sin 0
  bcLine := fun _ ↦ 0
  yMag := fun _ ↦ 1
  delta := fun _ ↦ 0
  sMax := fun _ ↦ 10
  thetaMin := fun _ ↦ -(Real.pi / 4)
  thetaMax := fun _ ↦ Real.pi / 4

/-- First AC operating point (`V_1 = 1`) on `twoBusVarVoltageNet` for
`erratum_literal_ell_nonconvex`. -/
noncomputable def twoBusVarVoltageAC1 : ACOperatingPoint (Fin 2) (Fin 2) (Fin 1) where
  pg := fun _ ↦ 0
  qg := fun _ ↦ 0
  v := fun _ ↦ 1
  θ := fun _ ↦ 0
  pSend := fun _ ↦ 0
  qSend := fun _ ↦ 0
  pRecv := fun _ ↦ 0
  qRecv := fun _ ↦ 0

/-- Second AC operating point (`V_1 = 2`) on `twoBusVarVoltageNet` for
`erratum_literal_ell_nonconvex`. -/
noncomputable def twoBusVarVoltageAC2 : ACOperatingPoint (Fin 2) (Fin 2) (Fin 1) where
  pg := fun i ↦ if i = 0 then -1 else 2
  qg := fun _ ↦ 0
  v := fun i ↦ if i = 0 then 1 else 2
  θ := fun _ ↦ 0
  pSend := fun _ ↦ -1
  qSend := fun _ ↦ 0
  pRecv := fun _ ↦ 2
  qRecv := fun _ ↦ 0

/-- **E2 Counterexample (`main2.tex` L482–485 `(10o)`, L856–859 `(14h)`)**: on the well-formed
network `twoBusVarVoltageNet` (with `ψ = 0`), two feasible RQC (and LRQC) solutions `q₁, q₂` at
`V₁ = 1` and `V₁ = 2` satisfy the literal `V_l^2 + V_m^2` equation for `\tilde{\ell}_{01}`, yet
their convex midpoint `(1/2) • q₁ + (1/2) • q₂` strictly violates it (`9 / 4 ≠ 5 / 2`). -/
theorem erratum_literal_ell_nonconvex :
    twoBusVarVoltageNet.IsWellFormed ∧
    IsRQCFeasible twoBusVarVoltageNet 0 (liftACToRQC twoBusVarVoltageNet 0 twoBusVarVoltageAC1) ∧
    IsRQCFeasible twoBusVarVoltageNet 0 (liftACToRQC twoBusVarVoltageNet 0 twoBusVarVoltageAC2) ∧
    IsLRQCFeasible twoBusVarVoltageNet 0 1 2
      (liftACToLRQC twoBusVarVoltageNet 0 1 twoBusVarVoltageAC1) ∧
    IsLRQCFeasible twoBusVarVoltageNet 0 1 2
      (liftACToLRQC twoBusVarVoltageNet 0 1 twoBusVarVoltageAC2) ∧
    let literalEll : ∀ {nSeg : ℕ}, LRQCPoint (Fin 2) (Fin 2) (Fin 1) nSeg → ℝ := fun pt ↦
      pt.v 0 ^ 2 + pt.v 1 ^ 2 - 2 * pt.cTilde 0
    let p₁ := liftACToLRQC twoBusVarVoltageNet 0 1 twoBusVarVoltageAC1
    let p₂ := liftACToLRQC twoBusVarVoltageNet 0 1 twoBusVarVoltageAC2
    let pMid := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
    p₁.ell 0 = literalEll p₁ ∧ p₂.ell 0 = literalEll p₂ ∧ pMid.ell 0 ≠ literalEll pMid := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hwf : twoBusVarVoltageNet.IsWellFormed := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [twoBusVarVoltageNet],
      fun k ↦ by fin_cases k <;> norm_num [twoBusVarVoltageNet], fun e ↦ ?_⟩
    refine ⟨by norm_num [twoBusVarVoltageNet], by simp [twoBusVarVoltageNet],
      by simp [twoBusVarVoltageNet], by norm_num [twoBusVarVoltageNet], ?_⟩
    dsimp [twoBusVarVoltageNet]; linarith
  have hac1 : IsACOPFFeasible twoBusVarVoltageNet twoBusVarVoltageAC1 := by
    refine ⟨?_, fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [busGenSum_def, busSendSum_def, busRecvSum_def, twoBusVarVoltageNet,
          twoBusVarVoltageAC1]
    · intro k; fin_cases k <;> norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC1]
    · intro i; fin_cases i <;> norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC1]
    · intro e; simp [acThetaDiff_apply, twoBusVarVoltageNet, twoBusVarVoltageAC1]
      linarith
    · intro e; simp [twoBusVarVoltageNet, twoBusVarVoltageAC1]
    · intro e; norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC1]
  have hac2 : IsACOPFFeasible twoBusVarVoltageNet twoBusVarVoltageAC2 := by
    refine ⟨?_, fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [busGenSum_def, busSendSum_def, busRecvSum_def, twoBusVarVoltageNet,
          twoBusVarVoltageAC2, Finset.sum_filter]
    · intro k; fin_cases k <;> norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC2]
    · intro i; fin_cases i <;> norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC2]
    · intro e; simp [acThetaDiff_apply, twoBusVarVoltageNet, twoBusVarVoltageAC2]
      linarith
    · intro e; simp [twoBusVarVoltageNet, twoBusVarVoltageAC2]; norm_num
    · intro e; norm_num [twoBusVarVoltageNet, twoBusVarVoltageAC2]
  have hθR : ∀ e : Fin 1, -(Real.pi / 2) ≤ rqcThetaLo twoBusVarVoltageNet 0 e ∧
      rqcThetaHi twoBusVarVoltageNet 0 e ≤ Real.pi / 2 := by
    intro e
    simp only [rqcThetaLo_apply, rqcThetaHi_apply]
    dsimp [twoBusVarVoltageNet]
    constructor <;> linarith
  have hθL : ∀ e : Fin 1, twoBusVarVoltageNet.thetaMin e < twoBusVarVoltageNet.thetaMax e ∧
      twoBusVarVoltageNet.thetaMax e - twoBusVarVoltageNet.thetaMin e ≤ Real.pi := by
    intro e; dsimp [twoBusVarVoltageNet]; constructor <;> linarith
  have hstep : ∀ e : Fin 1,
      (twoBusVarVoltageNet.thetaMax e - twoBusVarVoltageNet.thetaMin e) / (1 : ℕ) < Real.pi := by
    intro e; dsimp [twoBusVarVoltageNet]; linarith
  refine ⟨hwf,
    liftACToRQC_isRQCFeasible hwf 0 hθR hac1,
    liftACToRQC_isRQCFeasible hwf 0 hθR hac2,
    liftACToLRQC_isLRQCFeasible hwf 0 Nat.one_pos (by norm_num) hθL hstep hac1,
    liftACToLRQC_isLRQCFeasible hwf 0 Nat.one_pos (by norm_num) hθL hstep hac2, ?_⟩
  intro literalEll p₁ p₂ pMid
  dsimp only [literalEll, pMid, p₁, p₂]
  simp only [lrqcPoint_add_ell, lrqcPoint_smul_ell, lrqcPoint_add_v, lrqcPoint_smul_v,
    lrqcPoint_add_cTilde, lrqcPoint_smul_cTilde, liftACToLRQC_ell, liftACToLRQC_v,
    liftACToLRQC_cTilde, acThetaDiff_apply, Pi.zero_apply, sub_zero, Real.cos_zero,
    Real.sin_zero, mul_zero, add_zero, mul_one]
  dsimp [twoBusVarVoltageNet, twoBusVarVoltageAC1, twoBusVarVoltageAC2]
  norm_num

end E2NonconvexCurrent

/-! ### E3: Algorithm 1 and `(11)` / `(14i)` extreme-point polytope discrepancies -/

section E3CircularArcPolytope

/-- **E3(a) Counterexample (`main2.tex` L587, L621–630 `(11)`, L860–866 `(14i)`)**: omitting the
arc endpoints `(cos L, sin L)` and `(cos U, sin U)` leaves `N_{seg}` planar vertices (`4 N_{seg}`
box-lifted vertices); on `[0, π / 2]` with `N_{seg} = 1`, the circle point `(cos 0, sin 0) = (1, 0)`
does not lie in the convex hull of the tangent intersection alone. -/
theorem erratum_omitted_arc_endpoints_miss_circle :
    ((1 : ℝ), (0 : ℝ)) ∉ convexHull ℝ {Optimization.circleTangentPoint 0 (Real.pi / 2)} := by
  have hpi4 : (0 + Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hpi4' : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
  have hpt : Optimization.circleTangentPoint 0 (Real.pi / 2) = ((1 : ℝ), (1 : ℝ)) := by
    rw [Optimization.circleTangentPoint_def, hpi4, hpi4', Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    simp
  rw [hpt, convexHull_singleton, Set.mem_singleton_iff]
  norm_num

/-- **E3(b) Counterexample (`main2.tex` L603–605)**: without the step-size guard
`(U - L) / N_{seg} < π`, Algorithm 1 at `L = 0, U = π, N_{seg} = 1` seeks the intersection of two
parallel endpoint tangent lines (`x = 1` and `x = -1`), which has no solution in `ℝ²`. -/
theorem erratum_parallel_tangents_no_intersection :
    ¬ ∃ p : ℝ × ℝ,
      Real.cos 0 * p.1 + Real.sin 0 * p.2 = 1 ∧
      Real.cos Real.pi * p.1 + Real.sin Real.pi * p.2 = 1 := by
  rintro ⟨⟨x, y⟩, h1, h2⟩
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi] at h1 h2
  linarith

/-- **E3(c) Counterexample (`main2.tex` L628 `(11)`, L862 `(14i)`)**: for `[L, U] = [0, π / 2]`
and `N_{seg} = 1` (`3` planar vertices `arcPolytopeVertices 0 (π / 2) 1`), **no** assignment of
angle coordinates `η₃ : Fin 3 → ℝ` allows the convex-hull angle constraint
`\theta_{lm} = \sum_k \lambda_k \eta_3^{(k)}` in `(11)` / `(14i)` to hold simultaneously at
`\theta_{lm} = 0`, `\pi / 6`, `\pi / 3`, and `\pi / 2`. -/
theorem erratum_arcPolytope_angle_convex_combo_unsatisfiable :
    ¬ ∃ η₃ : Fin 3 → ℝ,
      ∀ x ∈ ({0, Real.pi / 6, Real.pi / 3, Real.pi / 2} : Set ℝ),
        ∃ lam : Fin 3 → ℝ,
          (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧
          (∑ k, lam k • Optimization.arcPolytopeVertices 0 (Real.pi / 2) 1 k =
            (Real.cos x, Real.sin x)) ∧
          (∑ k, lam k * η₃ k = x) := by
  rintro ⟨η₃, h⟩
  have hv0 : Optimization.arcPolytopeVertices 0 (Real.pi / 2) 1 0 = (1, 1) := by
    simp only [Optimization.arcPolytopeVertices_def, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
      Optimization.arcSubdivNode_def, CharP.cast_eq_zero, Nat.cast_one, div_one, sub_zero,
      zero_mul, add_zero, Optimization.circleTangentPoint_def, Nat.zero_add, one_mul]
    rw [show (0 + (0 + Real.pi / 2)) / 2 = Real.pi / 4 by ring,
      show (0 + Real.pi / 2) / 2 = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ext <;> simp
  have hv1 : Optimization.arcPolytopeVertices 0 (Real.pi / 2) 1 1 = (1, 0) := by
    simp [Optimization.arcPolytopeVertices_def]
  have hv2 : Optimization.arcPolytopeVertices 0 (Real.pi / 2) 1 2 = (0, 1) := by
    simp [Optimization.arcPolytopeVertices_def]
  have hsolve : ∀ (x : ℝ) (lam : Fin 3 → ℝ), (∑ k, lam k = 1) →
      (∑ k, lam k • Optimization.arcPolytopeVertices 0 (Real.pi / 2) 1 k =
        (Real.cos x, Real.sin x)) →
      lam 0 = Real.cos x + Real.sin x - 1 ∧
      lam 1 = 1 - Real.sin x ∧
      lam 2 = 1 - Real.cos x := by
    intro x lam hsum1 hvec
    rw [Fin.sum_univ_three] at hsum1 hvec
    rw [hv0, hv1, hv2] at hvec
    have hfst := congrArg Prod.fst hvec
    have hsnd := congrArg Prod.snd hvec
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, add_zero] at hfst hsnd
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨lam0, _, hsum0, hvec0, hang0⟩ := h 0 (by simp)
  obtain ⟨hl00, hl01, hl02⟩ := hsolve 0 lam0 hsum0 hvec0
  simp only [Real.cos_zero, Real.sin_zero] at hl00 hl01 hl02
  rw [Fin.sum_univ_three, show lam0 0 = 0 by linarith, show lam0 1 = 1 by linarith,
    show lam0 2 = 0 by linarith] at hang0
  have hη1 : η₃ 1 = 0 := by linarith
  obtain ⟨lam3, _, hsum3, hvec3, hang3⟩ := h (Real.pi / 2) (by simp)
  obtain ⟨hl30, hl31, hl32⟩ := hsolve (Real.pi / 2) lam3 hsum3 hvec3
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two] at hl30 hl31 hl32
  rw [Fin.sum_univ_three, show lam3 0 = 0 by linarith, show lam3 1 = 0 by linarith,
    show lam3 2 = 1 by linarith] at hang3
  have hη2 : η₃ 2 = Real.pi / 2 := by linarith
  obtain ⟨lam1, _, hsum1, hvec1, hang1⟩ := h (Real.pi / 6) (by simp)
  obtain ⟨hl10, hl11, hl12⟩ := hsolve (Real.pi / 6) lam1 hsum1 hvec1
  simp only [Real.cos_pi_div_six, Real.sin_pi_div_six] at hl10 hl11 hl12
  rw [Fin.sum_univ_three, hl10, hl11, hl12, hη1, hη2] at hang1
  obtain ⟨lam2, _, hsum2, hvec2, hang2⟩ := h (Real.pi / 3) (by simp)
  obtain ⟨hl20, hl21, hl22⟩ := hsolve (Real.pi / 3) lam2 hsum2 hvec2
  simp only [Real.cos_pi_div_three, Real.sin_pi_div_three] at hl20 hl21 hl22
  rw [Fin.sum_univ_three, hl20, hl21, hl22, hη1, hη2] at hang2
  have hpi_eq : (3 * Real.sqrt 3 - 5) * Real.pi = 0 := by linarith
  have h3_eq : 3 * Real.sqrt 3 = 5 := by
    have hfac := mul_eq_zero.mp hpi_eq
    linarith [hfac.resolve_right Real.pi_ne_zero]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

end E3CircularArcPolytope

/-! ### E4: Curvature envelopes `(12)`, `(13)`, `(16)`–`(28)`, and Algorithm 2 -/

section E4CurvatureEnvelopes

/-- **E4(a) Counterexample (`main2.tex` L757–761 `(12)`, L1835–1839 `(16)`, L2017–2021 `(25)`)**:
at standard angle bounds `θLo = 0, θHi = π / 2` (`δ = 0, ψ = π / 2`), the extra `- ψ_l` inside the
linear factor `(\theta_{lm} - \overline{\theta}_{lm} - \psi_l)` causes both `F` and `H` to evaluate
to `1 ≠ 0` at the endpoint `\theta_{lm} = \overline{\theta}_{lm} = \pi / 2`. -/
theorem erratum_spurious_psi_in_F_nonvanishing_endpoint :
    let θLo : ℝ := 0
    let θHi : ℝ := Real.pi / 2
    let δ : ℝ := 0
    let ψ : ℝ := Real.pi / 2
    let fLit := fun θ : ℝ ↦
      Real.cos (θ - δ - ψ) - Real.cos (θHi - δ - ψ) -
        ((Real.cos (θHi - δ - ψ) - Real.cos (θLo - δ - ψ)) / (θHi - θLo)) *
          (θ - θHi - ψ)
    let hLit := fun θ : ℝ ↦
      Real.sin (θ - δ - ψ) - Real.sin (θHi - δ - ψ) -
        ((Real.sin (θHi - δ - ψ) - Real.sin (θLo - δ - ψ)) / (θHi - θLo)) *
          (θ - θHi - ψ)
    θLo < θHi ∧ θHi - θLo ≤ Real.pi ∧
    fLit θHi = 1 ∧ fLit θHi ≠ 0 ∧ hLit θHi = 1 ∧ hLit θHi ≠ 0 := by
  intro θLo θHi δ ψ fLit hLit
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨by dsimp only [θLo, θHi]; linarith, by dsimp only [θLo, θHi]; linarith, ?_, ?_, ?_, ?_⟩
  · dsimp only [fLit, θLo, θHi, δ, ψ]
    rw [show Real.pi / 2 - 0 - Real.pi / 2 = 0 by ring,
      show (0 : ℝ) - 0 - Real.pi / 2 = -(Real.pi / 2) by ring,
      show Real.pi / 2 - Real.pi / 2 - Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two]
    field_simp; ring
  · dsimp only [fLit, θLo, θHi, δ, ψ]
    rw [show Real.pi / 2 - 0 - Real.pi / 2 = 0 by ring,
      show (0 : ℝ) - 0 - Real.pi / 2 = -(Real.pi / 2) by ring,
      show Real.pi / 2 - Real.pi / 2 - Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two]
    field_simp; norm_num
  · dsimp only [hLit, θLo, θHi, δ, ψ]
    rw [show Real.pi / 2 - 0 - Real.pi / 2 = 0 by ring,
      show (0 : ℝ) - 0 - Real.pi / 2 = -(Real.pi / 2) by ring,
      show Real.pi / 2 - Real.pi / 2 - Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two]
    field_simp; ring
  · dsimp only [hLit, θLo, θHi, δ, ψ]
    rw [show Real.pi / 2 - 0 - Real.pi / 2 = 0 by ring,
      show (0 : ℝ) - 0 - Real.pi / 2 = -(Real.pi / 2) by ring,
      show Real.pi / 2 - Real.pi / 2 - Real.pi / 2 = -(Real.pi / 2) by ring,
      Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two]
    field_simp; norm_num

/-- **E4(b) Counterexample (`main2.tex` L782–815 `(13a)`–`(13c)`, L1854–1868 `(17)`–`(18)`,
L1915–1962 Alg. 2 (`1933`), L2027–2058 `(26a)`–`(26c)`)**: by the Mean Value Theorem, `dF/dx = 0`
and `dH/dx = 0` admit an interior root on **every** non-degenerate interval `[L, U]` (`L < U`),
including constant-curvature `[0, π / 3]`, so the `|Z| < 1` ("no roots") classification branch in
`(13)`, `(18)`, `(26)`, and Algorithm 2 is vacuous. -/
theorem erratum_rolle_vacuous_zero_root_branch :
    (∀ L U : ℝ, L < U →
      (∃ c ∈ Set.Ioo L U, -Real.sin c - (Real.cos U - Real.cos L) / (U - L) = 0) ∧
      (∃ c ∈ Set.Ioo L U, Real.cos c - (Real.sin U - Real.sin L) / (U - L) = 0)) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 3), 0 ≤ Real.cos t) ∧
      ∃ c ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
        -Real.sin c - (Real.cos (Real.pi / 3) - Real.cos 0) / (Real.pi / 3 - 0) = 0) := by
  have hall : ∀ L U : ℝ, L < U →
      (∃ c ∈ Set.Ioo L U, -Real.sin c - (Real.cos U - Real.cos L) / (U - L) = 0) ∧
      (∃ c ∈ Set.Ioo L U, Real.cos c - (Real.sin U - Real.sin L) / (U - L) = 0) := by
    intro L U hLU
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.cos
        (fun x ↦ -Real.sin x) hLU Real.continuous_cos.continuousOn
        (fun x _ ↦ Real.hasDerivAt_cos x)
      exact ⟨c, hc, by linarith⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin
        (fun x ↦ Real.cos x) hLU Real.continuous_sin.continuousOn
        (fun x _ ↦ Real.hasDerivAt_sin x)
      exact ⟨c, hc, by linarith⟩
  refine ⟨hall, fun t ht ↦ Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ?_⟩,
    (hall 0 (Real.pi / 3) (by linarith [Real.pi_pos])).1⟩
  linarith [ht.2, Real.pi_pos]

/-- **E4(c) Counterexample (`main2.tex` L1887–1890 `(20)`, L1901–1904 `(22)`, L1941–1942 Alg. 2)**:
for `G_lo U x := sin x * (x - U) - cos U + cos x`, `G_lo'(x) = cos x * (x - U)`. On
`[L, U] = [-2π / 3, π / 3]` (span `π`), its unique interior root is the inflection point
`x = -π / 2`, whose tangent line `cosTangent (-π / 2)` fails to upper-bound `cos` at `L = -2π / 3`
(`-π / 6 < -1 / 2`) and fails to lower-bound `cos` at `U = π / 3` (`1 / 2 < 5π / 6`). -/
theorem erratum_dG_root_inflection_not_valid_tangent_bound :
    (∀ U x : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t * (t - U) - Real.cos U + Real.cos t)
        (Real.cos x * (x - U)) x) ∧
    (-(Real.pi / 2) ∈ Set.Ioo (-(2 * Real.pi / 3)) (Real.pi / 3) ∧
      Real.cos (-(Real.pi / 2)) * (-(Real.pi / 2) - Real.pi / 3) = 0 ∧
      Optimization.cosTangent (-(Real.pi / 2)) (-(2 * Real.pi / 3)) <
        Real.cos (-(2 * Real.pi / 3)) ∧
      Real.cos (Real.pi / 3) < Optimization.cosTangent (-(Real.pi / 2)) (Real.pi / 3)) := by
  refine ⟨fun U x ↦ ?_, ?_⟩
  · have hmul := (Real.hasDerivAt_sin x).mul ((hasDerivAt_id x).sub_const U)
    have hsub := (hmul.sub_const (Real.cos U)).add (Real.hasDerivAt_cos x)
    refine hsub.congr_deriv ?_
    simp only [id_eq]
    ring
  · have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcos_2pi3 : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2) := by
      rw [Real.cos_neg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have htan_l : Optimization.cosTangent (-(Real.pi / 2)) (-(2 * Real.pi / 3)) =
        -(Real.pi / 6) := by
      rw [Optimization.cosTangent_def, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      ring
    have htan_u : Optimization.cosTangent (-(Real.pi / 2)) (Real.pi / 3) = 5 * Real.pi / 6 := by
      rw [Optimization.cosTangent_def, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      ring
    refine ⟨⟨by linarith, by linarith⟩, by simp, ?_, ?_⟩
    · rw [htan_l, hcos_2pi3]; linarith
    · rw [htan_u, Real.cos_pi_div_three]; linarith

/-- **E4(d) Counterexample (`main2.tex` L1980–1983 `(23c)`–`(23d)`, L1998–2001 `(24c)`–`(24d)`,
L2073–2076 `(27c)`–`(27d)`, L2091–2094 `(28c)`–`(28d)`)**: enforcing the printed secant chord
formulas as both lower and upper envelope bounds on a constant-curvature interval collapses the
feasible envelope to the chord line and excludes `(π / 6, cos(π / 6))` on `[0, π / 3]` as well as
`(π / 3, sin(π / 3))` on `[π / 6, π / 2]`. -/
theorem erratum_identical_secant_chord_collapses_envelope :
    (Optimization.cosSecant 0 (Real.pi / 3) (Real.pi / 6) < Real.cos (Real.pi / 6)) ∧
    (((Real.sin (Real.pi / 2) - Real.sin (Real.pi / 6)) / (Real.pi / 2 - Real.pi / 6)) *
        (Real.pi / 3 - Real.pi / 6) + Real.sin (Real.pi / 6) < Real.sin (Real.pi / 3)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos_sec : Optimization.cosSecant 0 (Real.pi / 3) (Real.pi / 6) = 3 / 4 := by
    rw [Optimization.cosSecant_def, Real.cos_zero, Real.cos_pi_div_three]
    field_simp; ring
  have hsin_sec :
      ((Real.sin (Real.pi / 2) - Real.sin (Real.pi / 6)) / (Real.pi / 2 - Real.pi / 6)) *
        (Real.pi / 3 - Real.pi / 6) + Real.sin (Real.pi / 6) = 3 / 4 := by
    rw [Real.sin_pi_div_two, Real.sin_pi_div_six]
    field_simp; ring
  have h3_4_lt : (3 / 4 : ℝ) < Real.sqrt 3 / 2 := by
    have h2 : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rw [hcos_sec, Real.cos_pi_div_six]; exact h3_4_lt
  · rw [hsin_sec, Real.sin_pi_div_three]; exact h3_4_lt

/-- **E4(e) Counterexample (`main2.tex` L769, L786–793, L1941–1942 Alg. 2, L1973–2003 `(23)`–`(24)`,
L2066–2096 `(27)`–`(28)`)**: on the valid inflection interval `[L, U] = [-π / 6, 2π / 3]`
(span `5π / 6 ≤ π`, with `IsCosConcaveConvex L U (π / 2)`), **every** tangent line on the
convex subinterval `[π / 2, 2π / 3]` lies strictly above `cos L` at `L`, so no valid
endpoint-tangent boundary point exists on `(π / 2, 2π / 3]` and a sound lower bound requires the
secant-chord fallback omitted from `(13)`, `(23)`–`(28)`, and Algorithm 2. -/
theorem erratum_inflection_endpoint_tangent_crosses_opposite_endpoint :
    let L : ℝ := -(Real.pi / 6)
    let U : ℝ := 2 * Real.pi / 3
    L < U ∧ U - L ≤ Real.pi ∧ Optimization.IsCosConcaveConvex L U (Real.pi / 2) ∧
    (∀ R ∈ Set.Icc (Real.pi / 2) U, Real.cos L < Optimization.cosTangent R L) := by
  intro L U
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrt3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by dsimp only [L, U]; linarith, by dsimp only [L, U]; linarith,
    ⟨⟨by dsimp only [L]; linarith, by dsimp only [U]; linarith⟩,
      Real.cos_pi_div_two, Real.sin_pi_div_two⟩, ?_⟩
  intro R hR
  have hcos_lo : -(1 / 2 : ℝ) ≤ Real.cos R := by
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hR.1], by dsimp only [U] at hR; linarith [hR.2]⟩
      ⟨by dsimp only [U]; linarith, by dsimp only [U]; linarith⟩ hR.2
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  have hsin_lo : Real.sqrt 3 / 2 ≤ Real.sin R := by
    have hsub : Real.pi - R ∈ Set.Icc (Real.pi / 3) (Real.pi / 2) :=
      ⟨by dsimp only [U] at hR; linarith [hR.2], by linarith [hR.1]⟩
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hsub.1], hsub.2⟩ hsub.1
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hmono
    exact hmono
  have hRsubL : (2 : ℝ) < R - L := by
    dsimp only [L]
    linarith [hR.1]
  have hcosL : Real.cos L = Real.sqrt 3 / 2 := by
    dsimp only [L]; rw [Real.cos_neg, Real.cos_pi_div_six]
  rw [Optimization.cosTangent_def, hcosL]
  have hprod : 2 * (Real.sqrt 3 / 2) ≤ Real.sin R * (R - L) := by
    nlinarith [Real.sqrt_nonneg 3]
  have hlin : -Real.sin R * (L - R) + Real.cos R = Real.cos R + Real.sin R * (R - L) := by ring
  rw [hlin]
  linarith

end E4CurvatureEnvelopes

end Papers.arxiv_2310_14463

