module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Strauss, Stefan Mitsch, "Slow Down,
   Move Over: A Case Study in Formal Verification, Refinement, and Testing of the
   Responsibility-Sensitive Safety Model for Self-Driving Cars", arXiv:2305.08812,
   https://arxiv.org/abs/2305.08812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08812.Compilation
public import Papers.arxiv_2305_08812.Safety

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Controller Refinement, Safety Transfer, and ModelPlex Runtime Monitors

This module formalizes Theorem 5 (`Refinement`), end-to-end `dRL` safety transfer and Python
compilation instantiation on `freeDriving-det`, and the ModelPlex discrete controller monitor
of Megan Strauss and Stefan Mitsch (`arXiv:2305.08812`, Sections 4 and 5.1).

## Main definitions

- `Papers.arxiv_2305_08812.freeDrivingDet`: deterministic free-driving hybrid program
  `a₁ := a_maxAccel; a₂ := -a_maxBrake` (`main.tex:491`).
- `Papers.arxiv_2305_08812.freeDrivingDetProg`: `det-HP` representation of `freeDrivingDet`.
- `Papers.arxiv_2305_08812.refinementAssumptions`: `Γ ≡ a_maxAccel > 0 ∧ a_maxBrake > 0`
  (`main.tex:495`).
- `Papers.arxiv_2305_08812.sameCtrlMonitor` and
  `Papers.arxiv_2305_08812.sameCtrlMonitorLiteral`: repaired and literal ModelPlex discrete
  controller monitors (`main.tex:679--684`).

## Main results

- `Papers.arxiv_2305_08812.freeDrivingDet_refines_freeDrivingSame`: Theorem 5 (`main.tex:494`).
- `Papers.arxiv_2305_08812.rss_same_refinement_safety_transfer`: safety inheritance for Model 1
  instantiated with `freeDrivingDet` via `dRL` safety transfer.
- `Papers.arxiv_2305_08812.freeDrivingDet_python_refines_freeDrivingSame`: end-to-end transfer
  from compiled Python execution of `freeDrivingDetProg` to `freeDrivingSame`.
- `Papers.arxiv_2305_08812.sameCtrlMonitor_iff_evalHP`: exact ModelPlex monitor equivalence.
-/

public section

namespace Papers.arxiv_2305_08812

section ControllerRefinement

/-- Deterministic free-driving controller `freeDriving-det ≜ a₁ := a_maxAccel; a₂ := -a_maxBrake`
(`main.tex:491`). -/
def freeDrivingDet : HP RSSVar :=
  .seq (.assign .a1 (.var .aMaxAccel)) (.assign .a2 (.neg (.var .aMaxBrake)))

/-- `det-HP` representation of `freeDriving-det`. -/
def freeDrivingDetProg : DetHP RSSVar :=
  .seq (.assign .a1 (.var .aMaxAccel)) (.assign .a2 (.neg (.var .aMaxBrake)))

/-- `freeDrivingDetProg` embeds identically as `freeDrivingDet`. -/
theorem freeDrivingDetProg_toHP : freeDrivingDetProg.toHP = freeDrivingDet := by
  simp only [freeDrivingDetProg, freeDrivingDet, DetHP.toHP_seq, DetHP.toHP_assign,
    ArithTerm.toTerm_var, ArithTerm.toTerm_neg]

/-- Standing assumptions `Γ ≡ a_maxAccel > 0 ∧ a_maxBrake > 0` of Theorem 5 (`main.tex:495`). -/
def refinementAssumptions : Formula RSSVar :=
  .and (.cmp .gt (.var .aMaxAccel) (.lit 0)) (.cmp .gt (.var .aMaxBrake) (.lit 0))

/-- Semantic characterization of `refinementAssumptions`. -/
theorem evalFormula_refinementAssumptions (ω : State RSSVar) :
    evalFormula refinementAssumptions ω ↔ 0 < ω .aMaxAccel ∧ 0 < ω .aMaxBrake := by
  simp only [refinementAssumptions, evalFormula_and, evalFormula_cmp, CmpOp.eval_gt,
    evalTerm_var, evalTerm_lit, gt_iff_lt]

/-- Semantic characterization of `freeDrivingDet` transitions. -/
theorem evalHP_freeDrivingDet_iff (ω ν : State RSSVar) :
    evalHP freeDrivingDet ω ν ↔
      ν .a1 = ω .aMaxAccel ∧
      ν .a2 = -ω .aMaxBrake ∧
      (∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ν v = ω v) := by
  simp only [freeDrivingDet, evalHP_seq, evalHP_assign, evalTerm_var, evalTerm_neg]
  constructor
  · rintro ⟨μ, ⟨hμa1, hμne⟩, ⟨hνa2, hνne⟩⟩
    refine ⟨?_, ?_, fun v hv1 hv2 ↦ by rw [hνne v hv2, hμne v hv1]⟩
    · rw [hνne .a1 (by decide), hμa1]
    · rw [hνa2, hμne .aMaxBrake (by decide)]
  · rintro ⟨ha1, ha2, hframe⟩
    let μ : State RSSVar := Function.update ω .a1 (ω .aMaxAccel)
    refine ⟨μ, ⟨by simp [μ], fun y hy ↦ by simp [μ, Function.update_of_ne hy]⟩, ?_, ?_⟩
    · rw [ha2]
      simp [μ]
    · intro y hy
      by_cases hy1 : y = .a1
      · subst hy1; simp [μ, ha1]
      · simp [μ, Function.update_of_ne hy1, hframe y hy1 hy]

/-- **Theorem 5 (Refinement)** (`main.tex:494--520`): the deterministic free-driving controller
`freeDriving-det` refines the nondeterministic RSS free-driving envelope `freeDriving_s` under
`Γ ≡ a_maxAccel > 0 ∧ a_maxBrake > 0`. -/
theorem freeDrivingDet_refines_freeDrivingSame :
    HP.RefinesUnder refinementAssumptions freeDrivingDet freeDrivingSame := by
  apply HP.refinesUnder_intro
  intro ω ν hΓ hdet
  rw [evalFormula_refinementAssumptions] at hΓ
  rw [evalHP_freeDrivingDet_iff] at hdet
  rw [evalHP_freeDrivingSame_iff]
  rcases hΓ with ⟨hamax, hamaxb⟩
  rcases hdet with ⟨ha1, ha2, hframe⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hframe⟩

/-- Replacing `freeDriving_s` by `freeDriving-det` in Model 1 refines the full RSS loop under
`paramBounds`. -/
theorem freeDrivingDet_loop_refines_same :
    HP.RefinesUnder paramBounds
      (.star (safetyLoopBody safeDistSameTerm edcSame freeDrivingDet properResponseSame))
      (.star (safetyLoopBody safeDistSameTerm edcSame freeDrivingSame properResponseSame)) := by
  apply refinesUnder_star
  · -- `paramBounds` is invariant across one deterministic loop iteration
    intro ω hP
    rw [evalFormula_box]
    intro ν hbody
    rw [evalHP_safetyLoopBody_iff] at hbody
    rcases hbody with ⟨μ, hctrl, hode⟩
    rw [evalHP_kinematicsODE_iff] at hode
    rcases hode with ⟨r, _, _, rfl⟩
    rw [evalHP_safetyCtrl_iff] at hctrl
    rcases hctrl with ⟨ξ, hbranch, _, hμ_ne_t⟩
    have hμ_eq : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → μ v = ω v := by
      intro v h1 h2 h3
      rw [hμ_ne_t v h3]
      rcases hbranch with ⟨_, hfd⟩ | ⟨_, hpr⟩
      · exact (evalHP_freeDrivingDet_iff ω ξ).mp hfd |>.2.2 v h1 h2
      · exact (evalHP_properResponseSame_iff ω ξ).mp hpr |>.2.2 v h1 h2
    rw [evalFormula_paramBounds] at hP ⊢
    simp only [kinematicsTrajectory_aMinBrake, kinematicsTrajectory_aMaxBrake,
      kinematicsTrajectory_aMaxAccel, kinematicsTrajectory_rho,
      hμ_eq .aMinBrake (by decide) (by decide) (by decide),
      hμ_eq .aMaxBrake (by decide) (by decide) (by decide),
      hμ_eq .aMaxAccel (by decide) (by decide) (by decide),
      hμ_eq .rho (by decide) (by decide) (by decide)]
    exact hP
  · -- Single loop iteration refinement
    apply HP.refinesUnder_intro
    intro ω ν hP hbody
    rw [evalHP_safetyLoopBody_iff] at hbody ⊢
    rcases hbody with ⟨μ, hctrl, hode⟩
    refine ⟨μ, ?_, hode⟩
    rw [evalHP_safetyCtrl_iff] at hctrl ⊢
    rcases hctrl with ⟨ξ, hbranch, ht⟩
    refine ⟨ξ, ?_, ht⟩
    rcases hbranch with ⟨hg, hfd⟩ | ⟨hg, hpr⟩
    · left
      refine ⟨hg, freeDrivingDet_refines_freeDrivingSame.eval ?_ hfd⟩
      rw [evalFormula_paramBounds] at hP
      rw [evalFormula_refinementAssumptions]
      exact ⟨hP.2.2.1, lt_trans hP.1 hP.2.1⟩
    · exact Or.inr ⟨hg, hpr⟩

/-- End-to-end `dRL` safety transfer (Fig. 1 and Section 4, `main.tex:493`): Model 1
instantiated with the deterministic controller `freeDriving-det` inherits collision-avoidance
safety directly from `same_longitudinal_safety` (Theorem 1). -/
theorem rss_same_refinement_safety_transfer :
    Formula.Valid
      (safetyTemplate safeDistSameTerm edcSame freeDrivingDet properResponseSame) := by
  rw [Formula.valid_iff]
  intro ω
  rw [evalFormula_safetyTemplate]
  intro hinit ν hstar
  have hsafe := (evalFormula_safetyTemplate _ _ _ _ ω).mp (same_longitudinal_safety.eval ω) hinit
  have hP : evalFormula paramBounds ω := by
    rw [evalFormula_safetyInit] at hinit
    rw [evalFormula_paramBounds]
    exact hinit.2.2.1
  exact hsafe ν (freeDrivingDet_loop_refines_same.eval hP hstar)

/-- End-to-end transfer from compiled Python execution of `freeDrivingDetProg` to the verified
nondeterministic `freeDriving_s` envelope (combining Theorem 5 and Theorem 6). -/
theorem freeDrivingDet_python_refines_freeDrivingSame {ν ω : State RSSVar}
    (hΓ : evalFormula refinementAssumptions ν)
    (hrun : PySteps (pyCompileProg freeDrivingDetProg, ν) (.done, ω)) :
    evalHP freeDrivingSame ν ω := by
  have hdet : evalHP freeDrivingDet ν ω := by
    simpa [freeDrivingDetProg_toHP] using detHP_compilation_correct freeDrivingDetProg ν ω hrun
  exact freeDrivingDet_refines_freeDrivingSame.eval hΓ hdet

/-- Concrete execution witness of `pyCompileProg freeDrivingDetProg` in Python reaching the
expected deterministic accelerations `a₁ = a_maxAccel` and `a₂ = -a_maxBrake`. -/
theorem freeDrivingDet_python_exec_witness :
    let ν : State RSSVar := mkRSSState 0 50 4 2 0 0 0 1 2 1 1 0
    let ω : State RSSVar := mkRSSState 0 50 4 2 1 (-2) 0 1 2 1 1 0
    evalFormula refinementAssumptions ν ∧
    PySteps (pyCompileProg freeDrivingDetProg, ν) (.done, ω) ∧
    evalHP freeDrivingSame ν ω := by
  intro ν ω
  have hΓ : evalFormula refinementAssumptions ν := by
    rw [evalFormula_refinementAssumptions]
    simp [ν]
  let μ : State RSSVar := mkRSSState 0 50 4 2 1 0 0 1 2 1 1 0
  have hstep1 : PyStep
      (pyCompileProg freeDrivingDetProg, ν)
      (.seq .done (.assign .a2 (.neg (.var .aMaxBrake))), μ) := by
    simp only [freeDrivingDetProg, pyCompileProg_seq, pyCompileProg_assign, pyCompileTerm_var,
      pyCompileTerm_neg]
    apply PyStep.seqFirst
    apply PyStep.assignExec (.var .aMaxAccel ν)
    refine ⟨by simp [μ, ν], ?_⟩
    intro y hy
    cases y <;> simp_all [μ, ν]
  have hstep2 : PyStep
      (.seq .done (.assign .a2 (.neg (.var .aMaxBrake))), μ)
      (.assign .a2 (.neg (.var .aMaxBrake)), μ) :=
    PyStep.seqElim _ μ
  have hstep3 : PyStep (.assign .a2 (.neg (.var .aMaxBrake)), μ) (.done, ω) := by
    apply PyStep.assignExec (.neg (.var .aMaxBrake μ))
    refine ⟨by simp [ω, μ], ?_⟩
    intro y hy
    cases y <;> simp_all [ω, μ]
  have hrun : PySteps (pyCompileProg freeDrivingDetProg, ν) (.done, ω) :=
    pySteps_trans (pySteps_single hstep1)
      (pySteps_trans (pySteps_single hstep2) (pySteps_single hstep3))
  exact ⟨hΓ, hrun, freeDrivingDet_python_refines_freeDrivingSame hΓ hrun⟩

end ControllerRefinement

section ModelPlexMonitor

/-- Quantifier-free ModelPlex discrete controller monitor derived from `ctrl` of Model 1 for
same-direction driving (`main.tex:679--684`, repaired with `safeDist_s` including `ρ²` and
`a₂⁺ ≥ -a_maxBrake`). -/
def sameCtrlMonitor (ω ν : State RSSVar) : Prop :=
  (safeDistSameVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) ≤
      ω .x2 - ω .x1 ∧
    (-ω .aMaxBrake ≤ ν .a1 ∧ ν .a1 ≤ ω .aMaxAccel) ∧
    (-ω .aMaxBrake ≤ ν .a2 ∧ ν .a2 ≤ ω .aMaxAccel) ∧
    ν .t = 0 ∧ (0 ≤ ω .v1 ∧ 0 ≤ ω .v2)) ∨
  (safeDistSameVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) ≥
      ω .x2 - ω .x1 ∧
    (ν .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
    (-ω .aMaxBrake ≤ ν .a2 ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
    ν .t = 0 ∧ (0 ≤ ω .v1 ∧ 0 ≤ ω .v2))

/-- Literal printed discrete monitor formula (`main.tex:680--683`, retaining `a₂⁺ ≥ a_maxBrake`
without the minus sign). -/
def sameCtrlMonitorLiteral (ω ν : State RSSVar) : Prop :=
  (safeDistSameLiteralVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) ≤
      ω .x2 - ω .x1 ∧
    (-ω .aMaxBrake ≤ ν .a1 ∧ ν .a1 ≤ ω .aMaxAccel) ∧
    (-ω .aMaxBrake ≤ ν .a2 ∧ ν .a2 ≤ ω .aMaxAccel) ∧
    ν .t = 0 ∧ (0 ≤ ω .v1 ∧ 0 ≤ ω .v2)) ∨
  (safeDistSameLiteralVal (ω .v1) (ω .v2) (ω .aMinBrake) (ω .aMaxBrake) (ω .aMaxAccel) (ω .rho) ≥
      ω .x2 - ω .x1 ∧
    (ν .a1 ≤ -ω .aMinBrake ∨ (ω .v1 = 0 ∧ ν .a1 = 0)) ∧
    (ω .aMaxBrake ≤ ν .a2 ∨ (ω .v2 = 0 ∧ ν .a2 = 0)) ∧
    ν .t = 0 ∧ (0 ≤ ω .v1 ∧ 0 ≤ ω .v2))

/-- Exact ModelPlex soundness and completeness for `sameCtrlMonitor`: when `edc_s` holds in `ω`
and non-bound variables agree between `ω` and `ν`, `sameCtrlMonitor ω ν` holds iff `(ω, ν)` is
a transition of `safetyCtrl safeDistSameTerm freeDrivingSame properResponseSame`. -/
theorem sameCtrlMonitor_iff_evalHP {ω ν : State RSSVar}
    (hedc : evalFormula edcSame ω)
    (hframe : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → v ≠ .t → ν v = ω v) :
    sameCtrlMonitor ω ν ↔
      evalHP (safetyCtrl safeDistSameTerm freeDrivingSame properResponseSame) ω ν := by
  rw [evalFormula_edcSame] at hedc
  rw [evalHP_safetyCtrl_iff]
  constructor
  · intro hmon
    let ξ : State RSSVar := Function.update ν .t (ω .t)
    have hξ_a1 : ξ .a1 = ν .a1 := by simp [ξ]
    have hξ_a2 : ξ .a2 = ν .a2 := by simp [ξ]
    have hξ_frame : ∀ v : RSSVar, v ≠ .a1 → v ≠ .a2 → ξ v = ω v := by
      intro v h1 h2
      by_cases hvt : v = .t
      · subst hvt; simp [ξ]
      · simp [ξ, Function.update_of_ne hvt, hframe v h1 h2 hvt]
    rcases hmon with ⟨hg, ha1, ha2, ht0, _⟩ | ⟨hg, ha1, ha2, ht0, _⟩
    · refine ⟨ξ, Or.inl ⟨by rw [evalTerm_safeDistSameTerm]; exact hg, ?_⟩,
        ht0, fun y hy ↦ by simp [ξ, Function.update_of_ne hy]⟩
      rw [evalHP_freeDrivingSame_iff]
      exact ⟨by rw [hξ_a1]; exact ha1, by rw [hξ_a2]; exact ha2, hξ_frame⟩
    · refine ⟨ξ, Or.inr ⟨by rw [evalTerm_safeDistSameTerm]; exact hg, ?_⟩,
        ht0, fun y hy ↦ by simp [ξ, Function.update_of_ne hy]⟩
      rw [evalHP_properResponseSame_iff]
      exact ⟨by rw [hξ_a1]; exact ha1, by rw [hξ_a2]; exact ha2, hξ_frame⟩
  · rintro ⟨ξ, hbranch, ht0, hν_ne_t⟩
    have hνa1 : ν .a1 = ξ .a1 := hν_ne_t .a1 (by decide)
    have hνa2 : ν .a2 = ξ .a2 := hν_ne_t .a2 (by decide)
    rcases hbranch with ⟨hg, hfd⟩ | ⟨hg, hpr⟩
    · rw [evalTerm_safeDistSameTerm] at hg
      rw [evalHP_freeDrivingSame_iff] at hfd
      exact Or.inl ⟨hg, by rw [hνa1]; exact hfd.1, by rw [hνa2]; exact hfd.2.1, ht0, hedc⟩
    · rw [evalTerm_safeDistSameTerm] at hg
      rw [evalHP_properResponseSame_iff] at hpr
      exact Or.inr ⟨hg, by rw [hνa1]; exact hpr.1, by rw [hνa2]; exact hpr.2.1, ht0, hedc⟩

/-- Witness showing that the literal printed monitor (`main.tex:683`, writing `a₂⁺ ≥ a_maxBrake`)
rejects a valid lead-car emergency braking transition (`v₂ = 4 > 0`, `a₂⁺ = -a_maxBrake`) of the
repaired same-direction controller. -/
theorem sameCtrlMonitor_literal_rejects_valid_braking :
    let ω : State RSSVar := mkRSSState 0 1 10 4 0 0 0 1 2 1 1 0
    let ν : State RSSVar := mkRSSState 0 1 10 4 (-1) (-2) 0 1 2 1 1 0
    evalHP (safetyCtrl safeDistSameTerm freeDrivingSame properResponseSame) ω ν ∧
    sameCtrlMonitor ω ν ∧
    ¬ sameCtrlMonitorLiteral ω ν := by
  intro ω ν
  have hmon : sameCtrlMonitor ω ν := by
    right
    refine ⟨?_, Or.inl (by simp [ω, ν]), Or.inl (by simp [ω, ν]), by simp [ν],
      by simp [ω]⟩
    rw [safeDistSameVal_eq]
    simp only [ω, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
      mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho]
    norm_num
  have htr : evalHP (safetyCtrl safeDistSameTerm freeDrivingSame properResponseSame) ω ν := by
    rw [← sameCtrlMonitor_iff_evalHP]
    · exact hmon
    · rw [evalFormula_edcSame]; simp [ω]
    · intro v h1 h2 h3; cases v <;> simp_all [ω, ν]
  have hnot : ¬ sameCtrlMonitorLiteral ω ν := by
    rintro (⟨hg, _, _, _, _⟩ | ⟨_, _, ha2, _, _⟩)
    · rw [safeDistSameLiteralVal_eq] at hg
      simp only [ω, mkRSSState_x1, mkRSSState_x2, mkRSSState_v1, mkRSSState_v2,
        mkRSSState_aMinBrake, mkRSSState_aMaxBrake, mkRSSState_aMaxAccel, mkRSSState_rho] at hg
      norm_num at hg
    · rcases ha2 with hge | ⟨hv20, _⟩
      · simp [ω, ν] at hge; norm_num at hge
      · simp [ω] at hv20
  exact ⟨htr, hmon, hnot⟩

end ModelPlexMonitor

section CompilationNonVacuityWitness

/-- Concrete non-trivial execution witness exercising `DetHP.while_`, `DetHP.ite`, `DetHP.seq`,
and `DetHP.assign` through `pyCompileProg`, `PySteps`, and `detHP_compilation_correct`. -/
theorem detHP_while_compilation_witness :
    let prog : DetHP Unit :=
      .while_ (.cmp .lt (.var ()) (.lit 1))
        (.ite (.cmp .le (.var ()) (.lit 0))
          (.assign () (.add (.var ()) (.lit 1)))
          (.assign () (.lit 2)))
    let ν₀ : State Unit := fun _ ↦ 0
    let ν₁ : State Unit := fun _ ↦ 1
    PySteps (pyCompileProg prog, ν₀) (.done, ν₁) ∧
    evalHP prog.toHP ν₀ ν₁ := by
  intro prog ν₀ ν₁
  let cond : PyExpr Unit := .binCmp .lt (.var ()) (.floatLit 1)
  let body : PyProg Unit :=
    .ite (.binCmp .le (.var ()) (.floatLit 0))
      (.assign () (.binArith .add (.var ()) (.floatLit 1)))
      (.assign () (.floatLit 2))
  let loop : PyProg Unit := .while_ cond body .pass
  have hcond_t : PyBoolEval ν₀ cond true :=
    .binCmp .lt (.var () ν₀) (.floatLit 1 ν₀) (by simp [ν₀])
  have hite_t : PyBoolEval ν₀ (.binCmp .le (.var ()) (.floatLit 0)) true :=
    .binCmp .le (.var () ν₀) (.floatLit 0 ν₀) (by simp [ν₀])
  have hcond_f : PyBoolEval ν₁ cond false :=
    .binCmp .lt (.var () ν₁) (.floatLit 1 ν₁) (by simp [ν₁])
  have s1 : PyStep (loop, ν₀) (.seq body loop, ν₀) := PyStep.whileTrue hcond_t
  have s2 : PyStep (.seq body loop, ν₀)
      (.seq (.assign () (.binArith .add (.var ()) (.floatLit 1))) loop, ν₀) :=
    PyStep.seqFirst (PyStep.ifTrue hite_t)
  have s3 : PyStep
      (.seq (.assign () (.binArith .add (.var ()) (.floatLit 1))) loop, ν₀)
      (.seq .done loop, ν₁) := by
    apply PyStep.seqFirst
    apply PyStep.assignExec (.binArith .add (.var () ν₀) (.floatLit 1 ν₀))
    exact ⟨by simp [ν₀, ν₁], fun y hy ↦ by cases y; exact False.elim (hy rfl)⟩
  have s4 : PyStep (.seq .done loop, ν₁) (loop, ν₁) := PyStep.seqElim loop ν₁
  have s5 : PyStep (loop, ν₁) (.pass, ν₁) := PyStep.whileFalse hcond_f
  have s6 : PyStep (.pass, ν₁) (.done, ν₁) := PyStep.passStep ν₁
  have hprog_eq : pyCompileProg prog = loop := by
    simp only [prog, loop, cond, body, pyCompileProg_while, pyCompileProg_ite,
      pyCompileProg_assign, pyCompileFormula_cmp, pyCompileTerm_var, pyCompileTerm_lit,
      pyCompileTerm_add]
  have hrun : PySteps (pyCompileProg prog, ν₀) (.done, ν₁) := by
    rw [hprog_eq]
    exact pySteps_trans (pySteps_single s1)
      (pySteps_trans (pySteps_single s2)
        (pySteps_trans (pySteps_single s3)
          (pySteps_trans (pySteps_single s4)
            (pySteps_trans (pySteps_single s5) (pySteps_single s6)))))
  exact ⟨hrun, detHP_compilation_correct prog ν₀ ν₁ hrun⟩

end CompilationNonVacuityWitness

end Papers.arxiv_2305_08812
