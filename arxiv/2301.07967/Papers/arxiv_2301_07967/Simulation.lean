module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Papers.arxiv_2301_07967.Defs

import Cslib.Foundations.Semantics.LTS.TraceEq
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Forward/Backward Simulations and Trace Equivalence between PSO and PPSO

This module formalizes Section 4 and Appendix A.1 of Lara Bargmann and Heike Wehrheim,
*View-Based Axiomatic Reasoning for PSO (Extended Version)* (`arXiv:2301.07967`):

- Lynch–Vaandrager trace-inclusion soundness of forward simulations (via
  `Cslib.LTS.IsSimulation.traces_subset`) and backward simulations for finite traces.
- **Theorem `th:fsim`** (`exists_forwardSimulation_pp_pso`): existence of a forward simulation
  from `TS_{PP}` to `TS_{PSO}` (`main.tex:606-612, 823-839`).
- **Lemma `lem:bsim`** (`reachable_pp_last_timestamp_fresh`) and `ppWellFormed_of_reachable`:
  inductive timestamp uniqueness/monotonicity invariant on reachable PPSO states
  (`main.tex:636-641, 841-858`).
- **Theorem `th:bsim`** (`exists_backwardSimulation_pso_pp`): existence of a backward simulation
  from `TS_{PSO}` to `TS_{PP}` (`main.tex:625-635, 861-891`).
- **Corollary `cor:treq`** (`traceEquiv_pso_pp`, `traceEquiv_pso_pp_unrestricted`,
  `traceEquiv_pso_ppWf`): trace equivalence of `TS_{PSO}`, `TS_{PP}`, and `TS_{PP,wf}`
  (`main.tex:643-645`).
- Counterexample witnesses documenting the two Section 4 formalization notes: omitting `s(x) = 0`
  in `I_{PP}` (`main.tex:586`) breaks trace inclusion, and leaving `B` unguarded on unreachable
  `PPState`s (`main.tex:631`) breaks the backward-simulation condition.
-/

public section

namespace Papers.arxiv_2301_07967

universe u v w z

/-! ### Lynch–Vaandrager Simulation Soundness -/

section SimulationSoundness

variable {Tid : Type u} {ActT : Type v} {StateA : Type w} {StateC : Type z}

/-- Forward simulation soundness (`main.tex:605`, Lynch–Vaandrager): if `F` is a forward
simulation from `tsA` to `tsC`, then `traces(tsA) ⊆ traces(tsC)`. Proved directly via
`Cslib.LTS.IsSimulation.traces_subset`. -/
theorem traces_subset_of_forwardSimulation
    {tsA : TransitionSystem Tid ActT StateA} {tsC : TransitionSystem Tid ActT StateC}
    {F : StateA → StateC → Prop} (hF : IsForwardSimulation tsA tsC F) :
    tsA.traces ⊆ tsC.traces := by
  intro α hα
  obtain ⟨σ₀, hσ₀, σ, hexec⟩ := (tsA.mem_traces_iff α).mp hα
  obtain ⟨μs, rfl, hmtr⟩ := (tsA.exec_iff σ₀ α σ).mp hexec
  obtain ⟨σ₀', hσ₀', hF0⟩ := hF.init_match σ₀ hσ₀
  have hmem : μs ∈ tsA.toLTS.traces σ₀ := ⟨σ, hmtr⟩
  have hmem' : μs ∈ tsC.toLTS.traces σ₀' := hF.step_sim.traces_subset hF0 hmem
  obtain ⟨σ', hmtr'⟩ := hmem'
  exact (tsC.mem_traces_iff (μs.map Prod.snd)).mpr
    ⟨σ₀', hσ₀', σ', (tsC.exec_iff σ₀' (μs.map Prod.snd) σ').mpr ⟨μs, rfl, hmtr'⟩⟩

/-- Backward simulation lifts a multistep execution backwards along a label sequence. -/
private theorem backwardSimulation_mtr
    {tsA : TransitionSystem Tid ActT StateA} {tsC : TransitionSystem Tid ActT StateC}
    {B : StateA → StateC → Prop} (hB : IsBackwardSimulation tsA tsC B)
    {σ₀ σ₁ : StateA} {μs : List (Tid × ActT)} (hmtr : tsA.toLTS.MTr σ₀ μs σ₁) :
    ∀ σ₂, B σ₁ σ₂ → ∃ σ₀', tsC.toLTS.MTr σ₀' μs σ₂ ∧ B σ₀ σ₀' := by
  induction hmtr with
  | refl =>
    intro σ₂ hrel
    exact ⟨σ₂, .refl, hrel⟩
  | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
    intro σ₃ hrel₃
    obtain ⟨σ₂, hmtr', hrel₂⟩ := ih σ₃ hrel₃
    have hT : tsA.T μ.1 μ.2 s₁ s₂ := (tsA.T_iff μ.1 μ.2 s₁ s₂).mpr htr
    obtain ⟨σ₁, hT', hrel₁⟩ := hB.step_back μ.1 μ.2 s₁ s₂ σ₂ hrel₂ hT
    have htr' : tsC.Tr σ₁ μ σ₂ := (tsC.T_iff μ.1 μ.2 σ₁ σ₂).mp hT'
    exact ⟨σ₁, .stepL htr' hmtr', hrel₁⟩

/-- Backward simulation soundness for finite traces (`main.tex:623`, Lynch–Vaandrager):
if `B` is a backward simulation from `tsA` to `tsC`, then `traces(tsA) ⊆ traces(tsC)`. -/
theorem traces_subset_of_backwardSimulation
    {tsA : TransitionSystem Tid ActT StateA} {tsC : TransitionSystem Tid ActT StateC}
    {B : StateA → StateC → Prop} (hB : IsBackwardSimulation tsA tsC B) :
    tsA.traces ⊆ tsC.traces := by
  intro α hα
  obtain ⟨σ₀, hσ₀, σ₁, hexec⟩ := (tsA.mem_traces_iff α).mp hα
  obtain ⟨μs, rfl, hmtr⟩ := (tsA.exec_iff σ₀ α σ₁).mp hexec
  obtain ⟨σ₂, hrel₂⟩ := hB.total σ₁
  obtain ⟨σ₀', hmtr', hrel₀⟩ := backwardSimulation_mtr hB hmtr σ₂ hrel₂
  exact (tsC.mem_traces_iff (μs.map Prod.snd)).mpr
    ⟨σ₀', hB.init_subset σ₀ hσ₀ σ₀' hrel₀, σ₂,
      (tsC.exec_iff σ₀' (μs.map Prod.snd) σ₂).mpr ⟨μs, rfl, hmtr'⟩⟩

end SimulationSoundness

/-! ### Forward Simulation from `TS_{PP}` to `TS_{PSO}` (Theorem `th:fsim`) -/

section ForwardSim

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Value-projection relation `F ⊆ Σ_{PP} × Σ_{PSO}` (`main.tex:611`):
same shared memory and value-identical write buffers after stripping timestamps. -/
def forwardRel (σ₁ : PPState Tid VarG Val) (σ₂ : PSOState Tid VarG Val) : Prop :=
  σ₁.s = σ₂.s ∧ ∀ t x, σ₂.wb t x = (σ₁.wb t x).map Prod.fst

theorem forwardRel_iff {σ₁ : PPState Tid VarG Val} {σ₂ : PSOState Tid VarG Val} :
    forwardRel σ₁ σ₂ ↔ σ₁.s = σ₂.s ∧ ∀ t x, σ₂.wb t x = (σ₁.wb t x).map Prod.fst := Iff.rfl

private theorem ppVal_eq_psoVal_of_forwardRel {σ₁ : PPState Tid VarG Val}
    {σ₂ : PSOState Tid VarG Val} (hF : forwardRel σ₁ σ₂) (t : Tid) (x : VarG) :
    ppVal σ₁ t x = psoVal σ₂ t x := by
  obtain ⟨hs, hwb⟩ := hF
  by_cases hnil : σ₁.wb t x = []
  · have h2 : σ₂.wb t x = [] := by rw [hwb t x, hnil]; rfl
    rw [ppVal_of_nil hnil, psoVal_of_nil h2, hs]
  · set init := (σ₁.wb t x).dropLast
    have hlast : σ₁.wb t x = init ++ [(σ₁.wb t x).getLast hnil] :=
      (List.dropLast_append_getLast hnil).symm
    rcases heq : (σ₁.wb t x).getLast hnil with ⟨v, q⟩
    rw [heq] at hlast
    have h2 : σ₂.wb t x = init.map Prod.fst ++ [v] := by
      rw [hwb t x, hlast, List.map_append]
      rfl
    rw [ppVal_of_append_singleton hlast, psoVal_of_append_singleton h2]

private theorem flPP_sim_flPSO [DecidableEq Tid] [DecidableEq VarG]
    {σ₁ σ₁' : PPState Tid VarG Val} (hfl : flPP σ₁ σ₁') :
    ∀ σ₂ : PSOState Tid VarG Val, forwardRel σ₁ σ₂ →
      ∃ σ₂', flPSO σ₂ σ₂' ∧ forwardRel σ₁' σ₂' := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl =>
    intro σ₂ hF
    exact ⟨σ₂, flPSO_refl σ₂, hF⟩
  | @tail b c _ hstep ih =>
    intro σ₂ hF
    obtain ⟨σ₂b, hfl₂, hFb⟩ := ih σ₂ hF
    obtain ⟨t, hflush⟩ := hstep
    cases hflush with
    | @flush x v q w hwb_eq _ =>
      have hwb2 : σ₂b.wb t x = v :: w.map Prod.fst := by
        rw [hFb.2 t x, hwb_eq]
        rfl
      let σ₂c : PSOState Tid VarG Val :=
        ⟨Function.update σ₂b.s x v, updateBuf σ₂b.wb t x (w.map Prod.fst)⟩
      have hstep2 : PSOFlushStep σ₂b t σ₂c := PSOFlushStep.flush hwb2
      refine ⟨σ₂c, flPSO_trans hfl₂ (flPSO_single hstep2), ?_, ?_⟩
      · exact congrArg (fun f ↦ Function.update f x v) hFb.1
      · intro t' x'
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp [σ₂c]
        · have hne : t' ≠ t ∨ x' ≠ x := not_and_or.mp htx
          simp only [σ₂c, updateBuf_of_ne _ _ hne]
          exact hFb.2 t' x'

private theorem ppActStep_sim_psoActStep [DecidableEq Tid] [DecidableEq VarG]
    {σ₁ σ₁' : PPState Tid VarG Val} {σ₂ : PSOState Tid VarG Val}
    {t : Tid} {a : Act VarG VarL Val}
    (hF : forwardRel σ₁ σ₂) (hstep : PPActStep σ₁ t a σ₁') :
    ∃ σ₂', PSOActStep σ₂ t a σ₂' ∧ forwardRel σ₁' σ₂' := by
  cases hstep with
  | @read x _ _ hv =>
    refine ⟨σ₂, PSOActStep.read ?_, hF⟩
    exact hv.trans (ppVal_eq_psoVal_of_forwardRel hF t x)
  | @write x v _ _ =>
    let σ₂' : PSOState Tid VarG Val :=
      ⟨σ₂.s, updateBuf σ₂.wb t x (σ₂.wb t x ++ [v])⟩
    refine ⟨σ₂', PSOActStep.write, hF.1, ?_⟩
    intro t' x'
    by_cases htx : t' = t ∧ x' = x
    · rcases htx with ⟨rfl, rfl⟩
      simp [σ₂', hF.2 t' x']
    · have hne : t' ≠ t ∨ x' ≠ x := not_and_or.mp htx
      simp only [σ₂', updateBuf_of_ne _ _ hne]
      exact hF.2 t' x'
  | fence hempty =>
    refine ⟨σ₂, PSOActStep.fence ?_, hF⟩
    intro x
    rw [hF.2 t x, hempty x]
    rfl

/-- `forwardRel` is a forward simulation from `tsPP` to `tsPSO` (`main.tex:610-612, 823-839`). -/
theorem forwardRel_isForwardSimulation [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    IsForwardSimulation (tsPP Tid VarG VarL Val) (tsPSO Tid VarG VarL Val) forwardRel where
  init_match σ₀ hσ₀ := by
    rw [tsPP_init_eq, mem_ppInit_iff] at hσ₀
    refine ⟨⟨σ₀.s, fun _ _ ↦ []⟩, ?_, rfl, ?_⟩
    · rw [tsPSO_init_eq, mem_psoInit_iff]
      exact ⟨hσ₀.1, fun _ _ ↦ rfl⟩
    · intro t x
      rw [hσ₀.2 t x]
      rfl
  step_sim σ₁ σ₂ hF μ σ₁' htr := by
    have hT : (tsPP Tid VarG VarL Val).T μ.1 μ.2 σ₁ σ₁' :=
      ((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 σ₁ σ₁').mpr htr
    obtain ⟨σ₁'', hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT
    obtain ⟨σ₂'', hfl₂, hF''⟩ := flPP_sim_flPSO hfl σ₂ hF
    obtain ⟨σ₂', hact₂, hF'⟩ := ppActStep_sim_psoActStep hF'' hact
    have hT2 : (tsPSO Tid VarG VarL Val).T μ.1 μ.2 σ₂ σ₂' :=
      (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr ⟨σ₂'', hfl₂, hact₂⟩
    exact ⟨σ₂', ((tsPSO Tid VarG VarL Val).T_iff μ.1 μ.2 σ₂ σ₂').mp hT2, hF'⟩

/-- **Theorem `th:fsim`** (`main.tex:606-608`):
There exists a forward simulation from `TS_{PP}` to `TS_{PSO}`. -/
theorem exists_forwardSimulation_pp_pso [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    ∃ F, IsForwardSimulation (tsPP Tid VarG VarL Val) (tsPSO Tid VarG VarL Val) F :=
  ⟨forwardRel, forwardRel_isForwardSimulation⟩

/-- Forward simulation from the well-formed subsystem `tsPPWf` to `tsPSO`. -/
theorem exists_forwardSimulation_ppWf_pso [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    ∃ F, IsForwardSimulation (tsPPWf Tid VarG VarL Val) (tsPSO Tid VarG VarL Val) F := by
  refine ⟨fun σ₁ σ₂ ↦ forwardRel σ₁.val σ₂, ?_, ?_⟩
  · intro σ₀ hσ₀
    have hσ₀' : σ₀.val ∈ (tsPP Tid VarG VarL Val).init := by
      rw [tsPP_init_eq]
      exact (tsPPWf_init_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hσ₀
    exact forwardRel_isForwardSimulation.init_match σ₀.val hσ₀'
  · intro σ₁ σ₂ hF μ σ₁' htr
    have hT : (tsPPWf Tid VarG VarL Val).T μ.1 μ.2 σ₁ σ₁' :=
      ((tsPPWf Tid VarG VarL Val).T_iff μ.1 μ.2 σ₁ σ₁').mpr htr
    have hT' : (tsPP Tid VarG VarL Val).T μ.1 μ.2 σ₁.val σ₁'.val :=
      (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hT
    have htr' : (tsPP Tid VarG VarL Val).Tr σ₁.val μ σ₁'.val :=
      ((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 σ₁.val σ₁'.val).mp hT'
    exact forwardRel_isForwardSimulation.step_sim hF μ σ₁'.val htr'

end ForwardSim

/-! ### Reachability Invariant and Lemma `lem:bsim` -/

section WellFormedInvariant

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Every initial PPSO state is timestamp-well-formed. -/
theorem ppWellFormed_of_ppInit [Zero Val] {σ : PPState Tid VarG Val} (h : σ ∈ PPInit) :
    PPWellFormed σ := by
  obtain ⟨_, hwb⟩ := mem_ppInit_iff.mp h
  refine ⟨?_, ?_, ?_⟩
  · have hempty : {p : Tid × VarG | σ.wb p.1 p.2 ≠ []} = ∅ := by
      ext ⟨t, x⟩
      simp [hwb t x]
    rw [hempty]
    exact Set.finite_empty
  · intro t x
    rw [hwb t x]
    exact List.Pairwise.nil
  · intro t₁ x₁ _ _ _ _ _ hmem
    rw [hwb t₁ x₁] at hmem
    cases hmem

/-- Single-step PPSO flushes preserve `PPWellFormed`. -/
theorem ppWellFormed_of_flush [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid}
    (hwf : PPWellFormed σ) (hstep : PPFlushStep σ t σ') :
    PPWellFormed σ' := by
  cases hstep with
  | @flush x _ _ _ hwb_eq _ =>
    refine ⟨?_, ?_, ?_⟩
    · refine hwf.finite_support.subset ?_
      rintro ⟨t', x'⟩ hne
      simp only [Set.mem_ofPred_eq] at hne ⊢
      by_cases htx : t' = t ∧ x' = x
      · rcases htx with ⟨rfl, rfl⟩
        rw [hwb_eq]
        simp
      · have hne' : t' ≠ t ∨ x' ≠ x := not_and_or.mp htx
        rwa [updateBuf_of_ne _ _ hne'] at hne
    · intro t' x'
      by_cases htx : t' = t ∧ x' = x
      · rcases htx with ⟨rfl, rfl⟩
        simp only [updateBuf_self]
        have hp := hwf.pairwise_lt t' x'
        rw [hwb_eq, List.map_cons, List.pairwise_cons] at hp
        exact hp.2
      · have hne' : t' ≠ t ∨ x' ≠ x := not_and_or.mp htx
        simp only [updateBuf_of_ne _ _ hne']
        exact hwf.pairwise_lt t' x'
    · intro t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
      have hmem1 : (v₁, q') ∈ σ.wb t₁ x₁ := by
        by_cases htx : t₁ = t ∧ x₁ = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [updateBuf_self] at h1
          rw [hwb_eq]
          exact List.mem_cons_of_mem _ h1
        · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx)] at h1
          exact h1
      have hmem2 : (v₂, q') ∈ σ.wb t₂ x₂ := by
        by_cases htx : t₂ = t ∧ x₂ = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [updateBuf_self] at h2
          rw [hwb_eq]
          exact List.mem_cons_of_mem _ h2
        · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx)] at h2
          exact h2
      exact hwf.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' hmem1 hmem2

/-- Reflexive-transitive PPSO flushes preserve `PPWellFormed`. -/
theorem ppWellFormed_of_flPP [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} (hwf : PPWellFormed σ) (hfl : flPP σ σ') :
    PPWellFormed σ' := by
  rw [flPP_iff] at hfl
  induction hfl with
  | refl => exact hwf
  | tail _ hstep ih =>
    obtain ⟨_, hflush⟩ := hstep
    exact ppWellFormed_of_flush ih hflush

/-- Visible PPSO actions preserve `PPWellFormed`. -/
theorem ppWellFormed_of_actStep [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {a : Act VarG VarL Val}
    (hwf : PPWellFormed σ) (hstep : PPActStep σ t a σ') :
    PPWellFormed σ' := by
  cases hstep with
  | read _ => exact hwf
  | fence _ => exact hwf
  | @write x _ q hfresh =>
    obtain ⟨hfresh_all, hfresh_gt⟩ := fresh_iff.mp hfresh
    refine ⟨?_, ?_, ?_⟩
    · refine (hwf.finite_support.insert (t, x)).subset ?_
      rintro ⟨t', x'⟩ hne
      simp only [Set.mem_insert_iff, Prod.mk.injEq, Set.mem_ofPred_eq] at hne ⊢
      by_cases htx : t' = t ∧ x' = x
      · exact Or.inl htx
      · right
        rwa [updateBuf_of_ne _ _ (not_and_or.mp htx)] at hne
    · intro t' x'
      by_cases htx : t' = t ∧ x' = x
      · rcases htx with ⟨rfl, rfl⟩
        simp only [updateBuf_self, List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hwf.pairwise_lt t' x', List.pairwise_singleton _ _, ?_⟩
        intro q₁ hq₁ q₂ hq₂
        rw [List.mem_singleton] at hq₂
        subst hq₂
        obtain ⟨⟨v₁, q₁'⟩, hmem, hEq⟩ := List.mem_map.mp hq₁
        simp only at hEq
        subst hEq
        exact hfresh_gt v₁ q₁' hmem
      · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx)]
        exact hwf.pairwise_lt t' x'
    · intro t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
      by_cases htx1 : t₁ = t ∧ x₁ = x
      · rcases htx1 with ⟨rfl, rfl⟩
        simp only [updateBuf_self, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h1
        by_cases htx2 : t₂ = t₁ ∧ x₂ = x₁
        · exact ⟨htx2.1.symm, htx2.2.symm⟩
        · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx2)] at h2
          rcases h1 with h1 | ⟨_, rfl⟩
          · exact hwf.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
          · exact absurd h2 (hfresh_all t₂ x₂ v₂)
      · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx1)] at h1
        by_cases htx2 : t₂ = t ∧ x₂ = x
        · rcases htx2 with ⟨rfl, rfl⟩
          simp only [updateBuf_self, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h2
          rcases h2 with h2 | ⟨_, rfl⟩
          · exact hwf.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
          · exact absurd h1 (hfresh_all t₁ x₁ v₁)
        · simp only [updateBuf_of_ne _ _ (not_and_or.mp htx2)] at h2
          exact hwf.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2

/-- PPSO transitions preserve `PPWellFormed`. -/
theorem ppWellFormed_of_T [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ σ' : PPState Tid VarG Val} {t : Tid} {a : Act VarG VarL Val}
    (hwf : PPWellFormed σ) (hT : (tsPP Tid VarG VarL Val).T t a σ σ') :
    PPWellFormed σ' := by
  obtain ⟨σ₁, hfl, hact⟩ := (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mp hT
  exact ppWellFormed_of_actStep (ppWellFormed_of_flPP hwf hfl) hact

/-- Every state reachable in `tsPP` satisfies `PPWellFormed`. -/
theorem ppWellFormed_of_reachable [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ : PPState Tid VarG Val} (h : (tsPP Tid VarG VarL Val).Reachable σ) :
    PPWellFormed σ := by
  obtain ⟨σ₀, hσ₀, α, hexec⟩ := ((tsPP Tid VarG VarL Val).reachable_iff σ).mp h
  obtain ⟨μs, _, hmtr⟩ := ((tsPP Tid VarG VarL Val).exec_iff σ₀ α σ).mp hexec
  rw [tsPP_init_eq] at hσ₀
  have hwf₀ : PPWellFormed σ₀ := ppWellFormed_of_ppInit hσ₀
  have aux : ∀ {s₁ s₂ : PPState Tid VarG Val} {νs : List (Tid × Act VarG VarL Val)},
      (tsPP Tid VarG VarL Val).toLTS.MTr s₁ νs s₂ → PPWellFormed s₁ → PPWellFormed s₂ := by
    intro s₁ s₂ νs hm
    induction hm with
    | refl => intro hw; exact hw
    | @stepL a μ b νs' c htr _ ih =>
      intro hw
      have hT := ((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 a b).mpr htr
      exact ih (ppWellFormed_of_T hw hT)
  exact aux hmtr hwf₀

/-- **Lemma `lem:bsim`** (`main.tex:636-641, 841-858`):
In any state `σ` reachable from `σ₀ ∈ I_{PP}` along a trace `α`, if `σ.wb t x` is nonempty with
last timestamp `q = ts(last(σ.wb t x))`, then `q` appears in no other write buffer and strictly
exceeds every other timestamp in `σ.wb t x`. -/
theorem reachable_pp_last_timestamp_fresh [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {t : Tid} {x : VarG} {σ₀ σ : PPState Tid VarG Val} {α : List (Act VarG VarL Val)}
    (hσ₀ : σ₀ ∈ PPInit) (hexec : (tsPP Tid VarG VarL Val).Exec σ₀ α σ)
    (hne : σ.wb t x ≠ []) :
    (∀ t' x' v', (t' ≠ t ∨ x' ≠ x) → (v', ((σ.wb t x).getLast hne).2) ∉ σ.wb t' x') ∧
    (∀ e ∈ σ.wb t x, e ≠ (σ.wb t x).getLast hne → e.2 < ((σ.wb t x).getLast hne).2) := by
  have hreach : (tsPP Tid VarG VarL Val).Reachable σ :=
    ((tsPP Tid VarG VarL Val).reachable_iff σ).mpr
      ⟨σ₀, tsPP_init_eq (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val) ▸ hσ₀, α, hexec⟩
  have hwf : PPWellFormed σ := ppWellFormed_of_reachable hreach
  set lastE := (σ.wb t x).getLast hne
  have hlast_mem : lastE ∈ σ.wb t x := List.getLast_mem hne
  constructor
  · intro t' x' v' hne_tx hmem
    have ⟨ht, hx⟩ := hwf.disjoint_ts t' x' t x v' lastE.1 lastE.2 hmem hlast_mem
    rcases hne_tx with hne_t | hne_x
    · exact hne_t ht
    · exact hne_x hx
  · intro e he hne_e
    set init := (σ.wb t x).dropLast
    have hinit : σ.wb t x = init ++ [lastE] :=
      (List.dropLast_append_getLast hne).symm
    have hp := hwf.pairwise_lt t x
    rw [hinit, List.map_append, List.map_cons, List.map_nil, List.pairwise_append] at hp
    rw [hinit, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hp.2.2 e.2 (List.mem_map_of_mem he) lastE.2 (List.mem_singleton_self _)
    · exact absurd he hne_e

end WellFormedInvariant

/-! ### Backward Simulation from `TS_{PSO}` to `TS_{PP}` (Theorem `th:bsim`) -/

section BackwardSim

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- Backward-simulation timestamp invariant on `PPState`: strictly increasing within each buffer,
disjoint across distinct buffers, and globally bounded below in `ℚ`. -/
structure PPBackwardWF (σ : PPState Tid VarG Val) : Prop where
  /-- Timestamps within each buffer are strictly increasing. -/
  pairwise_lt : ∀ t x, ((σ.wb t x).map Prod.snd).Pairwise (· < ·)
  /-- Distinct buffers do not share any timestamp. -/
  disjoint_ts : ∀ t₁ x₁ t₂ x₂ v₁ v₂ q,
    (v₁, q) ∈ σ.wb t₁ x₁ → (v₂, q) ∈ σ.wb t₂ x₂ → t₁ = t₂ ∧ x₁ = x₂
  /-- There exists a strict rational lower bound on all timestamps in all buffers. -/
  bddBelow : ∃ b : ℚ, ∀ t x v q, (v, q) ∈ σ.wb t x → b < q

/-- Well-formed backward simulation relation `B ⊆ Σ_{PSO} × Σ_{PP}` repairing the unguarded
candidate at `main.tex:631` with `PPBackwardWF`. -/
def backwardRel (σ₁ : PSOState Tid VarG Val) (σ₂ : PPState Tid VarG Val) : Prop :=
  σ₁.s = σ₂.s ∧ (∀ t x, σ₁.wb t x = (σ₂.wb t x).map Prod.fst) ∧ PPBackwardWF σ₂

private theorem psoVal_eq_ppVal_of_backwardRel {σ₁ : PSOState Tid VarG Val}
    {σ₂ : PPState Tid VarG Val} (hB : backwardRel σ₁ σ₂) (t : Tid) (x : VarG) :
    psoVal σ₁ t x = ppVal σ₂ t x :=
  (ppVal_eq_psoVal_of_forwardRel ⟨hB.1.symm, hB.2.1⟩ t x).symm

private theorem psoActStep_back_ppActStep [DecidableEq Tid] [DecidableEq VarG]
    {σ₁ σ₁' : PSOState Tid VarG Val} {σ₂' : PPState Tid VarG Val}
    {t : Tid} {a : Act VarG VarL Val}
    (hB : backwardRel σ₁' σ₂') (hact : PSOActStep σ₁ t a σ₁') :
    ∃ σ₂, PPActStep σ₂ t a σ₂' ∧ backwardRel σ₁ σ₂ := by
  cases hact with
  | @read x _ _ hv =>
    refine ⟨σ₂', PPActStep.read ?_, hB⟩
    exact hv.trans (psoVal_eq_ppVal_of_backwardRel hB t x)
  | fence hempty =>
    refine ⟨σ₂', PPActStep.fence ?_, hB⟩
    intro x
    have hmap := hB.2.1 t x
    rw [hempty x] at hmap
    exact List.map_eq_nil_iff.mp hmap.symm
  | @write x v =>
    have hmap : σ₁.wb t x ++ [v] = (σ₂'.wb t x).map Prod.fst := by
      have h := hB.2.1 t x
      simp only [updateBuf_self] at h
      exact h
    have hne : σ₂'.wb t x ≠ [] := by
      intro hempty
      rw [hempty] at hmap
      simp at hmap
    set w := (σ₂'.wb t x).dropLast
    have hw : σ₂'.wb t x = w ++ [(σ₂'.wb t x).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rcases hlast : (σ₂'.wb t x).getLast hne with ⟨v', q⟩
    rw [hlast] at hw
    have hv_eq : v' = v := by
      rw [hw, List.map_append, List.map_cons, List.map_nil] at hmap
      exact (List.cons.inj (List.append_inj_right' hmap rfl)).1.symm
    subst hv_eq
    have hw_map : σ₁.wb t x = w.map Prod.fst := by
      rw [hw, List.map_append, List.map_cons, List.map_nil] at hmap
      exact List.append_inj_left' hmap rfl
    let σ₂ : PPState Tid VarG Val := ⟨σ₂'.s, updateBuf σ₂'.wb t x w⟩
    have hp := hB.2.2.pairwise_lt t x
    rw [hw, List.map_append, List.map_cons, List.map_nil, List.pairwise_append] at hp
    have hfresh : fresh σ₂ t x q := by
      rw [fresh_iff]
      refine ⟨?_, ?_⟩
      · intro t' x' v'' hmem
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [σ₂, updateBuf_self] at hmem
          have hlt := hp.2.2 q (List.mem_map_of_mem hmem) q (List.mem_singleton_self q)
          exact lt_irrefl q hlt
        · simp only [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)] at hmem
          have ⟨ht, hx⟩ := hB.2.2.disjoint_ts t' x' t x v'' v' q hmem
            (by rw [hw]; exact List.mem_append_right _ (List.mem_singleton_self _))
          exact htx ⟨ht, hx⟩
      · intro v'' q' hmem
        simp only [σ₂, updateBuf_self] at hmem
        exact hp.2.2 q' (List.mem_map_of_mem hmem) q (List.mem_singleton_self q)
    have hstep2 : PPActStep (VarL := VarL) σ₂ t (.wr x v') σ₂' := by
      have hupd : ⟨σ₂.s, updateBuf σ₂.wb t x (σ₂.wb t x ++ [(v', q)])⟩ = σ₂' := by
        refine PPState.ext rfl (funext fun t' ↦ funext fun x' ↦ ?_)
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp [σ₂, hw]
        · simp [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)]
      rw [← hupd]
      exact PPActStep.write hfresh
    have hwf2 : PPBackwardWF σ₂ := by
      refine ⟨?_, ?_, ?_⟩
      · intro t' x'
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [σ₂, updateBuf_self]
          exact hp.1
        · simp only [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)]
          exact hB.2.2.pairwise_lt t' x'
      · intro t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
        have hmem1 : (v₁, q') ∈ σ₂'.wb t₁ x₁ := by
          by_cases htx : t₁ = t ∧ x₁ = x
          · rcases htx with ⟨rfl, rfl⟩
            simp only [σ₂, updateBuf_self] at h1
            rw [hw]; exact List.mem_append_left _ h1
          · simp only [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)] at h1
            exact h1
        have hmem2 : (v₂, q') ∈ σ₂'.wb t₂ x₂ := by
          by_cases htx : t₂ = t ∧ x₂ = x
          · rcases htx with ⟨rfl, rfl⟩
            simp only [σ₂, updateBuf_self] at h2
            rw [hw]; exact List.mem_append_left _ h2
          · simp only [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)] at h2
            exact h2
        exact hB.2.2.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' hmem1 hmem2
      · obtain ⟨b, hb⟩ := hB.2.2.bddBelow
        refine ⟨b, fun t' x' v'' q' hmem ↦ ?_⟩
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [σ₂, updateBuf_self] at hmem
          exact hb t' x' v'' q' (by rw [hw]; exact List.mem_append_left _ hmem)
        · simp only [σ₂, updateBuf_of_ne _ _ (not_and_or.mp htx)] at hmem
          exact hb t' x' v'' q' hmem
    refine ⟨σ₂, hstep2, hB.1, ?_, hwf2⟩
    intro t' x'
    by_cases htx : t' = t ∧ x' = x
    · rcases htx with ⟨rfl, rfl⟩
      simp [σ₂, hw_map]
    · have hne' := not_and_or.mp htx
      have h := hB.2.1 t' x'
      simp only [updateBuf_of_ne _ _ hne'] at h
      simp [σ₂, updateBuf_of_ne _ _ hne', h]

private theorem psoFlushStep_back_ppFlushStep [DecidableEq Tid] [DecidableEq VarG]
    {σ₁a σ₁b : PSOState Tid VarG Val} {σ₂b : PPState Tid VarG Val} {t : Tid}
    (hB : backwardRel σ₁b σ₂b) (hflush : PSOFlushStep σ₁a t σ₁b) :
    ∃ σ₂a, PPFlushStep σ₂a t σ₂b ∧ backwardRel σ₁a σ₂a := by
  cases hflush with
  | @flush x v w hwb_eq =>
    obtain ⟨b, hb⟩ := hB.2.2.bddBelow
    let σ₂a : PPState Tid VarG Val :=
      ⟨σ₁a.s, updateBuf σ₂b.wb t x ((v, b) :: σ₂b.wb t x)⟩
    have hnf : nextFlush σ₂a t x := by
      rw [nextFlush_iff]
      refine ⟨v, b, σ₂b.wb t x, by simp [σ₂a], ?_⟩
      intro t' x' v' q' hmem hne
      simp only [σ₂a, updateBuf_of_ne _ _ hne] at hmem
      exact hb t' x' v' q' hmem
    have hstep2 : PPFlushStep σ₂a t σ₂b := by
      have hupd : ⟨Function.update σ₂a.s x v, updateBuf σ₂a.wb t x (σ₂b.wb t x)⟩ = σ₂b := by
        refine PPState.ext hB.1 (funext fun t' ↦ funext fun x' ↦ ?_)
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp
        · simp [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx)]
      rw [← hupd]
      exact PPFlushStep.flush (q := b) (by simp [σ₂a]) hnf
    have hwf2 : PPBackwardWF σ₂a := by
      refine ⟨?_, ?_, ?_⟩
      · intro t' x'
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [σ₂a, updateBuf_self, List.map_cons, List.pairwise_cons]
          refine ⟨?_, hB.2.2.pairwise_lt t' x'⟩
          intro q' hq'
          obtain ⟨⟨v', q''⟩, hmem, hEq⟩ := List.mem_map.mp hq'
          simp only at hEq
          subst hEq
          exact hb t' x' v' q'' hmem
        · simp only [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx)]
          exact hB.2.2.pairwise_lt t' x'
      · intro t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
        by_cases htx1 : t₁ = t ∧ x₁ = x
        · rcases htx1 with ⟨rfl, rfl⟩
          simp only [σ₂a, updateBuf_self, List.mem_cons, Prod.mk.injEq] at h1
          by_cases htx2 : t₂ = t₁ ∧ x₂ = x₁
          · exact ⟨htx2.1.symm, htx2.2.symm⟩
          · simp only [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx2)] at h2
            rcases h1 with ⟨_, rfl⟩ | h1
            · exact absurd (hb t₂ x₂ v₂ q' h2) (lt_irrefl q')
            · exact hB.2.2.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
        · simp only [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx1)] at h1
          by_cases htx2 : t₂ = t ∧ x₂ = x
          · rcases htx2 with ⟨rfl, rfl⟩
            simp only [σ₂a, updateBuf_self, List.mem_cons, Prod.mk.injEq] at h2
            rcases h2 with ⟨_, rfl⟩ | h2
            · exact absurd (hb t₁ x₁ v₁ q' h1) (lt_irrefl q')
            · exact hB.2.2.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
          · simp only [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx2)] at h2
            exact hB.2.2.disjoint_ts t₁ x₁ t₂ x₂ v₁ v₂ q' h1 h2
      · refine ⟨b - 1, fun t' x' v' q' hmem ↦ ?_⟩
        by_cases htx : t' = t ∧ x' = x
        · rcases htx with ⟨rfl, rfl⟩
          simp only [σ₂a, updateBuf_self, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, rfl⟩ | hmem
          · linarith
          · linarith [hb t' x' v' q' hmem]
        · simp only [σ₂a, updateBuf_of_ne _ _ (not_and_or.mp htx)] at hmem
          linarith [hb t' x' v' q' hmem]
    refine ⟨σ₂a, hstep2, rfl, ?_, hwf2⟩
    intro t' x'
    by_cases htx : t' = t ∧ x' = x
    · rcases htx with ⟨rfl, rfl⟩
      have h := hB.2.1 t' x'
      simp only [updateBuf_self] at h
      simp [σ₂a, hwb_eq, h]
    · have hne' := not_and_or.mp htx
      have h := hB.2.1 t' x'
      simp only [updateBuf_of_ne _ _ hne'] at h
      simp [σ₂a, updateBuf_of_ne _ _ hne', h]

private theorem flPSO_back_flPP [DecidableEq Tid] [DecidableEq VarG]
    {σ₁ σ₁'' : PSOState Tid VarG Val} (hfl : flPSO σ₁ σ₁'') :
    ∀ σ₂'', backwardRel σ₁'' σ₂'' → ∃ σ₂, flPP σ₂ σ₂'' ∧ backwardRel σ₁ σ₂ := by
  rw [flPSO_iff] at hfl
  induction hfl with
  | refl =>
    intro σ₂'' hB
    exact ⟨σ₂'', flPP_refl σ₂'', hB⟩
  | @tail b c _ hstep ih =>
    intro σ₂c hBc
    obtain ⟨t, hflush⟩ := hstep
    obtain ⟨σ₂b, hstep2, hBb⟩ := psoFlushStep_back_ppFlushStep hBc hflush
    obtain ⟨σ₂a, hfl2, hBa⟩ := ih σ₂b hBb
    exact ⟨σ₂a, flPP_trans hfl2 (flPP_single hstep2), hBa⟩

/-- Helper assigning strictly increasing, globally distinct, positive rational timestamps
`k + 1 / (n + 2)` to a list of values starting at index `k`. -/
private def tagListAux (n k : ℕ) : List Val → List (Val × ℚ)
  | [] => []
  | v :: vs => (v, (k : ℚ) + 1 / ((n : ℚ) + 2)) :: tagListAux n (k + 1) vs

private theorem tagListAux_map_fst (n k : ℕ) (l : List Val) :
    (tagListAux n k l).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons v vs ih => simp [tagListAux, ih]

private theorem mem_tagListAux {n k : ℕ} {l : List Val} {v : Val} {q : ℚ}
    (h : (v, q) ∈ tagListAux n k l) :
    ∃ i : ℕ, k ≤ i ∧ q = (i : ℚ) + 1 / ((n : ℚ) + 2) := by
  induction l generalizing k with
  | nil => cases h
  | cons hd tl ih =>
    simp only [tagListAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | hmem
    · exact ⟨k, le_rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ih hmem
      exact ⟨i, Nat.le_of_succ_le hi, rfl⟩

private theorem tagListAux_ne_nil_of_mem {n k : ℕ} {l : List Val} {e : Val × ℚ}
    (h : e ∈ tagListAux n k l) : l ≠ [] := by
  cases l with
  | nil => cases h
  | cons _ _ => simp

private theorem tagListAux_pairwise_lt (n k : ℕ) (l : List Val) :
    ((tagListAux n k l).map Prod.snd).Pairwise (· < ·) := by
  induction l generalizing k with
  | nil => exact List.Pairwise.nil
  | cons v vs ih =>
    simp only [tagListAux, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (k + 1)⟩
    intro q' hq'
    obtain ⟨⟨v', q''⟩, hmem, hEq⟩ := List.mem_map.mp hq'
    simp only at hEq
    subst hEq
    obtain ⟨i, hi, rfl⟩ := mem_tagListAux hmem
    have hlt : (k : ℚ) < (i : ℚ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hi)
    linarith

private theorem tag_ts_inj {n₁ n₂ i₁ i₂ : ℕ}
    (h : (i₁ : ℚ) + 1 / ((n₁ : ℚ) + 2) = (i₂ : ℚ) + 1 / ((n₂ : ℚ) + 2)) :
    n₁ = n₂ ∧ i₁ = i₂ := by
  have h1pos : (0 : ℚ) < 1 / ((n₁ : ℚ) + 2) := by positivity
  have h2pos : (0 : ℚ) < 1 / ((n₂ : ℚ) + 2) := by positivity
  have h1lt : 1 / ((n₁ : ℚ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [show (0 : ℚ) ≤ n₁ from Nat.cast_nonneg n₁]
  have h2lt : 1 / ((n₂ : ℚ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [show (0 : ℚ) ≤ n₂ from Nat.cast_nonneg n₂]
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle : (i₁ : ℚ) + 1 ≤ (i₂ : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · rfl
    · have hle : (i₂ : ℚ) + 1 ≤ (i₁ : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  subst hi
  have hdiv : 1 / ((n₁ : ℚ) + 2) = 1 / ((n₂ : ℚ) + 2) := by linarith
  have hden : (n₁ : ℚ) + 2 = (n₂ : ℚ) + 2 := by
    have := congrArg Inv.inv hdiv
    simpa [one_div] using this
  have hn : (n₁ : ℚ) = (n₂ : ℚ) := by linarith
  exact ⟨Nat.cast_injective hn, rfl⟩

/-- `backwardRel` is a backward simulation from `tsPSO` to `tsPP` for countable `Tid` and `VarG`
(`main.tex:625-635, 861-891`). -/
theorem backwardRel_isBackwardSimulation [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    [Countable Tid] [Countable VarG] :
    IsBackwardSimulation (tsPSO Tid VarG VarL Val) (tsPP Tid VarG VarL Val) backwardRel where
  init_subset σ₀ hσ₀ σ₂ hB := by
    rw [tsPSO_init_eq, mem_psoInit_iff] at hσ₀
    rw [tsPP_init_eq, mem_ppInit_iff]
    refine ⟨fun x ↦ hB.1 ▸ hσ₀.1 x, fun t x ↦ ?_⟩
    have hmap := hB.2.1 t x
    rw [hσ₀.2 t x] at hmap
    exact List.map_eq_nil_iff.mp hmap.symm
  step_back t a σ₁ σ₁' σ₂' hB hT := by
    obtain ⟨σ₁'', hfl, hact⟩ := (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT
    obtain ⟨σ₂'', hact2, hB''⟩ := psoActStep_back_ppActStep hB hact
    obtain ⟨σ₂, hfl2, hB1⟩ := flPSO_back_flPP hfl σ₂'' hB''
    exact ⟨σ₂, (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mpr ⟨σ₂'', hfl2, hact2⟩, hB1⟩
  total σ₁ := by
    classical
    let _ : Encodable (Tid × VarG) := Encodable.ofCountable (Tid × VarG)
    let σ₂ : PPState Tid VarG Val :=
      ⟨σ₁.s, fun t x ↦ tagListAux (Encodable.encode (t, x)) 0 (σ₁.wb t x)⟩
    refine ⟨σ₂, rfl, fun t x ↦ (tagListAux_map_fst _ 0 _).symm, ?_, ?_, ?_⟩
    · intro t x
      exact tagListAux_pairwise_lt _ 0 _
    · intro t₁ x₁ t₂ x₂ v₁ v₂ q h1 h2
      obtain ⟨i₁, _, hq1⟩ := mem_tagListAux h1
      obtain ⟨i₂, _, hq2⟩ := mem_tagListAux h2
      have ⟨henc, _⟩ := tag_ts_inj (hq1.symm.trans hq2)
      exact Prod.mk.inj (Encodable.encode_injective henc)
    · refine ⟨0, fun t x v q hmem ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := mem_tagListAux hmem
      have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      have hpos : (0 : ℚ) < 1 / ((Encodable.encode (t, x) : ℚ) + 2) := by positivity
      linarith

/-- **Theorem `th:bsim`** (`main.tex:625-627`):
There exists a backward simulation from `TS_{PSO}` to `TS_{PP}`. -/
theorem exists_backwardSimulation_pso_pp [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    [Countable Tid] [Countable VarG] :
    ∃ B, IsBackwardSimulation (tsPSO Tid VarG VarL Val) (tsPP Tid VarG VarL Val) B :=
  ⟨backwardRel, backwardRel_isBackwardSimulation⟩

end BackwardSim

/-! ### Trace Equivalence (Corollary `cor:treq`) -/

section TraceEquivalence

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z}

/-- **Corollary `cor:treq`** (`main.tex:643-645`):
`TS_{PSO}` and `TS_{PP}` are trace equivalent (derived directly from Theorems `th:fsim` and
`th:bsim` via Lynch–Vaandrager soundness). -/
theorem traceEquiv_pso_pp [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    [Countable Tid] [Countable VarG] :
    TraceEquiv (tsPSO Tid VarG VarL Val) (tsPP Tid VarG VarL Val) := by
  rw [traceEquiv_iff]
  apply Set.Subset.antisymm
  · obtain ⟨B, hB⟩ := exists_backwardSimulation_pso_pp (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)
    exact traces_subset_of_backwardSimulation hB
  · obtain ⟨F, hF⟩ := exists_forwardSimulation_pp_pso (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)
    exact traces_subset_of_forwardSimulation hF

/-- Finite-support predicate on `PSOState`: only finitely many write buffers are nonempty. -/
private def PSOFiniteSupport (σ : PSOState Tid VarG Val) : Prop :=
  {p : Tid × VarG | σ.wb p.1 p.2 ≠ []}.Finite

private theorem psoFiniteSupport_of_init [Zero Val] {σ : PSOState Tid VarG Val} (h : σ ∈ PSOInit) :
    PSOFiniteSupport σ := by
  obtain ⟨_, hwb⟩ := mem_psoInit_iff.mp h
  have hempty : {p : Tid × VarG | σ.wb p.1 p.2 ≠ []} = ∅ := by
    ext ⟨t, x⟩; simp [hwb t x]
  rw [PSOFiniteSupport, hempty]; exact Set.finite_empty

private theorem psoFiniteSupport_of_flush [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PSOState Tid VarG Val} {t : Tid}
    (hf : PSOFiniteSupport σ) (hstep : PSOFlushStep σ t σ') :
    PSOFiniteSupport σ' := by
  cases hstep with
  | @flush x _ _ hwb =>
    refine hf.subset ?_
    rintro ⟨t', x'⟩ hne
    simp only [Set.mem_ofPred_eq] at hne ⊢
    by_cases htx : t' = t ∧ x' = x
    · rcases htx with ⟨rfl, rfl⟩; rw [hwb]; simp
    · rwa [updateBuf_of_ne _ _ (not_and_or.mp htx)] at hne

private theorem psoFiniteSupport_of_flPSO [DecidableEq Tid] [DecidableEq VarG]
    {σ σ' : PSOState Tid VarG Val} (hf : PSOFiniteSupport σ) (hfl : flPSO σ σ') :
    PSOFiniteSupport σ' := by
  rw [flPSO_iff] at hfl
  induction hfl with
  | refl => exact hf
  | tail _ hstep ih =>
    obtain ⟨_, hflush⟩ := hstep
    exact psoFiniteSupport_of_flush ih hflush

private theorem psoFiniteSupport_of_T [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ σ' : PSOState Tid VarG Val} {t : Tid} {a : Act VarG VarL Val}
    (hf : PSOFiniteSupport σ) (hT : (tsPSO Tid VarG VarL Val).T t a σ σ') :
    PSOFiniteSupport σ' := by
  obtain ⟨σ₁, hfl, hact⟩ := (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mp hT
  have hf1 := psoFiniteSupport_of_flPSO hf hfl
  cases hact with
  | read _ => exact hf1
  | fence _ => exact hf1
  | @write x _ =>
    refine (hf1.insert (t, x)).subset ?_
    rintro ⟨t', x'⟩ hne
    simp only [Set.mem_insert_iff, Prod.mk.injEq, Set.mem_ofPred_eq] at hne ⊢
    by_cases htx : t' = t ∧ x' = x
    · exact Or.inl htx
    · right; rwa [updateBuf_of_ne _ _ (not_and_or.mp htx)] at hne

private theorem exists_backwardRel_of_finiteSupport
    {σ₁ : PSOState Tid VarG Val} (hf : PSOFiniteSupport σ₁) :
    ∃ σ₂ : PPState Tid VarG Val, backwardRel σ₁ σ₂ := by
  classical
  let s : Finset (Tid × VarG) := hf.toFinset
  let e := s.equivFin
  let idx : Tid × VarG → ℕ := fun p ↦ if hp : p ∈ s then (e ⟨p, hp⟩).val else 0
  let σ₂ : PPState Tid VarG Val := ⟨σ₁.s, fun t x ↦ tagListAux (idx (t, x)) 0 (σ₁.wb t x)⟩
  refine ⟨σ₂, rfl, fun t x ↦ (tagListAux_map_fst _ 0 _).symm, ?_, ?_, ?_⟩
  · intro t x; exact tagListAux_pairwise_lt _ 0 _
  · intro t₁ x₁ t₂ x₂ v₁ v₂ q h1 h2
    obtain ⟨i₁, _, hq1⟩ := mem_tagListAux h1
    obtain ⟨i₂, _, hq2⟩ := mem_tagListAux h2
    have ⟨hidx, _⟩ := tag_ts_inj (hq1.symm.trans hq2)
    have hne1 : σ₁.wb t₁ x₁ ≠ [] := tagListAux_ne_nil_of_mem h1
    have hne2 : σ₁.wb t₂ x₂ ≠ [] := tagListAux_ne_nil_of_mem h2
    have hm1 : (t₁, x₁) ∈ s := hf.mem_toFinset.mpr hne1
    have hm2 : (t₂, x₂) ∈ s := hf.mem_toFinset.mpr hne2
    simp only [idx, dite_eq_left, hm1, hm2] at hidx
    have heq : (⟨(t₁, x₁), hm1⟩ : s) = ⟨(t₂, x₂), hm2⟩ := e.injective (Fin.ext hidx)
    exact Prod.mk.inj (Subtype.ext_iff.mp heq)
  · refine ⟨0, fun t x v q hmem ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_tagListAux hmem
    have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    have hpos : (0 : ℚ) < 1 / ((idx (t, x) : ℚ) + 2) := by positivity
    linarith

private theorem backward_mtr_raw [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ₀ σ₁ : PSOState Tid VarG Val} {μs : List (Tid × Act VarG VarL Val)}
    (hmtr : (tsPSO Tid VarG VarL Val).toLTS.MTr σ₀ μs σ₁) :
    ∀ σ₂, backwardRel σ₁ σ₂ →
      ∃ σ₀', (tsPP Tid VarG VarL Val).toLTS.MTr σ₀' μs σ₂ ∧ backwardRel σ₀ σ₀' := by
  induction hmtr with
  | refl =>
    intro σ₂ hB
    exact ⟨σ₂, .refl, hB⟩
  | @stepL s₁ μ s₂ μs' s₃ htr _ ih =>
    intro σ₃ hB3
    obtain ⟨σ₂, hmtr2, hB2⟩ := ih σ₃ hB3
    have hT := ((tsPSO Tid VarG VarL Val).T_iff μ.1 μ.2 s₁ s₂).mpr htr
    obtain ⟨s₁'', hfl, hact⟩ := (tsPSO_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
      (Val := Val)).mp hT
    obtain ⟨σ₂'', hact2, hB''⟩ := psoActStep_back_ppActStep hB2 hact
    obtain ⟨σ₁, hfl2, hB1⟩ := flPSO_back_flPP hfl σ₂'' hB''
    have hT2 : (tsPP Tid VarG VarL Val).T μ.1 μ.2 σ₁ σ₂ :=
      (tsPP_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr ⟨σ₂'', hfl2, hact2⟩
    exact ⟨σ₁, .stepL (((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 σ₁ σ₂).mp hT2) hmtr2, hB1⟩

/-- Thread-labeled multi-step simulation from architectural `tsPSO` to raw `tsPP` without
countability assumptions. -/
theorem pso_mtr_to_pp_mtr [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ₀ σ₁ : PSOState Tid VarG Val} {μs : List (Tid × Act VarG VarL Val)}
    (hσ₀ : σ₀ ∈ (tsPSO Tid VarG VarL Val).init)
    (hmtr : (tsPSO Tid VarG VarL Val).toLTS.MTr σ₀ μs σ₁) :
    ∃ τ₀ ∈ (tsPP Tid VarG VarL Val).init, ∃ τ₁,
      (tsPP Tid VarG VarL Val).toLTS.MTr τ₀ μs τ₁ := by
  rw [tsPSO_init_eq] at hσ₀
  have hf : PSOFiniteSupport σ₁ := by
    have aux : ∀ {s₁ s₂ : PSOState Tid VarG Val} {νs : List (Tid × Act VarG VarL Val)},
        (tsPSO Tid VarG VarL Val).toLTS.MTr s₁ νs s₂ →
        PSOFiniteSupport s₁ → PSOFiniteSupport s₂ := by
      intro s₁ s₂ νs hm
      induction hm with
      | refl => intro hf'; exact hf'
      | @stepL a μ b νs' c htr _ ih =>
        intro hf'
        exact ih (psoFiniteSupport_of_T hf' (((tsPSO Tid VarG VarL Val).T_iff μ.1 μ.2 a b).mpr htr))
    exact aux hmtr (psoFiniteSupport_of_init hσ₀)
  obtain ⟨σ₂, hB2⟩ := exists_backwardRel_of_finiteSupport hf
  obtain ⟨σ₀', hmtr', hB0⟩ := backward_mtr_raw hmtr σ₂ hB2
  refine ⟨σ₀', ?_, σ₂, hmtr'⟩
  rw [tsPP_init_eq, mem_ppInit_iff]
  rw [mem_psoInit_iff] at hσ₀
  refine ⟨fun x ↦ hB0.1 ▸ hσ₀.1 x, fun t x ↦ ?_⟩
  have hmap := hB0.2.1 t x
  rw [hσ₀.2 t x] at hmap
  exact List.map_eq_nil_iff.mp hmap.symm

/-- Thread-labeled multi-step simulation from raw `tsPP` to well-formed `tsPPWf`. -/
theorem pp_mtr_to_ppWf_mtr [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ₀ σ₁ : PPState Tid VarG Val} {μs : List (Tid × Act VarG VarL Val)}
    (hσ₀ : σ₀ ∈ (tsPP Tid VarG VarL Val).init)
    (hmtr : (tsPP Tid VarG VarL Val).toLTS.MTr σ₀ μs σ₁) :
    ∃ τ₀ ∈ (tsPPWf Tid VarG VarL Val).init, ∃ τ₁,
      (tsPPWf Tid VarG VarL Val).toLTS.MTr τ₀ μs τ₁ := by
  rw [tsPP_init_eq] at hσ₀
  have lift : ∀ {s₁ s₂ : PPState Tid VarG Val} {νs : List (Tid × Act VarG VarL Val)},
      (tsPP Tid VarG VarL Val).toLTS.MTr s₁ νs s₂ →
      (hwf : PPWellFormed s₁) →
      ∃ hwf₂ : PPWellFormed s₂,
        (tsPPWf Tid VarG VarL Val).toLTS.MTr ⟨s₁, hwf⟩ νs ⟨s₂, hwf₂⟩ := by
    intro s₁ s₂ νs hm
    induction hm with
    | refl => intro hwf; exact ⟨hwf, .refl⟩
    | @stepL a μ b νs' c htr _ ih =>
      intro hwf
      have hT := ((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 a b).mpr htr
      have hwfb := ppWellFormed_of_T hwf hT
      obtain ⟨hwfc, hmtr'⟩ := ih hwfb
      have hTwf : (tsPPWf Tid VarG VarL Val).T μ.1 μ.2 ⟨a, hwf⟩ ⟨b, hwfb⟩ :=
        (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mpr hT
      exact ⟨hwfc, .stepL (((tsPPWf Tid VarG VarL Val).T_iff μ.1 μ.2 ⟨a, hwf⟩ ⟨b, hwfb⟩).mp hTwf)
        hmtr'⟩
  have hwf₀ := ppWellFormed_of_ppInit hσ₀
  obtain ⟨hwf, hmtr'⟩ := lift hmtr hwf₀
  exact ⟨⟨σ₀, hwf₀⟩, (tsPPWf_init_iff (Tid := Tid) (VarG := VarG) (VarL := VarL)
    (Val := Val)).mpr hσ₀, ⟨σ₁, hwf⟩, hmtr'⟩

/-- Thread-labeled multi-step simulation from architectural `tsPSO` to well-formed `tsPPWf`. -/
theorem pso_mtr_to_ppWf_mtr [DecidableEq Tid] [DecidableEq VarG] [Zero Val]
    {σ₀ σ₁ : PSOState Tid VarG Val} {μs : List (Tid × Act VarG VarL Val)}
    (hσ₀ : σ₀ ∈ (tsPSO Tid VarG VarL Val).init)
    (hmtr : (tsPSO Tid VarG VarL Val).toLTS.MTr σ₀ μs σ₁) :
    ∃ τ₀ ∈ (tsPPWf Tid VarG VarL Val).init, ∃ τ₁,
      (tsPPWf Tid VarG VarL Val).toLTS.MTr τ₀ μs τ₁ := by
  obtain ⟨σ₀', hσ₀', σ₁', hmtr'⟩ := pso_mtr_to_pp_mtr hσ₀ hmtr
  exact pp_mtr_to_ppWf_mtr hσ₀' hmtr'

/-- Unrestricted Corollary `cor:treq`: `TS_{PSO}` and `TS_{PP}` are trace equivalent for arbitrary
types `Tid`, `VarG`, `VarL`, `Val` without countability assumptions. -/
theorem traceEquiv_pso_pp_unrestricted [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TraceEquiv (tsPSO Tid VarG VarL Val) (tsPP Tid VarG VarL Val) := by
  rw [traceEquiv_iff]
  apply Set.Subset.antisymm
  · intro α hα
    obtain ⟨σ₀, hσ₀, σ₁, hexec⟩ := ((tsPSO Tid VarG VarL Val).mem_traces_iff α).mp hα
    obtain ⟨μs, rfl, hmtr⟩ := ((tsPSO Tid VarG VarL Val).exec_iff σ₀ α σ₁).mp hexec
    obtain ⟨τ₀, hτ₀, τ₁, hmtr'⟩ := pso_mtr_to_pp_mtr hσ₀ hmtr
    exact ((tsPP Tid VarG VarL Val).mem_traces_iff (μs.map Prod.snd)).mpr
      ⟨τ₀, hτ₀, τ₁, ((tsPP Tid VarG VarL Val).exec_iff τ₀ (μs.map Prod.snd) τ₁).mpr
        ⟨μs, rfl, hmtr'⟩⟩
  · exact traces_subset_of_forwardSimulation forwardRel_isForwardSimulation

/-- Trace equivalence between raw `tsPP` and well-formed `tsPPWf`. -/
theorem traceEquiv_pp_ppWf [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TraceEquiv (tsPP Tid VarG VarL Val) (tsPPWf Tid VarG VarL Val) := by
  rw [traceEquiv_iff]
  apply Set.Subset.antisymm
  · intro α hα
    obtain ⟨σ₀, hσ₀, σ, hexec⟩ := ((tsPP Tid VarG VarL Val).mem_traces_iff α).mp hα
    obtain ⟨μs, rfl, hmtr⟩ := ((tsPP Tid VarG VarL Val).exec_iff σ₀ α σ).mp hexec
    obtain ⟨τ₀, hτ₀, τ₁, hmtr'⟩ := pp_mtr_to_ppWf_mtr hσ₀ hmtr
    exact ((tsPPWf Tid VarG VarL Val).mem_traces_iff (μs.map Prod.snd)).mpr
      ⟨τ₀, hτ₀, τ₁, ((tsPPWf Tid VarG VarL Val).exec_iff τ₀ (μs.map Prod.snd) τ₁).mpr
        ⟨μs, rfl, hmtr'⟩⟩
  · intro α hα
    obtain ⟨σ₀, hσ₀, σ, hexec⟩ := ((tsPPWf Tid VarG VarL Val).mem_traces_iff α).mp hα
    obtain ⟨μs, rfl, hmtr⟩ := ((tsPPWf Tid VarG VarL Val).exec_iff σ₀ α σ).mp hexec
    have drop : ∀ {s₁ s₂ : PPWfState Tid VarG Val} {νs : List (Tid × Act VarG VarL Val)},
        (tsPPWf Tid VarG VarL Val).toLTS.MTr s₁ νs s₂ →
        (tsPP Tid VarG VarL Val).toLTS.MTr s₁.val νs s₂.val := by
      intro s₁ s₂ νs hm
      induction hm with
      | refl => exact .refl
      | @stepL a μ b νs' c htr _ ih =>
        have hTwf := ((tsPPWf Tid VarG VarL Val).T_iff μ.1 μ.2 a b).mpr htr
        have hT := (tsPPWf_T_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hTwf
        exact .stepL (((tsPP Tid VarG VarL Val).T_iff μ.1 μ.2 a.val b.val).mp hT) ih
    have hσ₀' : σ₀.val ∈ (tsPP Tid VarG VarL Val).init := by
      rw [tsPP_init_eq]
      exact (tsPPWf_init_iff (Tid := Tid) (VarG := VarG) (VarL := VarL) (Val := Val)).mp hσ₀
    exact ((tsPP Tid VarG VarL Val).mem_traces_iff (μs.map Prod.snd)).mpr
      ⟨σ₀.val, hσ₀', σ.val, ((tsPP Tid VarG VarL Val).exec_iff σ₀.val (μs.map Prod.snd) σ.val).mpr
        ⟨μs, rfl, drop hmtr⟩⟩

/-- Trace equivalence between architectural `tsPSO` and well-formed `tsPPWf`. -/
theorem traceEquiv_pso_ppWf [DecidableEq Tid] [DecidableEq VarG] [Zero Val] :
    TraceEquiv (tsPSO Tid VarG VarL Val) (tsPPWf Tid VarG VarL Val) := by
  rw [traceEquiv_iff]
  exact ((traceEquiv_iff _ _).mp traceEquiv_pso_pp_unrestricted).trans
    ((traceEquiv_iff _ _).mp traceEquiv_pp_ppWf)

end TraceEquivalence

/-! ### Formalization Notes Counterexamples (Section 4) -/

section FormalizationNoteCounterexamples

/-- Transition system `tsPP` with the literal `main.tex:586` initial-state set omitting
`s(x) = 0`. -/
def tsPPLiteralInit (Tid : Type u) (VarG : Type v) (VarL : Type w) (Val : Type z)
    [DecidableEq Tid] [DecidableEq VarG] :
    TransitionSystem Tid (Act VarG VarL Val) (PPState Tid VarG Val) where
  Tr σ μ σ' := Relation.Comp flPP (fun τ τ' ↦ PPActStep τ μ.1 μ.2 τ') σ σ'
  init := {σ | ∀ t x, σ.wb t x = []}

/-- **Formalization Note 1 witness (`main.tex:586`)**:
If `I_{PP}` omits the §2.1 standing condition `∀ x, s(x) = 0`, then `TS_{PP}` admits the trace
`[rd(0, 0, 1)]` which is not a trace of `TS_{PSO}`, refuting trace equivalence and forward
simulation into `TS_{PSO}`. -/
theorem not_traceEquiv_literal_ppInit :
    ¬ TraceEquiv (tsPPLiteralInit (Fin 2) (Fin 2) (Fin 2) ℤ)
        (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) := by
  intro heq
  rw [traceEquiv_iff] at heq
  have hmem_pp : [Act.rd (0 : Fin 2) (0 : Fin 2) (1 : ℤ)] ∈
      (tsPPLiteralInit (Fin 2) (Fin 2) (Fin 2) ℤ).traces := by
    let σ₀ : PPState (Fin 2) (Fin 2) ℤ := ⟨fun _ ↦ 1, fun _ _ ↦ []⟩
    refine ((tsPPLiteralInit (Fin 2) (Fin 2) (Fin 2) ℤ).mem_traces_iff _).mpr
      ⟨σ₀, fun _ _ ↦ rfl, σ₀,
        ((tsPPLiteralInit (Fin 2) (Fin 2) (Fin 2) ℤ).exec_iff σ₀ _ σ₀).mpr
          ⟨[(0, .rd 0 0 1)], rfl, Cslib.LTS.MTr.single _ ?_⟩⟩
    exact ⟨σ₀, flPP_refl σ₀, PPActStep.read (by rw [ppVal_of_nil rfl])⟩
  rw [heq] at hmem_pp
  obtain ⟨σ₀, hσ₀, σ₁, hexec⟩ :=
    ((tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).mem_traces_iff _).mp hmem_pp
  obtain ⟨μs, hmap, hmtr⟩ :=
    ((tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).exec_iff σ₀ _ σ₁).mp hexec
  rw [tsPSO_init_eq, mem_psoInit_iff] at hσ₀
  cases μs with
  | nil => simp at hmap
  | cons μ μs' =>
    cases μs' with
    | cons _ _ => simp at hmap
    | nil =>
      rcases μ with ⟨t, a'⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      subst hmap
      have htr := (Cslib.LTS.MTr.singleton_iff _ _ _ _).mp hmtr
      have hT := ((tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T_iff t (.rd 0 0 1) σ₀ σ₁).mpr htr
      obtain ⟨σm, hfl, hact⟩ := (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2)
        (VarL := Fin 2) (Val := ℤ)).mp hT
      have hσm : σm = σ₀ := by
        clear hact
        rw [flPSO_iff] at hfl
        induction hfl with
        | refl => rfl
        | @tail b c _ hstep ih =>
          subst ih
          obtain ⟨t', hflush⟩ := hstep
          cases hflush with
          | @flush x _ _ hwb =>
            rw [hσ₀.2 t' x] at hwb
            cases hwb
      subst hσm
      cases hact with
      | read hv =>
        rw [psoVal_of_nil (hσ₀.2 t 0), hσ₀.1 0] at hv
        omega

/-- **Formalization Note 2 witness (`main.tex:631`)**:
The literal unguarded relation `B(σ₁, σ₂) ↔ σ₁.s = σ₂.s ∧ ∀ t x, σ₁.wb t x = (σ₂.wb t x).map fst`
is not a backward simulation from `TS_{PSO}` to `TS_{PP}` on all of `Σ_{PP}`, because unreachable
states with decreasing timestamps cannot reverse a `PSO-Write` step. -/
theorem not_backwardSimulation_literal_B :
    ¬ IsBackwardSimulation (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ) (tsPP (Fin 2) (Fin 2) (Fin 2) ℤ)
        (fun σ₁ σ₂ ↦ σ₁.s = σ₂.s ∧ ∀ t x, σ₁.wb t x = (σ₂.wb t x).map Prod.fst) := by
  intro hB
  let σ₁ : PSOState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf (fun _ _ ↦ []) 0 0 [0]⟩
  let σ₁' : PSOState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf σ₁.wb 0 0 (σ₁.wb 0 0 ++ [0])⟩
  let σ₂' : PPState (Fin 2) (Fin 2) ℤ :=
    ⟨fun _ ↦ 0, updateBuf (fun _ _ ↦ []) 0 0 [(0, 5), (0, 3)]⟩
  have hrel : σ₁'.s = σ₂'.s ∧ ∀ t x, σ₁'.wb t x = (σ₂'.wb t x).map Prod.fst := by
    refine ⟨rfl, fun t x ↦ ?_⟩
    by_cases htx : t = 0 ∧ x = 0
    · rcases htx with ⟨rfl, rfl⟩
      simp [σ₁, σ₁', σ₂']
    · have hne := not_and_or.mp htx
      simp [σ₁, σ₁', σ₂', updateBuf_of_ne _ _ hne]
  have hT : (tsPSO (Fin 2) (Fin 2) (Fin 2) ℤ).T 0 (.wr 0 0) σ₁ σ₁' :=
    (tsPSO_T_iff (Tid := Fin 2) (VarG := Fin 2) (VarL := Fin 2) (Val := ℤ)).mpr
      ⟨σ₁, flPSO_refl σ₁, PSOActStep.write⟩
  obtain ⟨σ₂, hT2, _⟩ := hB.step_back 0 (.wr 0 0) σ₁ σ₁' σ₂' hrel hT
  obtain ⟨σ₂m, _, hact2⟩ := (tsPP_T_iff (Tid := Fin 2) (VarG := Fin 2)
    (VarL := Fin 2) (Val := ℤ)).mp hT2
  generalize hs₂ : σ₂' = s₂ at hact2
  cases hact2 with
  | write hfresh =>
    rename_i q
    have hwb0 : σ₂m.wb 0 0 ++ [(0, q)] = [(0, 5), (0, 3)] := by
      have h := congrFun (congrFun (congrArg PPState.wb hs₂) 0) 0
      simpa [σ₂', updateBuf_self] using h.symm
    have hlen : (σ₂m.wb 0 0).length = 1 := by
      simpa using congrArg List.length hwb0
    cases hbuf : σ₂m.wb 0 0 with
    | nil => simp [hbuf] at hlen
    | cons e rest =>
      cases rest with
      | cons _ _ => simp [hbuf] at hlen
      | nil =>
        rw [hbuf] at hwb0
        simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hwb0
        rcases hwb0 with ⟨he, hq⟩
        have hq3 : q = 3 := (Prod.mk.inj hq).2
        have hmem5 : (0, (5 : ℚ)) ∈ σ₂m.wb 0 0 := by rw [hbuf, he]; simp
        have hlt : (5 : ℚ) < q := (fresh_iff.mp hfresh).2 0 5 hmem5
        rw [hq3] at hlt
        norm_num at hlt

end FormalizationNoteCounterexamples

end Papers.arxiv_2301_07967
