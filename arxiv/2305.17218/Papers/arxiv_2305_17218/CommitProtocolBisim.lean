module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.CommitProtocol
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Backward Step Inversion and Weak Barbed Bisimulation Correctness

This module completes the generic commit-protocol bisimulation proof from `CommitProtocol.lean`
by proving backward step simulation (`ready_sim_bwd`, `proto_step`) via `RhoProc.rhoStep_scopeStep`
and assembling the bridging weak barbed bisimulation theorem
`ProtocolSpec.weakBarbedBisimilar_compile` and compilation correctness equivalence
`ProtocolSpec.correctness` (used for both Theorem 1 and Theorem 2 of `arXiv:2305.17218`).

## Main results

- `ProtocolSpec.ready_sim_fwd`: forward step simulation from `Ready` states.
- `ProtocolSpec.ready_sim_bwd`: backward step inversion from `Ready` states.
- `ProtocolSpec.proto_step`: backward step preservation across intermediate protocol phases.
- `ProtocolSpec.weakBarbedBisimilar_compile`: `S ≈̇ compileState S` for every source state `S`.
- `ProtocolSpec.correctness`: `S₁ ≈̇ S₂ ↔ compileState S₁ ≈̇ compileState S₂`.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w b

namespace ProtocolSpec

variable {Chan : Type u} {Z : Type v} {State : Type w} {Barb : Type b}
variable [DecidableEq Chan] [DecidableEq Z] [DecidableEq State]
variable (spec : ProtocolSpec Chan Z State Barb)

theorem ready_sim_fwd {S : State} {P : RhoProc Chan Z State} {S' : State}
    (hR : spec.Ready S P) (hstep : spec.srcSys.Step S S') :
    spec.targetSys.WeakStep P (spec.compileState S') := by
  obtain ⟨act, hact_mem, htar⟩ := (spec.step_iff_exists_action S S').mp hstep
  subst htar
  have hspec := spec.action_spec S act hact_mem
  rcases hspec with ⟨_, huse_nil, hiteSends_ns, hiteElse_no, _, hfin_ns, rem, hcfgS, hcfgT⟩
  have hrem_ns : ∀ e ∈ rem, e.1 ∈ spec.nonSyncChans := fun e he ↦
    spec.config_mem_nonSync S e (by rw [hcfgS]; simp [he])
  have htoEval : ∃ P₁, spec.targetSys.WeakStep P P₁ ∧
      RhoProc.NoDeepOtherNew spec.callFree spec.sync P₁ ∧
      RhoProc.scopeView spec.callFree spec.sync P₁ =
        (Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S}, 0) := by
    rcases hR.2 with hcall | heval
    · let P1 := RhoProc.par (spec.compileConfig S) (spec.compileDefs S)
      have hcong0 := spec.cong_of_scopeView_eq hR.1 (spec.noDeepOtherNew_compileState S)
        (by rw [hcall, spec.scopeView_compileState])
      have hunf : RhoProc.RhoStep spec.compileDefs spec.callFree P P1 :=
        .struct hcong0
          (.struct (.par_comm _ _) (.par (.callUnfold S)) (.par_comm _ _))
          (.refl P1)
      refine ⟨P1, BarbedSystem.weakStep_single hunf,
        ⟨(spec.noOtherNew_parOfMultiset_sends _).toNoDeepOtherNew,
          (spec.noOtherNew_defs S).toNoDeepOtherNew⟩, ?_⟩
      simp [P1, spec.scopeView_compileConfig]
    · exact ⟨P, spec.targetSys.weakStep_refl P, hR.1, heval⟩
  obtain ⟨P₁, hreach1, hno₁, hview₁⟩ := htoEval
  set preMset : Multiset (Chan × Z) :=
    ((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
    ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem
  let P₁' := RhoProc.par
    (RhoProc.par (Protocol.groundParSends act.guard) (spec.compileDefs S))
    (RhoProc.parOfMultiset (Protocol.sendsMset preMset))
  have hnoP₁' : RhoProc.NoDeepOtherNew spec.callFree spec.sync P₁' :=
    ⟨⟨(Protocol.noOtherNew_groundParSends spec.sync act.guard).toNoDeepOtherNew,
      (spec.noOtherNew_defs S).toNoDeepOtherNew⟩,
      (spec.noOtherNew_parOfMultiset_sends preMset).toNoDeepOtherNew⟩
  have hviewP₁' : RhoProc.scopeView spec.callFree spec.sync P₁' =
      RhoProc.scopeView spec.callFree spec.sync P₁ := by
    rw [hview₁, hcfgS]
    simp only [P₁', RhoProc.scopeView_par, Protocol.scopeView_groundParSends,
      spec.scopeView_parOfMultiset_sends, spec.scopeView_compileDefs, add_zero]
    simp only [preMset, Protocol.sendsMset_add]
    refine Prod.ext ?_ rfl
    ac_rfl
  have hcong₁ := spec.cong_of_scopeView_eq hno₁ hnoP₁' hviewP₁'.symm
  have hbranchMem :
      Protocol.compileBranch spec.kbReg spec.workReg spec.sync act ∈
        (spec.actions S).map (Protocol.compileBranch spec.kbReg spec.workReg spec.sync) :=
    List.mem_map.mpr ⟨act, hact_mem, rfl⟩
  have hmatch : RhoProc.MatchGuard (ProcId := State)
      (act.guard.map fun e ↦ (e.1, some (.ground e.2)))
      (act.guard.map fun e ↦ (e.1, .ground e.2)) [] := by
    have hmap : (act.guard.map fun e ↦ (e.1, some (RhoProc.ground (ProcId := State) e.2))) =
        (act.guard.map fun e ↦ (e.1, RhoProc.ground (ProcId := State) e.2)).map
          fun (e : Chan × RhoProc Chan Z State) ↦ (e.1, some e.2) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact RhoProc.MatchGuard.exact_list
  have hcomm : RhoProc.RhoStep spec.compileDefs spec.callFree
      (.par (Protocol.groundParSends act.guard) (spec.compileDefs S))
      (Protocol.actionBody spec.kbReg spec.workReg spec.sync act) := by
    have hst := RhoProc.RhoStep.comm (defs := spec.compileDefs) (callFree := spec.callFree)
      hbranchMem hmatch
    simpa [spec.compileDefs_eq_choice, Protocol.groundParSends_eq_parSends,
      RhoProc.substAt_nil] using hst
  let Q := RhoProc.par
    (Protocol.actionBody spec.kbReg spec.workReg spec.sync act)
    (RhoProc.parOfMultiset (Protocol.sendsMset preMset))
  have hstep2 : RhoProc.RhoStep spec.compileDefs spec.callFree P₁ Q :=
    .struct hcong₁ (.par hcomm) (.refl Q)
  have hnoBody : RhoProc.NoOtherNew spec.sync
      (Protocol.actionBody spec.kbReg spec.workReg spec.sync act) := by
    cases hite : act.useIte with
    | true =>
        rw [Protocol.actionBody_true _ _ _ _ hite]
        exact ⟨⟨Protocol.noOtherNew_groundParSends spec.sync act.iteSends,
          Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act⟩, hiteElse_no⟩
    | false =>
        rw [Protocol.actionBody_false _ _ _ _ hite]
        exact Protocol.noOtherNew_afterIteBody spec.kbReg spec.workReg spec.sync act
  have hnoQ : RhoProc.NoDeepOtherNew spec.callFree spec.sync Q :=
    ⟨hnoBody.toNoDeepOtherNew, (spec.noOtherNew_parOfMultiset_sends preMset).toNoDeepOtherNew⟩
  cases hite : act.useIte with
  | true =>
      have hprotoQ : spec.Proto act.target Q := by
        refine Proto.itePhase act rem hnoQ rfl hite hiteSends_ns hiteElse_no hfin_ns hrem_ns
          hcfgT ?_
        simp only [Q, Protocol.actionBody_true _ _ _ _ hite, RhoProc.scopeView_par,
          RhoProc.scopeView_ite, spec.scopeView_parOfMultiset_sends, add_zero, preMset]
        exact Prod.ext (add_comm _ _) rfl
      exact spec.targetSys.weakStep_trans
        (spec.targetSys.weakStep_trans hreach1 (BarbedSystem.weakStep_single hstep2))
        (spec.proto_reach hprotoQ)
  | false =>
      have hiteNil : act.iteSends = [] := huse_nil hite
      cases hreads : act.kbReads with
      | nil =>
          cases hdels : act.kbDels with
          | nil =>
              have hviewQ : RhoProc.scopeView spec.callFree spec.sync Q =
                  RhoProc.scopeView spec.callFree spec.sync (spec.compileState act.target) := by
                rw [spec.scopeView_compileState, hcfgT, hiteNil, hreads]
                simp only [Q, Protocol.actionBody_false _ _ _ _ hite,
                  Protocol.afterIteBody_nil _ _ _ _ hreads, hdels, Protocol.delAndFinish_nil,
                  RhoProc.scopeView_par, RhoProc.scopeView_call, Protocol.scopeView_groundParSends,
                  spec.scopeView_parOfMultiset_sends, add_zero]
                simp only [preMset, hreads, hdels, List.map_nil, Multiset.coe_nil, zero_add,
                  Protocol.sendsMset_add]
                refine Prod.ext ?_ rfl
                ac_rfl
              exact spec.targetSys.weakStep_trans hreach1
                (BarbedSystem.weakStep_single
                  (.struct (.refl P₁) hstep2
                    (spec.cong_of_scopeView_eq hnoQ (spec.noDeepOtherNew_compileState act.target)
                      hviewQ)))
          | cons d ds =>
              have hprotoQ : spec.Proto act.target Q := by
                refine Proto.delPhase (d :: ds) (List.cons_ne_nil d ds) act.finalSends rem hnoQ
                  hfin_ns hrem_ns ?_ ?_
                · rw [hcfgT, hiteNil, hreads]; simp
                · simp only [Q, Protocol.actionBody_false _ _ _ _ hite,
                    Protocol.afterIteBody_nil _ _ _ _ hreads, hdels,
                    Protocol.scopeView_delAndFinish_cons, RhoProc.scopeView_par,
                    spec.scopeView_parOfMultiset_sends, add_zero]
                  simp only [preMset, hreads, hdels, List.map_nil, Multiset.coe_nil, zero_add]
                  exact Prod.ext (add_comm _ _) rfl
              exact spec.targetSys.weakStep_trans
                (spec.targetSys.weakStep_trans hreach1 (BarbedSystem.weakStep_single hstep2))
                (spec.proto_reach hprotoQ)
      | cons r rs =>
          have hn : 0 < (r :: rs).length := Nat.succ_pos _
          have hprotoQ : spec.Proto act.target Q := by
            refine Proto.readPhase (r :: rs).length hn (r :: rs : Multiset _) 0 0 act.kbDels
              act.finalSends rem hnoQ (by simp) hfin_ns hrem_ns ?_ ?_
            · rw [hcfgT, hiteNil, hreads]
              simp only [Multiset.coe_nil, zero_add, Multiset.map_zero, add_zero, Multiset.map_coe]
            · simp only [Q, Protocol.actionBody_false _ _ _ _ hite,
                Protocol.afterIteBody_cons _ _ _ _ r rs hreads, RhoProc.scopeView_par,
                spec.scopeView_new_readInit, spec.scopeView_parOfMultiset_sends, zero_add, add_zero]
              simp only [preMset, hreads, Multiset.map_zero, Multiset.map_coe, add_zero]
          exact spec.targetSys.weakStep_trans
            (spec.targetSys.weakStep_trans hreach1 (BarbedSystem.weakStep_single hstep2))
            (spec.proto_reach hprotoQ)

theorem ready_sim_bwd {S : State} {P P' : RhoProc Chan Z State}
    (hR : spec.Ready S P) (hstep : spec.targetSys.Step P P') :
    spec.Ready S P' ∨ ∃ S', spec.srcSys.Step S S' ∧ (spec.Ready S' P' ∨ spec.Proto S' P') := by
  have hno' := RhoProc.noDeepOtherNew_of_step spec.closedDefs spec.noOtherNew_defs hR.1 hstep
  have hsc := RhoProc.rhoStep_scopeStep spec.closedDefs spec.noOtherNew_defs hR.1 hstep
  generalize hv : RhoProc.scopeView spec.callFree spec.sync P = v at hsc
  generalize hv' : RhoProc.scopeView spec.callFree spec.sync P' = v' at hsc
  rcases hR.2 with hcall | heval
  · rw [hcall] at hv
    cases hsc with
    | inScope =>
        rename_i B F_used M_rem F_rem S_rem _ _ _ _ _
        have hS := congrArg Prod.snd hv
        simp at hS
    | free hb =>
        rename_i lhs rhs F_rem S_rem
        have hF : lhs + F_rem = Protocol.sendsMset (spec.configMset S) + {.call S} :=
          (congrArg Prod.fst hv).symm
        have hS0 : S_rem = 0 := (congrArg Prod.snd hv).symm
        subst hS0
        cases hb with
        | comm =>
            rename_i branches _ _ _ _ _ _
            have hmem : RhoProc.choice branches ∈
                Protocol.sendsMset (spec.configMset S) + {.call S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | iteTrue =>
            rename_i q
            have hmem : RhoProc.ite true rhs q ∈
                Protocol.sendsMset (spec.configMset S) + {RhoProc.call S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | iteFalse p =>
            have hmem : RhoProc.ite false p rhs ∈
                Protocol.sendsMset (spec.configMset S) + {RhoProc.call S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | dropQuote =>
            have hmem : RhoProc.drop rhs ∈
                Protocol.sendsMset (spec.configMset S) + {RhoProc.call S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | callUnfold id =>
            have hmem : RhoProc.call id ∈
                Protocol.sendsMset (spec.configMset S) + {.call S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              RhoProc.call.injEq] at hmem
            rcases hmem with ⟨_, _, h⟩ | rfl
            · cases h
            · have hFrem : F_rem = Protocol.sendsMset (spec.configMset id) := by
                have h1 : {RhoProc.call id} + F_rem =
                    {RhoProc.call id} + Protocol.sendsMset (spec.configMset id) := by
                  rw [hF, add_comm]
                exact add_left_cancel h1
              left
              refine ⟨hno', Or.inr ?_⟩
              rw [hv']
              simp only [hFrem, spec.scopeView_compileDefs, add_zero]
              exact Prod.ext (add_comm _ _) rfl
  · rw [heval] at hv
    cases hsc with
    | inScope =>
        have hS := congrArg Prod.snd hv
        simp at hS
    | free hb =>
        rename_i lhs rhs F_rem S_rem
        have hF : lhs + F_rem = Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} :=
          (congrArg Prod.fst hv).symm
        have hS0 : S_rem = 0 := (congrArg Prod.snd hv).symm
        subst hS0
        cases hb with
        | iteTrue =>
            rename_i q
            have hmem : RhoProc.ite true rhs q ∈
                Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              spec.compileDefs_eq_choice] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | iteFalse p =>
            have hmem : RhoProc.ite false p rhs ∈
                Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              spec.compileDefs_eq_choice] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | callUnfold id =>
            have hmem : RhoProc.call id ∈
                Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              spec.compileDefs_eq_choice] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | dropQuote =>
            have hmem : RhoProc.drop rhs ∈
                Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              spec.compileDefs_eq_choice] at hmem
            rcases hmem with ⟨_, _, h⟩ | h <;> cases h
        | comm hmem hm =>
            rename_i branches g body sends env
            have hch : RhoProc.choice branches ∈
                Protocol.sendsMset (spec.configMset S) + {spec.compileDefs S} := by
              rw [← hF]; simp
            simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
              spec.compileDefs_eq_choice, RhoProc.choice.injEq] at hch
            rcases hch with ⟨_, _, h⟩ | rfl
            · cases h
            · rcases List.mem_map.mp hmem with ⟨act, hact_mem, hbr⟩
              simp only [Protocol.compileBranch_eq, Prod.mk.injEq] at hbr
              rcases hbr with ⟨rfl, rfl⟩
              have hmap :
                  (act.guard.map fun e ↦
                    (e.1, some (RhoProc.ground (Chan := Chan) (ProcId := State) e.2))) =
                  (act.guard.map fun e ↦
                    (e.1, RhoProc.ground (Chan := Chan) (ProcId := State) e.2)).map
                    fun e ↦ (e.1, some e.2) := by
                simp [List.map_map, Function.comp_def]
              rw [hmap] at hm
              obtain ⟨rfl, rfl⟩ := RhoProc.MatchGuard.exact_list_inv hm
              have hspec := spec.action_spec S act hact_mem
              rcases hspec with ⟨_, huse_nil, hiteSends_ns, hiteElse_no, _, hfin_ns, rem, hcfgS,
                hcfgT⟩
              have hrem_ns : ∀ e ∈ rem, e.1 ∈ spec.nonSyncChans := fun e he ↦
                spec.config_mem_nonSync S e (by rw [hcfgS]; simp [he])
              have hFrem : F_rem = Protocol.sendsMset
                  (((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
                   ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem) := by
                have hguard_eq :
                    ((List.map (fun e ↦ RhoProc.send e.1 e.2)
                      (act.guard.map fun e ↦ (e.1, RhoProc.ground e.2)) :
                      List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) =
                    Protocol.sendsMset (act.guard : Multiset _) := by
                  simp only [Protocol.sendsMset_coe, List.map_map, Function.comp_def]
                rw [hguard_eq, hcfgS] at hF
                have h1 :
                    (Protocol.sendsMset (act.guard : Multiset _) + {spec.compileDefs S}) + F_rem =
                    (Protocol.sendsMset (act.guard : Multiset _) + {spec.compileDefs S}) +
                    Protocol.sendsMset
                      (((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
                       ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem) := by
                  simp only [spec.compileDefs_eq_choice] at hF ⊢
                  rw [hF]
                  simp only [Protocol.sendsMset_add]
                  ac_rfl
                exact add_left_cancel h1
              have hsrc : spec.srcSys.Step S act.target :=
                (spec.step_iff_exists_action S act.target).mpr ⟨act, hact_mem, rfl⟩
              right
              refine ⟨act.target, hsrc, ?_⟩
              cases hite : act.useIte with
              | true =>
                  right
                  refine Proto.itePhase act rem hno' rfl hite hiteSends_ns hiteElse_no hfin_ns
                    hrem_ns hcfgT ?_
                  rw [hv']
                  simp only [RhoProc.substAt_nil, Protocol.actionBody_true _ _ _ _ hite, hFrem,
                    RhoProc.scopeView_ite, add_zero]
                  exact Prod.ext (add_comm _ _) rfl
              | false =>
                  have hiteNil : act.iteSends = [] := huse_nil hite
                  cases hreads : act.kbReads with
                  | nil =>
                      cases hdels : act.kbDels with
                      | nil =>
                          left
                          refine ⟨hno', Or.inl ?_⟩
                          rw [hv', hcfgT, hiteNil, hreads]
                          simp only [RhoProc.substAt_nil, Protocol.actionBody_false _ _ _ _ hite,
                            Protocol.afterIteBody_nil _ _ _ _ hreads, hreads, hdels,
                            Protocol.delAndFinish_nil, hFrem, RhoProc.scopeView_par,
                            RhoProc.scopeView_call, Protocol.scopeView_groundParSends,
                            List.map_nil, Multiset.coe_nil, zero_add, add_zero,
                            Protocol.sendsMset_add]
                          refine Prod.ext ?_ rfl
                          ac_rfl
                      | cons d ds =>
                          right
                          refine Proto.delPhase (d :: ds) (List.cons_ne_nil d ds) act.finalSends
                            rem hno' hfin_ns hrem_ns ?_ ?_
                          · rw [hcfgT, hiteNil, hreads]; simp
                          · rw [hv']
                            simp only [RhoProc.substAt_nil, Protocol.actionBody_false _ _ _ _ hite,
                              Protocol.afterIteBody_nil _ _ _ _ hreads, hreads, hdels,
                              Protocol.scopeView_delAndFinish_cons, hFrem, List.map_nil,
                              Multiset.coe_nil, zero_add, add_zero]
                            exact Prod.ext (add_comm _ _) rfl
                  | cons r rs =>
                      right
                      have hn : 0 < (r :: rs).length := Nat.succ_pos _
                      refine Proto.readPhase (r :: rs).length hn (r :: rs : Multiset _) 0 0
                        act.kbDels act.finalSends rem hno' (by simp) hfin_ns hrem_ns ?_ ?_
                      · rw [hcfgT, hiteNil, hreads]
                        simp only [Multiset.coe_nil, zero_add, Multiset.map_zero, add_zero,
                          Multiset.map_coe]
                      · rw [hv']
                        simp only [RhoProc.substAt_nil, Protocol.actionBody_false _ _ _ _ hite,
                          Protocol.afterIteBody_cons _ _ _ _ r rs hreads, hreads, hFrem,
                          spec.scopeView_new_readInit, zero_add, add_zero, Multiset.map_zero,
                          Multiset.map_coe]

theorem proto_step {S' : State} {P P' : RhoProc Chan Z State}
    (hP : spec.Proto S' P) (hstep : spec.targetSys.Step P P') :
    spec.Ready S' P' ∨ spec.Proto S' P' := by
  cases hP with
  | itePhase act rem hno htar _ hiteSends _ hfin hrem hcfg hview =>
      subst htar
      have hno' := RhoProc.noDeepOtherNew_of_step spec.closedDefs spec.noOtherNew_defs hno hstep
      have hsc := RhoProc.rhoStep_scopeStep spec.closedDefs spec.noOtherNew_defs hno hstep
      generalize hv : RhoProc.scopeView spec.callFree spec.sync P = v at hsc
      generalize hv' : RhoProc.scopeView spec.callFree spec.sync P' = v' at hsc
      rw [hview] at hv
      cases hsc with
      | inScope =>
          have hS := congrArg Prod.snd hv
          simp at hS
      | free hb =>
          rename_i lhs rhs F_rem S_rem
          set preMset : Multiset (Chan × Z) :=
            ((act.kbReads.map fun rw ↦ (spec.kbReg, rw.1) : List _) : Multiset _) +
            ((act.kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) + rem
          set iteP : RhoProc Chan Z State :=
            RhoProc.ite true (.par (Protocol.groundParSends act.iteSends)
              (Protocol.afterIteBody spec.kbReg spec.workReg spec.sync act)) act.iteElse
          have hF : lhs + F_rem = Protocol.sendsMset preMset + {iteP} :=
            (congrArg Prod.fst hv).symm
          have hS0 : S_rem = 0 := (congrArg Prod.snd hv).symm
          subst hS0
          cases hb with
          | comm =>
              rename_i branches _ _ _ _ _ _
              have hmem : RhoProc.choice branches ∈ Protocol.sendsMset preMset + {iteP} := by
                rw [← hF]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
                iteP] at hmem
              rcases hmem with ⟨_, _, h⟩ | h <;> cases h
          | iteFalse p =>
              have hmem : RhoProc.ite false p rhs ∈ Protocol.sendsMset preMset + {iteP} := by
                rw [← hF]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
                iteP] at hmem
              rcases hmem with ⟨_, _, h⟩ | h <;> cases h
          | callUnfold id =>
              have hmem : RhoProc.call id ∈ Protocol.sendsMset preMset + {iteP} := by
                rw [← hF]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
                iteP] at hmem
              rcases hmem with ⟨_, _, h⟩ | h <;> cases h
          | dropQuote =>
              have hmem : RhoProc.drop rhs ∈ Protocol.sendsMset preMset + {iteP} := by
                rw [← hF]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
                iteP] at hmem
              rcases hmem with ⟨_, _, h⟩ | h <;> cases h
          | iteTrue =>
              rename_i q
              have hmem : RhoProc.ite true rhs q ∈ Protocol.sendsMset preMset + {iteP} := by
                rw [← hF]; simp
              simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff,
                iteP, RhoProc.ite.injEq, true_and] at hmem
              rcases hmem with ⟨_, _, h⟩ | ⟨rfl, rfl⟩
              · cases h
              · have hFrem : F_rem = Protocol.sendsMset preMset := by
                  have h1 : ({iteP} : Multiset _) + F_rem =
                      ({iteP} : Multiset _) + Protocol.sendsMset preMset := by
                    rw [hF, add_comm]
                  exact add_left_cancel h1
                have hbase : ∀ e ∈ (act.iteSends : Multiset _) + rem,
                    e.1 ∈ spec.nonSyncChans := fun e he ↦
                  (Multiset.mem_add.mp he).elim (fun h ↦ hiteSends e (Multiset.mem_coe.mp h))
                    (hrem e)
                cases hreads : act.kbReads with
                | nil =>
                    cases hdels : act.kbDels with
                    | nil =>
                        left
                        refine ⟨hno', Or.inl ?_⟩
                        rw [hv', hcfg, hreads]
                        simp only [hFrem, preMset, Protocol.afterIteBody_nil _ _ _ _ hreads, hreads,
                          hdels, Protocol.delAndFinish_nil, RhoProc.scopeView_par,
                          RhoProc.scopeView_call, Protocol.scopeView_groundParSends, List.map_nil,
                          Multiset.coe_nil, zero_add, add_zero, Protocol.sendsMset_add]
                        refine Prod.ext ?_ rfl
                        dsimp only
                        ac_rfl
                    | cons d ds =>
                        right
                        refine Proto.delPhase (d :: ds) (List.cons_ne_nil d ds) act.finalSends
                          ((act.iteSends : Multiset _) + rem) hno' hfin hbase ?_ ?_
                        · rw [hcfg, hreads]; simp only [List.map_nil, Multiset.coe_nil, add_zero]
                          ac_rfl
                        · rw [hv']
                          simp only [hFrem, preMset, Protocol.afterIteBody_nil _ _ _ _ hreads,
                            hreads, hdels, Protocol.scopeView_delAndFinish_cons,
                            RhoProc.scopeView_par, Protocol.scopeView_groundParSends, List.map_nil,
                            Multiset.coe_nil, zero_add, add_zero, Protocol.sendsMset_add]
                          refine Prod.ext ?_ rfl
                          dsimp only
                          ac_rfl
                | cons r rs =>
                    right
                    have hn : 0 < (r :: rs).length := Nat.succ_pos _
                    refine Proto.readPhase (r :: rs).length hn (r :: rs : Multiset _) 0 0
                      act.kbDels act.finalSends ((act.iteSends : Multiset _) + rem) hno'
                      (by simp) hfin hbase ?_ ?_
                    · rw [hcfg, hreads]
                      simp only [Multiset.map_zero, add_zero, Multiset.map_coe]
                      ac_rfl
                    · rw [hv']
                      simp only [hFrem, preMset, Protocol.afterIteBody_cons _ _ _ _ r rs hreads,
                        hreads, RhoProc.scopeView_par, Protocol.scopeView_groundParSends,
                        spec.scopeView_new_readInit, add_zero, zero_add, Multiset.map_zero,
                        Multiset.map_coe, Protocol.sendsMset_add]
                      refine Prod.ext ?_ rfl
                      dsimp only
                      rw [add_comm (Protocol.sendsMset (act.iteSends : Multiset (Chan × Z))),
                        add_assoc, add_comm (Protocol.sendsMset rem)]
  | readPhase n hn pendingReads onSync doneWork kbDels finalSends baseSends hno hcard hfin hbase
      hcfg hview =>
      have hno' := RhoProc.noDeepOtherNew_of_step spec.closedDefs spec.noOtherNew_defs hno hstep
      have hsc := RhoProc.rhoStep_scopeStep spec.closedDefs spec.noOtherNew_defs hno hstep
      generalize hv : RhoProc.scopeView spec.callFree spec.sync P = v at hsc
      generalize hv' : RhoProc.scopeView spec.callFree spec.sync P' = v' at hsc
      rw [hview] at hv
      cases hsc with
      | free hb =>
          rename_i lhs rhs F_rem S_rem
          have hF : lhs + F_rem = Protocol.sendsMset _ := (congrArg Prod.fst hv).symm
          refine False.elim (Protocol.not_baseStep_of_all_sends hb fun a ha ↦ ?_)
          have hm := hF ▸ Multiset.mem_add.mpr (Or.inl ha)
          rcases Protocol.mem_sendsMset_iff.mp hm with ⟨e, _, rfl⟩
          exact ⟨e.1, .ground e.2, rfl⟩
      | inScope hb hFu hMr hB_eq =>
          rename_i lhs rhs B F_used M_rem F_rem S_rem
          have hF_eq : F_used + F_rem = Protocol.sendsMset
              ((pendingReads.map fun rw ↦ (spec.kbReg, rw.1)) +
               ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
               (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends) :=
            (congrArg Prod.fst hv).symm
          have hS_eq : B ::ₘ S_rem =
              {(pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
               (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
               {Protocol.readJoin spec.kbReg spec.sync n
                  (Protocol.delAndFinish spec.kbReg kbDels finalSends S')}} :=
            (congrArg Prod.snd hv).symm
          have hS_parts : B =
              (pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
              (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
              {Protocol.readJoin spec.kbReg spec.sync n
                (Protocol.delAndFinish spec.kbReg kbDels finalSends S')} ∧ S_rem = 0 := by
            have hcardS : (B ::ₘ S_rem).card = 1 := by rw [hS_eq, Multiset.card_singleton]
            simp only [Multiset.card_cons, Nat.succ_inj] at hcardS
            have hS0 : S_rem = 0 := Multiset.card_eq_zero.mp hcardS
            subst hS0
            simp only [Multiset.cons_zero, Multiset.singleton_inj] at hS_eq
            exact ⟨hS_eq, rfl⟩
          rcases hS_parts with ⟨rfl, rfl⟩
          have hallB : ∀ a ∈
              (pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
              (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
              {Protocol.readJoin spec.kbReg spec.sync n
                (Protocol.delAndFinish spec.kbReg kbDels finalSends S')},
              spec.sync ∈ RhoProc.freeChans spec.callFree a := by
            intro a ha
            simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at ha
            rcases ha with (⟨rw, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl
            · exact Protocol.sync_mem_freeChans_readWorker spec.callFree spec.kbReg spec.workReg
                spec.sync rw
            · simp
            · exact Protocol.sync_mem_freeChans_readJoin spec.callFree spec.kbReg spec.sync hn _
          have hallFused_send : ∀ a ∈ F_used, ∃ e, a = Protocol.sendGround e := by
            intro a ha
            have hm := hF_eq ▸ Multiset.mem_add.mpr (Or.inl ha)
            rcases Protocol.mem_sendsMset_iff.mp hm with ⟨e, _, rfl⟩
            exact ⟨e, rfl⟩
          set B0 : Multiset (RhoProc Chan Z State) :=
            (pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
            (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
            {Protocol.readJoin spec.kbReg spec.sync n
              (Protocol.delAndFinish spec.kbReg kbDels finalSends S')}
          cases hb with
          | iteTrue =>
              rename_i q
              have hmem : RhoProc.ite true rhs q ∈ B0 + F_used := by rw [hB_eq]; simp
              simp only [B0, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hmem
              rcases hmem with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | hfu
              · cases h
              · cases h
              · cases h
              · rcases hallFused_send _ hfu with ⟨_, h⟩; cases h
          | iteFalse p =>
              have hmem : RhoProc.ite false p rhs ∈ B0 + F_used := by rw [hB_eq]; simp
              simp only [B0, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hmem
              rcases hmem with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | hfu
              · cases h
              · cases h
              · cases h
              · rcases hallFused_send _ hfu with ⟨_, h⟩; cases h
          | callUnfold id =>
              have hmem : RhoProc.call id ∈ B0 + F_used := by rw [hB_eq]; simp
              simp only [B0, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hmem
              rcases hmem with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | hfu
              · cases h
              · cases h
              · cases h
              · rcases hallFused_send _ hfu with ⟨_, h⟩; cases h
          | dropQuote =>
              have hmem : RhoProc.drop rhs ∈ B0 + F_used := by rw [hB_eq]; simp
              simp only [B0, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hmem
              rcases hmem with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | hfu
              · cases h
              · cases h
              · cases h
              · rcases hallFused_send _ hfu with ⟨_, h⟩; cases h
          | comm hmem hm =>
              rename_i branches g body sends env
              have hch : RhoProc.choice branches ∈ B0 + F_used := by rw [hB_eq]; simp
              simp only [B0, Multiset.mem_add, Multiset.mem_map, Multiset.mem_singleton] at hch
              rcases hch with ((⟨rw, hrw, hEqW⟩ | ⟨_, _, hEqS⟩) | hEqJ) | hfu
              · -- Case A: a `readWorker` fires on `(kVal, wOut) ∈ pendingReads`
                rcases rw with ⟨kVal, wOut⟩
                simp only [Protocol.readWorker_eq_choice, RhoProc.choice.injEq] at hEqW
                subst hEqW
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, rfl⟩
                cases hm with
                | exact hm' =>
                    cases hm'
                    have hkbNotSync : spec.sync ∉ RhoProc.freeChans spec.callFree
                        (.send spec.kbReg (.ground kVal)) := by
                      simp [spec.kbReg_ne_sync.symm]
                    have hwSync : spec.sync ∈ RhoProc.freeChans spec.callFree
                        (Protocol.readWorker spec.kbReg spec.workReg spec.sync (kVal, wOut)) :=
                      Protocol.sync_mem_freeChans_readWorker spec.callFree spec.kbReg spec.workReg
                        spec.sync (kVal, wOut)
                    have hFused_eq : F_used = {RhoProc.send spec.kbReg (.ground kVal)} := by
                      have hf := congrArg
                        (Multiset.filter (fun a ↦ spec.sync ∉ RhoProc.freeChans spec.callFree a))
                        hB_eq
                      simp only [Multiset.filter_add, List.map_cons, List.map_nil] at hf
                      rw [Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hallB a ha)),
                        Multiset.filter_eq_self.mpr hFu,
                        Multiset.filter_eq_self.mpr (by simpa using hkbNotSync),
                        Multiset.filter_eq_nil.mpr (by simp),
                        Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hMr a ha)),
                        zero_add, add_zero, add_zero] at hf
                      exact hf
                    set wP : RhoProc Chan Z State :=
                      Protocol.readWorker spec.kbReg spec.workReg spec.sync (kVal, wOut)
                    have hMrem_eq : B0 = {wP} + M_rem := by
                      have hf := congrArg
                        (Multiset.filter (fun a ↦ spec.sync ∈ RhoProc.freeChans spec.callFree a))
                        hB_eq
                      simp only [Multiset.filter_add, List.map_cons, List.map_nil] at hf
                      rw [Multiset.filter_eq_self.mpr hallB,
                        Multiset.filter_eq_nil.mpr hFu,
                        Multiset.filter_eq_nil.mpr (by simpa using hkbNotSync),
                        Multiset.filter_eq_self.mpr (by simp),
                        Multiset.filter_eq_self.mpr hMr,
                        add_zero, zero_add] at hf
                      simpa [wP, Protocol.readWorker_eq_choice] using hf
                    obtain ⟨pending', rfl⟩ := Multiset.exists_cons_of_mem hrw
                    have hMrem_val : M_rem =
                        (pending'.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
                        (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
                        {Protocol.readJoin spec.kbReg spec.sync n
                          (Protocol.delAndFinish spec.kbReg kbDels finalSends S')} := by
                      have h1 : ({wP} : Multiset _) + M_rem =
                          ({wP} : Multiset _) +
                          ((pending'.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
                           (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) +
                           {Protocol.readJoin spec.kbReg spec.sync n
                             (Protocol.delAndFinish spec.kbReg kbDels finalSends S')}) := by
                        rw [← hMrem_eq]
                        simp only [B0, wP, Multiset.map_cons, Multiset.cons_add,
                          Multiset.singleton_add]
                      exact add_left_cancel h1
                    have hFrem_val : F_rem = Protocol.sendsMset
                        ((pending'.map fun rw ↦ (spec.kbReg, rw.1)) +
                         ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
                         (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends) := by
                      rw [hFused_eq] at hF_eq
                      have h1 : {RhoProc.send spec.kbReg (.ground kVal)} + F_rem =
                          {RhoProc.send spec.kbReg (.ground kVal)} +
                          Protocol.sendsMset
                            ((pending'.map fun rw ↦ (spec.kbReg, rw.1)) +
                             ((kbDels.map fun d ↦ (spec.kbReg, d) : List _) : Multiset _) +
                             (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends) := by
                        rw [hF_eq]
                        simp only [Multiset.map_cons, Protocol.sendsMset_add,
                          Protocol.sendsMset_cons, Multiset.cons_add, Multiset.singleton_add]
                      exact add_left_cancel h1
                    right
                    refine Proto.readPhase n hn pending' (kVal ::ₘ onSync) (wOut ::ₘ doneWork)
                      kbDels finalSends baseSends hno' ?_ hfin hbase ?_ ?_
                    · simp only [Multiset.card_cons] at hcard ⊢; omega
                    · rw [hcfg]
                      simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
                    · have hF_s : ∀ a ∈ ({RhoProc.send spec.workReg (.ground wOut)} :
                          Multiset (RhoProc Chan Z State)),
                          spec.sync ∉ RhoProc.freeChans spec.callFree a := by
                        intro a ha; simp only [Multiset.mem_singleton] at ha; subst ha
                        simp [spec.workReg_ne_sync.symm]
                      have hB_s : ∀ a ∈ ({RhoProc.send spec.sync (.ground kVal)} + M_rem :
                          Multiset (RhoProc Chan Z State)),
                          spec.sync ∈ RhoProc.freeChans spec.callFree a := by
                        intro a ha; simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
                        rcases ha with rfl | hr
                        · simp
                        · exact hMr a hr
                      rw [hv']
                      simp only [RhoProc.substAt_nil, RhoProc.scopeView_par,
                        RhoProc.scopeView_send, add_zero]
                      rw [show M_rem + ({RhoProc.send spec.workReg (.ground wOut)} +
                            {RhoProc.send spec.sync (.ground kVal)}) =
                          {RhoProc.send spec.workReg (.ground wOut)} +
                            ({RhoProc.send spec.sync (.ground kVal)} + M_rem) by ac_rfl,
                        RhoProc.bindSync_split spec.callFree spec.sync _ _ hF_s hB_s (by simp),
                        hFrem_val, hMrem_val]
                      refine Prod.ext ?_ ?_
                      · dsimp only
                        simp only [Protocol.sendsMset_add, ← Multiset.singleton_add,
                          Multiset.map_add, Multiset.map_singleton, Protocol.sendsMset_singleton]
                        ac_rfl
                      · dsimp only
                        simp only [← Multiset.singleton_add, Multiset.map_add,
                          Multiset.map_singleton]
                        congr 1
                        ac_rfl
              · cases hEqS
              · -- Case B: the synchronization join `readJoin n cont` fires
                simp only [Protocol.readJoin_eq_choice, RhoProc.choice.injEq] at hEqJ
                subst hEqJ
                simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, rfl⟩
                obtain ⟨rfl, henvLen⟩ := RhoProc.MatchGuard.replicate_none_inv hm
                have hallLhsSync : ∀ a ∈
                    (((env.map (spec.sync, ·)).map fun e ↦ RhoProc.send e.1 e.2 :
                      List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) +
                    {Protocol.readJoin spec.kbReg spec.sync n
                      (Protocol.delAndFinish spec.kbReg kbDels finalSends S')},
                    spec.sync ∈ RhoProc.freeChans spec.callFree a := by
                  intro a ha
                  simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map,
                    Multiset.mem_singleton] at ha
                  rcases ha with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | rfl
                  · simp
                  · exact Protocol.sync_mem_freeChans_readJoin spec.callFree spec.kbReg spec.sync
                      hn _
                have hFused0 : F_used = 0 := by
                  have hf := congrArg
                    (Multiset.filter (fun a ↦ spec.sync ∉ RhoProc.freeChans spec.callFree a))
                    hB_eq
                  simp only [Multiset.filter_add] at hf
                  rw [Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hallB a ha)),
                    Multiset.filter_eq_self.mpr hFu,
                    Multiset.filter_eq_nil.mpr (fun a ha hnot ↦
                      hnot (hallLhsSync a (Multiset.mem_add.mpr (Or.inl ha)))),
                    Multiset.filter_eq_nil.mpr (fun a ha hnot ↦
                      hnot (hallLhsSync a (Multiset.mem_add.mpr (Or.inr (by
                        simpa [Protocol.readJoin_eq_choice] using ha))))),
                    Multiset.filter_eq_nil.mpr (fun a ha hnot ↦ hnot (hMr a ha)),
                    zero_add, add_zero, add_zero] at hf
                  exact hf
                subst hFused0
                rw [add_zero] at hB_eq
                rw [zero_add] at hF_eq
                have hMrem0 : M_rem = 0 := by
                  have hc := congrArg Multiset.card hB_eq
                  simp only [B0, Multiset.card_add, Multiset.card_map, Multiset.card_singleton,
                    Multiset.coe_card, List.length_map, henvLen] at hc
                  exact Multiset.card_eq_zero.mp (by omega)
                subst hMrem0
                rw [add_zero] at hB_eq
                have hB_cancel :
                    (pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
                    (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v)) =
                    (env.map (RhoProc.send spec.sync) : Multiset (RhoProc Chan Z State)) := by
                  have h1 :
                      ((pendingReads.map (Protocol.readWorker spec.kbReg spec.workReg spec.sync)) +
                        (onSync.map fun v ↦ RhoProc.send spec.sync (.ground v))) +
                      {Protocol.readJoin spec.kbReg spec.sync n
                        (Protocol.delAndFinish spec.kbReg kbDels finalSends S')} =
                      (env.map (RhoProc.send spec.sync) : Multiset (RhoProc Chan Z State)) +
                      {Protocol.readJoin spec.kbReg spec.sync n
                        (Protocol.delAndFinish spec.kbReg kbDels finalSends S')} := by
                    simpa [B0, Protocol.readJoin_eq_choice, List.map_map,
                      Function.comp_def] using hB_eq
                  exact add_right_cancel h1
                have hpend0 : pendingReads = 0 := by
                  rw [Multiset.eq_zero_iff_forall_notMem]
                  intro rw hrw
                  have hm : Protocol.readWorker spec.kbReg spec.workReg spec.sync rw ∈
                      (env.map (RhoProc.send spec.sync) : Multiset (RhoProc Chan Z State)) := by
                    rw [← hB_cancel]
                    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hrw))
                  simp only [Multiset.mem_coe, List.mem_map] at hm
                  rcases hm with ⟨_, _, h⟩
                  cases h
                subst hpend0
                rw [Multiset.map_zero, zero_add] at hB_cancel
                have henvMset : (env : Multiset (RhoProc Chan Z State)) =
                    onSync.map RhoProc.ground := by
                  have h1 : (env : Multiset (RhoProc Chan Z State)).map (RhoProc.send spec.sync) =
                      (onSync.map RhoProc.ground).map (RhoProc.send spec.sync) := by
                    rw [Multiset.map_coe, ← hB_cancel, Multiset.map_map]
                    rfl
                  exact Multiset.map_injective (fun a b h ↦ by cases h; rfl) h1
                have hkbRestore :
                    (env.map (RhoProc.send spec.kbReg) : Multiset (RhoProc Chan Z State)) =
                      Protocol.sendsMset (onSync.map fun v ↦ (spec.kbReg, v)) := by
                  rw [← Multiset.map_coe, henvMset, Protocol.sendsMset_map, Multiset.map_map]
                  rfl
                set cont := Protocol.delAndFinish spec.kbReg kbDels finalSends S'
                have hsubst : RhoProc.substAt 0 env (.par (RhoProc.sendVars spec.kbReg 0 n) cont) =
                    .par (RhoProc.parList (env.map (RhoProc.send spec.kbReg))) cont := by
                  simp only [RhoProc.substAt_par]
                  rw [← henvLen, RhoProc.substAt_sendVars_zero,
                    RhoProc.substAt_of_noFreeVars (Protocol.noFreeVars_delAndFinish spec.kbReg
                      kbDels finalSends S' 0)]
                have hsyncNotFree : ∀ a ∈
                    (env.map (RhoProc.send spec.kbReg) : Multiset (RhoProc Chan Z State)) +
                    (RhoProc.scopeView spec.callFree spec.sync cont).1,
                    spec.sync ∉ RhoProc.freeChans spec.callFree a := by
                  intro a ha
                  simp only [Multiset.mem_add, hkbRestore, Protocol.mem_sendsMset_iff,
                    Multiset.mem_map] at ha
                  rcases ha with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | hca
                  · simp [spec.kbReg_ne_sync.symm]
                  · exact Protocol.scopeView_delAndFinish_noSync spec.callFree spec.sync
                      spec.kbReg kbDels finalSends S' spec.sync_not_mem spec.kbReg_ne_sync
                      (fun e he hEq ↦ spec.sync_not_mem (hEq ▸ hfin e he)) a hca
                have hcont2 : (RhoProc.scopeView spec.callFree spec.sync cont).2 = 0 :=
                  Protocol.scopeView_delAndFinish_snd spec.callFree spec.sync spec.kbReg kbDels
                    finalSends S'
                cases hkb : kbDels with
                | nil =>
                    left
                    refine ⟨hno', Or.inl ?_⟩
                    rw [hv', hcfg]
                    simp only [hsubst, RhoProc.scopeView_par, Protocol.scopeView_parList_sends,
                      zero_add, add_zero, hcont2]
                    rw [RhoProc.bindSync_of_no_sync spec.callFree spec.sync _ hsyncNotFree,
                      hkbRestore, hF_eq]
                    simp only [cont, hkb, Protocol.delAndFinish_nil, RhoProc.scopeView_par,
                      RhoProc.scopeView_call, Protocol.scopeView_groundParSends, List.map_nil,
                      Multiset.coe_nil, Multiset.map_zero, zero_add, Protocol.sendsMset_add]
                    refine Prod.ext ?_ rfl
                    ac_rfl
                | cons d ds =>
                    right
                    have hbase' : ∀ e ∈
                        (onSync.map fun v ↦ (spec.kbReg, v)) +
                        (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends,
                        e.1 ∈ spec.nonSyncChans := by
                      intro e he
                      simp only [Multiset.mem_add, Multiset.mem_map] at he
                      rcases he with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | hb'
                      · exact spec.kbReg_mem
                      · exact spec.workReg_mem
                      · exact hbase e hb'
                    refine Proto.delPhase (d :: ds) (List.cons_ne_nil d ds) finalSends
                      ((onSync.map fun v ↦ (spec.kbReg, v)) +
                        (doneWork.map fun w ↦ (spec.workReg, w)) + baseSends)
                      hno' hfin hbase' ?_ ?_
                    · rw [hcfg]; simp only [Multiset.map_zero, zero_add]; ac_rfl
                    · rw [hv']
                      simp only [hsubst, RhoProc.scopeView_par, Protocol.scopeView_parList_sends,
                        zero_add, add_zero, hcont2]
                      rw [RhoProc.bindSync_of_no_sync spec.callFree spec.sync _ hsyncNotFree,
                        hkbRestore, hF_eq]
                      simp only [cont, hkb, Protocol.scopeView_delAndFinish_cons, Multiset.map_zero,
                        zero_add, Protocol.sendsMset_add]
                      refine Prod.ext ?_ rfl
                      ac_rfl
              · rcases hallFused_send _ hfu with ⟨_, h⟩; cases h
  | delPhase kbDels hne finalSends baseSends hno _ _ hcfg hview =>
      have hno' := RhoProc.noDeepOtherNew_of_step spec.closedDefs spec.noOtherNew_defs hno hstep
      have hsc := RhoProc.rhoStep_scopeStep spec.closedDefs spec.noOtherNew_defs hno hstep
      generalize hv : RhoProc.scopeView spec.callFree spec.sync P = v at hsc
      generalize hv' : RhoProc.scopeView spec.callFree spec.sync P' = v' at hsc
      rw [hview] at hv
      cases kbDels with
      | nil => exact False.elim (hne rfl)
      | cons d ds =>
          cases hsc with
          | inScope =>
              have hS := congrArg Prod.snd hv
              simp at hS
          | free hb =>
              rename_i lhs rhs F_rem S_rem
              set delMset : Multiset (Chan × Z) :=
                (((d :: ds).map fun x ↦ (spec.kbReg, x) : List _) : Multiset _) + baseSends
              set delP : RhoProc Chan Z State :=
                Protocol.delAndFinish spec.kbReg (d :: ds) finalSends S'
              have hF : lhs + F_rem = Protocol.sendsMset delMset + {delP} :=
                (congrArg Prod.fst hv).symm
              have hS0 : S_rem = 0 := (congrArg Prod.snd hv).symm
              subst hS0
              cases hb with
              | iteTrue =>
                  rename_i q
                  have hmem : RhoProc.ite true rhs q ∈ Protocol.sendsMset delMset + {delP} := by
                    rw [← hF]; simp
                  simp only [delP, Multiset.mem_add, Multiset.mem_singleton,
                    Protocol.mem_sendsMset_iff, Protocol.delAndFinish_cons_eq_choice] at hmem
                  rcases hmem with ⟨_, _, h⟩ | h <;> cases h
              | iteFalse p =>
                  have hmem : RhoProc.ite false p rhs ∈ Protocol.sendsMset delMset + {delP} := by
                    rw [← hF]; simp
                  simp only [delP, Multiset.mem_add, Multiset.mem_singleton,
                    Protocol.mem_sendsMset_iff, Protocol.delAndFinish_cons_eq_choice] at hmem
                  rcases hmem with ⟨_, _, h⟩ | h <;> cases h
              | callUnfold id =>
                  have hmem : RhoProc.call id ∈ Protocol.sendsMset delMset + {delP} := by
                    rw [← hF]; simp
                  simp only [delP, Multiset.mem_add, Multiset.mem_singleton,
                    Protocol.mem_sendsMset_iff, Protocol.delAndFinish_cons_eq_choice] at hmem
                  rcases hmem with ⟨_, _, h⟩ | h <;> cases h
              | dropQuote =>
                  have hmem : RhoProc.drop rhs ∈ Protocol.sendsMset delMset + {delP} := by
                    rw [← hF]; simp
                  simp only [delP, Multiset.mem_add, Multiset.mem_singleton,
                    Protocol.mem_sendsMset_iff, Protocol.delAndFinish_cons_eq_choice] at hmem
                  rcases hmem with ⟨_, _, h⟩ | h <;> cases h
              | comm hmem hm =>
                  rename_i branches g body sends env
                  have hch : RhoProc.choice branches ∈ Protocol.sendsMset delMset + {delP} := by
                    rw [← hF]; simp
                  simp only [delP, Multiset.mem_add, Multiset.mem_singleton,
                    Protocol.mem_sendsMset_iff, Protocol.delAndFinish_cons_eq_choice,
                    RhoProc.choice.injEq] at hch
                  rcases hch with ⟨_, _, h⟩ | rfl
                  · cases h
                  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                    rcases hmem with ⟨rfl, rfl⟩
                    set delPairs : List (Chan × Z) := (d :: ds).map fun x ↦ (spec.kbReg, x)
                    have hmap :
                        ((d :: ds).map fun x ↦
                          (spec.kbReg, some (RhoProc.ground (Chan := Chan) (ProcId := State) x))) =
                        (delPairs.map fun e ↦
                          (e.1, RhoProc.ground (Chan := Chan) (ProcId := State) e.2)).map
                          fun e ↦ (e.1, some e.2) := by
                      simp [delPairs, List.map_map, Function.comp_def]
                    rw [hmap] at hm
                    obtain ⟨rfl, rfl⟩ := RhoProc.MatchGuard.exact_list_inv hm
                    have hFrem : F_rem = Protocol.sendsMset baseSends := by
                      have hdel_eq :
                          ((List.map (fun e ↦ RhoProc.send e.1 e.2)
                            (delPairs.map fun e ↦ (e.1, RhoProc.ground e.2)) :
                            List (RhoProc Chan Z State)) : Multiset (RhoProc Chan Z State)) =
                          Protocol.sendsMset (delPairs : Multiset _) := by
                        simp only [Protocol.sendsMset_coe, List.map_map, Function.comp_def]
                      rw [hdel_eq] at hF
                      have h1 :
                          (Protocol.sendsMset (delPairs : Multiset _) + {delP}) + F_rem =
                          (Protocol.sendsMset (delPairs : Multiset _) + {delP}) +
                          Protocol.sendsMset baseSends := by
                        simp only [delP, Protocol.delAndFinish_cons_eq_choice] at hF ⊢
                        rw [hF]
                        simp only [delMset, delPairs, Protocol.sendsMset_add]
                        ac_rfl
                      exact add_left_cancel h1
                    left
                    refine ⟨hno', Or.inl ?_⟩
                    rw [hv', hcfg]
                    simp only [RhoProc.substAt_nil, RhoProc.scopeView_par, RhoProc.scopeView_call,
                      Protocol.scopeView_groundParSends, hFrem, add_zero, Protocol.sendsMset_add]
                    refine Prod.ext ?_ rfl
                    ac_rfl

/-- Bridging weak barbed bisimulation: every source state `S` is weakly barbed bisimilar to its
compiled ρ-calculus / rholang process `compileState S`. -/
theorem weakBarbedBisimilar_compile (S : State) :
    WeakBarbedBisimilar spec.srcSys spec.targetSys S (spec.compileState S) := by
  refine ⟨fun s p ↦ spec.Ready s p ∨ spec.Proto s p, Or.inl (spec.ready_compileState S), ?_⟩
  exact isWeakBarbedBisimulation_of_protocol
    spec.compileState spec.Ready spec.Proto
    spec.ready_compileState
    spec.barb_compileState
    (fun _ _ hR μ ↦ spec.barb_iff_of_ready hR μ)
    (fun _ _ _ hR hst ↦ spec.ready_sim_fwd hR hst)
    (fun _ _ _ hR hst ↦ spec.ready_sim_bwd hR hst)
    (fun _ _ hP μ hμ ↦ spec.proto_barb hP μ hμ)
    (fun _ _ hP ↦ spec.proto_reach hP)
    (fun _ _ _ hP hst ↦ spec.proto_step hP hst)

/-- Compilation correctness theorem: two source states are weakly barbed bisimilar iff their
compiled ρ-calculus / rholang processes are weakly barbed bisimilar. -/
theorem correctness (S₁ S₂ : State) :
    HomWeakBarbedBisimilar spec.srcSys S₁ S₂ ↔
      HomWeakBarbedBisimilar spec.targetSys (spec.compileState S₁) (spec.compileState S₂) :=
  weakBarbedBisimilar_iff_of_bridge spec.compileState spec.weakBarbedBisimilar_compile S₁ S₂

end ProtocolSpec

end Papers.arxiv_2305_17218
