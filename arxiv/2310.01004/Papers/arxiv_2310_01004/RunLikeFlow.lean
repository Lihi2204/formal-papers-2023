module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01004.RunProfile

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Section 4 (Part 2b): Equivalence of Run-Like Flows and Recursive Run Profiles

Proves milestone stepping (`milestone_advance`) and the exact characterization
`X ∈ 𝒳 ↔ ∃ t : ℕ, X = Run(G, t)` (`isRunLikeRSF_iff_exists_recRunProfile`,
`local-rec-arrival.tex:289`) of `arXiv:2310.01004`.
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

universe u

namespace RecArrivalGraph

section SingleLine

variable {k : ℕ} (G : RecArrivalGraph.{u} k) [NeZero k]

/-- If `mainRun τ = ⟨i, β, .callPort b, q⟩` calls an already-completed component `c = Y_i(b)`
(`T_c ≤ τ`), then all intermediate steps `1 ≤ d ≤ firstExitTime hc + 1` stay inside already-exited
components (leaving `recRunProfile` unchanged) and step `τ + firstExitTime hc + 2` increments
`(.callPort b, .retPort b (exitOf hc))` in `i`. -/
theorem subcall_already_exited_no_fv {τ s_c : ℕ} {i : Fin k}
    {β : G.CallStack 0 i} (b : G.Box i) (q : G.SwitchPos i)
    (hτ : G.mainRun τ = ⟨i, β, .callPort b, q⟩)
    (hs_c : G.firstEntryTime (G.boxLabel i b) = s_c)
    (hc : G.CompTerminates (G.boxLabel i b))
    (hT_le : s_c + G.firstExitTime hc ≤ τ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ G.firstExitTime hc + 1) (l : Fin k) :
    ¬G.IsFirstVisitTime l (τ + d) := by
  set c := G.boxLabel i b
  obtain ⟨β_c, -, hmain_sc, -⟩ := G.firstEntryTime_spec hs_c
  set T := G.firstExitTime hc
  have hm_le : d - 1 ≤ T := by omega
  have hrun_τ : G.mainRun (τ + d) = G.pushPrefix (β.snoc b q) (G.compRun c (d - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm τ,
      Function.iterate_add_apply,
      ← compRun_eq_iterate, ← mainRun_eq_compRun, hτ, Function.iterate_succ_apply]
    change G.step^[m] (G.pushPrefix (β.snoc b q) (G.initState c)) = _
    exact G.step_iter_pushPrefix _ fun u hu =>
      G.not_isRootExit_of_lt_firstExitTime hc (by omega)
  have hrun_sc : G.mainRun (s_c + (d - 1)) = G.pushPrefix β_c (G.compRun c (d - 1)) := by
    rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c, Function.iterate_add_apply,
      ← compRun_eq_iterate, ← mainRun_eq_compRun,
      hmain_sc]
    exact G.step_iter_pushPrefix (s := d - 1) β_c fun u hu =>
      G.not_isRootExit_of_lt_firstExitTime hc (by omega)
  intro hfv
  obtain ⟨s_l, hs_l, _, hnT, -, hcl, _⟩ := hfv
  have hcl_c : (G.compRun c (d - 1)).curr = l := by rw [hrun_τ] at hcl; exact hcl
  have hcl_old : (G.mainRun (s_c + (d - 1))).curr = l := by rw [hrun_sc]; exact hcl_c
  have hsl_le : s_l ≤ s_c + (d - 1) := by
    by_contra hgt
    obtain ⟨_, -, -, hbef⟩ := G.firstEntryTime_spec hs_l
    exact hbef _ (by omega) hcl_old
  obtain ⟨c', β', s', hact', -, hdep', hdec'⟩ := G.compRun_decompose c (d - 1)
  have hc'l : c' = l := by
    have hcc : (G.compRun c' s').curr = c' := by
      rcases hcs : G.compRun c' s' with ⟨_, stk, _, _⟩
      rw [hcs] at hdep'
      obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hdep'
      rfl
    rw [hdec'] at hcl_c; exact hcc.symm.trans hcl_c
  subst hc'l
  have hl_term : ∃ hl : G.CompTerminates c', G.firstExitTime hl ≤ T := by
    have : ∀ {z : Fin k} {p : G.CallStack c z}, G.ActiveStack p →
        ∃ hz : G.CompTerminates z, G.firstExitTime hz ≤ G.firstExitTime hc := by
      intro z p hp
      induction hp with
      | nil => exact ⟨hc, le_rfl⟩
      | @snoc j p₀ b' q' _ hcall ih =>
        obtain ⟨hj, hlej⟩ := ih
        obtain ⟨sc', hprec', hsc'⟩ := hcall
        obtain ⟨hz, hlez⟩ := G.firstExitTime_callee_lt hsc' hprec' hj
        exact ⟨hz, by omega⟩
    exact this hact'
  obtain ⟨hl, hl_le⟩ := hl_term
  -- Even tighter: `s_l + firstExitTime hl ≤ s_c + T ≤ τ < τ + d`!
  have hTl_le : s_l + G.firstExitTime hl ≤ s_c + T := by
    by_contra hgt
    obtain ⟨β_l, -, hmain_sl, -⟩ := G.firstEntryTime_spec hs_l
    -- At `s_c + T`, `mainRun (s_c + T) = pushPrefix β_c (compRun c T)` vs `s_l + firstExitTime hl`.
    by_cases heq : d - 1 = T
    · have hre : (G.compRun c T).IsRootExit := G.firstExitTime_isRootExit hc
      rw [← heq, hdec'] at hre
      have hβ'0 : β'.depth = 0 := by
        have := hre.1; simp only [pushPrefix_stack_depth, hdep'] at this; omega
      obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero β' hβ'0
      have hex_at : (G.mainRun (s_c + T)).curr = c ∧ (G.mainRun (s_c + T)).vertex.IsExit := by
        rw [← heq, hrun_sc, hdec']; exact ⟨by rw [← hdec']; exact hcl_c, hre.2⟩
      have hle_scT : G.firstCompExitTime c ≤ ((s_c + T : ℕ) : ℕ∞) :=
        sInf_le ⟨s_c + T, rfl, hex_at.1, hex_at.2⟩
      rw [(G.firstCompExitTime_eq hs_l).1 hl, Nat.cast_le] at hle_scT; omega
    · obtain ⟨qE, hqE⟩ := G.compRun_firstExitTime hl
      have hs'_le : s' ≤ G.firstExitTime hl := by
        by_contra hgt'
        have hstay := G.compRun_eq_of_isRootExit (G.firstExitTime_isRootExit hl) (i := s')
          (by omega)
        have hre_s' : (G.compRun c' s').IsRootExit := hstay ▸ G.firstExitTime_isRootExit hl
        have hcc' : (G.compRun c' s').curr = c' := by
          rcases hcs : G.compRun c' s' with ⟨_, stk, _, _⟩
          rw [hcs] at hdep'
          obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hdep'; rfl
        have hex_now : (G.mainRun (s_c + (d - 1))).curr = c' ∧
            (G.mainRun (s_c + (d - 1))).vertex.IsExit := by
          rw [hrun_sc, hdec']; exact ⟨hcc', hre_s'.2⟩
        have hle : G.firstCompExitTime c' ≤ ((s_c + (d - 1) : ℕ) : ℕ∞) :=
          sInf_le ⟨s_c + (d - 1), rfl, hex_now.1, hex_now.2⟩
        rw [(G.firstCompExitTime_eq hs_l).1 hl, Nat.cast_le] at hle
        omega
      let rem := G.firstExitTime hl - s'
      have hreach_ex : G.compRun c (d - 1 + rem) =
        G.pushPrefix β' (G.compRun c' (G.firstExitTime hl)) := by
        have hiter : ∀ r ≤ rem, G.compRun c (d - 1 + r) =
          G.pushPrefix β' (G.compRun c' (s' + r)) := by
          intro r hr
          induction r with
          | zero => simp only [add_zero]; exact hdec'
          | succ r ihr =>
            rw [← Nat.add_assoc, compRun_succ, ihr (by omega),
              G.step_pushPrefix β' (G.not_isRootExit_of_lt_firstExitTime hl (by omega)),
              ← compRun_succ, Nat.add_assoc]
        simpa only [show s' + rem = G.firstExitTime hl by omega] using hiter rem le_rfl
      have hrem_le : d - 1 + rem ≤ T := by
        by_contra hgt_r
        have hiter_T : G.compRun c T = G.pushPrefix β' (G.compRun c' (s' + (T - (d - 1)))) := by
          have hiter : ∀ r ≤ T - (d - 1),
              G.compRun c (d - 1 + r) = G.pushPrefix β' (G.compRun c' (s' + r)) := by
            intro r hr
            induction r with
            | zero => simp only [add_zero]; exact hdec'
            | succ r ihr =>
              rw [← Nat.add_assoc, compRun_succ, ihr (by omega),
                G.step_pushPrefix β' (G.not_isRootExit_of_lt_firstExitTime hl (by omega)),
                ← compRun_succ, Nat.add_assoc]
          simpa only [show d - 1 + (T - (d - 1)) = T by omega] using hiter (T - (d - 1)) le_rfl
        have hre_T := G.firstExitTime_isRootExit hc
        have hre_sub : (G.compRun c' (s' + (T - (d - 1)))).IsRootExit := by
          rw [hiter_T] at hre_T
          exact ⟨by have := hre_T.1; simp only [pushPrefix_stack_depth] at this; omega, hre_T.2⟩
        exact G.not_isRootExit_of_lt_firstExitTime hl (by omega) hre_sub
      have hrun_ex : G.mainRun (s_c + (d - 1 + rem)) =
          G.pushPrefix β_c (G.compRun c (d - 1 + rem)) := by
        rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c, Function.iterate_add_apply,
          ← compRun_eq_iterate, ← mainRun_eq_compRun,
          hmain_sc]
        exact G.step_iter_pushPrefix (s := d - 1 + rem) β_c fun u hu =>
          G.not_isRootExit_of_lt_firstExitTime hc (by omega)
      have hle : G.firstCompExitTime c' ≤ ((s_c + (d - 1 + rem) : ℕ) : ℕ∞) :=
        sInf_le ⟨s_c + (d - 1 + rem), rfl, by rw [hrun_ex, hreach_ex, hqE]; rfl,
          by rw [hrun_ex, hreach_ex, hqE]; exact (G.exitOf hl).2⟩
      rw [(G.firstCompExitTime_eq hs_l).1 hl, Nat.cast_le] at hle; omega
  rw [(G.firstCompExitTime_eq hs_l).1 hl, Nat.cast_le] at hnT; omega


omit [NeZero k] in
private theorem box_exit_spec {i c : Fin k} {b : G.Box i} (hbc : G.boxLabel i b = c)
    {X : G.RecFlow} {t : ℕ} {q : G.SwitchPos c}
    (hcr : G.compRun c t = ⟨c, .nil, G.currVertex c (X c), q⟩)
    (hpre : ∀ u < t, ¬(G.compRun c u).IsRootExit)
    (hex : (G.currVertex c (X c)).IsExit)
    (hc_term : G.CompTerminates (G.boxLabel i b)) :
    G.firstExitTime hc_term = t ∧
      G.currVertex (G.boxLabel i b) (X (G.boxLabel i b)) = .node (G.exitOf hc_term).1 := by
  subst hbc
  have hre : (G.compRun (G.boxLabel i b) t).IsRootExit := by rw [hcr]; exact ⟨rfl, hex⟩
  have hT : G.firstExitTime hc_term = t := le_antisymm
    (by by_contra h; exact G.not_isRootExit_of_lt_firstExitTime hc_term (not_le.mp h) hre)
    (by by_contra h; exact hpre _ (not_le.mp h) (G.firstExitTime_isRootExit hc_term))
  obtain ⟨_, hqE⟩ := G.compRun_firstExitTime hc_term
  rw [hT, hcr] at hqE; injection hqE with _ _ hv _; exact ⟨hT, hv⟩

private theorem pushPrefix_entry_le {i c : Fin k} {b : G.Box i} (hbc : G.boxLabel i b = c)
    (β : G.CallStack 0 i) (q : G.SwitchPos i) {n : ℕ}
    (h : G.mainRun n = G.pushPrefix (β.snoc b q) (G.initState (G.boxLabel i b))) :
    G.firstEntryTime c ≤ (n : ℕ∞) := by
  subst hbc; apply sInf_le; refine ⟨n, rfl, ?_⟩; rw [h]; exact ⟨rfl, rfl⟩

private theorem computeIncPair_of_exit {X : G.RecFlow} (hnc : ¬G.IsCompleteRSF X)
    (hnl : ¬G.IsLassoedRSF X) {b : G.Box (G.prevPendingComp X)}
    (hbc : G.boxLabel (G.prevPendingComp X) b = G.activeComp X)
    (hvi : G.currVertex (G.prevPendingComp X) (X (G.prevPendingComp X)) = .callPort b)
    (d : G.ExitNode (G.boxLabel (G.prevPendingComp X) b))
    (hvc : G.currVertex (G.boxLabel (G.prevPendingComp X) b)
      (X (G.boxLabel (G.prevPendingComp X) b)) = .node d.1) :
    G.computeIncPair X = some ⟨G.prevPendingComp X, (.callPort b, .retPort b d)⟩ := by
  simp only [computeIncPair_apply]; rw [ite_eq_right (not_or.mpr ⟨hnc, hnl⟩)]
  have hns : ¬(G.currVertex (G.activeComp X) (X (G.activeComp X))).IsSource := by
    rw [← hbc, hvc]; exact fun h => h d.2
  rw [dite_eq_right hns]
  generalize hv0 : G.currVertex (G.activeComp X) (X (G.activeComp X)) = v0 at hns ⊢
  cases v0 with
  | node dn =>
    dsimp only
    have hdn : dn ∈ G.exits (G.activeComp X) := not_not.mp hns
    rw [dite_eq_left hdn, hvi]; dsimp only; rw [dite_eq_left hbc, Option.some.injEq]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (congrArg (CompVertex.retPort b) ?_)))
    exact (fun z (hz : G.boxLabel (G.prevPendingComp X) b = z) (dz : G.Node z)
      (hdz : dz ∈ G.exits z) (hvz : G.currVertex z (X z) = .node dz) =>
      show (hz ▸ (⟨dz, hdz⟩ : G.ExitNode z)) = d by
        subst hz; exact Subtype.ext (CompVertex.node.inj (hvz.symm.trans hvc))) _ hbc dn hdn hv0
  | callPort bc =>
    exact (hnl (G.mem_pendingComps_iff.mpr (by rw [hv0]; trivial))).elim
  | retPort _ _ => exact (hns trivial).elim

/-- Advancing `LineRunMilestone m τ X` either stays at `X` for all `t ≥ τ` (when `X` is complete or
lassoed) or reaches `LineRunMilestone (m + 1) τ' X'` with `recRunProfile t = X` for all
`τ ≤ t < τ'`. -/
theorem milestone_advance {m τ : ℕ} {X : G.RecFlow} (hm : G.LineRunMilestone m τ X) :
    ((G.IsCompleteRSF X ∨ G.IsLassoedRSF X) →
      G.recFlowLine (m + 1) = none ∧ ∀ t ≥ τ, G.recRunProfile t = X) ∧
    ((¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X) →
      ∃ τ' X', τ < τ' ∧ G.LineRunMilestone (m + 1) τ' X' ∧
        ∀ t, τ ≤ t → t < τ' → G.recRunProfile t = X) := by
  have hX : G.IsRunLikeRSF X := (G.recFlowLine_isRunLikeRSF hm.line_eq).1
  obtain ⟨j, hj⟩ := hX.pendingChain
  let r := (G.pendingComps X).card
  set c := G.activeComp X
  have hact_c : c = j (Fin.last r) := hj.activeComp_eq
  -- Helper freezing `recRunProfile` when `mainRun` stays constant (complete) or loops in a lasso.
  refine ⟨fun hcl => ?_, fun ⟨hnc, hnl⟩ => ?_⟩
  · refine ⟨by simp only [recFlowLine_succ, hm.line_eq, Option.bind_some,
      hX.computeIncPair_spec.1 hcl, Option.map_none], ?_⟩
    rcases hcl with hcomp | hlasso
    · have hcur := hm.cursor_sync
      dsimp only at hcur
      rw [ite_eq_left hcomp] at hcur
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hm.profile_eq
      | succ n htn ih =>
        rw [G.recRunProfile_succ_unchanged, ih]
        intro l hfv
        exfalso
        obtain ⟨s, hs, hsn, hnT, -, hcl_n, -⟩ := hfv
        have hstay : G.mainRun (n + 1) = G.mainRun τ :=
          G.compRun_eq_of_isRootExit hcur (by omega)
        have hl0 : l = 0 := by
          rw [hstay] at hcl_n
          rcases hgt : G.mainRun τ with ⟨c0, st0, v0, q0⟩
          rw [hgt] at hcur hcl_n
          obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero st0 hcur.1
          exact hcl_n.symm
        subst hl0
        have hT0 : G.firstCompExitTime 0 ≤ (τ : ℕ∞) := by
          apply sInf_le
          refine ⟨τ, rfl, ?_, hcur.2⟩
          have hd0 := hcur.1
          rcases hgt : G.mainRun τ with ⟨c0, st0, v0, q0⟩
          rw [hgt] at hd0
          obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero st0 hd0; rfl
        have : ((n + 1 : ℕ) : ℕ∞) ≤ (τ : ℕ∞) := by
          simpa only [Nat.cast_add, Nat.cast_one] using hnT.trans hT0
        rw [Nat.cast_le] at this; omega
    · have hnc : ¬G.IsCompleteRSF X := fun hc => hX.not_complete_and_lassoed ⟨hc, hlasso⟩
      have hcc_n : c ∉ G.completeComps X :=
        Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X) hlasso
      have hcur := hm.cursor_sync
      dsimp only at hcur
      rw [ite_eq_right hnc, ite_eq_right hcc_n, ite_eq_left (.inr hlasso)] at hcur
      obtain ⟨s_i, hs_i, hsi_le, hfv_i⟩ := hcur
      set i := G.prevPendingComp X
      obtain ⟨a_i, β_i, q_i, _, hai_le, hact_i, hmain_si, _, hgap_i, _, hcri, hmai, _, _⟩ :=
        hm.visited_sync i s_i hs_i hsi_le
      have hai_eq : τ = a_i := by
        by_contra hne; exact hgap_i τ (by omega) le_rfl hfv_i
      rw [← hai_eq] at hcri hmai hgap_i
      have hr_pos : 0 < r := by
        obtain ⟨m₀, -⟩ := (hj.2.2.2.1 c).mp hlasso
        exact lt_of_le_of_lt (Nat.zero_le _) m₀.isLt
      have hi_step : G.pendingNext X i = some c := by
        have hi_eq : i = j ⟨r - 1, by omega⟩ := by
          unfold i; simp only [prevPendingComp_apply]; rw [hj.iter_eq (r -
            1) (by omega), Option.getD_some]
        rw [hi_eq]; exact (hj.step_eq ⟨r - 1, by omega⟩).trans
          (by rw [hact_c]; congr 2
              exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
      simp only [pendingNext_apply] at hi_step
      rcases hvi : G.currVertex i (X i) with _ | b | _ <;> rw [hvi] at hi_step
      · cases hi_step
      · simp only [Option.some.injEq] at hi_step
        rw [hvi] at hmai
        have hc_nz : X c ≠ G.zeroCompFlow c := fun hz => by
          have := G.mem_pendingComps_iff.mp hlasso
          rw [hz, currVertex_zeroCompFlow] at this; exact this
        have hSc_le : G.firstEntryTime c ≤ (τ : ℕ∞) := by
          by_contra hgt; exact hc_nz (hm.unvisited_zero c (not_le.mp hgt))
        obtain ⟨s_c, hs_c, hsc_le⟩ : ∃ s_c : ℕ, G.firstEntryTime c = s_c ∧ s_c ≤ τ := by
          cases hz : G.firstEntryTime c with
          | top => exact (ENat.natCast_ne_top τ (top_le_iff.mp (hz ▸ hSc_le))).elim
          | coe sc => exact ⟨sc, rfl, Nat.cast_le.mp (hz ▸ hSc_le)⟩
        obtain ⟨_, β_c, _, _, _, _, hmain_sc, _, _, _, _, _, _, _⟩ :=
          hm.visited_sync c s_c hs_c hsc_le
        obtain ⟨β₁, hβ₁_dep, hstep1⟩ : ∃ β₁ : G.CallStack 0 c,
            β₁.depth = β_i.depth + 1 ∧ G.mainRun (τ + 1) = G.pushPrefix β₁ (G.initState c) := by
          have hs1 : G.mainRun (τ + 1) =
              G.pushPrefix (β_i.snoc b q_i) (G.initState (G.boxLabel i b)) :=
            (G.compRun_succ 0 τ).trans (by rw [← mainRun_eq_compRun, hmai]; rfl)
          exact (fun z (hz : z = c) (βz : G.CallStack 0 z) (hd : βz.depth = β_i.depth + 1)
            (h1 : G.mainRun (τ + 1) = G.pushPrefix βz (G.initState z)) => by
              subst z; exact ⟨βz, hd, h1⟩) _ hi_step (β_i.snoc b q_i) (CallStack.depth_snoc ..) hs1
        have hnc_term : ¬G.CompTerminates c := by
          intro hct
          have hT_c := (G.firstCompExitTime_eq hs_c).1 hct
          -- If `s_c + firstExitTime hct ≤ τ`, then `c` already exited at `s_c + firstExitTime hct ≤
          -- τ`,
          -- forcing `currVertex c (X c)` to be an exit, contradicting `c ∈ J_X`!
          by_cases hle_τ : s_c + G.firstExitTime hct ≤ τ
          · obtain ⟨a_c, β_c', q_c, hsc_a, hac_τ, _, hms', hfv_ac, hgap_c, hpre_ac, hcr_ac, _, _,
            _⟩ :=
              hm.visited_sync c s_c hs_c hsc_le
            have hfv_T : G.IsFirstVisitTime c (s_c + G.firstExitTime hct) :=
              (G.isFirstVisitTime_iff hs_c hms' _).mpr
                ⟨by omega, fun u hu => G.not_isRootExit_of_lt_firstExitTime hct (by omega),
                 by rw [Nat.add_sub_cancel_left]; exact (G.firstExitTime_isRootExit hct).1⟩
            have hac_eq : a_c = s_c + G.firstExitTime hct := by
              apply le_antisymm
              · by_contra hgt
                exact hpre_ac (G.firstExitTime hct) (by omega) (G.firstExitTime_isRootExit hct)
              · by_contra hlt
                exact hgap_c _ (by omega) hle_τ hfv_T
            have hre_ac := G.firstExitTime_isRootExit hct
            rw [show G.firstExitTime hct = a_c - s_c by omega, hcr_ac] at hre_ac
            exact CompVertex.not_isExit_of_isCall (G.mem_pendingComps_iff.mp hlasso) hre_ac.2
          · -- `s_c ≤ τ < s_c + firstExitTime hct`, so `mainRun (τ + 1)` splits via `β_c` and
            -- `compRun c` reaches `c` on a non-empty stack `(β_i.snoc b q_i) \ β_c`, violating
            -- strict decrease of `firstExitTime`!
            have hrun_sc : G.mainRun (τ + 1) = G.pushPrefix β_c (G.compRun c (τ + 1 - s_c)) := by
              conv_lhs => rw [show τ + 1 = s_c + (τ + 1 - s_c) by omega]
              rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c,
                Function.iterate_add_apply, ← compRun_eq_iterate,
                ← mainRun_eq_compRun, hmain_sc]
              exact G.step_iter_pushPrefix (s := τ + 1 - s_c) β_c fun u hu =>
                G.not_isRootExit_of_lt_firstExitTime hct (by omega)
            have hpos_m : 0 < τ + 1 - s_c := by omega
            have hdep_gt : β_c.depth < β₁.depth := by
              have hrun_τ : G.mainRun τ = G.pushPrefix β_c (G.compRun c (τ - s_c)) := by
                conv_lhs => rw [show τ = s_c + (τ - s_c) by omega]
                rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c,
                  Function.iterate_add_apply, ← compRun_eq_iterate,
                  ← mainRun_eq_compRun, hmain_sc]
                exact G.step_iter_pushPrefix (s := τ - s_c) β_c fun u hu =>
                  G.not_isRootExit_of_lt_firstExitTime hct (by omega)
              have hd := congrArg (fun st : G.State 0 => st.stack.depth) (hmai.symm.trans hrun_τ)
              simp only [pushPrefix_stack_depth] at hd; omega
            obtain ⟨c', β', s', hact', -, hdep', hdec'⟩ := G.compRun_decompose c (τ + 1 - s_c)
            have hc'c : c' = c := by
              have hcc : (G.compRun c' s').curr = c' := by
                rcases hcs : G.compRun c' s' with ⟨_, stk, _, _⟩
                rw [hcs] at hdep'
                obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hdep'; rfl
              have := congrArg State.curr (hstep1.symm.trans hrun_sc)
              rw [hdec'] at this; exact hcc.symm.trans this.symm
            subst c'
            have hβ'_pos : 0 < β'.depth := by
              have hd := congrArg (fun st : G.State 0 => st.stack.depth) (hstep1.symm.trans hrun_sc)
              rw [hdec'] at hd
              simp only [pushPrefix_stack_depth, initState_eq_mk, CallStack.depth_nil, hdep',
                add_zero] at hd; omega
            have hanti : ∀ {z : Fin k} {p : G.CallStack c z}, G.ActiveStack p → 0 < p.depth →
                ∃ hz : G.CompTerminates z, G.firstExitTime hz < G.firstExitTime hct := by
              intro z p hp; induction hp with
              | nil => intro h; simp only [CallStack.depth_nil] at h; omega
              | @snoc j0 p0 b0 q0 _ hcall ih =>
                intro _; obtain ⟨sc0, hpr0, hsc0⟩ := hcall
                rcases Nat.eq_zero_or_pos p0.depth with h0 | hp0
                · obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero p0 h0
                  obtain ⟨hz, hle⟩ := G.firstExitTime_callee_lt hsc0 hpr0 hct
                  exact ⟨hz, by omega⟩
                · obtain ⟨hj0, hlt0⟩ := ih hp0
                  obtain ⟨hz, hle⟩ := G.firstExitTime_callee_lt hsc0 hpr0 hj0
                  exact ⟨hz, by omega⟩
            obtain ⟨_, hlt⟩ := hanti hact' hβ'_pos
            exact lt_irrefl _ hlt
        set P := τ + 1 - s_c
        have hP_pos : 0 < P := by omega
        have hrun_sc_all : ∀ u, G.mainRun (s_c + u) = G.pushPrefix β_c (G.compRun c u) := by
          intro u
          rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c, Function.iterate_add_apply,
            ← compRun_eq_iterate,
            ← mainRun_eq_compRun, hmain_sc]
          exact G.step_iter_pushPrefix (s := u) β_c fun w _ hre =>
            hnc_term ((G.compTerminates_iff_exists_isRootExit c).mpr ⟨w, hre⟩)
        have hdep_strict : β_c.depth < β₁.depth := by
          have heq_τ : G.mainRun τ = G.pushPrefix β_c (G.compRun c (τ - s_c)) := by
            have h0 := hrun_sc_all (τ - s_c)
            rwa [show s_c + (τ - s_c) = τ by omega] at h0
          have hd := congrArg (fun st : G.State 0 => st.stack.depth) (hmai.symm.trans heq_τ)
          simp only [pushPrefix_stack_depth] at hd; omega
        have hloop_state : ∀ u : ℕ, ∃ (r_u : ℕ), r_u < P ∧
            (G.mainRun (τ + 1 + u)).curr = (G.mainRun (s_c + r_u)).curr ∧
            (G.mainRun (s_c + r_u)).stack.depth < (G.mainRun (τ + 1 + u)).stack.depth := by
          have hP_eq : G.pushPrefix β_c (G.compRun c P) = G.pushPrefix β₁ (G.initState c) := by
            rw [← hrun_sc_all P, show s_c + P = τ + 1 by omega, hstep1]
          obtain ⟨c1, δ, s1, _, _, hds1, hdecP⟩ := G.compRun_decompose c P
          have hc1 : c1 = c := by
            have hcc : (G.compRun c1 s1).curr = c1 := by
              rcases hcs : G.compRun c1 s1 with ⟨_, stk, _, _⟩
              rw [hcs] at hds1; obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hds1; rfl
            have := congrArg State.curr hP_eq; rw [hdecP] at this; exact hcc.symm.trans this
          subst c1
          have hδ_pos : 0 < δ.depth := by
            have := congrArg (fun st : G.State 0 => st.stack.depth) hP_eq
            rw [hdecP] at this
            simp only [pushPrefix_stack_depth, hds1, initState_eq_mk, CallStack.depth_nil,
              add_zero] at this; omega
          have hcompP : G.compRun c P = G.pushPrefix δ (G.initState c) := by
            rcases hcs1 : G.compRun c s1 with ⟨_, stk1, v1, q1⟩
            rw [hcs1] at hds1 hdecP
            obtain ⟨rfl, rfl⟩ := CallStack.eq_nil_of_depth_eq_zero stk1 hds1
            rw [hdecP] at hP_eq
            have hv : v1 = .node (G.entry c) := by
              dsimp only [pushPrefix_mk, initState_eq_mk] at hP_eq; injection hP_eq with _ _ hv _
            have hq : q1 = G.initSwitch c := by
              dsimp only [pushPrefix_mk, initState_eq_mk] at hP_eq; injection hP_eq with _ _ _ hq
            subst hv hq; exact hdecP
          have hpow : ∀ q_num : ℕ, ∃ β_q : G.CallStack 0 c,
              β_c.depth < β_q.depth ∧
              G.mainRun (τ + 1 + P * q_num) = G.pushPrefix β_q (G.initState c) := by
            intro q_num; induction q_num with
            | zero => exact ⟨β₁, hdep_strict, hstep1⟩
            | succ q_num ihq =>
              obtain ⟨β_q, hlt_q, hmq⟩ := ihq
              refine ⟨β_q.append δ, by rw [CallStack.depth_append]; omega, ?_⟩
              rw [Nat.mul_succ, ← Nat.add_assoc, mainRun_eq_compRun, compRun_eq_iterate,
                Nat.add_comm (τ + 1 +
                  P * q_num) P, Function.iterate_add_apply, ← compRun_eq_iterate,
                ← mainRun_eq_compRun, hmq, G.step_iter_pushPrefix (s := P) β_q (fun w _ hre =>
                  hnc_term ((G.compTerminates_iff_exists_isRootExit c).mpr ⟨w, hre⟩)),
                hcompP, pushPrefix_pushPrefix]
          intro u
          obtain ⟨β_q, hlt_q, hmq⟩ := hpow (u / P)
          have hmu : G.mainRun (τ + 1 + u) = G.pushPrefix β_q (G.compRun c (u % P)) := by
            conv_lhs => rw [← Nat.div_add_mod u P, ← Nat.add_assoc]
            rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm _ (u % P),
              Function.iterate_add_apply,
              ← compRun_eq_iterate, ← mainRun_eq_compRun, hmq]
            exact G.step_iter_pushPrefix (s := u % P) β_q fun w _ hre =>
              hnc_term ((G.compTerminates_iff_exists_isRootExit c).mpr ⟨w, hre⟩)
          refine ⟨u % P, Nat.mod_lt u hP_pos, by rw [hmu, hrun_sc_all (u % P)]; rfl, ?_⟩
          rw [hmu, hrun_sc_all (u % P), pushPrefix_stack_depth, pushPrefix_stack_depth]; omega
        have hno_fv_after : ∀ u (l : Fin k), ¬G.IsFirstVisitTime l (τ + 1 + u) := by
          intro u l hfv
          obtain ⟨s_l, hs_l, _, hnT_l, hc_sl, hcl, hstk⟩ := hfv
          obtain ⟨r_u, hr_lt, hcurr_eq, hdep_lt⟩ := hloop_state u
          have hsl_le : s_l ≤ s_c + r_u := by
            by_contra hgt
            obtain ⟨_, -, -, hbef⟩ := G.firstEntryTime_spec hs_l
            exact hbef (s_c + r_u) (by omega) (hcurr_eq ▸ hcl)
          have hdep_sl : (G.mainRun s_l).stack.depth ≤ (G.mainRun (s_c + r_u)).stack.depth := by
            obtain ⟨β_l, -, hmain_sl, -⟩ := G.firstEntryTime_spec hs_l
            by_cases hlt_T : ((s_c + r_u : ℕ) : ℕ∞) ≤ G.firstCompExitTime l
            · have hpre : ∀ w < s_c + r_u - s_l, ¬(G.compRun l w).IsRootExit := by
                intro w hw hre
                have hl_t : G.CompTerminates l :=
                  (G.compTerminates_iff_exists_isRootExit l).mpr ⟨w, hre⟩
                rw [(G.firstCompExitTime_eq hs_l).1 hl_t, Nat.cast_le] at hlt_T
                exact G.not_isRootExit_of_lt_firstExitTime hl_t (by omega) hre
              have hst : G.mainRun (s_c + r_u) =
                  G.pushPrefix β_l (G.compRun l (s_c + r_u - s_l)) := by
                conv_lhs => rw [show s_c + r_u = s_l + (s_c + r_u - s_l) by omega]
                rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_l,
                  Function.iterate_add_apply, ← compRun_eq_iterate,
                  ← mainRun_eq_compRun, hmain_sl]
                exact G.step_iter_pushPrefix (s := s_c + r_u - s_l) β_l hpre
              rw [hst, hmain_sl, pushPrefix_stack_depth, pushPrefix_stack_depth]
              dsimp only [initState_eq_mk, CallStack.depth_nil]; omega
            · exfalso
              have hlt' : ((τ + 1 + u : ℕ) : ℕ∞) < ((s_c + r_u : ℕ) : ℕ∞) :=
                lt_of_le_of_lt hnT_l (not_le.mp hlt_T)
              rw [Nat.cast_lt] at hlt'; omega
          have hdep_eq : (G.mainRun (τ + 1 + u)).stack.depth = (G.mainRun s_l).stack.depth := by
            revert hcl hc_sl hstk
            rcases G.mainRun (τ + 1 + u) with ⟨c1, st1, _, _⟩
            rcases G.mainRun s_l with ⟨c2, st2, _, _⟩
            dsimp only; rintro rfl rfl h; exact congrArg CallStack.depth (eq_of_heq h)
          omega
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hm.profile_eq
        | succ n htn ih =>
          rw [G.recRunProfile_succ_unchanged fun l hfv =>
            (hno_fv_after (n - τ) l (by rwa [show τ + 1 + (n - τ) = n + 1 by omega])).elim, ih]
      · cases hi_step
  · -- Active step: `X` is neither complete nor lassoed.
    obtain ⟨p, hci, hpm, hX', _⟩ := hX.computeIncPair_spec.2 ⟨hnc, hnl⟩
    set X' := G.addFlow X (G.unitFlow p.1 p.2)
    have hline' : G.recFlowLine (m + 1) = some X' := by
      simp only [recFlowLine_succ, hm.line_eq, Option.bind_some, hci, Option.map_some, X']
    -- Helper executing a single source step in `c` from a time `t₀ ≥ τ` where `mainRun t₀` is at
    -- `c`'s latest first-visit state (and `recRunProfile t = X` on `[τ, t₀]`).
    have hdo_source : ∀ (t₀ s_c : ℕ) (hs : (G.currVertex c (X c)).IsSource),
        τ ≤ t₀ → (∀ t, τ ≤ t → t ≤ t₀ → G.recRunProfile t = X) →
        G.firstEntryTime c = s_c → s_c ≤ t₀ → G.IsFirstVisitTime c t₀ →
        (∀ l, l ≠ c → (t₀ : ℕ∞) < G.firstEntryTime l → X l = G.zeroCompFlow l) →
        (∀ (l : Fin k) (s : ℕ), G.firstEntryTime l = s → s ≤ t₀ →
          ∃ (a : ℕ) (β : G.CallStack 0 l) (q : G.SwitchPos l),
            s ≤ a ∧ a ≤ t₀ ∧ G.ActiveStack β ∧
            G.mainRun s = G.pushPrefix β (G.initState l) ∧
            G.IsFirstVisitTime l a ∧
            (∀ n, a < n → n ≤ t₀ → ¬G.IsFirstVisitTime l n) ∧
            (∀ u < a - s, ¬(G.compRun l u).IsRootExit) ∧
            G.compRun l (a - s) = ⟨l, .nil, G.currVertex l (X l), q⟩ ∧
            G.mainRun a = ⟨l, β, G.currVertex l (X l), q⟩ ∧
            G.SwitchMatchesFlow l (X l) q ∧
            FuncDigraph.iter (G.compSummaryStep l) (G.compFlowVal l (X l))
              (G.entryVertex l, G.initSwitch l) = some (G.currVertex l (X l), q)) →
        ∃ τ' Y, τ < τ' ∧ G.LineRunMilestone (m + 1) τ' Y ∧
          ∀ t, τ ≤ t → t < τ' → G.recRunProfile t = X := by
      intro t₀ s_c hs hτt₀ hprof_eq hs_c hs_le hfv_t₀ hunv hvis
      obtain ⟨a_c, β_c, q_c, _, hac_le, hact_bc, hmain_sc, _, hgap_c, hpre_c, hcrc, hmac, hsw_c,
        hiter_c⟩ := hvis c s_c hs_c hs_le
      have hac_eq : a_c = t₀ := by by_contra hne; exact hgap_c t₀ (by omega) le_rfl hfv_t₀
      subst a_c
      let u : G.Source c := ⟨G.currVertex c (X c), hs⟩
      let w := (G.succ c (q_c u) u).1
      have hw_next : G.nextSwitchDest c (X c) u = w :=
        G.nextSwitchDest_of_switchMatchesFlow hsw_c u
      have hp_eq : p = ⟨c, (u.1, w)⟩ := by
        have hci0 := hci; simp only [computeIncPair_apply] at hci0
        rw [ite_eq_right (not_or.mpr ⟨hnc, hnl⟩)] at hci0
        rw [dite_eq_left hs, Option.some.injEq] at hci0
        exact hci0.symm.trans (Sigma.ext rfl (heq_of_eq (Prod.ext rfl hw_next)))
      have hnre_t₀ : ¬(G.compRun c (t₀ - s_c)).IsRootExit := by
        rw [hcrc]; exact fun h => CompVertex.not_isExit_of_isSource hs h.2
      have hpre_1 : ∀ x < t₀ + 1 - s_c, ¬(G.compRun c x).IsRootExit := by
        intro x hx
        rcases lt_or_eq_of_le (show x ≤ t₀ - s_c by omega) with hlt | rfl
        · exact hpre_c x hlt
        · exact hnre_t₀
      have hcrc_1 : G.compRun c (t₀ + 1 - s_c) = ⟨c, .nil, w, G.flip c u q_c⟩ := by
        rw [show t₀ + 1 - s_c = (t₀ - s_c) + 1 by omega, compRun_succ, hcrc]
        rcases hu_eq : G.currVertex c (X c) with n | _ | ⟨b, d⟩
        · have hn : n ∉ G.exits c := by
            have : (G.currVertex c (X c)).IsSource := hs; rwa [hu_eq] at this
          have hsub : (⟨.node n, hn⟩ : G.Source c) = u := Subtype.ext hu_eq.symm
          simp only [step_apply, hn, ↓reduceDIte]; rw [hsub]
        · have : (G.currVertex c (X c)).IsSource := hs; rw [hu_eq] at this; exact this.elim
        · have hsub : (⟨.retPort b d, trivial⟩ : G.Source c) = u := Subtype.ext hu_eq.symm
          simp only [step_apply]; rw [hsub]
      have hmac_1 : G.mainRun (t₀ + 1) = ⟨c, β_c, w, G.flip c u q_c⟩ := by
        have hst : G.mainRun (s_c + (t₀ + 1 - s_c)) =
            G.pushPrefix β_c (G.compRun c (t₀ + 1 - s_c)) := by
          rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c, Function.iterate_add_apply,
            ← compRun_eq_iterate,
            ← mainRun_eq_compRun, hmain_sc]
          exact G.step_iter_pushPrefix (s := t₀ + 1 - s_c) β_c hpre_1
        rw [show s_c + (t₀ + 1 - s_c) = t₀ + 1 by omega, hcrc_1] at hst
        exact hst
      have hfv_1 : G.IsFirstVisitTime c (t₀ + 1) :=
        (G.isFirstVisitTime_iff hs_c hmain_sc (t₀ + 1)).mpr
          ⟨by omega, hpre_1, by rw [hcrc_1]; rfl⟩
      have hva : G.runVertexAt c t₀ = some u.1 := by
        simp only [runVertexAt_apply]; rw [hmac]; exact dite_eq_left rfl
      have hvw : G.runVertexAt c (t₀ + 1) = some w := by
        simp only [runVertexAt_apply]; rw [hmac_1]; exact dite_eq_left rfl
      have he_mem : (u.1, w) ∈ G.flowEdges c := hw_next ▸ G.nextSwitchEdge_mem_flowEdges c (X c) u
      have hprof_1 : G.recRunProfile (t₀ + 1) = X' := by
        rw [G.recRunProfile_succ_step le_rfl hfv_t₀ (fun n h1 h2 => by omega) hfv_1 hva hvw he_mem,
          hprof_eq t₀ hτt₀ le_rfl, show X' = G.addFlow X (G.unitFlow c (u.1, w)) by
            dsimp only [X']; rw [hp_eq]]
      have hXc_eq : X' c = G.addCompFlow (X c) (G.unitCompFlow c (u.1, w)) := by
        change G.addFlow X (G.unitFlow p.1 p.2) c = _
        rw [hp_eq]; simp only [addFlow_apply, unitFlow_self]
      have hother : ∀ l ≠ c, X' l = X l := fun l hl => by
        change G.addFlow X (G.unitFlow p.1 p.2) l = _; rw [hp_eq]
        funext e'; simp only [addFlow_apply, G.unitFlow_of_ne (u.1, w) hl, addCompFlow_apply,
          zeroCompFlow_apply,
          add_zero]
      have hcurr_c' : G.currVertex c (X' c) = w := by
        have hsf_u : G.IsCompSwitchingFlowTo c (X c) u.1 := (hX.rsf.comp c).spec
        have h1 := (hsf_u.inc_source (hX.compLue c)).1.currVertex_eq
        rwa [hw_next, ← hXc_eq] at h1
      have hval_c' : G.compFlowVal c (X' c) = G.compFlowVal c (X c) + 1 := by
        have hfv_eq : G.flowVal X' = G.flowVal X + 1 := by
          change G.flowVal (G.addFlow X (G.unitFlow p.1 p.2)) = _; rw [hp_eq]
          exact G.flowVal_add_unit X he_mem
        have hsum : ∀ Y : G.RecFlow, G.flowVal Y = G.compFlowVal c (Y c) +
            (Finset.univ.erase c).sum fun l => G.compFlowVal l (Y l) :=
          fun Y => (Finset.add_sum_erase Finset.univ (fun l => G.compFlowVal l (Y l))
            (Finset.mem_univ c)).symm
        have hrest : ((Finset.univ.erase c).sum fun l => G.compFlowVal l (X' l)) =
            (Finset.univ.erase c).sum fun l => G.compFlowVal l (X l) :=
          Finset.sum_congr rfl fun l hl => by rw [hother l (Finset.ne_of_mem_erase hl)]
        rw [hsum X', hsum X, hrest] at hfv_eq; omega
      refine ⟨t₀ + 1, X', by omega, ⟨hline', hprof_1, fun l hlt => ?_, fun l s hs_l hsl => ?_, ?_⟩,
        fun t h1 h2 => hprof_eq t h1 (by omega)⟩
      · have hlc : l ≠ c := fun h => by subst h; rw [hs_c, Nat.cast_lt] at hlt; omega
        rw [hother l hlc]; exact hunv l hlc (lt_trans (Nat.cast_lt.mpr (by omega)) hlt)
      · by_cases hlc : l = c
        · subst hlc
          cases ENat.natCast_inj.mp (hs_c.symm.trans hs_l)
          refine ⟨t₀ + 1, β_c, G.flip c u q_c, by omega, le_rfl, hact_bc, hmain_sc, hfv_1,
            fun _ h1 h2 => by omega, hpre_1, hcurr_c' ▸ hcrc_1, hcurr_c' ▸ hmac_1, ?_, ?_⟩
          · rw [hXc_eq]; exact G.switchMatchesFlow_step_source hsw_c u
          · rw [hval_c', FuncDigraph.iter_succ, hiter_c, Option.bind_some, hcurr_c']
            simp only [compSummaryStep_apply]; rw [dite_eq_left hs]
        · have hsl_t₀ : s ≤ t₀ := by
            rcases lt_or_eq_of_le hsl with hlt | rfl
            · omega
            · exfalso
              obtain ⟨_, -, hm_s, -⟩ := G.firstEntryTime_spec hs_l
              have : (G.mainRun (t₀ + 1)).curr = l := by rw [hm_s]; rfl
              rw [hmac_1] at this; exact hlc this.symm
          obtain ⟨a, β, q, hsa, hat₀, hact_b, hms, hfva, hgapa, hprea, hcra, hmaa, hswa, hitera⟩ :=
            hvis l s hs_l hsl_t₀
          have hnf1 : ¬G.IsFirstVisitTime l (t₀ + 1) := fun hf =>
            hlc (by have := hf.choose_spec.2.2.2.2.1; rw [hmac_1] at this; exact this.symm)
          rw [hother l hlc]
          exact ⟨a, β, q, hsa, by omega, hact_b, hms, hfva, fun n h1 h2 => by
              rcases lt_or_eq_of_le h2 with hlt | rfl
              · exact hgapa n h1 (by omega)
              · exact hnf1,
            hprea, hcra, hmaa, hswa, hitera⟩
      · dsimp only
        rcases hw_eq : w with nw | bw | ⟨bw, dw⟩
        · have hnext_eq : G.pendingNext X' = G.pendingNext X := by
            funext l
            by_cases hl : l = c
            · subst hl
              have hn2 : G.pendingNext X c = none := by
                rw [← Option.not_isSome_iff_eq_none, G.pendingNext_isSome_iff]; exact hnl
              rw [hn2]; simp only [pendingNext_apply, hcurr_c', hw_eq]
            · simp only [pendingNext_apply, hother l hl]
          have hJ_eq : G.pendingComps X' = G.pendingComps X := by
            ext l; simp only [← G.pendingNext_isSome_iff, hnext_eq]
          have hact' : G.activeComp X' = c := by simp only [activeComp_apply, hnext_eq, hJ_eq, c]
          rw [hact']
          split_ifs with hcomp' hcc' hcond'
          · have hc0 : c = 0 := by
              by_contra hc0
              have := G.mem_completeComps_iff.mp hcomp'
              rw [hother 0 (Ne.symm hc0)] at this
              exact hnc (G.mem_completeComps_iff.mpr this)
            have hS0 : G.firstEntryTime 0 = ((0 : ℕ) : ℕ∞) :=
              le_antisymm (sInf_le ⟨0, rfl, rfl, rfl⟩) zero_le
            have hs0 : s_c = 0 := ENat.natCast_inj.mp (hs_c.symm.trans (hc0.symm ▸ hS0))
            have hβ0 : β_c.depth = 0 := by
              have hd := congrArg (fun st : G.State 0 => st.stack.depth) (hs0 ▸ hmain_sc)
              simp only [mainRun_eq_compRun, compRun_zero, pushPrefix_stack_depth, initState_eq_mk,
                CallStack.depth_nil, add_zero] at hd
              exact hd.symm
            refine ⟨by rw [hmac_1]; exact hβ0, ?_⟩
            rw [hmac_1]; dsimp only; rw [← hcurr_c']
            exact G.mem_completeComps_iff.mp (by rwa [hc0])
          · exact .inl ⟨s_c, hs_c, by omega, hfv_1⟩
          · exfalso
            rcases hcond' with hlt | hll'
            · rw [hs_c, Nat.cast_lt] at hlt; omega
            · rw [isLassoedRSF_iff, hact', mem_pendingComps_iff, hcurr_c', hw_eq] at hll'
              exact hll'
          · exact ⟨s_c, hs_c, by omega, hfv_1⟩
        · have hupd_p : G.pendingNext X' =
              Function.update (G.pendingNext X) c (some (G.boxLabel c bw)) := by
            funext l; by_cases hl : l = c
            · rw [hl, Function.update_self]; simp only [pendingNext_apply, hcurr_c', hw_eq]
            · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
          have hJ_eq : G.pendingComps X' = insert c (G.pendingComps X) := by
            ext l; rw [← G.pendingNext_isSome_iff, hupd_p, Finset.mem_insert,
              ← G.pendingNext_isSome_iff]
            by_cases hl : l = c
            · rw [hl, Function.update_self]; simp only [Option.isSome_some, true_or]
            · simp only [Function.update_of_ne hl, hl, false_or]
          have hcard : (G.pendingComps X').card = r + 1 := by
            rw [hJ_eq, Finset.card_insert_of_notMem hnl]
          have hit_r : FuncDigraph.iter (G.pendingNext X') r 0 = some c := by
            have : ∀ (n : ℕ) (hn : n ≤ r),
                FuncDigraph.iter (G.pendingNext X') n 0 = some (j ⟨n, Nat.lt_succ_of_le hn⟩) := by
              intro n hn; induction n with
              | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
              | succ n ih =>
                rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some, hupd_p]
                have hne : j ⟨n, by omega⟩ ≠ c := fun h =>
                  hnl ((hj.2.2.2.1 c).mpr ⟨⟨n, by omega⟩, h⟩)
                rw [Function.update_of_ne hne]; exact hj.step_eq ⟨n, by omega⟩
            exact hact_c ▸ this r le_rfl
          have hprev' : G.prevPendingComp X' = c := by
            simp only [prevPendingComp_apply]; rw [hcard, Nat.add_sub_cancel, hit_r,
              Option.getD_some]
          have hncomp' : ¬G.IsCompleteRSF X' := by
            have h0p : (0 : Fin k) ∈ G.pendingComps X' := by
              rw [hJ_eq]
              rcases Nat.eq_zero_or_pos r with h0 | hp
              · have hc0 : c = 0 := by rw [hact_c, ← hj.2.1]; congr 1; exact Fin.ext h0
                exact hc0 ▸ Finset.mem_insert_self c _
              · exact Finset.mem_insert_of_mem ((hj.2.2.2.1 0).mpr ⟨⟨0, hp⟩, hj.2.1⟩)
            exact Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X') h0p
          have hprev_fv : ∃ s : ℕ, G.firstEntryTime (G.prevPendingComp X') = s ∧ s ≤ t₀ + 1 ∧
              G.IsFirstVisitTime (G.prevPendingComp X') (t₀ + 1) := by
            rw [hprev']; exact ⟨s_c, hs_c, by omega, hfv_1⟩
          rw [ite_eq_right hncomp']
          by_cases hcc' : G.activeComp X' ∈ G.completeComps X'
          · rw [ite_eq_left hcc']; exact .inr hprev_fv
          · rw [ite_eq_right hcc', ite_eq_left ?_]
            · exact hprev_fv
            · by_cases hll' : G.IsLassoedRSF X'
              · exact .inr hll'
              · left; by_contra hge
                have hne_c : G.activeComp X' ≠ c := fun h =>
                  hll' (by simp only [isLassoedRSF_iff]; rw [h,
                    hJ_eq]; exact Finset.mem_insert_self c _)
                have hz : X (G.activeComp X') = G.zeroCompFlow _ := by
                  rcases hX.compStatus (G.activeComp X') with hp | hc' | hz | ha
                  · exact (hll' (by
                      simp only [isLassoedRSF_iff]; rw [hJ_eq]
                      exact Finset.mem_insert_of_mem hp)).elim
                  · exact (hcc' (by rw [mem_completeComps_iff, hother _ hne_c]
                                    exact G.mem_completeComps_iff.mp hc')).elim
                  · exact hz
                  · exact (hne_c ha).elim
                have hno : ¬(G.entryVertex (G.activeComp X')).IsExit := fun hex =>
                  hcc' (G.mem_completeComps_iff.mpr (by
                    rw [hother _ hne_c, hz, currVertex_zeroCompFlow]; exact hex))
                have hsrc_o : (G.entryVertex (G.activeComp X')).IsSource :=
                  (CompVertex.trichotomy _).elim id fun h =>
                    h.elim (fun hc => by cases hc) (fun hx => (hno hx).elim)
                have hle := not_lt.mp hge
                cases hza : G.firstEntryTime (G.activeComp X') with
                | top => exact ENat.natCast_ne_top _ (top_le_iff.mp (hza ▸ hle))
                | coe sa =>
                  have hsa1 : sa ≤ t₀ + 1 := Nat.cast_le.mp (hza ▸ hle)
                  obtain ⟨_, -, hms_a, -⟩ := G.firstEntryTime_spec hza
                  have hlt_t0 : sa < t₀ := by
                    have hne1 : sa ≠ t₀ + 1 := fun h => by
                      have hc1 : (G.mainRun (t₀ + 1)).curr = G.activeComp X' := by
                        rw [← h, hms_a]; rfl
                      rw [hmac_1] at hc1; exact hne_c hc1.symm
                    have hne0 : sa ≠ t₀ := fun h => by
                      have hc0 : (G.mainRun t₀).curr = G.activeComp X' := by
                        rw [← h, hms_a]; rfl
                      rw [hmac] at hc0; exact hne_c hc0.symm
                    omega
                  have hfv_s0 : G.IsFirstVisitTime (G.activeComp X') sa :=
                    (G.isFirstVisitTime_iff hza hms_a sa).mpr
                      ⟨le_rfl, fun _ h => by omega, by rw [Nat.sub_self]; rfl⟩
                  have hfv_s1 : G.IsFirstVisitTime (G.activeComp X') (sa + 1) :=
                    (G.isFirstVisitTime_iff hza hms_a (sa + 1)).mpr
                      ⟨by omega, fun x hx => by
                        obtain rfl : x = 0 := by omega
                        exact fun h => hno h.2,
                       by have hc1 := G.compRun_succ (G.activeComp X') 0
                          rw [Nat.add_sub_cancel_left, hc1, compRun_zero]
                          dsimp only [initState_eq_mk, step_apply]
                          exact congrArg (fun s : G.State _ => s.stack.depth)
                            (dite_eq_right hno)⟩
                  have hmem_e := G.s0_mem_flowEdges (G.activeComp X') ⟨G.entryVertex _, hsrc_o⟩
                  have hstep_s := G.recRunProfile_succ_step le_rfl hfv_s0
                    (fun _ h1 h2 => by omega) hfv_s1
                    (by simp only [runVertexAt_apply]; rw [hms_a]; exact dite_eq_left rfl)
                    (by
                      have hms1 : G.mainRun (sa + 1) = G.step (G.mainRun sa) := G.compRun_succ 0 sa
                      have hne_ex : G.entry (G.activeComp X') ∉ G.exits _ := hno
                      rw [hms_a] at hms1
                      simp only [pushPrefix_mk, initState_eq_mk, CallStack.append_nil, step_apply,
                        hne_ex,
                        ↓reduceDIte, initSwitch_apply, succ_false] at hms1
                      simp only [runVertexAt_apply]; rw [hms1]; exact dite_eq_left rfl)
                    hmem_e
                  have h1 : 0 < G.recRunProfile (sa + 1) (G.activeComp X')
                      (G.entryVertex _, (G.s0 _ ⟨G.entryVertex _, hsrc_o⟩).1) := by
                    rw [hstep_s]
                    simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
                      ↓reduceIte]; omega
                  have hmono : ∀ t1 t2, t1 ≤ t2 →
                      G.recRunProfile t1 (G.activeComp X')
                        (G.entryVertex _, (G.s0 _ ⟨G.entryVertex _, hsrc_o⟩).1) ≤
                      G.recRunProfile t2 (G.activeComp X')
                        (G.entryVertex _, (G.s0 _ ⟨G.entryVertex _, hsrc_o⟩).1) := by
                    intro t1 t2 h12; induction t2, h12 using Nat.le_induction with
                    | base => exact le_rfl
                    | succ n _ ihn =>
                      apply ihn.trans
                      simp only [recRunProfile_apply, hmem_e, ↓reduceIte, compVisitTimes_apply]
                      conv_rhs => rw [List.range_succ, List.filter_append]
                      have htail : ∀ (xs ys : List ℕ),
                          G.countEdgeSteps (G.activeComp X')
                            (G.entryVertex _, (G.s0 _ ⟨G.entryVertex _, hsrc_o⟩).1) xs ≤
                          G.countEdgeSteps (G.activeComp X')
                            (G.entryVertex _, (G.s0 _ ⟨G.entryVertex _, hsrc_o⟩).1) (xs ++ ys) := by
                        intro xs ys; induction xs with
                        | nil => exact Nat.zero_le _
                        | cons x rest ihr =>
                          cases rest with
                          | nil => simp only [countEdgeSteps_singleton]; exact Nat.zero_le _
                          | cons y rs =>
                            simp only [List.cons_append, countEdgeSteps_cons_cons]
                            exact Nat.add_le_add_left (ihr) _
                      exact htail _ _
                  have hpos := lt_of_lt_of_le h1 (hmono (sa + 1) t₀ (by omega))
                  rw [hprof_eq t₀ hτt₀ le_rfl, hz] at hpos; exact lt_irrefl 0 hpos
        · have hd0 : w.IsDest (G.entry c) := (G.succ c (q_c u) u).2
          have hr0 : w.IsReturn := by rw [hw_eq]; trivial
          exact (CompVertex.not_isReturn_of_isDest hd0 hr0).elim
    -- Helper executing a return transition across box `b` in `i = prevPendingComp X` at time
    -- `t₁ + 1` when `mainRun (t₁ + 1) = ⟨i, β_i, .retPort b dNode, q_i⟩`.
    have hdo_return : ∀ (t₁ s_i a_i : ℕ) (β_i : G.CallStack 0 (G.prevPendingComp X))
        (b : G.Box (G.prevPendingComp X)) (q_i : G.SwitchPos (G.prevPendingComp X))
        (hc_term : G.CompTerminates (G.boxLabel (G.prevPendingComp X) b)),
        G.boxLabel (G.prevPendingComp X) b = c →
        c ∈ G.completeComps X →
        G.currVertex (G.prevPendingComp X) (X (G.prevPendingComp X)) = .callPort b →
        G.currVertex (G.boxLabel (G.prevPendingComp X) b)
          (X (G.boxLabel (G.prevPendingComp X) b)) = .node (G.exitOf hc_term).1 →
        τ ≤ t₁ → (∀ t, τ ≤ t → t ≤ t₁ → G.recRunProfile t = X) →
        G.firstEntryTime (G.prevPendingComp X) = s_i → s_i ≤ a_i → a_i ≤ t₁ →
        G.ActiveStack β_i →
        G.mainRun s_i = G.pushPrefix β_i (G.initState (G.prevPendingComp X)) →
        G.IsFirstVisitTime (G.prevPendingComp X) a_i →
        (∀ n, a_i < n → n ≤ t₁ → ¬G.IsFirstVisitTime (G.prevPendingComp X) n) →
        (∀ u < t₁ + 1 - s_i, ¬(G.compRun (G.prevPendingComp X) u).IsRootExit) →
        G.compRun (G.prevPendingComp X) (t₁ + 1 - s_i) =
          ⟨_, .nil, .retPort b (G.exitOf hc_term), q_i⟩ →
        G.mainRun a_i = ⟨_, β_i, .callPort b, q_i⟩ →
        G.mainRun (t₁ + 1) = ⟨_, β_i, .retPort b (G.exitOf hc_term), q_i⟩ →
        G.SwitchMatchesFlow (G.prevPendingComp X) (X (G.prevPendingComp X)) q_i →
        FuncDigraph.iter (G.compSummaryStep (G.prevPendingComp X))
          (G.compFlowVal (G.prevPendingComp X) (X (G.prevPendingComp X)))
          (G.entryVertex _, G.initSwitch _) = some (.callPort b, q_i) →
        (∀ l, (t₁ : ℕ∞) < G.firstEntryTime l → X l = G.zeroCompFlow l) →
        (∀ l ≠ G.prevPendingComp X, ∀ (s : ℕ), G.firstEntryTime l = s → s ≤ t₁ →
          ∃ (a : ℕ) (β : G.CallStack 0 l) (q : G.SwitchPos l),
            s ≤ a ∧ a ≤ t₁ ∧ G.ActiveStack β ∧
            G.mainRun s = G.pushPrefix β (G.initState l) ∧
            G.IsFirstVisitTime l a ∧
            (∀ n, a < n → n ≤ t₁ → ¬G.IsFirstVisitTime l n) ∧
            (∀ u < a - s, ¬(G.compRun l u).IsRootExit) ∧
            G.compRun l (a - s) = ⟨l, .nil, G.currVertex l (X l), q⟩ ∧
            G.mainRun a = ⟨l, β, G.currVertex l (X l), q⟩ ∧
            G.SwitchMatchesFlow l (X l) q ∧
            FuncDigraph.iter (G.compSummaryStep l) (G.compFlowVal l (X l))
              (G.entryVertex l, G.initSwitch l) = some (G.currVertex l (X l), q)) →
        ∃ τ' Y, τ < τ' ∧ G.LineRunMilestone (m + 1) τ' Y ∧
          ∀ t, τ ≤ t → t < τ' → G.recRunProfile t = X := by
      intro t₁ s_i a_i β_i b q_i hc_term hbc hc_comp hvi hvc hτt₁ hprof_eq hs_i hsi_ai hai_t₁
        hact_bi hmain_si hfv_ai hgap_i hpre_1 hcri_1 hmai hmai_1 hsw_i hiter_i hunv hvis
      let i := G.prevPendingComp X
      let dNode := G.exitOf hc_term
      let e : G.Vertex i × G.Vertex i := (.callPort b, .retPort b dNode)
      have hp_eq : p = ⟨i, e⟩ := Option.some_injective _
        (hci.symm.trans (G.computeIncPair_of_exit hnc hnl hbc hvi dNode hvc))
      have he_mem : e ∈ G.flowEdges i := G.boxEdge_mem_flowEdges i b dNode
      have hfv_1 : G.IsFirstVisitTime i (t₁ + 1) :=
        (G.isFirstVisitTime_iff hs_i hmain_si (t₁ + 1)).mpr
          ⟨by omega, hpre_1, by rw [hcri_1]; rfl⟩
      have hva : G.runVertexAt i a_i = some (.callPort b) := by
        simp only [runVertexAt_apply]; rw [hmai]; exact dite_eq_left rfl
      have hvw : G.runVertexAt i (t₁ + 1) = some (.retPort b dNode) := by
        simp only [runVertexAt_apply]; rw [hmai_1]; exact dite_eq_left rfl
      have hprof_1 : G.recRunProfile (t₁ + 1) = X' := by
        rw [G.recRunProfile_succ_step hai_t₁ hfv_ai hgap_i hfv_1 hva hvw he_mem,
          hprof_eq t₁ hτt₁ le_rfl]
        dsimp only [X']; rw [hp_eq]
      have hXi_eq : X' i = G.addCompFlow (X i) (G.unitCompFlow i e) := by
        change G.addFlow X (G.unitFlow p.1 p.2) i = _
        rw [hp_eq]; simp only [addFlow_apply, unitFlow_self]
      have hother : ∀ l ≠ i, X' l = X l := fun l hl => by
        change G.addFlow X (G.unitFlow p.1 p.2) l = _; rw [hp_eq]
        funext e'; simp only [addFlow_apply, G.unitFlow_of_ne e hl, addCompFlow_apply,
          zeroCompFlow_apply, add_zero]
      have hcurr_i' : G.currVertex i (X' i) = .retPort b dNode := by
        have hsf_i : G.IsCompSwitchingFlowTo i (X i) (.callPort b) := hvi ▸ (hX.rsf.comp i).spec
        have hagree : ∀ f ∈ G.boxEdges i b, 0 < X i f → f = e := by
          intro f hf hpf; obtain ⟨d2, rfl⟩ := G.mem_boxEdges_iff.mp hf
          have h2 := hX.rsf.boxConsistent i b d2 hpf; rw [hvc] at h2
          have hd2 : d2 = dNode := Subtype.ext (CompVertex.node.inj h2).symm
          rw [hd2]
        rw [hXi_eq]; exact (hsf_i.inc_box dNode (hvi ▸ hX.compLue i) hagree).1.currVertex_eq
      have hval_i' : G.compFlowVal i (X' i) = G.compFlowVal i (X i) + 1 := by
        have hfv_eq : G.flowVal X' = G.flowVal X + 1 := by
          change G.flowVal (G.addFlow X (G.unitFlow p.1 p.2)) = _; rw [hp_eq]
          exact G.flowVal_add_unit X he_mem
        have hsum : ∀ Y : G.RecFlow, G.flowVal Y = G.compFlowVal i (Y i) +
            (Finset.univ.erase i).sum fun l => G.compFlowVal l (Y l) :=
          fun Y => (Finset.add_sum_erase Finset.univ (fun l => G.compFlowVal l (Y l))
            (Finset.mem_univ i)).symm
        have hrest : ((Finset.univ.erase i).sum fun l => G.compFlowVal l (X' l)) =
            (Finset.univ.erase i).sum fun l => G.compFlowVal l (X l) :=
          Finset.sum_congr rfl fun l hl => by rw [hother l (Finset.ne_of_mem_erase hl)]
        rw [hsum X', hsum X, hrest] at hfv_eq; omega
      refine ⟨t₁ + 1, X', by omega, ⟨hline', hprof_1, fun l hlt => ?_, fun l s hs_l hsl => ?_, ?_⟩,
        fun t h1 h2 => hprof_eq t h1 (by omega)⟩
      · have hli : l ≠ i := fun h => by subst h; rw [hs_i, Nat.cast_lt] at hlt; omega
        rw [hother l hli]; exact hunv l (lt_trans (Nat.cast_lt.mpr (by omega)) hlt)
      · by_cases hli : l = i
        · subst hli
          cases ENat.natCast_inj.mp (hs_i.symm.trans hs_l)
          refine ⟨t₁ + 1, β_i, q_i, by omega, le_rfl, hact_bi, hmain_si, hfv_1,
            fun _ h1 h2 => by omega, hpre_1, hcurr_i' ▸ hcri_1, hcurr_i' ▸ hmai_1, ?_, ?_⟩
          · intro u' hne
            have h0 : (u'.1, (G.s0 i u').1) ≠ e := fun h =>
              CompVertex.not_isCall_of_isSource u'.2 (by rw [(Prod.mk.inj h).1]; trivial)
            have h1 : (u'.1, (G.s1 i u').1) ≠ e := fun h =>
              CompVertex.not_isCall_of_isSource u'.2 (by rw [(Prod.mk.inj h).1]; trivial)
            rw [hXi_eq]
            simpa only [addCompFlow_apply, unitCompFlow_apply, h0, h1, ↓reduceIte,
              add_zero] using hsw_i u' hne
          · rw [hval_i', FuncDigraph.iter_succ, hiter_i, Option.bind_some, hcurr_i']
            have hns : ¬(CompVertex.callPort b : G.Vertex i).IsSource := id
            simp only [compSummaryStep_apply]; rw [dite_eq_right hns,
              dite_eq_left hc_term]
        · have hsl_t₁ : s ≤ t₁ := by
            rcases lt_or_eq_of_le hsl with h | rfl
            · omega
            · exfalso
              obtain ⟨_, -, hms, -⟩ := G.firstEntryTime_spec hs_l
              have : (G.mainRun (t₁ + 1)).curr = l := by rw [hms]; rfl
              rw [hmai_1] at this; exact hli this.symm
          obtain ⟨a, β, q, hsa, hat, hab, hms, hfa, hga, hpra, hcra, hmaa, hswa, hita⟩ :=
            hvis l hli s hs_l hsl_t₁
          have hnf1 : ¬G.IsFirstVisitTime l (t₁ + 1) := fun hf =>
            hli (by have := hf.choose_spec.2.2.2.2.1; rw [hmai_1] at this; exact this.symm)
          rw [hother l hli]
          exact ⟨a, β, q, hsa, by omega, hab, hms, hfa, fun n h1 h2 => by
              rcases lt_or_eq_of_le h2 with h | rfl
              · exact hga n h1 (by omega)
              · exact hnf1,
            hpra, hcra, hmaa, hswa, hita⟩
      · have hr_pos : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h0 | hp
          · exfalso; apply hnc; simp only [isCompleteRSF_iff]
            have hc0 : c = 0 := by rw [hact_c, ← hj.2.1]; congr 1; exact Fin.ext h0
            rwa [← hc0]
          · exact hp
        have hi_j : i = j ⟨r - 1, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := by
          unfold i; simp only [prevPendingComp_apply]; rw [hj.iter_eq (r -
            1) (by omega), Option.getD_some]
        have hupd_p : G.pendingNext X' = Function.update (G.pendingNext X) i none := by
          funext l
          by_cases hl : l = i
          · rw [hl, Function.update_self]; simp only [pendingNext_apply, hcurr_i']
          · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
        have hJ_eq : G.pendingComps X' = (G.pendingComps X).erase i := by
          ext l; rw [← G.pendingNext_isSome_iff, hupd_p, Finset.mem_erase,
            ← G.pendingNext_isSome_iff]
          by_cases hl : l = i
          · rw [hl, Function.update_self]; simp only [Option.isSome_none, Bool.false_eq_true,
              ne_eq, not_true_eq_false, false_and]
          · simp only [Function.update_of_ne hl, ne_eq, hl, not_false_eq_true, true_and]
        have hi_pen : i ∈ G.pendingComps X := G.mem_pendingComps_iff.mpr (by rw [hvi]; trivial)
        have hcard : (G.pendingComps X').card = r - 1 := by
          rw [hJ_eq, Finset.card_erase_of_mem hi_pen]
        have hact' : G.activeComp X' = i := by
          simp only [activeComp_apply]; rw [hcard]
          have : ∀ (n : ℕ) (hn : n ≤ r - 1), FuncDigraph.iter (G.pendingNext X') n 0 =
              some (j ⟨n, Nat.lt_succ_of_le (hn.trans (Nat.sub_le _ _))⟩) := by
            intro n hn; induction n with
            | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
            | succ n ih =>
              rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some, hupd_p]
              have hne : j ⟨n, Nat.lt_succ_of_le (by omega)⟩ ≠ i := fun h => by
                have hv := congrArg Fin.val (@hj.2.2.1 ⟨n, by omega⟩ ⟨r - 1, by omega⟩
                  (h.trans hi_j))
                dsimp only at hv; omega
              rw [Function.update_of_ne hne]; exact hj.step_eq ⟨n, by omega⟩
          rw [this _ le_rfl, Option.getD_some, hi_j]
        have hncomp' : ¬G.IsCompleteRSF X' := by
          by_cases hi0 : i = 0
          · rw [isCompleteRSF_iff, ← hi0, mem_completeComps_iff, hcurr_i']; exact id
          · rw [isCompleteRSF_iff, mem_completeComps_iff, hother 0 (Ne.symm hi0)]
            exact mt G.mem_completeComps_iff.mpr hnc
        have hni_cc : i ∉ G.completeComps X' := by
          rw [mem_completeComps_iff, hcurr_i']; exact id
        have hni_ll : ¬G.IsLassoedRSF X' := by
          rw [isLassoedRSF_iff, hact', mem_pendingComps_iff, hcurr_i']; exact id
        have hni_lt : ¬(((t₁ + 1 : ℕ) : ℕ∞) < G.firstEntryTime i) := by
          rw [hs_i, Nat.cast_lt]; omega
        dsimp only
        rw [hact', ite_eq_right hncomp', ite_eq_right hni_cc, ite_eq_right (not_or.mpr ⟨hni_lt,
          hni_ll⟩)]
        exact ⟨s_i, hs_i, by omega, hfv_1⟩
    -- Dispatch on the active cursor case of `hm.cursor_sync`!
    have hcur := hm.cursor_sync
    dsimp only at hcur
    rw [ite_eq_right hnc] at hcur
    by_cases hcc : c ∈ G.completeComps X
    · rw [ite_eq_left hcc] at hcur
      have hr_pos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with h0 | hp
        · exfalso; apply hnc; simp only [isCompleteRSF_iff]
          have hc0 : c = 0 := by rw [hact_c, ← hj.2.1]; congr 1; exact Fin.ext h0
          rwa [← hc0]
        · exact hp
      let i := G.prevPendingComp X
      have hi_j : i = j ⟨r - 1, by omega⟩ := by
        unfold i; simp only [prevPendingComp_apply]; rw [hj.iter_eq (r -
          1) (by omega), Option.getD_some]
      have hi_step : G.pendingNext X i = some c := by
        rw [hi_j]; exact (hj.step_eq ⟨r - 1, by omega⟩).trans
          (by rw [hact_c]; congr 2
              exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
      simp only [pendingNext_apply] at hi_step
      rcases hvi : G.currVertex i (X i) with _ | b | _ <;> rw [hvi] at hi_step
      · cases hi_step
      · simp only [Option.some.injEq] at hi_step
        have hi_nz : X i ≠ G.zeroCompFlow i := fun hz => by
          rw [hz, currVertex_zeroCompFlow] at hvi; cases hvi
        obtain ⟨s_i, hs_i, hsi_le⟩ : ∃ s_i : ℕ, G.firstEntryTime i = s_i ∧ s_i ≤ τ := by
          have hle : G.firstEntryTime i ≤ (τ : ℕ∞) := by
            by_contra hgt; exact hi_nz (hm.unvisited_zero i (not_le.mp hgt))
          cases hz : G.firstEntryTime i with
          | top => exact (ENat.natCast_ne_top τ (top_le_iff.mp (hz ▸ hle))).elim
          | coe si => exact ⟨si, rfl, Nat.cast_le.mp (hz ▸ hle)⟩
        obtain ⟨a_i, β_i, q_i, hsi_ai, hai_τ, hact_bi, hmain_si, hfv_ai, hgap_i, hpre_ai, hcri,
          hmai, hsw_i, hiter_i⟩ := hm.visited_sync i s_i hs_i hsi_le
        rw [hvi] at hcri hmai hiter_i
        have hfet_ge : ∀ n : ℕ, (n : ℕ∞) < G.firstEntryTime c →
            ((n + 1 : ℕ) : ℕ∞) ≤ G.firstEntryTime c := fun n hlt => by
          cases hz : G.firstEntryTime c with
          | top => exact le_top
          | coe m => rw [hz, Nat.cast_lt] at hlt; rw [Nat.cast_le]; omega
        rcases hcur with ⟨s_c, hs_c, hsc_le, hfv_c⟩ | ⟨s_i', hs_i', _, hfv_iτ⟩
        · -- Subcase 1a: `mainRun τ` just hit `c`'s exit on `c`'s first visit; `τ + 1` pops to `i`.
          obtain ⟨a_c, β_c, q_c, _, _, _, hmain_sc, _, hgap_c, hpre_c, hcrc, hmac, _, _⟩ :=
            hm.visited_sync c s_c hs_c hsc_le
          have hac_eq : a_c = τ := by by_contra hne; exact hgap_c τ (by omega) le_rfl hfv_c
          subst a_c
          have hex_c := G.mem_completeComps_iff.mp hcc
          have hc_term : G.CompTerminates (G.boxLabel i b) := by
            rw [hi_step]
            exact (G.compTerminates_iff_exists_isRootExit c).mpr
              ⟨τ - s_c, by rw [hcrc]; exact ⟨rfl, hex_c⟩⟩
          obtain ⟨hT_eq, hvc_exit⟩ := G.box_exit_spec hi_step hcrc hpre_c hex_c hc_term
          have hsc_ai : s_c = a_i + 1 := by
            have hle : s_c ≤ a_i + 1 := by
              have h1 : G.mainRun (a_i + 1) =
                  G.pushPrefix (β_i.snoc b q_i) (G.initState (G.boxLabel i b)) :=
                (G.compRun_succ 0 a_i).trans (by rw [← mainRun_eq_compRun, hmai]; rfl)
              have := G.pushPrefix_entry_le hi_step β_i q_i h1
              rw [hs_c, Nat.cast_le] at this; exact this
            by_contra hne
            have hlt : s_c < a_i := by
              have hne0 : s_c ≠ a_i := fun h => by
                subst h
                have h1 : (G.mainRun s_c).curr = i := by rw [hmai]
                have h2 : (G.mainRun s_c).curr = c := by rw [hmain_sc]; rfl
                exact CompVertex.not_isExit_of_isCall (by rw [← h1.symm.trans h2, hvi]; trivial)
                  hex_c
              omega
            have hrun_ai : G.mainRun a_i = G.pushPrefix β_c (G.compRun c (a_i - s_c)) := by
              conv_lhs => rw [show a_i = s_c + (a_i - s_c) by omega]
              rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_c,
                Function.iterate_add_apply, ← compRun_eq_iterate,
                ← mainRun_eq_compRun, hmain_sc]
              exact G.step_iter_pushPrefix (s := a_i - s_c) β_c fun u hu => hpre_c u (by omega)
            obtain ⟨c', δ, s', hact_δ, hpre_δ, hd_s', hdec_ai⟩ := G.compRun_decompose c (a_i - s_c)
            have hc'i : c' = i := by
              have hcc' : (G.compRun c' s').curr = c' := by
                rcases hcs : G.compRun c' s' with ⟨_, stk, _, _⟩
                rw [hcs] at hd_s'; obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hd_s'
                rfl
              have := congrArg State.curr (hmai.symm.trans hrun_ai)
              rw [hdec_ai] at this; exact hcc'.symm.trans this.symm
            subst c'
            have hcall_δ : G.ActiveStack (δ.snoc b q_i) := .snoc b q_i hact_δ ⟨s', hpre_δ, by
              rcases hcs' : G.compRun i s' with ⟨_, st', v', q'⟩
              rw [hcs'] at hd_s'
              obtain ⟨rfl, rfl⟩ := CallStack.eq_nil_of_depth_eq_zero st' hd_s'
              rw [hrun_ai, hdec_ai, hcs'] at hmai; dsimp only [pushPrefix_mk] at hmai
              injection hmai with _ _ hv hq; subst hv hq; rfl⟩
            have hanti : ∀ {z : Fin k} {pz : G.CallStack c z}, G.ActiveStack pz → 0 < pz.depth →
                ∀ h0 : G.CompTerminates c, ∃ hz : G.CompTerminates z,
                  G.firstExitTime hz < G.firstExitTime h0 := by
              intro z pz hpz; induction hpz with
              | nil => intro h; simp only [CallStack.depth_nil] at h; omega
              | @snoc j0 p0 b0 q0 _ hcl0 ih =>
                intro _ h0; obtain ⟨sc0, hpr0, hsc0⟩ := hcl0
                rcases Nat.eq_zero_or_pos p0.depth with h0d | hpd
                · obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero p0 h0d
                  obtain ⟨hz, hle0⟩ := G.firstExitTime_callee_lt hsc0 hpr0 h0
                  exact ⟨hz, by omega⟩
                · obtain ⟨hj0, hlt0⟩ := ih hpd h0
                  obtain ⟨hz, hle0⟩ := G.firstExitTime_callee_lt hsc0 hpr0 hj0
                  exact ⟨hz, by omega⟩
            obtain ⟨hz, hlt_self⟩ := hanti hcall_δ (by simp) (hi_step ▸ hc_term)
            exact (fun w (hw : w = c) (hw1 : G.CompTerminates w) (hw2 : G.CompTerminates c)
              (hl : G.firstExitTime hw1 < G.firstExitTime hw2) => show False by
                subst w; exact lt_irrefl _ hl) _ hi_step hz (hi_step ▸ hc_term) hlt_self
          obtain ⟨hret_i, hpos_i⟩ := G.step_iter_callPort_return .nil b q_i hc_term
          have hτ_eq : τ + 1 = a_i + (G.firstExitTime hc_term + 2) := by omega
          have hcri_shift : ∀ d, G.compRun i (a_i - s_i + d) =
              G.step^[d] ⟨i, .nil, .callPort b, q_i⟩ := by
            intro d; rw [compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
              ← compRun_eq_iterate, hcri]
          have hpre_1 : ∀ u < τ + 1 - s_i, ¬(G.compRun i u).IsRootExit := by
            intro u hu
            rcases lt_trichotomy u (a_i - s_i) with hlt | rfl | hgt
            · exact hpre_ai u hlt
            · rw [hcri]; exact fun h => h.2
            · have hp := hpos_i (u - (a_i - s_i)) (by omega) (by omega)
              rw [← hcri_shift, show a_i - s_i + (u - (a_i - s_i)) = u by omega] at hp
              exact fun h => by have := h.1; dsimp only [CallStack.depth_nil] at hp; omega
          have hcri_1 : G.compRun i (τ + 1 - s_i) =
            ⟨i, .nil, .retPort b (G.exitOf hc_term), q_i⟩ := by
            rw [show τ + 1 - s_i = a_i - s_i + (G.firstExitTime hc_term + 2) by omega,
              hcri_shift, hret_i]
          have hmai_1 : G.mainRun (τ + 1) = ⟨i, β_i, .retPort b (G.exitOf hc_term), q_i⟩ := by
            have hst : G.mainRun (s_i + (τ + 1 - s_i)) =
                G.pushPrefix β_i (G.compRun i (τ + 1 - s_i)) := by
              rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_i,
                Function.iterate_add_apply, ← compRun_eq_iterate,
                ← mainRun_eq_compRun, hmain_si]
              exact G.step_iter_pushPrefix (s := τ + 1 - s_i) β_i hpre_1
            rw [show s_i + (τ + 1 - s_i) = τ + 1 by omega, hcri_1] at hst; exact hst
          exact hdo_return τ s_i a_i β_i b q_i hc_term hi_step hcc hvi hvc_exit le_rfl
            (fun t h1 h2 => (show t = τ by omega) ▸ hm.profile_eq)
            hs_i hsi_ai hai_τ hact_bi hmain_si hfv_ai hgap_i hpre_1 hcri_1 hmai hmai_1 hsw_i
            hiter_i hm.unvisited_zero (fun l _ s hs hsl => hm.visited_sync l s hs hsl)
        · -- Subcase 1b: `mainRun τ` is at `i`'s `.callPort b`, invoking an already-completed `c`
          -- (`s_c + T_c ≤ τ`), returning in `T_c + 2` steps!
          have hai_eq : a_i = τ := by by_contra hne; exact hgap_i τ (by omega) le_rfl hfv_iτ
          subst hai_eq
          have hex_c := G.mem_completeComps_iff.mp hcc
          by_cases hSc_gt : (a_i : ℕ∞) < G.firstEntryTime c
          · -- Unentered `c` with `o_c ∈ Ex_c`! `a_i + 1` enters `c` at `o_c ∈ Ex_c` (`T_c = 0`),
            -- and `a_i + 2` returns directly to `i`!
            have hzc := hm.unvisited_zero c hSc_gt
            have ho_ex : G.entry c ∈ G.exits c := by
              rwa [hzc, currVertex_zeroCompFlow] at hex_c
            have hc_term : G.CompTerminates (G.boxLabel i b) := by
              rw [hi_step]
              exact (G.compTerminates_iff_exists_isRootExit c).mpr ⟨0, rfl, ho_ex⟩
            obtain ⟨hT0, hvc_exit⟩ := G.box_exit_spec hi_step
              (t := 0) (q := G.initSwitch c)
              (by simp only [compRun_zero, hzc, currVertex_zeroCompFlow]; rfl)
              (fun _ h => (Nat.not_lt_zero _ h).elim) hex_c hc_term
            have hstep1 : G.mainRun (a_i + 1) =
                G.pushPrefix (β_i.snoc b q_i) (G.initState (G.boxLabel i b)) :=
              (G.compRun_succ 0 a_i).trans (by rw [← mainRun_eq_compRun, hmai]; rfl)
            have hs_c1 : G.firstEntryTime c = ((a_i + 1 : ℕ) : ℕ∞) :=
              le_antisymm (G.pushPrefix_entry_le hi_step β_i q_i hstep1) (hfet_ge a_i hSc_gt)
            have hprof_1 : G.recRunProfile (a_i + 1) = X := by
              rw [G.recRunProfile_succ_unchanged, hm.profile_eq]
              intro l hfv
              have hcl := hfv.choose_spec.2.2.2.2.1
              rw [hstep1, show (G.pushPrefix _ _).curr = G.boxLabel i b from rfl, hi_step] at hcl
              exact hcl ▸ hs_c1
            obtain ⟨hret_i, hpos_i⟩ := G.step_iter_callPort_return .nil b q_i hc_term
            rw [hT0] at hret_i hpos_i
            have hshift : ∀ d, G.compRun i (a_i - s_i + d) =
                G.step^[d] ⟨i, .nil, .callPort b, q_i⟩ := by
              intro d; rw [compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
                ← compRun_eq_iterate, hcri]
            have hpre_2 : ∀ u < a_i + 2 - s_i, ¬(G.compRun i u).IsRootExit := by
              intro u hu
              rcases lt_trichotomy u (a_i - s_i) with hlt | rfl | hgt
              · exact hpre_ai u hlt
              · rw [hcri]; exact fun h => h.2
              · have hp := hpos_i 1 le_rfl le_rfl
                rw [show u = a_i - s_i + 1 by omega, hshift]
                exact fun h => by have := h.1; dsimp only [CallStack.depth_nil] at hp; omega
            have hcri_2 : G.compRun i (a_i + 2 - s_i) =
                ⟨i, .nil, .retPort b (G.exitOf hc_term), q_i⟩ := by
              rw [show a_i + 2 - s_i = a_i - s_i + 2 by omega, hshift, hret_i]
            have hmai_2 : G.mainRun (a_i + 2) = ⟨i, β_i, .retPort b (G.exitOf hc_term), q_i⟩ := by
              have hst : G.mainRun (s_i + (a_i + 2 - s_i)) =
                  G.pushPrefix β_i (G.compRun i (a_i + 2 - s_i)) := by
                rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_i,
                  Function.iterate_add_apply, ← compRun_eq_iterate,
                  ← mainRun_eq_compRun, hmain_si]
                exact G.step_iter_pushPrefix (s := a_i + 2 - s_i) β_i hpre_2
              rw [show s_i + (a_i + 2 - s_i) = a_i + 2 by omega, hcri_2] at hst; exact hst
            have hic_ne : c ≠ i := fun h =>
              CompVertex.not_isExit_of_isCall (by rw [h, hvi]; trivial) hex_c
            exact hdo_return (a_i + 1) s_i a_i β_i b q_i hc_term hi_step hcc hvi hvc_exit
              (by omega)
              (fun t h1 h2 => if h : t = a_i + 1 then h ▸ hprof_1
                else (show t = a_i by omega) ▸ hm.profile_eq)
              hs_i hsi_ai (by omega) hact_bi hmain_si hfv_ai
              (fun n h1 h2 => by
                obtain rfl : n = a_i + 1 := by omega
                exact fun hf => hic_ne (by
                  have := hf.choose_spec.2.2.2.2.1; rw [hstep1] at this
                  exact hi_step.symm.trans this))
              hpre_2 hcri_2 hmai hmai_2 hsw_i hiter_i
              (fun l hlt => hm.unvisited_zero l (lt_trans (Nat.cast_lt.mpr (by omega)) hlt))
              (fun l hli s hs hsl => by
                by_cases hlc : l = c
                · rw [← hi_step] at hlc; subst hlc
                  cases ENat.natCast_inj.mp ((hi_step ▸ hs_c1).symm.trans hs)
                  have hzc' : X (G.boxLabel i b) = G.zeroCompFlow _ := hi_step.symm ▸ hzc
                  have hfv_c1 : G.IsFirstVisitTime (G.boxLabel i b) (a_i + 1) :=
                    (G.isFirstVisitTime_iff (hi_step.symm ▸ hs_c1) hstep1 (a_i + 1)).mpr
                      ⟨le_rfl, fun _ h => by omega, by rw [Nat.sub_self]; rfl⟩
                  refine ⟨a_i + 1, β_i.snoc b q_i, G.initSwitch _, le_rfl, le_rfl,
                    .snoc b q_i hact_bi ⟨a_i - s_i, hpre_ai, hcri⟩, hstep1, hfv_c1,
                    fun _ h1 h2 => by omega, fun _ h => by omega, ?_, ?_,
                    fun _ _ => by simp only [hzc', initSwitch_apply, ↓reduceIte]; rfl, ?_⟩
                  · simp only [Nat.sub_self, hzc', currVertex_zeroCompFlow]; rfl
                  · rw [hstep1]; simp only [hzc', currVertex_zeroCompFlow]; rfl
                  · have hv0 := (hzc' ▸ (hX.rsf.comp
                      (G.boxLabel i b)).spec).eq_zeroCompFlow_iff_compFlowVal_eq_zero.mp rfl
                    simp only [hzc', hv0, FuncDigraph.iter_zero, currVertex_zeroCompFlow]
                · have hsl0 : s ≤ a_i := by
                    rcases lt_or_eq_of_le hsl with h | rfl
                    · omega
                    · exfalso
                      obtain ⟨_, -, hms, -⟩ := G.firstEntryTime_spec hs
                      have : (G.mainRun (a_i + 1)).curr = l := by rw [hms]; rfl
                      rw [hstep1] at this; exact hlc (this.symm.trans hi_step)
                  obtain ⟨a, β, q, hsa, hat, hab, hms, hfa, hga, hpra, hcra, hmaa, hswa, hita⟩ :=
                    hm.visited_sync l s hs hsl0
                  exact ⟨a, β, q, hsa, by omega, hab, hms, hfa, fun n h1 h2 => by
                      rcases lt_or_eq_of_le h2 with h | rfl
                      · exact hga n h1 (by omega)
                      · exact fun hf => hlc (hf.choose_spec.2.2.2.2.1.symm.trans
                          (by rw [hstep1]; exact hi_step)),
                    hpra, hcra, hmaa, hswa, hita⟩)
          · -- Already entered & completed `c`: `s_c + T_c ≤ a_i`!
            obtain ⟨s_c, hs_c, hsc_le⟩ : ∃ s_c : ℕ, G.firstEntryTime c = s_c ∧ s_c ≤ a_i := by
              have hle := le_of_not_gt hSc_gt
              cases hz : G.firstEntryTime c with
              | top => exact (ENat.natCast_ne_top _ (top_le_iff.mp (hz ▸ hle))).elim
              | coe sc => exact ⟨sc, rfl, Nat.cast_le.mp (hz ▸ hle)⟩
            obtain ⟨a_c, _, _, hsc_ac, hac_ai, _, _, _, _, hpre_c, hcrc, _, _, _⟩ :=
              hm.visited_sync c s_c hs_c hsc_le
            have hc_term : G.CompTerminates (G.boxLabel i b) := by
              rw [hi_step]
              exact (G.compTerminates_iff_exists_isRootExit c).mpr
                ⟨a_c - s_c, by rw [hcrc]; exact ⟨rfl, hex_c⟩⟩
            obtain ⟨hT_eq, hvc_exit⟩ := G.box_exit_spec hi_step hcrc hpre_c hex_c hc_term
            set T := G.firstExitTime hc_term
            have hno_mid : ∀ d, 1 ≤ d → d ≤ T + 1 → ∀ l, ¬G.IsFirstVisitTime l (a_i + d) :=
              fun d h1 h2 => G.subcall_already_exited_no_fv b q_i hmai (hi_step ▸ hs_c) hc_term
                (by omega) h1 h2
            have hprof_mid : ∀ t, a_i ≤ t → t ≤ a_i + T + 1 → G.recRunProfile t = X := by
              intro t h1 h2
              induction t, h1 using Nat.le_induction with
              | base => exact hm.profile_eq
              | succ n hn ih =>
                rw [G.recRunProfile_succ_unchanged fun l hfv =>
                  (hno_mid (n + 1 - a_i) (by omega) (by omega) l
                    (by rwa [show a_i + (n + 1 - a_i) = n + 1 by omega])).elim,
                  ih (by omega)]
            obtain ⟨hret_i, hpos_i⟩ := G.step_iter_callPort_return .nil b q_i hc_term
            have hshift : ∀ d, G.compRun i (a_i - s_i + d) =
                G.step^[d] ⟨i, .nil, .callPort b, q_i⟩ := by
              intro d; rw [compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
                ← compRun_eq_iterate, hcri]
            have hpre_end : ∀ u < a_i + T + 2 - s_i, ¬(G.compRun i u).IsRootExit := by
              intro u hu
              rcases lt_trichotomy u (a_i - s_i) with hlt | rfl | hgt
              · exact hpre_ai u hlt
              · rw [hcri]; exact fun h => h.2
              · have hp := hpos_i (u - (a_i - s_i)) (by omega) (by omega)
                rw [← hshift, show a_i - s_i + (u - (a_i - s_i)) = u by omega] at hp
                exact fun h => by have := h.1; dsimp only [CallStack.depth_nil] at hp; omega
            have hcri_end : G.compRun i (a_i + T + 2 - s_i) =
                ⟨i, .nil, .retPort b (G.exitOf hc_term), q_i⟩ := by
              rw [show a_i + T + 2 - s_i = a_i - s_i + (T + 2) by omega, hshift, hret_i]
            have hmai_end : G.mainRun (a_i + T + 2) =
                ⟨i, β_i, .retPort b (G.exitOf hc_term), q_i⟩ := by
              have hst : G.mainRun (s_i + (a_i + T + 2 - s_i)) =
                  G.pushPrefix β_i (G.compRun i (a_i + T + 2 - s_i)) := by
                rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm s_i,
                  Function.iterate_add_apply, ← compRun_eq_iterate,
                  ← mainRun_eq_compRun, hmain_si]
                exact G.step_iter_pushPrefix (s := a_i + T + 2 - s_i) β_i hpre_end
              rw [show s_i + (a_i + T + 2 - s_i) = a_i + T + 2 by omega, hcri_end] at hst; exact hst
            exact hdo_return (a_i + T + 1) s_i a_i β_i b q_i hc_term hi_step hcc hvi hvc_exit
              (by omega) hprof_mid hs_i hsi_ai (by omega) hact_bi hmain_si hfv_ai
              (fun n h1 h2 => by
                simpa only [show a_i + (n - a_i) = n by omega] using
                  hno_mid (n - a_i) (by omega) (by omega) i)
              hpre_end hcri_end hmai hmai_end hsw_i hiter_i
              (fun l hlt => hm.unvisited_zero l (lt_trans (Nat.cast_lt.mpr (by omega)) hlt))
              (fun l _ s hs hsl => by
                have hsl0 : s ≤ a_i := by
                  by_contra hgt
                  obtain ⟨βl, -, hmsl, -⟩ := G.firstEntryTime_spec hs
                  have hfv_s : G.IsFirstVisitTime l s :=
                    (G.isFirstVisitTime_iff hs hmsl s).mpr
                      ⟨le_rfl, fun _ h => by omega, by rw [Nat.sub_self]; rfl⟩
                  exact hno_mid (s - a_i) (by omega) (by omega) l
                    (by rwa [show a_i + (s - a_i) = s by omega])
                obtain ⟨a, β, q, hsa, hat, hab, hms, hfa, hga, hpra, hcra, hmaa, hswa, hita⟩ :=
                  hm.visited_sync l s hs hsl0
                exact ⟨a, β, q, hsa, by omega, hab, hms, hfa, fun n h1 h2 => by
                    by_cases hna : n ≤ a_i
                    · exact hga n h1 hna
                    · simpa only [show a_i + (n - a_i) = n by omega] using
                        hno_mid (n - a_i) (by omega) (by omega) l,
                  hpra, hcra, hmaa, hswa, hita⟩)
      · cases hi_step
    · -- `c ∉ completeComps X` and `c ∉ pendingComps X`, so `d^c_X ∈ Sor_c`!
      rw [ite_eq_right hcc] at hcur
      have hsrc : (G.currVertex c (X c)).IsSource :=
        (CompVertex.trichotomy _).elim id fun h =>
          h.elim (fun hc => (hnl (G.mem_pendingComps_iff.mpr hc)).elim)
            (fun hx => (hcc (G.mem_completeComps_iff.mpr hx)).elim)
      by_cases hSc_gt : (τ : ℕ∞) < G.firstEntryTime c
      · -- First-ever entry into `c` at `τ + 1` (`o_c ∉ Ex_c`), then source step at `τ + 2`!
        rw [ite_eq_left (.inl hSc_gt)] at hcur
        obtain ⟨s_i, hs_i, hsi_le, hfv_i⟩ := hcur
        let i := G.prevPendingComp X
        obtain ⟨a_i, β_i, q_i, _, _, hact_bi, hmain_si, _, hgap_i, hpre_ai, hcri, hmai, _, _⟩ :=
          hm.visited_sync i s_i hs_i hsi_le
        have hai_eq : a_i = τ := by by_contra hne; exact hgap_i τ (by omega) le_rfl hfv_i
        subst hai_eq
        have hr_pos : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h0 | hp
          · exfalso
            have hc0 : c = 0 := by rw [hact_c, ← hj.2.1]; congr 1; exact Fin.ext h0
            have hS0 : G.firstEntryTime 0 = ((0 : ℕ) : ℕ∞) :=
              le_antisymm (sInf_le ⟨0, rfl, rfl, rfl⟩) zero_le
            rw [hc0, hS0] at hSc_gt; exact not_lt_of_ge zero_le hSc_gt
          · exact hp
        have hi_step : G.pendingNext X i = some c := by
          have hi_j : i = j ⟨r - 1, by omega⟩ := by
            unfold i; simp only [prevPendingComp_apply]; rw [hj.iter_eq (r -
              1) (by omega), Option.getD_some]
          rw [hi_j]; exact (hj.step_eq ⟨r - 1, by omega⟩).trans
            (by rw [hact_c]; congr 2
                exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
        simp only [pendingNext_apply] at hi_step
        rcases hvi : G.currVertex i (X i) with _ | b | _ <;> rw [hvi] at hi_step
        · cases hi_step
        · simp only [Option.some.injEq] at hi_step
          rw [hvi] at hcri hmai
          have hstep1 : G.mainRun (a_i + 1) =
              G.pushPrefix (β_i.snoc b q_i) (G.initState (G.boxLabel i b)) :=
            (G.compRun_succ 0 a_i).trans (by rw [← mainRun_eq_compRun, hmai]; rfl)
          have hs_c1 : G.firstEntryTime c = ((a_i + 1 : ℕ) : ℕ∞) := by
            refine le_antisymm (G.pushPrefix_entry_le hi_step β_i q_i hstep1) ?_
            cases hz : G.firstEntryTime c with
            | top => exact le_top
            | coe m => rw [hz, Nat.cast_lt] at hSc_gt; rw [Nat.cast_le]; omega
          have hprof_1 : G.recRunProfile (a_i + 1) = X := by
            rw [G.recRunProfile_succ_unchanged, hm.profile_eq]
            intro l hfv
            have hcl := hfv.choose_spec.2.2.2.2.1
            rw [hstep1, show (G.pushPrefix _ _).curr = G.boxLabel i b from rfl, hi_step] at hcl
            exact hcl ▸ hs_c1
          have hzc := hm.unvisited_zero c hSc_gt
          have hfv_b1 : G.IsFirstVisitTime (G.boxLabel i b) (a_i + 1) :=
            (G.isFirstVisitTime_iff (hi_step.symm ▸ hs_c1) hstep1 (a_i + 1)).mpr
              ⟨le_rfl, fun _ h => by omega, by rw [Nat.sub_self]; rfl⟩
          have hfv_c1 : G.IsFirstVisitTime c (a_i + 1) := hi_step ▸ hfv_b1
          exact hdo_source (a_i + 1) (a_i + 1) hsrc (by omega)
            (fun t h1 h2 => if h : t = a_i + 1 then h ▸ hprof_1
              else (show t = a_i by omega) ▸ hm.profile_eq)
            hs_c1 le_rfl hfv_c1
            (fun l _ hlt => hm.unvisited_zero l (lt_trans (Nat.cast_lt.mpr (by omega)) hlt))
            (fun l s hs hsl => by
              by_cases hlc : l = c
              · rw [← hi_step] at hlc; subst l
                cases ENat.natCast_inj.mp ((hi_step ▸ hs_c1).symm.trans hs)
                have hzc' : X (G.boxLabel i b) = G.zeroCompFlow _ := hi_step.symm ▸ hzc
                refine ⟨a_i + 1, β_i.snoc b q_i, G.initSwitch _, le_rfl, le_rfl,
                  .snoc b q_i hact_bi ⟨a_i - s_i, hpre_ai, hcri⟩, hstep1, hfv_b1,
                  fun _ h1 h2 => by omega, fun _ h => by omega, ?_, ?_,
                  fun _ _ => by simp only [hzc', initSwitch_apply, ↓reduceIte]; rfl, ?_⟩
                · simp only [Nat.sub_self, hzc', currVertex_zeroCompFlow]; rfl
                · rw [hstep1]; simp only [hzc', currVertex_zeroCompFlow]; rfl
                · have hv0 := (hzc' ▸ (hX.rsf.comp
                    (G.boxLabel i b)).spec).eq_zeroCompFlow_iff_compFlowVal_eq_zero.mp rfl
                  simp only [hzc', hv0, FuncDigraph.iter_zero, currVertex_zeroCompFlow]
              · have hsl0 : s ≤ a_i := by
                  rcases lt_or_eq_of_le hsl with h | rfl
                  · omega
                  · exfalso
                    obtain ⟨_, -, hms, -⟩ := G.firstEntryTime_spec hs
                    have : (G.mainRun (a_i + 1)).curr = l := by rw [hms]; rfl
                    rw [hstep1] at this; exact hlc (this.symm.trans hi_step)
                obtain ⟨a, β, q, hsa, hat, hab, hms, hfa, hga, hpra, hcra, hmaa, hswa, hita⟩ :=
                  hm.visited_sync l s hs hsl0
                exact ⟨a, β, q, hsa, by omega, hab, hms, hfa, fun n h1 h2 => by
                    rcases lt_or_eq_of_le h2 with h | rfl
                    · exact hga n h1 (by omega)
                    · exact fun hf => hlc (hf.choose_spec.2.2.2.2.1.symm.trans
                        (by rw [hstep1]; exact hi_step)),
                  hpra, hcra, hmaa, hswa, hita⟩)
        · cases hi_step
      · -- Already inside `c` at source `d^c_X`: step directly at `τ + 1`!
        rw [ite_eq_right (not_or.mpr ⟨hSc_gt, hnl⟩)] at hcur
        obtain ⟨s_c, hs_c, hsc_le, hfv_c⟩ := hcur
        exact hdo_source τ s_c hsrc le_rfl
          (fun t h1 h2 => (show t = τ by omega) ▸ hm.profile_eq)
          hs_c hsc_le hfv_c (fun l _ hlt => hm.unvisited_zero l hlt) hm.visited_sync

/-- Every defined point `recFlowLine m = some X` satisfies `LineRunMilestone m τ X` for some `τ`. -/
theorem exists_milestone_of_recFlowLine {m : ℕ} {X : G.RecFlow}
    (h : G.recFlowLine m = some X) : ∃ τ : ℕ, G.LineRunMilestone m τ X := by
  induction m generalizing X with
  | zero =>
    simp only [recFlowLine_zero, Option.some.injEq] at h
    exact h ▸ ⟨0, G.milestone_zero⟩
  | succ m ih =>
    obtain ⟨Y, hY⟩ : ∃ Y, G.recFlowLine m = some Y :=
      match hz : G.recFlowLine m with
      | none => False.elim (by rw [recFlowLine_succ, hz, Option.bind_none] at h; cases h)
      | some Y => ⟨Y, rfl⟩
    obtain ⟨τ, hm⟩ := ih hY
    have hnc : ¬G.IsCompleteRSF Y ∧ ¬G.IsLassoedRSF Y := by
      by_contra hc
      have hor : G.IsCompleteRSF Y ∨ G.IsLassoedRSF Y :=
        if h1 : G.IsCompleteRSF Y then .inl h1 else .inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      rw [((G.milestone_advance hm).1 hor).1] at h; cases h
    obtain ⟨τ', X', -, hm', -⟩ := (G.milestone_advance hm).2 hnc
    exact Option.some_injective _ (hm'.line_eq.symm.trans h) ▸ ⟨τ', hm'⟩

/-- **Run-Like Characterization (`local-rec-arrival.tex:289`):** a recursive flow tuple `X ∈ ℱ` is a
run-like recursive switching flow (`X ∈ 𝒳`) if and only if `X = Run(G, t)` (`recRunProfile t`) for
some time `t : ℕ`. -/
theorem isRunLikeRSF_iff_exists_recRunProfile (X : G.RecFlow) :
    G.IsRunLikeRSF X ↔ ∃ t : ℕ, X = G.recRunProfile t := by
  refine ⟨fun hX => ?_, fun ⟨t, hx⟩ => hx ▸ ?_⟩
  · obtain ⟨τ, hm⟩ := G.exists_milestone_of_recFlowLine (G.isRunLikeRSF_iff_recFlowLine.mp hX)
    exact ⟨τ, hm.profile_eq.symm⟩
  · have hcov : ∀ b m τ (Y : G.RecFlow), G.LineRunMilestone m τ Y → τ ≤ t → t - τ ≤ b →
        G.IsRunLikeRSF (G.recRunProfile t) := by
      intro b; induction b with
      | zero =>
        intro m τ Y hm hle hd
        exact (show t = τ by omega) ▸ hm.profile_eq ▸ (G.recFlowLine_isRunLikeRSF hm.line_eq).1
      | succ b ih =>
        intro m τ Y hm hle hd
        by_cases hcl : G.IsCompleteRSF Y ∨ G.IsLassoedRSF Y
        · exact ((G.milestone_advance hm).1 hcl).2 t hle ▸ (G.recFlowLine_isRunLikeRSF hm.line_eq).1
        · obtain ⟨τ', Y', hlt, hm', hmid⟩ := (G.milestone_advance hm).2 (not_or.mp hcl)
          exact if ht' : t < τ' then hmid t hle ht' ▸ (G.recFlowLine_isRunLikeRSF hm.line_eq).1
            else ih (m + 1) τ' Y' hm' (by omega) (by omega)
    exact hcov t 0 0 G.zeroFlow G.milestone_zero (Nat.zero_le t) le_rfl

end SingleLine
end RecArrivalGraph
end Papers.arxiv_2310_01004
