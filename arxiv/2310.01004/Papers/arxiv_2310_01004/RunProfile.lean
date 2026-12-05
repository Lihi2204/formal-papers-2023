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

public import Papers.arxiv_2310_01004.SwitchingFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Section 4 (Part 2): Run Profiles, Finished Run-Like Flows, `Adv`/`Prev`, and Overflow Note

This module completes the combinatorial theory of Section 4 (`local-rec-arrival.tex`, lines
236–407) of Thomas Webster, *The Recursive Arrival Problem* (`arXiv:2310.01004`):

* Computable single-step increment (`computeIncPair`) and decrement (`computeDecPair`) functions
  implementing Lemmas 4.1–4.2 and generating the deterministic line `recFlowLine` enumerating `𝒳`.
* Recursive run profiles `Run(G, t)` (`recRunProfile`, `local-rec-arrival.tex:236-240`) and exact
  equivalence `X ∈ 𝒳 ↔ ∃ t : ℕ, X = Run(G, t)` (`isRunLikeRSF_iff_exists_recRunProfile`,
  `local-rec-arrival.tex:289`).
* Component state-space pigeonhole bound (`2 ^ (2 * |V_l|)`), overflowing, just-overflowing,
  post-overflowing, and finished run-like recursive switching flows
  (`local-rec-arrival.tex:336-348`), existence and uniqueness of a finished run-like recursive
  switching flow `X* ∈ 𝒳` (lying in
  `ℱ^N` for `N = 2 ^ (2 * max_l |V_l|) + 1`), and exact certification of termination at exit `d`
  versus non-termination (`local-rec-arrival.tex:354-359`).
* The local-search successor `advFlow` (`Adv`) and predecessor `prevFlow` (`Prev`) on `ℱ^N` with
  potential `flowVal` (`Val`), satisfying all Unique End of Potential Line axioms
  (`local-rec-arrival.tex:374-407`).
* Public counterexample theorem `literal_justOverflowing_counterexample` documenting the
  last-used-edge subtlety in the literal `just-overflowing`/`post-overflowing` wording
  (`local-rec-arrival.tex:340-345`): on a 1-component 5-node instance, for *every* function
  `p : ℕ → ℕ`, two distinct flows `X₁ ≠ X₂` in `𝒳 ∩ ℱ^{2^{p(5)} + 1}` satisfy the literal
  `just-overflowing` predicate while `Adv_lit(Prev_lit(X₂)) ≠ X₂ ≠ 0`.
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

universe u

namespace RecArrivalGraph

section SingleLine

variable {k : ℕ} (G : RecArrivalGraph.{u} k) [NeZero k]

/-! ### 1. Computable Increment, Decrement, and Single-Line Enumeration of `𝒳` -/

/-- Computable `Decidable` instance for `IsCompleteRSF`. -/
noncomputable instance instDecidableIsCompleteRSF (X : G.RecFlow) : Decidable (G.IsCompleteRSF X) :=
  Finset.decidableMem 0 (G.completeComps X)

/-- Computable `Decidable` instance for `IsLassoedRSF`. -/
noncomputable instance instDecidableIsLassoedRSF (X : G.RecFlow) : Decidable (G.IsLassoedRSF X) :=
  Finset.decidableMem (G.activeComp X) (G.pendingComps X)

/-- Predecessor component `j_{r_X}` immediately preceding `j_{r_X + 1}` when `r_X ≥ 1`. -/
@[expose] noncomputable def prevPendingComp (X : G.RecFlow) : Fin k :=
  (FuncDigraph.iter (G.pendingNext X) ((G.pendingComps X).card - 1) 0).getD 0

theorem prevPendingComp_apply (X : G.RecFlow) :
    G.prevPendingComp X =
      (FuncDigraph.iter (G.pendingNext X) ((G.pendingComps X).card - 1) 0).getD 0 := rfl

/-- Computable function producing the unique increment `(i, e)` of Lemma 4.1 for `X ∈ 𝒳`, or `none`
when `X` is complete or lassoed. -/
@[expose] noncomputable def computeIncPair (X : G.RecFlow) :
    Option (Σ i : Fin k, G.Vertex i × G.Vertex i) :=
  if G.IsCompleteRSF X ∨ G.IsLassoedRSF X then
    none
  else
    let c := G.activeComp X
    let vc := G.currVertex c (X c)
    if hs : vc.IsSource then
      some (⟨c, (vc, G.nextSwitchDest c (X c) ⟨vc, hs⟩)⟩)
    else
      match vc with
      | .node d =>
        if hd : d ∈ G.exits c then
          let i := G.prevPendingComp X
          match G.currVertex i (X i) with
          | .callPort b =>
            if hbc : G.boxLabel i b = c then
              some (⟨i, (.callPort b, .retPort b (hbc ▸ (⟨d, hd⟩ : G.ExitNode c)))⟩)
            else
              none
          | _ => none
        else
          none
      | _ => none

theorem computeIncPair_apply (X : G.RecFlow) :
    G.computeIncPair X =
    if G.IsCompleteRSF X ∨ G.IsLassoedRSF X then
      none
    else
      let c := G.activeComp X
      let vc := G.currVertex c (X c)
      if hs : vc.IsSource then
        some (⟨c, (vc, G.nextSwitchDest c (X c) ⟨vc, hs⟩)⟩)
      else
        match vc with
        | .node d =>
          if hd : d ∈ G.exits c then
            let i := G.prevPendingComp X
            match G.currVertex i (X i) with
            | .callPort b =>
              if hbc : G.boxLabel i b = c then
                some (⟨i, (.callPort b, .retPort b (hbc ▸ (⟨d, hd⟩ : G.ExitNode c)))⟩)
              else
                none
            | _ => none
          else
            none
        | _ => none := rfl

/-- Exact specification of `computeIncPair` on any `X ∈ 𝒳`. -/
theorem IsRunLikeRSF.computeIncPair_spec {G : RecArrivalGraph.{u} k} {X : G.RecFlow}
    (hX : G.IsRunLikeRSF X) :
    ((G.IsCompleteRSF X ∨ G.IsLassoedRSF X) → G.computeIncPair X = none) ∧
    ((¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X) →
      ∃ p, G.computeIncPair X = some p ∧ p.2 ∈ G.flowEdges p.1 ∧
        G.IsRunLikeRSF (G.addFlow X (G.unitFlow p.1 p.2)) ∧
        ∀ q, q.2 ∈ G.flowEdges q.1 → G.IsRunLikeRSF (G.addFlow X (G.unitFlow q.1 q.2)) →
          q = p) := by
  refine ⟨fun h => ite_eq_left h, fun ⟨hnc, hnl⟩ => ?_⟩
  obtain ⟨p, ⟨hpm, hpr⟩, huniq⟩ := (G.unique_inc_rsf hX).1 ⟨hnc, hnl⟩
  suffices G.computeIncPair X = some p from ⟨p, this, hpm, hpr, fun q hqm hqr => huniq q ⟨hqm, hqr⟩⟩
  have hcl : ¬(G.IsCompleteRSF X ∨ G.IsLassoedRSF X) := not_or.mpr ⟨hnc, hnl⟩
  unfold computeIncPair
  rw [ite_eq_right hcl]
  set c := G.activeComp X
  obtain ⟨j, hj⟩ := hX.pendingChain
  have hact : c = j (Fin.last _) := hj.activeComp_eq
  by_cases hs : (G.currVertex c (X c)).IsSource
  · rw [dite_eq_left hs, Option.some.injEq]
    apply huniq
    refine ⟨G.nextSwitchEdge_mem_flowEdges c (X c) ⟨_, hs⟩, ?_⟩
    -- Compare with `p`: since `p` increments `X`, either `p.1 = c` at source or `c ∈ K_X`.
    rcases p with ⟨ip, ep⟩
    dsimp only at hpm hpr
    by_cases hip : ip = c
    · subst hip
      have hsf := (hX.rsf.comp c).spec
      have hsf' : G.IsCompSwitchingFlowTo c (G.addCompFlow (X c) (G.unitCompFlow c ep))
          (G.currVertex c (G.addCompFlow (X c) (G.unitCompFlow c ep))) := by
        simpa only [addFlow_apply, unitFlow_self] using (hpr.rsf.comp c).spec
      have hlue' := by simpa only [addFlow_apply, unitFlow_self] using hpr.compLue c
      obtain ⟨h1, -, -, hsrc⟩ := hsf.inc_inversion hpm hsf' hlue'
      have h2' : ep.2 = G.nextSwitchDest c (X c) ⟨G.currVertex c (X c), hs⟩ := by
        convert hsrc (h1.symm ▸ hs) using 2
      have hep : ep = (G.currVertex c (X c),
          G.nextSwitchDest c (X c) ⟨G.currVertex c (X c), hs⟩) :=
        Prod.ext h1 h2'
      exact hep ▸ hpr
    · exfalso
      -- `p` could not come from `c ∈ K_X` (since `hs`), and the source candidate also lies in `𝒳`
      -- by uniqueness once we check `ip` cannot differ from `c`.
      have hsf := (hX.rsf.comp ip).spec
      have hsf' : G.IsCompSwitchingFlowTo ip (G.addCompFlow (X ip) (G.unitCompFlow ip ep))
          (G.currVertex ip (G.addCompFlow (X ip) (G.unitCompFlow ip ep))) := by
        simpa only [addFlow_apply, unitFlow_self] using (hpr.rsf.comp ip).spec
      have hlue' := by simpa only [addFlow_apply, unitFlow_self] using hpr.compLue ip
      obtain ⟨h1, h2, -, -⟩ := hsf.inc_inversion hpm hsf' hlue'
      by_cases hpen : ip ∈ G.pendingComps X
      · obtain ⟨m, hm⟩ := (hj.2.2.2.1 ip).mp hpen
        have hcall := G.mem_pendingComps_iff.mp hpen
        rcases hci : G.currVertex ip (X ip) with _ | b | _
        · rw [hci] at hcall; exact hcall.elim
        · obtain ⟨d, rfl⟩ :=
            G.mem_boxEdges_iff.mp (G.mem_boxEdges_of_fst_eq_callPort hpm (h1.trans hci))
          have hp' : 0 < G.addFlow X (G.unitFlow ip (.callPort b, .retPort b d)) ip
              (.callPort b, .retPort b d) := by
            simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              ↓reduceIte]; omega
          have hbc := hpr.rsf.boxConsistent ip b d hp'
          have hne_ip : G.boxLabel ip b ≠ ip := fun h => by
            have hx : (G.currVertex (G.boxLabel ip b) (G.addFlow X
              (G.unitFlow ip (.callPort b, .retPort b d)) (G.boxLabel ip b))).IsExit := hbc ▸ d.2
            rw [h] at hx; simp only [addFlow_apply, unitFlow_self, ← h2] at hx; exact hx
          have hadd0 : G.addFlow X (G.unitFlow ip (.callPort b, .retPort b d))
              (G.boxLabel ip b) = X (G.boxLabel ip b) := by
            funext e'
            simp only [addFlow_apply, G.unitFlow_of_ne (.callPort b, .retPort b d) hne_ip,
              addCompFlow_apply, zeroCompFlow_apply, add_zero]
          rw [hadd0] at hbc
          have hcal_c : G.boxLabel ip b ∈ G.completeComps X :=
            G.mem_completeComps_iff.mpr (hbc ▸ d.2)
          have hms : j m.succ = G.boxLabel ip b := Option.some_injective _
            ((hm ▸ hj.step_eq m).symm.trans (by simp only [pendingNext_apply, hci]))
          have hlast : m.succ = Fin.last _ := by
            by_contra hne
            obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hne
            exact Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) hcal_c
              ((hj.2.2.2.1 _).mpr ⟨m', (congrArg j hm').trans hms⟩)
          have hcc : c = G.boxLabel ip b := by rw [hact, ← hlast, hms]
          exact CompVertex.not_isExit_of_isSource hs (G.mem_completeComps_iff.mp (hcc ▸ hcal_c))
        · rw [hci] at hcall; exact hcall.elim
      · have hnc_ip : ip ∉ G.completeComps X := fun hc =>
          G.not_isExit_fst_of_mem_flowEdges hpm (h1 ▸ G.mem_completeComps_iff.mp hc)
        have hsrc_ip : (G.currVertex ip (X ip)).IsSource :=
          (CompVertex.trichotomy _).elim id fun h =>
            h.elim (fun hc => (hpen (G.mem_pendingComps_iff.mpr hc)).elim)
              (fun hx => (hnc_ip (G.mem_completeComps_iff.mpr hx)).elim)
        have hint : ep ∈ G.internalEdges ip := G.mem_internalEdges_of_isSource hpm (h1 ▸ hsrc_ip)
        set X' := G.addFlow X (G.unitFlow ip ep)
        have hother : ∀ l ≠ ip, X' l = X l := fun l hl => by
          funext e'
          simp only [X', addFlow_apply, G.unitFlow_of_ne ep hl, addCompFlow_apply,
            zeroCompFlow_apply, add_zero]
        by_cases hwc : (G.currVertex ip (X' ip)).IsCall
        · have hJ' : G.pendingComps X' = insert ip (G.pendingComps X) := by
            ext l; rw [mem_pendingComps_iff, Finset.mem_insert, mem_pendingComps_iff]
            by_cases hl : l = ip
            · subst hl; simp only [hwc, true_or]
            · simp only [hother l hl, hl, false_or]
          obtain ⟨j', hj'⟩ := hpr.pendingChain
          have hit : ∀ (n : ℕ) (hn : n ≤ (G.pendingComps X).card),
              FuncDigraph.iter (G.pendingNext X') n 0 = some (j ⟨n, Nat.lt_succ_of_le hn⟩) := by
            intro n hn
            induction n with
            | zero => simp only [FuncDigraph.iter_zero, ← hj.2.1]; rfl
            | succ n ih =>
              rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some]
              have hne_i : j ⟨n, by omega⟩ ≠ ip := fun h =>
                hpen ((hj.2.2.2.1 ip).mpr ⟨⟨n, by omega⟩, h⟩)
              simp only [pendingNext_apply, hother _ hne_i]; exact hj.step_eq ⟨n, by omega⟩
          have hcard' : (G.pendingComps X').card = (G.pendingComps X).card + 1 := by
            rw [hJ', Finset.card_insert_of_notMem hpen]
          obtain ⟨mi, hmi⟩ := (hj'.2.2.2.1 ip).mp (hJ' ▸ Finset.mem_insert_self ip _)
          rcases lt_or_eq_of_le (show mi.val ≤ (G.pendingComps X).card by omega) with hlt | heq
          · have hji := Option.some_injective _
              ((hj'.iter_eq mi.val (by omega)).symm.trans (hit mi.val hlt.le))
            exact hpen ((hj.2.2.2.1 ip).mpr ⟨⟨mi.val, hlt⟩, hji.symm.trans hmi⟩)
          · have hji := Option.some_injective _
              ((hj'.iter_eq mi.val (by omega)).symm.trans (hit mi.val heq.le))
            have : j ⟨mi.val, by omega⟩ = c := by rw [hact]; congr 1; exact Fin.ext heq
            exact hip (hmi.symm.trans (hji.trans this))
        · let S : Set (Fin k) := {z | z ∈ G.pendingComps X ∨ z ∈ G.completeComps X ∨ z = c}
          have h0S : (0 : Fin k) ∈ S := by
            rcases Nat.eq_zero_or_pos (G.pendingComps X).card with h0 | hp
            · exact .inr (.inr (by rw [hact, ← hj.2.1]; congr 1; exact Fin.ext h0.symm))
            · exact .inl ((hj.2.2.2.1 0).mpr ⟨⟨0, hp⟩, hj.2.1⟩)
          have hwalk : ∀ z, Relation.ReflTransGen (G.callDepEdge X') 0 z → z ∈ S := by
            intro z hz
            induction hz with
            | refl => exact h0S
            | @tail a y _ hay ih =>
              rcases hay with hp | ⟨b, rfl, f, hf, hpf⟩
              · have ha_ip : a ≠ ip := fun h => hwc (by
                  subst h
                  exact G.mem_pendingComps_iff.mp (G.pendingNext_isSome_iff.mp (by rw [hp]; rfl)))
                have hp0 : G.pendingEdge X a y := by
                  change G.pendingNext X' a = some y at hp
                  change G.pendingNext X a = some y
                  simpa only [pendingNext_apply, hother a ha_ip] using hp
                obtain ⟨m, -, rfl⟩ := (hj.2.2.2.2 _ _).mp hp0
                by_cases hm : m.succ = Fin.last _
                · exact .inr (.inr (hm ▸ hact.symm))
                · obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hm
                  exact .inl ((hj.2.2.2.1 _).mpr ⟨m', congrArg j hm'⟩)
              · have hpf0 : 0 < X a f := by
                  by_cases ha : a = ip
                  · subst ha
                    have hfp : f ∈ G.potentialEdges a := by
                      obtain ⟨d, rfl⟩ := G.mem_boxEdges_iff.mp hf
                      exact G.mem_potentialEdges_iff.mpr ⟨b, d, rfl⟩
                    have hne : f ≠ ep := fun h =>
                      Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges a) hint
                        (h ▸ hfp)
                    simpa only [X', addFlow_apply, unitFlow_self, addCompFlow_apply,
                      unitCompFlow_apply, hne,
                      ↓reduceIte, add_zero] using hpf
                  · rwa [hother a ha] at hpf
                exact .inr (.inl (hX.rsf.mem_completeComps_of_boxPos hf hpf0))
          have hnz_ip : X' ip ≠ G.zeroCompFlow ip := fun hz => by
            have := congrFun hz ep
            simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              ↓reduceIte,
              zeroCompFlow_apply] at this
            omega
          rcases hwalk ip (hpr.reachable ip hnz_ip) with hp | hc | ha
          · exact hpen hp
          · exact hnc_ip hc
          · exact hip ha
  · rw [dite_eq_right hs]
    have hex : (G.currVertex c (X c)).IsExit := by
      rcases CompVertex.trichotomy (G.currVertex c (X c)) with h1 | h2 | h3
      · exact (hs h1).elim
      · exact (hnl (G.mem_pendingComps_iff.mpr h2)).elim
      · exact h3
    generalize hvc : G.currVertex (G.activeComp X) (X (G.activeComp X)) = vc at hs hex ⊢
    cases vc with
    | node d =>
      dsimp only; have hd : d ∈ G.exits c := hex; rw [dite_eq_left hd]
      have hc_comp : c ∈ G.completeComps X := G.mem_completeComps_iff.mpr (by rwa [hvc])
      have hr_pos : 0 < (G.pendingComps X).card := by
        rcases Nat.eq_zero_or_pos (G.pendingComps X).card with h0 | hp
        · exfalso; apply hnc; simp only [isCompleteRSF_iff]
          have hc0 : c = 0 := by rw [hact, ← hj.2.1]; congr 1; exact Fin.ext h0
          rwa [← hc0]
        · exact hp
      let r := (G.pendingComps X).card
      have hprev : G.prevPendingComp X = j ⟨r - 1, by omega⟩ := by
        unfold prevPendingComp; rw [hj.iter_eq (r - 1) (by omega), Option.getD_some]
      have hstep : G.pendingNext X (G.prevPendingComp X) = some c := by
        rw [hprev]; exact (hj.step_eq ⟨r - 1, by omega⟩).trans
          (by rw [hact]; congr 2; exact Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
      simp only [pendingNext_apply] at hstep
      rcases hvi : G.currVertex (G.prevPendingComp X) (X (G.prevPendingComp X)) with _ | b | _ <;>
        rw [hvi] at hstep
      · cases hstep
      · simp only [Option.some.injEq] at hstep
        dsimp only; rw [dite_eq_left hstep, Option.some.injEq]
        rcases p with ⟨ip, ep⟩
        dsimp only at hpm hpr
        have hsf := (hX.rsf.comp ip).spec
        have hsf' : G.IsCompSwitchingFlowTo ip (G.addCompFlow (X ip) (G.unitCompFlow ip ep))
            (G.currVertex ip (G.addCompFlow (X ip) (G.unitCompFlow ip ep))) := by
          simpa only [addFlow_apply, unitFlow_self] using (hpr.rsf.comp ip).spec
        have hlue' := by simpa only [addFlow_apply, unitFlow_self] using hpr.compLue ip
        obtain ⟨h1, h2, -, -⟩ := hsf.inc_inversion hpm hsf' hlue'
        have hip_pen : ip ∈ G.pendingComps X := by
          by_contra hnpen
          have hnc_ip : ip ∉ G.completeComps X := fun hc =>
            G.not_isExit_fst_of_mem_flowEdges hpm (h1 ▸ G.mem_completeComps_iff.mp hc)
          have hsrc_ip : (G.currVertex ip (X ip)).IsSource :=
            (CompVertex.trichotomy _).elim id fun h =>
              h.elim (fun hc => (hnpen (G.mem_pendingComps_iff.mpr hc)).elim)
                (fun hx => (hnc_ip (G.mem_completeComps_iff.mpr hx)).elim)
          set X' := G.addFlow X (G.unitFlow ip ep)
          have hother : ∀ l ≠ ip, X' l = X l := fun l hl => by
            funext e'
            simp only [X', addFlow_apply, G.unitFlow_of_ne ep hl, addCompFlow_apply,
              zeroCompFlow_apply, add_zero]
          let S : Set (Fin k) := {z | z ∈ G.pendingComps X ∨ z ∈ G.completeComps X}
          have h0S : (0 : Fin k) ∈ S := .inl ((hj.2.2.2.1 0).mpr ⟨⟨0, hr_pos⟩, hj.2.1⟩)
          have hwalk : ∀ z, Relation.ReflTransGen (G.callDepEdge X') 0 z → z ∈ S := by
            intro z hz
            induction hz with
            | refl => exact h0S
            | @tail a y _ hay ih =>
              have ha_ip : a ≠ ip := fun h => by subst h; exact ih.elim hnpen hnc_ip
              rcases hay with hp | ⟨b', rfl, f, hf, hpf⟩
              · have hp0 : G.pendingEdge X a y := by
                  change G.pendingNext X' a = some y at hp; change G.pendingNext X a = some y
                  simpa only [pendingNext_apply, hother a ha_ip] using hp
                obtain ⟨m, -, rfl⟩ := (hj.2.2.2.2 _ _).mp hp0
                by_cases hm : m.succ = Fin.last _
                · exact .inr (hm ▸ hact ▸ hc_comp)
                · obtain ⟨m', hm'⟩ := Fin.eq_castSucc_of_ne_last hm
                  exact .inl ((hj.2.2.2.1 _).mpr ⟨m', congrArg j hm'⟩)
              · rw [hother a ha_ip] at hpf
                exact .inr (hX.rsf.mem_completeComps_of_boxPos hf hpf)
          have hnz_ip : X' ip ≠ G.zeroCompFlow ip := fun hz => by
            have := congrFun hz ep
            simp only [X', addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              ↓reduceIte,
              zeroCompFlow_apply] at this; omega
          exact (hwalk ip (hpr.reachable ip hnz_ip)).elim hnpen hnc_ip
        obtain ⟨m, hm_ip⟩ := (hj.2.2.2.1 ip).mp hip_pen
        have hcall := G.mem_pendingComps_iff.mp hip_pen
        rcases hcip : G.currVertex ip (X ip) with _ | bp | _
        · rw [hcip] at hcall; exact hcall.elim
        · obtain ⟨dp, rfl⟩ :=
            G.mem_boxEdges_iff.mp (G.mem_boxEdges_of_fst_eq_callPort hpm (h1.trans hcip))
          have hp' : 0 < G.addFlow X (G.unitFlow ip (.callPort bp, .retPort bp dp)) ip
              (.callPort bp, .retPort bp dp) := by
            simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              ↓reduceIte]; omega
          have hbc := hpr.rsf.boxConsistent ip bp dp hp'
          have hne_m : G.boxLabel ip bp ≠ ip := fun h => by
            have hx : (G.currVertex (G.boxLabel ip bp) (G.addFlow X
              (G.unitFlow ip (.callPort bp, .retPort bp dp)) (G.boxLabel ip bp))).IsExit :=
              hbc ▸ dp.2
            rw [h] at hx; simp only [addFlow_apply, unitFlow_self, ← h2] at hx; exact hx
          have hadd_m : G.addFlow X (G.unitFlow ip (.callPort bp, .retPort bp dp))
              (G.boxLabel ip bp) = X (G.boxLabel ip bp) := by
            funext e'
            simp only [addFlow_apply, G.unitFlow_of_ne (.callPort bp, .retPort bp dp) hne_m,
              addCompFlow_apply, zeroCompFlow_apply, add_zero]
          rw [hadd_m] at hbc
          have hcal_c : G.boxLabel ip bp ∈ G.completeComps X :=
            G.mem_completeComps_iff.mpr (hbc ▸ dp.2)
          have hms : j m.succ = G.boxLabel ip bp := Option.some_injective _
            ((hm_ip ▸ hj.step_eq m).symm.trans (by simp only [pendingNext_apply, hcip]))
          have hm_val : m.val = r - 1 := by
            by_contra hne
            have hlt : m.val + 1 < r := by have := m.isLt; omega
            exact Finset.disjoint_right.mp (G.disjoint_pendingComps_completeComps X) hcal_c
              ((hj.2.2.2.1 _).mpr ⟨⟨m.val + 1, hlt⟩, hms⟩)
          have hi_eq : G.prevPendingComp X = ip :=
            (hprev.trans (congrArg j (Fin.ext hm_val.symm))).trans hm_ip
          exact (fun i (hi : i = ip) (b' : G.Box i) (hvi' : G.currVertex i (X i) = .callPort b')
              (hs' : G.boxLabel i b' = c) =>
            show (⟨i, (.callPort b', .retPort b' (hs' ▸ ⟨d, hd⟩))⟩ : Σ l, G.Vertex l × G.Vertex l) =
                ⟨ip, (.callPort bp, .retPort bp dp)⟩ by
              subst hi; cases CompVertex.callPort.inj (hvi'.symm.trans hcip)
              refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (congrArg (CompVertex.retPort b') ?_)))
              exact (fun z (hz : G.boxLabel i b' = z) (dz : G.Node z) (hdz : dz ∈ G.exits z)
                (hvz : G.currVertex z (X z) = .node dz) =>
                show (hz ▸ (⟨dz, hdz⟩ : G.ExitNode z)) = dp by
                  subst hz; exact Subtype.ext (CompVertex.node.inj (hvz.symm.trans hbc)))
                _ hs' d hd hvc) _ hi_eq b hvi hstep
        · rw [hcip] at hcall; exact hcall.elim
      · cases hstep
    | callPort _ => exact hex.elim
    | retPort _ _ => exact hex.elim

/-- Computable `Decidable` instance for `IsCompLastUsedPred`. -/
noncomputable instance instDecidableIsCompLastUsedPred (l : Fin k) (x : G.CompFlow l)
    (d u : G.Vertex l) :
    Decidable (G.IsCompLastUsedPred l x d u) :=
  instDecidableAnd

/-- Computable function producing the unique decrement `(i, e)` of Lemma 4.2 for non-zero `X ∈ 𝒳`,
or `none` when `X = 0`. -/
@[expose] noncomputable def computeDecPair (X : G.RecFlow) :
    Option (Σ i : Fin k, G.Vertex i × G.Vertex i) :=
  if G.flowVal X = 0 then
    none
  else
    let c := G.activeComp X
    let i :=
      by classical exact if c ∉ G.pendingComps X ∧ G.compFlowVal c (X c) ≠ 0 ∧
        G.completedCallCount X c = 0 then
        c
      else
        G.prevPendingComp X
    let w := G.currVertex i (X i)
    match (Finset.univ.filter fun u : G.Vertex i =>
        G.IsCompLastUsedPred i (X i) w u).toList with
    | u :: _ => some ⟨i, (u, w)⟩
    | [] => none

theorem computeDecPair_apply (X : G.RecFlow) :
    G.computeDecPair X =
    if G.flowVal X = 0 then
      none
    else
      let c := G.activeComp X
      let i :=
        by classical exact if c ∉ G.pendingComps X ∧ G.compFlowVal c (X c) ≠ 0 ∧
          G.completedCallCount X c = 0 then
          c
        else
          G.prevPendingComp X
      let w := G.currVertex i (X i)
      match (Finset.univ.filter fun u : G.Vertex i =>
          G.IsCompLastUsedPred i (X i) w u).toList with
      | u :: _ => some ⟨i, (u, w)⟩
      | [] => none := rfl

/-- Exact specification of `computeDecPair` on any `X ∈ 𝒳`. -/
theorem IsRunLikeRSF.computeDecPair_spec {G : RecArrivalGraph.{u} k} {X : G.RecFlow}
    (hX : G.IsRunLikeRSF X) :
    (X = G.zeroFlow → G.computeDecPair X = none) ∧
    (X ≠ G.zeroFlow →
      ∃ p, G.computeDecPair X = some p ∧ p.2 ∈ G.flowEdges p.1 ∧ 0 < X p.1 p.2 ∧
        G.IsRunLikeRSF (G.subUnitFlow X p.1 p.2) ∧
        ∀ q, q.2 ∈ G.flowEdges q.1 → 0 < X q.1 q.2 →
          G.IsRunLikeRSF (G.subUnitFlow X q.1 q.2) → q = p) := by
  refine ⟨fun hz => ite_eq_left (hz ▸ G.flowVal_zeroFlow), fun hnz => ?_⟩
  obtain ⟨⟨ip, ep⟩, hpspec, huniq⟩ := (G.unique_dec_rsf hX).1 hnz
  obtain ⟨hpm, hpp, hpr⟩ : ep ∈ G.flowEdges ip ∧ 0 < X ip ep ∧
    G.IsRunLikeRSF (G.subUnitFlow X ip ep) := hpspec
  suffices G.computeDecPair X = some ⟨ip, ep⟩ from
    ⟨⟨ip, ep⟩, this, hpm, hpp, hpr, fun q hqm hqp hqr => huniq q ⟨hqm, hqp, hqr⟩⟩
  have hv_nz : G.flowVal X ≠ 0 := mt hX.eq_zeroFlow_iff_flowVal_eq_zero.mpr hnz
  unfold computeDecPair
  rw [ite_eq_right hv_nz]
  set X' := G.subUnitFlow X ip ep
  have hadd : G.addFlow X' (G.unitFlow ip ep) = X := G.addFlow_subUnitFlow_cancel hpp
  have hnc_X' : ¬G.IsCompleteRSF X' ∧ ¬G.IsLassoedRSF X' := by
    by_contra h
    have hor : G.IsCompleteRSF X' ∨ G.IsLassoedRSF X' := by
      by_cases hc : G.IsCompleteRSF X'
      · exact .inl hc
      · exact .inr (by by_contra hl; exact h ⟨hc, hl⟩)
    exact (G.unique_inc_rsf hpr).2 hor ⟨⟨ip, ep⟩, hpm, hadd ▸ hX⟩
  obtain ⟨p_inc, hci_X', -, -, huniq_inc⟩ := hpr.computeIncPair_spec.2 hnc_X'
  have hp_eq := huniq_inc ⟨ip, ep⟩ hpm (hadd ▸ hX)
  subst hp_eq
  have hadd_c : G.addCompFlow (X' ip) (G.unitCompFlow ip ep) = X ip := by
    simpa only [addFlow_apply, unitFlow_self] using congrFun hadd ip
  have hother : ∀ l ≠ ip, X' l = X l := fun l hl => by
    funext e'; simp only [X', subUnitFlow_apply, G.unitFlow_of_ne _ hl, subCompFlow_apply,
      zeroCompFlow_apply,
      Nat.sub_zero]
  obtain ⟨he1, he2_raw, -, -⟩ := (hpr.rsf.comp ip).spec.inc_inversion hpm
    (hadd_c.symm ▸ (hX.rsf.comp ip).spec) (hadd_c.symm ▸ hX.compLue ip)
  have he2 : ep.2 = G.currVertex ip (X ip) := by rwa [hadd_c] at he2_raw
  have hpred : G.IsCompLastUsedPred ip (X ip) (G.currVertex ip (X ip)) ep.1 := by
    have heq_p : (ep.1, G.currVertex ip (X ip)) = ep := Prod.ext rfl he2.symm
    have hsf_u : G.IsCompSwitchingFlowTo ip (X' ip) ep.1 := he1.symm ▸ (hpr.rsf.comp ip).spec
    have hlue_u : FuncDigraph.IsLueValid (G.compLueNext ip (X' ip)) ep.1 :=
      he1.symm ▸ hpr.compLue ip
    have hpm_p : (ep.1, G.currVertex ip (X ip)) ∈ G.flowEdges ip := heq_p.symm ▸ hpm
    have hadd_p : G.addCompFlow (X' ip) (G.unitCompFlow ip (ep.1, G.currVertex ip (X ip))) =
        X ip := heq_p.symm ▸ hadd_c
    have hp := hsf_u.isCompLastUsedPred_of_inc hpm_p hlue_u
      (hadd_p.symm ▸ (hX.rsf.comp ip).spec) (hadd_p.symm ▸ hX.compLue ip)
    rwa [hadd_p] at hp
  have hpick_u : ∀ (i : Fin k), i = ip →
      (match (Finset.univ.filter fun u : G.Vertex i =>
          G.IsCompLastUsedPred i (X i) (G.currVertex i (X i)) u).toList with
        | u :: _ => some (⟨i, (u, G.currVertex i (X i))⟩ : Σ l, G.Vertex l × G.Vertex l)
        | [] => none) = some ⟨ip, ep⟩ := by
    intro i hi; subst hi
    have hip_nz : X i ≠ G.zeroCompFlow i := fun hz => by rw [hz] at hpp; exact lt_irrefl 0 hpp
    obtain ⟨u₀, hu₀, huniq_u⟩ :=
      (hX.rsf.comp i).spec.existsUnique_lastUsedPred (hX.compLue i) hip_nz
    have hS : (Finset.univ.filter fun u : G.Vertex i =>
        G.IsCompLastUsedPred i (X i) (G.currVertex i (X i)) u) = {ep.1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu => (huniq_u u hu).trans (huniq_u ep.1 hpred).symm, fun h => h ▸ hpred⟩
    rw [hS, Finset.toList_singleton, Option.some.injEq]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl he2.symm))
  apply hpick_u
  -- Show the selected component equals `ip` by inspecting `computeIncPair X' = some ⟨ip, ep⟩`.
  unfold computeIncPair at hci_X'
  rw [ite_eq_right (not_or.mpr hnc_X')] at hci_X'
  set c' := G.activeComp X' with hc'_def
  obtain ⟨j', hj'⟩ := hpr.pendingChain
  have hact' : c' = j' (Fin.last _) := hj'.activeComp_eq
  by_cases hs' : (G.currVertex c' (X' c')).IsSource
  · rw [dite_eq_left hs', Option.some.injEq] at hci_X'
    have hip_c' : ip = c' := (congrArg Sigma.fst hci_X').symm
    have hc'_ip : G.activeComp X' = ip := hip_c'.symm
    have hact_ip : ip = j' (Fin.last _) := hip_c'.trans hact'
    have hs_ip : (G.currVertex ip (X' ip)).IsSource := hip_c'.symm ▸ hs'
    have hnl_ip : ip ∉ G.pendingComps X' := by
      intro hp; exact hnc_X'.2 (by simp only [isLassoedRSF_iff]; rwa [hc'_ip])
    have hint : ep ∈ G.internalEdges ip := G.mem_internalEdges_of_isSource hpm (he1 ▸ hs_ip)
    have hcc_pos_iff : ∀ l, 0 < G.completedCallCount X l ↔ 0 < G.completedCallCount X' l := by
      intro l
      have hfeq : ∀ (a : Fin k) (b : G.Box a) (f : G.Vertex a × G.Vertex a),
          f ∈ G.boxEdges a b → X a f = X' a f := by
        intro a b f hf; rw [← hadd]
        by_cases ha : a = ip
        · subst ha
          have hfp : f ∈ G.potentialEdges a := by
            obtain ⟨d, rfl⟩ := G.mem_boxEdges_iff.mp hf
            exact G.mem_potentialEdges_iff.mpr ⟨b, d, rfl⟩
          have hne : f ≠ ep := fun h =>
            Finset.disjoint_left.mp (G.disjoint_internalEdges_potentialEdges a) hint (h ▸ hfp)
          simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply, hne,
            ↓reduceIte, add_zero]
        · simp only [addFlow_apply, G.unitFlow_of_ne ep ha, addCompFlow_apply, zeroCompFlow_apply,
          add_zero]
      simp only [G.completedCallCount_pos_iff]
      exact ⟨fun ⟨a, b, hab, f, hf, hp⟩ => ⟨a, b, hab, f, hf, hfeq a b f hf ▸ hp⟩,
        fun ⟨a, b, hab, f, hf, hp⟩ => ⟨a, b, hab, f, hf, (hfeq a b f hf).symm ▸ hp⟩⟩
    rcases hci : G.currVertex ip (X ip) with n | b | ⟨b, d⟩
    · have hnext_eq : G.pendingNext X = G.pendingNext X' := by
        funext l
        by_cases hl : l = ip
        · subst hl
          have hn2 : G.pendingNext X' l = none := by
            rw [← Option.not_isSome_iff_eq_none, G.pendingNext_isSome_iff]
            exact hnl_ip
          rw [hn2]; simp only [pendingNext_apply, hci]
        · simp only [pendingNext_apply, hother l hl]
      have hJ_eq : G.pendingComps X = G.pendingComps X' := by
        ext l; simp only [← G.pendingNext_isSome_iff, hnext_eq]
      have hact_eq : G.activeComp X = ip := by
        have : G.activeComp X = G.activeComp X' := by simp only [activeComp_apply, hnext_eq, hJ_eq]
        exact this.trans hc'_ip
      have hvnz : G.compFlowVal ip (X ip) ≠ 0 := mt
        (hX.rsf.comp ip).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero.mpr
        (fun hz => by rw [hz] at hpp; exact lt_irrefl 0 hpp)
      have hcc0 : G.completedCallCount X ip = 0 := by
        by_contra h
        exact CompVertex.not_isExit_of_isSource hs_ip (G.mem_completeComps_iff.mp
          (hpr.rsf.mem_completeComps_of_cc_pos ((hcc_pos_iff ip).mp (Nat.pos_of_ne_zero h))))
      rw [ite_eq_left ⟨hact_eq ▸ hJ_eq ▸ hnl_ip, hact_eq ▸ hvnz, hact_eq ▸ hcc0⟩, hact_eq]
    · have hupd_p : G.pendingNext X =
          Function.update (G.pendingNext X') ip (some (G.boxLabel ip b)) := by
        funext l
        by_cases hl : l = ip
        · subst hl; simp only [Function.update_self, pendingNext_apply, hci]
        · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
      have hJ_eq : G.pendingComps X = insert ip (G.pendingComps X') := by
        ext l; rw [← G.pendingNext_isSome_iff, hupd_p, Finset.mem_insert,
          ← G.pendingNext_isSome_iff]
        by_cases hl : l = ip
        · subst hl; simp only [Function.update_self, Option.isSome_some, true_or]
        · simp only [Function.update_of_ne hl, hl, false_or]
      have hcard : (G.pendingComps X).card = (G.pendingComps X').card + 1 := by
        rw [hJ_eq, Finset.card_insert_of_notMem hnl_ip]
      have hit_r : FuncDigraph.iter (G.pendingNext X) (G.pendingComps X').card 0 = some ip := by
        have : ∀ (m : ℕ) (hm : m ≤ (G.pendingComps X').card),
            FuncDigraph.iter (G.pendingNext X) m 0 = some (j' ⟨m, Nat.lt_succ_of_le hm⟩) := by
          intro m hm
          induction m with
          | zero => simp only [FuncDigraph.iter_zero, ← hj'.2.1]; rfl
          | succ m ih =>
            rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some, hupd_p]
            have hne : j' ⟨m, by omega⟩ ≠ ip := fun h =>
              hnl_ip ((hj'.2.2.2.1 ip).mpr ⟨⟨m, by omega⟩, h⟩)
            rw [Function.update_of_ne hne]; exact hj'.step_eq ⟨m, by omega⟩
        exact hact_ip ▸ this _ le_rfl
      have hact_eq : G.activeComp X = G.boxLabel ip b := by
        simp only [activeComp_apply]
        rw [hcard, FuncDigraph.iter_succ, hit_r, Option.bind_some, hupd_p, Function.update_self,
          Option.getD_some]
      have hfalse : ¬(G.activeComp X ∉ G.pendingComps X ∧
          G.compFlowVal (G.activeComp X) (X (G.activeComp X)) ≠ 0 ∧
          G.completedCallCount X (G.activeComp X) = 0) := by
        rintro ⟨hnp, hvnz, hcc0⟩
        rw [hact_eq] at hnp hvnz hcc0
        have hnz_cal : X (G.boxLabel ip b) ≠ G.zeroCompFlow _ := fun hz =>
          hvnz ((hX.rsf.comp _).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero.mp hz)
        have hne_c' : G.boxLabel ip b ≠ ip := fun h =>
          hnp (by rw [h, hJ_eq]; exact Finset.mem_insert_self ip _)
        have hnp' : G.boxLabel ip b ∉ G.pendingComps X' := fun hp =>
          hnp (by rw [hJ_eq]; exact Finset.mem_insert_of_mem hp)
        have hnz' : X' (G.boxLabel ip b) ≠ G.zeroCompFlow _ := by rwa [hother _ hne_c']
        have hcomp' : G.boxLabel ip b ∈ G.completeComps X' := by
          rcases hpr.compStatus (G.boxLabel ip b) with hp | hc | hz | ha
          · exact (hnp' hp).elim
          · exact hc
          · exact (hnz' hz).elim
          · exact (hne_c' (ha.trans hc'_ip)).elim
        have hcc_p := (hcc_pos_iff _).mpr
          (hpr.cc_pos_of_complete_ne_active hcomp' hnz' (fun h => hne_c' (h.trans hc'_ip)))
        omega
      rw [ite_eq_right hfalse]
      unfold prevPendingComp
      rw [hcard, Nat.add_sub_cancel, hit_r, Option.getD_some]
    · have hdest : (G.currVertex ip (X ip)).IsDest (G.entry ip) := by
        obtain ⟨us, h | h⟩ := G.mem_internalEdges_iff.mp hint
        · rw [← he2, (Prod.mk.inj h).2]; exact (G.s0 ip us).2
        · rw [← he2, (Prod.mk.inj h).2]; exact (G.s1 ip us).2
      have hret : (G.currVertex ip (X ip)).IsReturn := by rw [hci]; trivial
      exact (CompVertex.not_isReturn_of_isDest hdest hret).elim
  · rw [dite_eq_right hs'] at hci_X'
    generalize hvc' : G.currVertex (G.activeComp X') (X' (G.activeComp X')) = vc' at hs' hci_X'
    cases vc' with
    | node d =>
      dsimp only at hci_X'
      split_ifs at hci_X' with hd
      rcases hvi' : G.currVertex (G.prevPendingComp X') (X' (G.prevPendingComp X')) with
        _ | b | _ <;> rw [hvi'] at hci_X'
      · cases hci_X'
      · dsimp only at hci_X'; split_ifs at hci_X' with hbc; simp only [Option.some.injEq] at hci_X'
        have hip_eq : G.prevPendingComp X' = ip := congrArg Sigma.fst hci_X'
        obtain ⟨b₀, hvi_ip, hbc_ip⟩ : ∃ b₀ : G.Box ip,
            G.currVertex ip (X' ip) = .callPort b₀ ∧ G.boxLabel ip b₀ = c' :=
          (fun z (hz : z = ip) (bz : G.Box z) (hv : G.currVertex z (X' z) = .callPort bz)
            (hb : G.boxLabel z bz = c') => by subst hz; exact ⟨bz, hv, hb⟩) _ hip_eq b hvi' hbc
        obtain ⟨dx, hep_eq⟩ := G.mem_boxEdges_iff.mp
          (G.mem_boxEdges_of_fst_eq_callPort hpm (he1.trans hvi_ip))
        have hc'_comp : c' ∈ G.completeComps X' :=
          G.mem_completeComps_iff.mpr (by rw [hvc']; exact hd)
        have hr'_pos : 0 < (G.pendingComps X').card := by
          rcases Nat.eq_zero_or_pos (G.pendingComps X').card with h0 | hp
          · exfalso; apply hnc_X'.1; simp only [isCompleteRSF_iff]
            rwa [← (by rw [hact', ← hj'.2.1]; congr 1; exact Fin.ext h0 : c' = 0)]
          · exact hp
        have hi_j' : ip = j' ⟨(G.pendingComps X').card - 1,
            Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := hip_eq.symm.trans
          (by unfold prevPendingComp; rw [hj'.iter_eq _ (by omega), Option.getD_some])
        have hi_pen' : ip ∈ G.pendingComps X' :=
          G.mem_pendingComps_iff.mpr (by rw [hvi_ip]; trivial)
        have hi_ncomp' : ip ∉ G.completeComps X' :=
          Finset.disjoint_left.mp (G.disjoint_pendingComps_completeComps X') hi_pen'
        have hupd_p : G.pendingNext X = Function.update (G.pendingNext X') ip none := by
          funext l; by_cases hl : l = ip
          · subst hl; simp only [Function.update_self, pendingNext_apply, ← he2, hep_eq]
          · simp only [Function.update_of_ne hl, pendingNext_apply, hother l hl]
        have hJ_eq : G.pendingComps X = (G.pendingComps X').erase ip := by
          ext l; rw [← G.pendingNext_isSome_iff, hupd_p, Finset.mem_erase,
            ← G.pendingNext_isSome_iff]
          by_cases hl : l = ip <;> [simp only [hl, Function.update_self, Option.isSome_none,
            Bool.false_eq_true, ne_eq, not_true_eq_false, false_and];
            simp only [Function.update_of_ne hl, ne_eq, hl, not_false_eq_true, true_and]]
        have hcard : (G.pendingComps X).card = (G.pendingComps X').card - 1 := by
          rw [hJ_eq, Finset.card_erase_of_mem hi_pen']
        have hact_eq : G.activeComp X = ip := by
          simp only [activeComp_apply]; rw [hcard]
          have : ∀ (m : ℕ) (hm : m ≤ (G.pendingComps X').card - 1),
              FuncDigraph.iter (G.pendingNext X) m 0 =
                some (j' ⟨m, Nat.lt_succ_of_le (hm.trans (Nat.sub_le _ _))⟩) := by
            intro m hm; induction m with
            | zero => simp only [FuncDigraph.iter_zero, ← hj'.2.1]; rfl
            | succ m ih =>
              rw [FuncDigraph.iter_succ, ih (by omega), Option.bind_some, hupd_p]
              have hne : j' ⟨m, Nat.lt_succ_of_le (by omega)⟩ ≠ ip := fun h => by
                have hv := congrArg Fin.val (@hj'.2.2.1 ⟨m, by omega⟩
                  ⟨(G.pendingComps X').card - 1, by omega⟩ (h.trans hi_j'))
                dsimp only at hv; omega
              rw [Function.update_of_ne hne]; exact hj'.step_eq ⟨m, by omega⟩
          rw [this _ le_rfl, Option.getD_some, hi_j']
        have hvnz : G.compFlowVal ip (X ip) ≠ 0 := mt
          (hX.rsf.comp ip).spec.eq_zeroCompFlow_iff_compFlowVal_eq_zero.mpr
          (fun hz => by rw [hz] at hpp; exact lt_irrefl 0 hpp)
        have hcal_ne : G.boxLabel ip b₀ ≠ ip := fun h => hi_ncomp' (h ▸ hbc_ip ▸ hc'_comp)
        have hcc0 : G.completedCallCount X ip = 0 := by
          by_contra h
          obtain ⟨a, b', hab', f, hf, hpf⟩ := G.completedCallCount_pos_iff.mp (Nat.pos_of_ne_zero h)
          rw [← hadd] at hpf
          have hpf' : 0 < X' a f := by
            by_cases ha : a = ip
            · subst ha
              have hne_f : f ≠ ep := fun hfe => hcal_ne ((by
                by_contra hbn
                exact Finset.disjoint_left.mp (G.disjoint_boxEdges a hbn) hf
                  (hfe ▸ hep_eq ▸ G.boxEdge_mem_boxEdges a b₀ dx) : b' = b₀) ▸ hab')
              simpa only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
                hne_f, ↓reduceIte,
                add_zero] using hpf
            · simpa only [addFlow_apply, G.unitFlow_of_ne ep ha, addCompFlow_apply,
              zeroCompFlow_apply, add_zero]
                using hpf
          exact hi_ncomp' (hab' ▸ hpr.rsf.mem_completeComps_of_boxPos hf hpf')
        rw [ite_eq_left ⟨hact_eq ▸ hJ_eq ▸ Finset.notMem_erase ip _,
          hact_eq ▸ hvnz, hact_eq ▸ hcc0⟩, hact_eq]
      · cases hci_X'
    | callPort _ => cases hci_X'
    | retPort _ _ => cases hci_X'

/-- Deterministic single-line enumeration `X^{(0)} = 0, X^{(1)}, …` of all run-like recursive
switching flows `𝒳` ordered by `Val(X)`. -/
@[expose] noncomputable def recFlowLine : ℕ → Option G.RecFlow
  | 0 => some G.zeroFlow
  | m + 1 => (recFlowLine m).bind fun X =>
      (G.computeIncPair X).map fun p => G.addFlow X (G.unitFlow p.1 p.2)

@[simp] theorem recFlowLine_zero : G.recFlowLine 0 = some G.zeroFlow := rfl

theorem recFlowLine_succ (m : ℕ) :
    G.recFlowLine (m + 1) = (G.recFlowLine m).bind fun X =>
      (G.computeIncPair X).map fun p => G.addFlow X (G.unitFlow p.1 p.2) := rfl

theorem recFlowLine_isRunLikeRSF {m : ℕ} {X : G.RecFlow} (h : G.recFlowLine m = some X) :
    G.IsRunLikeRSF X ∧ G.flowVal X = m := by
  induction m generalizing X with
  | zero =>
    simp only [recFlowLine, Option.some.injEq] at h
    exact h ▸ ⟨G.zeroFlow_isRunLikeRSF, G.flowVal_zeroFlow⟩
  | succ m ih =>
    simp only [recFlowLine, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨Y, hY, p, hp, rfl⟩ := h
    obtain ⟨hY_rl, hY_val⟩ := ih hY
    have hnc : ¬G.IsCompleteRSF Y ∧ ¬G.IsLassoedRSF Y := by
      by_contra hc
      have hor : G.IsCompleteRSF Y ∨ G.IsLassoedRSF Y := by
        by_cases h1 : G.IsCompleteRSF Y
        · exact .inl h1
        · exact .inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      rw [hY_rl.computeIncPair_spec.1 hor] at hp; cases hp
    obtain ⟨q, hq, hqm, hqr, -⟩ := hY_rl.computeIncPair_spec.2 hnc
    cases Option.some_injective _ (hp.symm.trans hq)
    exact ⟨hqr, by rw [G.flowVal_add_unit Y hqm, hY_val]⟩

theorem isRunLikeRSF_iff_recFlowLine {X : G.RecFlow} :
    G.IsRunLikeRSF X ↔ G.recFlowLine (G.flowVal X) = some X := by
  refine ⟨?_, fun h => (G.recFlowLine_isRunLikeRSF h).1⟩
  suffices ∀ (m : ℕ) {Y : G.RecFlow}, G.IsRunLikeRSF Y → G.flowVal Y = m →
      G.recFlowLine m = some Y from fun hX => this (G.flowVal X) hX rfl
  intro m
  induction m with
  | zero =>
    intro Y hY hv
    simp only [recFlowLine, Option.some.injEq]
    exact (hY.eq_zeroFlow_iff_flowVal_eq_zero.mpr hv).symm
  | succ m ih =>
    intro Y hY hv
    have hnz : Y ≠ G.zeroFlow := fun h => by rw [h, G.flowVal_zeroFlow] at hv; omega
    obtain ⟨⟨ip, ep⟩, -, hpm_r, hpp_r, hpr_r, -⟩ := hY.computeDecPair_spec.2 hnz
    have hpm : ep ∈ G.flowEdges ip := hpm_r
    have hpp : 0 < Y ip ep := hpp_r
    have hpr : G.IsRunLikeRSF (G.subUnitFlow Y ip ep) := hpr_r
    set Z := G.subUnitFlow Y ip ep
    have hadd : G.addFlow Z (G.unitFlow ip ep) = Y := G.addFlow_subUnitFlow_cancel hpp
    have hvZ : G.flowVal Z = m := by
      have hsub := G.flowVal_sub_unit Y hpm hpp
      change G.flowVal Z + 1 = G.flowVal Y at hsub
      omega
    have hlineZ := ih hpr hvZ
    have hnc : ¬G.IsCompleteRSF Z ∧ ¬G.IsLassoedRSF Z := by
      by_contra hc
      have hor : G.IsCompleteRSF Z ∨ G.IsLassoedRSF Z := by
        by_cases h1 : G.IsCompleteRSF Z
        · exact .inl h1
        · exact .inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      exact (G.unique_inc_rsf hpr).2 hor ⟨⟨ip, ep⟩, hpm, hadd ▸ hY⟩
    obtain ⟨q, hq, -, -, huniq⟩ := hpr.computeIncPair_spec.2 hnc
    have hpq : (⟨ip, ep⟩ : Σ i, G.Vertex i × G.Vertex i) = q := huniq ⟨ip, ep⟩ hpm (hadd ▸ hY)
    subst hpq
    simp only [recFlowLine, hlineZ, Option.bind_some, hq, Option.map_some, hadd]

theorem recFlowLine_mono {m₁ m₂ : ℕ} {X₁ X₂ : G.RecFlow} (hle : m₁ ≤ m₂)
    (h₁ : G.recFlowLine m₁ = some X₁) (h₂ : G.recFlowLine m₂ = some X₂) (l : Fin k)
    (e : G.Vertex l × G.Vertex l) : X₁ l e ≤ X₂ l e := by
  induction m₂, hle using Nat.le_induction generalizing X₂ with
  | base => cases Option.some_injective _ (h₁.symm.trans h₂); exact le_rfl
  | succ m hle ih =>
    simp only [recFlowLine, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h₂
    obtain ⟨Y, hY, p, -, rfl⟩ := h₂
    exact (ih hY).trans (Nat.le_add_right _ _)

/-! ### 2. Recursive Run Profile `Run(G, t)` and Run-Like Equivalence -/

/-- First entry time `S_l = inf {t | v_t = o_l} ∈ ℕ∞` of component `G^l` along `mainRun`
(`local-rec-arrival.tex:236`). -/
@[expose] noncomputable def firstEntryTime (l : Fin k) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ ∃ hc : (G.mainRun n).curr = l,
    hc ▸ (G.mainRun n).vertex = G.entryVertex l}

/-- First exit time `T_l = inf {t | v_t ∈ Ex_l} ∈ ℕ∞` of component `G^l` along `mainRun`
(`local-rec-arrival.tex:236`). -/
@[expose] noncomputable def firstCompExitTime (l : Fin k) : ℕ∞ :=
  sInf {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ (G.mainRun n).curr = l ∧ (G.mainRun n).vertex.IsExit}

/-- Predicate testing whether `n : ℕ` lies in the first-visit component subsequence
`t^l_1 < t^l_2 < …` of `G^l` (`S_l ≤ n ≤ T_l`, current component `l`, and call stack equal to
`β^l = β_{S_l}`, `local-rec-arrival.tex:236`). -/
@[expose] def IsFirstVisitTime (l : Fin k) (n : ℕ) : Prop :=
  ∃ s : ℕ, G.firstEntryTime l = s ∧ s ≤ n ∧ (n : ℕ∞) ≤ G.firstCompExitTime l ∧
    (G.mainRun s).curr = l ∧ (G.mainRun n).curr = l ∧
    HEq (G.mainRun n).stack (G.mainRun s).stack

/-- Strictly increasing list of all first-visit times `t^l_1 < t^l_2 < … ≤ t` of component `G^l`
up to global step `t`. -/
@[expose] noncomputable def compVisitTimes (l : Fin k) (t : ℕ) : List ℕ :=
  (List.range (t + 1)).filter fun n =>
    @decide (G.IsFirstVisitTime l n) (Classical.propDecidable _)

theorem compVisitTimes_apply (l : Fin k) (t : ℕ) :
    G.compVisitTimes l t = (List.range (t + 1)).filter fun n =>
      @decide (G.IsFirstVisitTime l n) (Classical.propDecidable _) := rfl

/-- Vertex of `mainRun n` cast into `G.Vertex l` when `(G.mainRun n).curr = l`. -/
@[expose] def runVertexAt (l : Fin k) (n : ℕ) : Option (G.Vertex l) :=
  if h : (G.mainRun n).curr = l then some (h ▸ (G.mainRun n).vertex) else none

theorem runVertexAt_apply (l : Fin k) (n : ℕ) :
    G.runVertexAt l n =
      if h : (G.mainRun n).curr = l then some (h ▸ (G.mainRun n).vertex) else none := rfl

/-- Count of consecutive pairs `(a, b)` in a time list realising edge `e ∈ V_l × V_l`. -/
@[expose] def countEdgeSteps (l : Fin k) (e : G.Vertex l × G.Vertex l) : List ℕ → ℕ
  | a :: b :: rest =>
    (if G.runVertexAt l a = some e.1 ∧ G.runVertexAt l b = some e.2 then 1 else 0) +
      countEdgeSteps l e (b :: rest)
  | _ => 0

/-- **Recursive Run Profile** `Run(G, t) = (Run(G¹, t), …, Run(Gᵏ, t))`
(`local-rec-arrival.tex:236-240`), counting transitions `(v_{t^l_j}, v_{t^l_{j+1}}) = e` with
`t^l_{j+1} ≤ t` for each `l ∈ [k]` and `e ∈ E_l ∪ F_l`. -/
@[expose] noncomputable def recRunProfile (t : ℕ) : G.RecFlow :=
  fun l e => if e ∈ G.flowEdges l then G.countEdgeSteps l e (G.compVisitTimes l t) else 0

theorem recRunProfile_apply (t : ℕ) (l : Fin k) (e : G.Vertex l × G.Vertex l) :
    G.recRunProfile t l e =
      if e ∈ G.flowEdges l then G.countEdgeSteps l e (G.compVisitTimes l t) else 0 := rfl

@[simp] theorem countEdgeSteps_nil (l : Fin k) (e : G.Vertex l × G.Vertex l) :
    G.countEdgeSteps l e [] = 0 := rfl

@[simp] theorem countEdgeSteps_singleton (l : Fin k) (e : G.Vertex l × G.Vertex l) (a : ℕ) :
    G.countEdgeSteps l e [a] = 0 := rfl

theorem countEdgeSteps_cons_cons (l : Fin k) (e : G.Vertex l × G.Vertex l)
    (a b : ℕ) (rest : List ℕ) :
    G.countEdgeSteps l e (a :: b :: rest) =
      (if G.runVertexAt l a = some e.1 ∧ G.runVertexAt l b = some e.2 then 1 else 0) +
        G.countEdgeSteps l e (b :: rest) := rfl

theorem countEdgeSteps_append_singleton (l : Fin k) (e : G.Vertex l × G.Vertex l) :
    ∀ (xs : List ℕ) (a b : ℕ),
      G.countEdgeSteps l e (xs ++ [a, b]) = G.countEdgeSteps l e (xs ++ [a]) +
        if G.runVertexAt l a = some e.1 ∧ G.runVertexAt l b = some e.2 then 1 else 0
  | [], a, b => by simp only [List.nil_append, countEdgeSteps, add_zero, zero_add]
  | [x], a, b => by simp only [List.cons_append, List.nil_append, countEdgeSteps, add_zero]
  | x :: y :: rest, a, b => by
    have ih := countEdgeSteps_append_singleton l e (y :: rest) a b
    simp only [List.cons_append, countEdgeSteps] at ih ⊢
    rw [ih, Nat.add_assoc]

private def stackMem (x : Fin k) : ∀ {a z : Fin k}, G.CallStack a z → Prop
  | a, _, .nil => x = a
  | _, _, .snoc (j := j) p b _ => stackMem x p ∨ x = G.boxLabel j b

/-- Exact characterization of `firstEntryTime l`: when `l` is ever visited, `S_l = s` is the
minimal time with `(mainRun s).curr = l`, and `mainRun s = pushPrefix β^l (initState l)` with
`ActiveStack β^l`. -/
theorem firstEntryTime_spec {l : Fin k} {s : ℕ} (hs : G.firstEntryTime l = s) :
    ∃ β : G.CallStack 0 l,
      G.ActiveStack β ∧
      G.mainRun s = G.pushPrefix β (G.initState l) ∧
      ∀ u < s, (G.mainRun u).curr ≠ l := by
  classical
  let P (n : ℕ) : Prop :=
    ∃ hc : (G.mainRun n).curr = l, hc ▸ (G.mainRun n).vertex = G.entryVertex l
  have hmem : (s : ℕ∞) ∈ {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ P n} := by
    have hne : {(t : ℕ∞) | ∃ n : ℕ, t = n ∧ P n}.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      have : G.firstEntryTime l = ⊤ := by simp only [firstEntryTime, P, he, sInf_empty]
      rw [hs] at this; exact ENat.natCast_ne_top s this
    rw [← hs]; exact csInf_mem hne
  obtain ⟨s', hs', hPs⟩ := hmem
  cases ENat.natCast_inj.mp hs'
  have hmin_P : ∀ u < s, ¬P u := by
    intro u hu hPu
    have hle : G.firstEntryTime l ≤ (u : ℕ∞) := sInf_le ⟨u, rfl, hPu⟩
    rw [hs, Nat.cast_le] at hle; omega
  have hmin_curr : ∀ u < s, (G.mainRun u).curr ≠ l := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu hcu
      rcases u with _ | u
      · exact hmin_P 0 hu ⟨hcu, by cases hcu; rfl⟩
      · have hprev_ne : (G.mainRun u).curr ≠ l := ih u (by omega) (by omega)
        have hstep : G.mainRun (u + 1) = G.step (G.mainRun u) := G.compRun_succ 0 u
        rcases hγ : G.mainRun u with ⟨c, stk, v, q⟩
        rw [hγ] at hprev_ne hstep
        cases v with
        | node n =>
          by_cases hn : n ∈ G.exits c
          · cases stk with
            | nil =>
              simp only [step_apply, hn, ↓reduceDIte] at hstep
              rw [hstep] at hcu; exact hprev_ne hcu
            | @snoc j prev b qPrev =>
              simp only [step_apply, hn, ↓reduceDIte] at hstep
              have hjl : j = l := by rw [hstep] at hcu; exact hcu
              subst hjl
              -- `prev.snoc b qPrev` was pushed from `l` at some earlier step `< u`!
              have hpush : ∃ w ≤ u, (G.mainRun w).curr = j := by
                suffices ∀ t : ℕ, ∀ {c' : Fin k} (st : G.CallStack 0 c'),
                    (G.mainRun t).curr = c' → HEq (G.mainRun t).stack st →
                    ∀ x, G.stackMem x st → ∃ w ≤ t, (G.mainRun w).curr = x by
                  have hmem_j : G.stackMem j (prev.snoc b qPrev) := by
                    rw [stackMem]; left
                    cases prev with
                    | nil => rw [stackMem]
                    | snoc _ _ _ => rw [stackMem]; exact Or.inr rfl
                  exact this u (prev.snoc b qPrev) (by rw [hγ]) (by rw [hγ]) j hmem_j
                intro t; induction t with
                | zero =>
                  intro c' st hc' hst x hx; cases hc'; cases eq_of_heq hst
                  change G.stackMem x .nil at hx; rw [stackMem] at hx; exact ⟨0, le_rfl, hx.symm⟩
                | succ t iht =>
                  intro c' st hc' hst x hx
                  have hst_eq : G.mainRun (t + 1) = G.step (G.mainRun t) := G.compRun_succ 0 t
                  by_cases hxc : x = c'
                  · exact ⟨t + 1, le_rfl, hc'.trans hxc.symm⟩
                  · rcases hgt : G.mainRun t with ⟨ct, stt, vt, qt⟩
                    rw [hgt] at hst_eq
                    have hsub : G.stackMem x stt := by
                      cases vt with
                      | node nv =>
                        by_cases hnv : nv ∈ G.exits ct
                        · cases stt with
                          | nil =>
                            simp only [step_apply, hnv, ↓reduceDIte] at hst_eq
                            rw [hst_eq] at hc' hst; cases hc'; cases eq_of_heq hst; exact hx
                          | snoc pr bb qq =>
                            simp only [step_apply, hnv, ↓reduceDIte] at hst_eq
                            rw [hst_eq] at hc' hst; cases hc'; cases eq_of_heq hst
                            rw [stackMem]; exact Or.inl hx
                        · simp only [step_apply, hnv, ↓reduceDIte] at hst_eq
                          rw [hst_eq] at hc' hst; cases hc'; cases eq_of_heq hst; exact hx
                      | callPort bb =>
                        simp only [step_apply] at hst_eq
                        rw [hst_eq] at hc' hst; cases hc'; cases eq_of_heq hst
                        change G.stackMem x (stt.snoc bb qt) at hx; rw [stackMem] at hx
                        exact Or.resolve_right hx hxc
                      | retPort bb dd =>
                        simp only [step_apply] at hst_eq
                        rw [hst_eq] at hc' hst; cases hc'; cases eq_of_heq hst; exact hx
                    obtain ⟨w, hw, hwc⟩ := iht stt (by rw [hgt]) (by rw [hgt]) x hsub
                    exact ⟨w, by omega, hwc⟩
              obtain ⟨w, hwu, hwc⟩ := hpush
              rcases lt_or_eq_of_le hwu with hlt | rfl
              · exact ih w (by omega) (by omega) hwc
              · exact hprev_ne (by rwa [← hγ])
          · simp only [step_apply, hn, ↓reduceDIte] at hstep
            rw [hstep] at hcu; exact hprev_ne hcu
        | callPort b =>
          simp only [step_apply] at hstep
          have hcl : G.boxLabel c b = l := by rw [hstep] at hcu; exact hcu
          subst hcl
          have hPu1 : P (u + 1) := by dsimp only [P]; rw [hstep]; exact ⟨rfl, rfl⟩
          exact hmin_P (u + 1) hu hPu1
        | retPort b d =>
          simp only [step_apply] at hstep
          rw [hstep] at hcu; exact hprev_ne hcu
  rcases s with _ | s
  · obtain ⟨hl0, -⟩ := hPs; subst hl0
    exact ⟨.nil, .nil 0, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  · obtain ⟨c, β, m, hact, hpre, hdep, hdec⟩ := G.compRun_decompose 0 s
    rcases hcm : G.compRun c m with ⟨c₀, stk, v, q⟩
    rw [hcm] at hdep hdec
    cases stk with
    | snoc _ _ _ => simp only [CallStack.depth_snoc, Nat.add_one_ne_zero] at hdep
    | nil =>
      have hcl : c ≠ l := by
        have : (G.mainRun s).curr = c := by rw [mainRun_eq_compRun, hdec]; rfl
        exact this ▸ hmin_curr s (by omega)
      have hstep : G.mainRun (s + 1) = G.step (G.pushPrefix β ⟨c, .nil, v, q⟩) := by
        rw [mainRun_eq_compRun, compRun_succ, hdec]
      obtain ⟨hPs1, hPs2⟩ := hPs
      cases v with
      | node n =>
        by_cases hn : n ∈ G.exits c
        · cases β with
          | nil =>
            simp only [pushPrefix_mk, CallStack.append_nil, step_apply, hn, ↓reduceDIte] at hstep
            exact (hcl (by rw [hstep] at hPs1; exact hPs1)).elim
          | @snoc j prev b qPrev =>
            simp only [pushPrefix_mk, CallStack.append_nil, step_apply, hn, ↓reduceDIte] at hstep
            revert hPs1 hPs2; rw [hstep]; rintro rfl hv; cases hv
        · simp only [pushPrefix_mk, CallStack.append_nil, step_apply, hn, ↓reduceDIte] at hstep
          exact (hcl (by rw [hstep] at hPs1; exact hPs1)).elim
      | callPort b =>
        simp only [pushPrefix_mk, CallStack.append_nil, step_apply] at hstep
        have hbl : G.boxLabel c b = l := by rw [hstep] at hPs1; exact hPs1
        subst hbl
        exact ⟨β.snoc b q, .snoc b q hact ⟨m, hpre, hcm⟩, hstep, hmin_curr⟩
      | retPort b d =>
        simp only [pushPrefix_mk, CallStack.append_nil, step_apply] at hstep
        exact (hcl (by rw [hstep] at hPs1; exact hPs1)).elim

/-- Exact characterization of `firstCompExitTime l` when `firstEntryTime l = s`: if `G^l`
terminates with first exit time `τ = firstExitTime hl`, then `firstCompExitTime l = s + τ`; if
`G^l` does not terminate, then `firstCompExitTime l = ⊤`. -/
theorem firstCompExitTime_eq {l : Fin k} {s : ℕ} (hs : G.firstEntryTime l = s) :
    (∀ hl : G.CompTerminates l, G.firstCompExitTime l = ((s + G.firstExitTime hl : ℕ) : ℕ∞)) ∧
    (¬G.CompTerminates l → G.firstCompExitTime l = ⊤) := by
  obtain ⟨β, hact, hmain_s, hbefore⟩ := G.firstEntryTime_spec hs
  have hshift : ∀ m, (∀ u < m, ¬(G.compRun l u).IsRootExit) →
      G.mainRun (s + m) = G.pushPrefix β (G.compRun l m) := by
    intro m hm
    rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
      ← compRun_eq_iterate, ← mainRun_eq_compRun, hmain_s]
    exact G.step_iter_pushPrefix β hm
  have hno_sub_exit : ∀ m, (∀ u < m, ¬(G.compRun l u).IsRootExit) →
      (G.compRun l m).curr = l → (G.compRun l m).vertex.IsExit → (G.compRun l m).IsRootExit := by
    intro m hm hcl hex
    by_cases hdep : (G.compRun l m).stack.depth = 0
    · exact ⟨hdep, hex⟩
    · exfalso
      obtain ⟨c, β', s', hact', -, hs'_dep, hdec⟩ := G.compRun_decompose l m
      have hcl' : c = l := by
        rcases hcs : G.compRun c s' with ⟨c₀, stk, _, _⟩
        rw [hcs] at hs'_dep hdec
        obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hs'_dep
        rw [hdec] at hcl; exact hcl
      subst hcl'
      have hl_term : G.CompTerminates c :=
        (G.compTerminates_iff_exists_isRootExit c).mpr
          ⟨s', hs'_dep, by rw [hdec] at hex; exact hex⟩
      have hβ'_pos : 0 < β'.depth := by
        have := congrArg (fun st : G.State c => st.stack.depth) hdec
        simp only [pushPrefix_stack_depth, hs'_dep, add_zero] at this
        omega
      have hlt_self : ∀ {a z : Fin k} {p : G.CallStack a z}, G.ActiveStack p → 0 < p.depth →
          ∀ (ha : G.CompTerminates a), ∃ hz : G.CompTerminates z,
            G.firstExitTime hz < G.firstExitTime ha := by
        intro a z p hp
        induction hp with
        | nil => intro h; exact (lt_irrefl 0 h).elim
        | @snoc j p₀ b q hp₀ hcall ih =>
          intro _ ha
          obtain ⟨sc, hprec, hsc⟩ := hcall
          rcases Nat.eq_zero_or_pos p₀.depth with h0 | hpos
          · obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero p₀ h0
            obtain ⟨hz, hle⟩ := G.firstExitTime_callee_lt hsc hprec ha
            exact ⟨hz, by omega⟩
          · obtain ⟨hj, hlt⟩ := ih hpos ha
            obtain ⟨hz, hle⟩ := G.firstExitTime_callee_lt hsc hprec hj
            exact ⟨hz, by omega⟩
      obtain ⟨hl₂, hlt⟩ := hlt_self hact' hβ'_pos hl_term
      exact lt_irrefl _ hlt
  refine ⟨fun hl => ?_, fun hnl => ?_⟩
  · set τ := G.firstExitTime hl
    apply le_antisymm
    · apply sInf_le
      refine ⟨s + τ, rfl, ?_, ?_⟩
      · rw [hshift τ (fun u hu => G.not_isRootExit_of_lt_firstExitTime hl hu)]
        obtain ⟨q, hq⟩ := G.compRun_firstExitTime hl; rw [hq]; rfl
      · rw [hshift τ (fun u hu => G.not_isRootExit_of_lt_firstExitTime hl hu)]
        obtain ⟨q, hq⟩ := G.compRun_firstExitTime hl; rw [hq]; exact (G.exitOf hl).2
    · apply le_sInf
      rintro _ ⟨n, rfl, hcn, hexn⟩
      rw [Nat.cast_le]
      by_contra hlt
      rcases lt_or_ge n s with hns | hsn
      · exact hbefore n hns hcn
      · have hm_lt : n - s < τ := by omega
        have hst := hshift (n - s) (fun u hu => G.not_isRootExit_of_lt_firstExitTime hl (by omega))
        rw [show s + (n - s) = n by omega] at hst
        have hcl : (G.compRun l (n - s)).curr = l := by rw [hst] at hcn; exact hcn
        have hexl : (G.compRun l (n - s)).vertex.IsExit := by rw [hst] at hexn; exact hexn
        exact G.not_isRootExit_of_lt_firstExitTime hl hm_lt
          (hno_sub_exit (n - s) (fun u hu => G.not_isRootExit_of_lt_firstExitTime hl (by omega))
            hcl hexl)
  · simp only [firstCompExitTime, sInf_eq_top, Set.mem_ofPred, forall_exists_index, and_imp]
    rintro _ n rfl hcn hexn
    rcases lt_or_ge n s with hns | hsn
    · exact (hbefore n hns hcn).elim
    · have hst := hshift (n - s) fun u _ hre =>
        hnl ((G.compTerminates_iff_exists_isRootExit l).mpr ⟨u, hre⟩)
      rw [show s + (n - s) = n by omega] at hst
      have hre := hno_sub_exit (n - s)
        (fun u _ hre => hnl ((G.compTerminates_iff_exists_isRootExit l).mpr ⟨u, hre⟩))
        (by rw [hst] at hcn; exact hcn) (by rw [hst] at hexn; exact hexn)
      exact (hnl ((G.compTerminates_iff_exists_isRootExit l).mpr ⟨n - s, hre⟩)).elim

/-- If component `l` is entered at time `s = S_l` (`mainRun s = pushPrefix β (initState l)`), then
`n` satisfies `IsFirstVisitTime l n` iff `s ≤ n`, `∀ u < n - s, ¬(compRun l u).IsRootExit`, and
`(compRun l (n - s)).stack.depth = 0`; moreover `mainRun n = pushPrefix β (compRun l (n - s))`. -/
theorem isFirstVisitTime_iff {l : Fin k} {s : ℕ} (hs : G.firstEntryTime l = s)
    {β : G.CallStack 0 l} (hmain_s : G.mainRun s = G.pushPrefix β (G.initState l)) (n : ℕ) :
    G.IsFirstVisitTime l n ↔
      s ≤ n ∧ (∀ u < n - s, ¬(G.compRun l u).IsRootExit) ∧
        (G.compRun l (n - s)).stack.depth = 0 := by
  have hshift : ∀ m, (∀ u < m, ¬(G.compRun l u).IsRootExit) →
      G.mainRun (s + m) = G.pushPrefix β (G.compRun l m) := by
    intro m hm
    rw [mainRun_eq_compRun, compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply,
      ← compRun_eq_iterate, ← mainRun_eq_compRun, hmain_s]
    exact G.step_iter_pushPrefix β hm
  have hpre_iff : s ≤ n →
      (((n : ℕ∞) ≤ G.firstCompExitTime l) ↔ ∀ u < n - s, ¬(G.compRun l u).IsRootExit) := by
    intro hsn
    obtain ⟨hT_term, hT_nt⟩ := G.firstCompExitTime_eq hs
    by_cases hl : G.CompTerminates l
    · rw [hT_term hl, Nat.cast_le]
      constructor
      · intro hle u hu; exact G.not_isRootExit_of_lt_firstExitTime hl (by omega)
      · intro hall; by_contra hgt
        exact hall (G.firstExitTime hl) (by omega) (G.firstExitTime_isRootExit hl)
    · rw [hT_nt hl]
      simp only [le_top, true_iff]
      exact fun u _ hre => hl ((G.compTerminates_iff_exists_isRootExit l).mpr ⟨u, hre⟩)
  constructor
  · rintro ⟨s', hs', hsn, hnT, -, hcn, hstk⟩
    cases ENat.natCast_inj.mp (hs.symm.trans hs')
    have hpre := (hpre_iff hsn).mp hnT
    refine ⟨hsn, hpre, ?_⟩
    have hst := hshift (n - s) hpre
    rw [show s + (n - s) = n by omega] at hst
    have hdep_eq : (G.mainRun n).stack.depth = (G.mainRun s).stack.depth := by
      revert hcn hstk; rw [hst, hmain_s]
      rcases G.compRun l (n - s) with ⟨c₀, stk₀, v₀, q₀⟩
      rintro (rfl : c₀ = l) hstk
      exact congrArg CallStack.depth (eq_of_heq hstk)
    rw [hst, hmain_s, pushPrefix_stack_depth, pushPrefix_stack_depth] at hdep_eq
    dsimp only [initState_eq_mk, CallStack.depth_nil] at hdep_eq
    omega
  · rintro ⟨hsn, hpre, hdep0⟩
    refine ⟨s, hs, hsn, (hpre_iff hsn).mpr hpre, by rw [hmain_s]; rfl, ?_, ?_⟩
    · have hst := hshift (n - s) hpre
      rw [show s + (n - s) = n by omega] at hst
      rw [hst]
      rcases hcm : G.compRun l (n - s) with ⟨c, stk, v, q⟩
      rw [hcm] at hdep0
      obtain ⟨rfl, -⟩ := CallStack.eq_nil_of_depth_eq_zero stk hdep0
      rfl
    · have hst := hshift (n - s) hpre
      rw [show s + (n - s) = n by omega] at hst
      rw [hst, hmain_s]
      rcases hcm : G.compRun l (n - s) with ⟨c, stk, v, q⟩
      rw [hcm] at hdep0
      obtain ⟨rfl, rfl⟩ := CallStack.eq_nil_of_depth_eq_zero stk hdep0
      rfl

/-- One-step evolution of `recRunProfile`: if `t + 1` is not a first-visit time of any component, or
is the initial entry `t + 1 = S_l`, then `recRunProfile (t + 1) = recRunProfile t`; if `t + 1` is a
first-visit time of `l` with previous first-visit time `a ≤ t` (no first-visit time in `(a, t]`) and
edge `e = (v_a, v_{t+1}) ∈ E_l ∪ F_l`, then `recRunProfile (t + 1) = recRunProfile t + U_{l, e}`. -/
theorem recRunProfile_succ_unchanged {t : ℕ}
    (h : ∀ l : Fin k, G.IsFirstVisitTime l (t + 1) → G.firstEntryTime l = ((t + 1 : ℕ) : ℕ∞)) :
    G.recRunProfile (t + 1) = G.recRunProfile t := by
  classical
  funext l e
  by_cases he : e ∈ G.flowEdges l
  · simp only [recRunProfile, he, ↓reduceIte, compVisitTimes]
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    by_cases hfv : G.IsFirstVisitTime l (t + 1)
    · have hs := h l hfv
      have hnil : ((List.range (t + 1)).filter fun n =>
          @decide (G.IsFirstVisitTime l n) (Classical.propDecidable _)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro n hn
        simp only [List.mem_range] at hn
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        rintro ⟨s, hs', hsn, -⟩
        cases ENat.natCast_inj.mp (hs.symm.trans hs')
        omega
      rw [hnil]
      simp only [@decide_eq_true _ (Classical.propDecidable _) hfv, Bool.cond_true,
        List.nil_append]
      rfl
    · simp only [@decide_eq_false _ (Classical.propDecidable _) hfv, Bool.cond_false,
        List.append_nil]
  · simp only [recRunProfile, he, ↓reduceIte]

theorem recRunProfile_succ_step {t a : ℕ} {l : Fin k} {u w : G.Vertex l}
    (hat : a ≤ t) (hfa : G.IsFirstVisitTime l a)
    (hgap : ∀ n, a < n → n ≤ t → ¬G.IsFirstVisitTime l n)
    (hf1 : G.IsFirstVisitTime l (t + 1))
    (hva : G.runVertexAt l a = some u) (hvw : G.runVertexAt l (t + 1) = some w)
    (he : (u, w) ∈ G.flowEdges l) :
    G.recRunProfile (t + 1) = G.addFlow (G.recRunProfile t) (G.unitFlow l (u, w)) := by
  classical
  have hcl : (G.mainRun (t + 1)).curr = l := hf1.choose_spec.2.2.2.2.1
  funext l' e'
  by_cases hll : l' = l
  · subst hll
    by_cases he' : e' ∈ G.flowEdges l'
    · have hsplit : List.range (t + 1) =
          List.range a ++ [a] ++ (List.range (t - a)).map (· + (a + 1)) := by
        apply List.ext_getElem
        · simp only [List.length_range, List.length_append, List.length_singleton, List.length_map]
          omega
        · intro idx h1 h2
          simp only [List.getElem_range]
          by_cases hia : idx < a
          · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
              List.getElem_range]
          · by_cases hieq : idx = a
            · subst hieq
              have hlen1 : idx < (List.range idx ++ [idx]).length := by simp
              have hlen2 : (List.range idx).length ≤ idx := by simp
              rw [List.getElem_append_left hlen1, List.getElem_append_right hlen2]
              simp only [List.length_range, Nat.sub_self, List.getElem_singleton]
            · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
              simp only [List.length_append, List.length_range, List.length_singleton]
              omega
      have htail_nil : (((List.range (t - a)).map (· + (a + 1))).filter
          fun n => decide (G.IsFirstVisitTime l' n)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro n hn
        simp only [List.mem_map, List.mem_range] at hn
        obtain ⟨d, hd, rfl⟩ := hn
        simp only [decide_eq_true_eq]
        exact hgap _ (by omega) (by omega)
      have hvt : G.compVisitTimes l' t =
          ((List.range a).filter fun n =>
            @decide (G.IsFirstVisitTime l' n) (Classical.propDecidable _)) ++ [a] := by
        simp only [compVisitTimes, hsplit, List.filter_append, List.filter_singleton, htail_nil,
          List.append_nil, @decide_eq_true _ (Classical.propDecidable _) hfa, Bool.cond_true]
      have hvt1 : G.compVisitTimes l' (t + 1) =
          ((List.range a).filter fun n =>
            @decide (G.IsFirstVisitTime l' n) (Classical.propDecidable _)) ++ [a, t + 1] := by
        rw [compVisitTimes, List.range_succ, List.filter_append, List.filter_singleton,
          ← compVisitTimes, hvt]
        simp only [@decide_eq_true _ (Classical.propDecidable _) hf1, Bool.cond_true,
          List.append_assoc]
        rfl
      simp only [recRunProfile, he', ↓reduceIte, addFlow_apply, unitFlow_self, addCompFlow_apply,
        unitCompFlow_apply,
        hvt, hvt1, G.countEdgeSteps_append_singleton, hva, hvw, Option.some.injEq]
      congr 1
      rcases e' with ⟨e1, e2⟩
      simp only [Prod.mk.injEq, eq_comm]
    · have hne : e' ≠ (u, w) := fun h => he' (h ▸ he)
      simp only [recRunProfile, he', ↓reduceIte, addFlow_apply, unitFlow_self, addCompFlow_apply,
        unitCompFlow_apply,
        hne]
  · have hnf : ¬G.IsFirstVisitTime l' (t + 1) := fun hf' =>
      hll (hf'.choose_spec.2.2.2.2.1.symm.trans hcl)
    simp only [addFlow_apply, G.unitFlow_of_ne _ hll, addCompFlow_apply, zeroCompFlow_apply,
      add_zero, recRunProfile]
    split_ifs with he'
    · rw [compVisitTimes, List.range_succ, List.filter_append, List.filter_singleton,
        ← compVisitTimes]
      simp only [@decide_eq_false _ (Classical.propDecidable _) hnf, Bool.cond_false,
        List.append_nil]
    · rfl

/-- Deterministic component-level summary transition function: steps at sources via `(succ, flip)`,
steps across boxes with terminating callees via `(.retPort b (exitOf hc), q)`, and halts at exits or
non-terminating boxes. -/
@[expose] noncomputable def compSummaryStep (l : Fin k)
    (st : G.Vertex l × G.SwitchPos l) : Option (G.Vertex l × G.SwitchPos l) :=
  if hs : st.1.IsSource then
    let u : G.Source l := ⟨st.1, hs⟩
    some ((G.succ l (st.2 u) u).1, G.flip l u st.2)
  else
    match st.1 with
    | .callPort b =>
      @dite _ (G.CompTerminates (G.boxLabel l b)) (Classical.propDecidable _)
        (fun hc => some (.retPort b (G.exitOf hc), st.2)) (fun _ => none)
    | _ => none

omit [NeZero k] in
theorem compSummaryStep_apply (l : Fin k)
    (st : G.Vertex l × G.SwitchPos l) :
    G.compSummaryStep l st =
    if hs : st.1.IsSource then
      let u : G.Source l := ⟨st.1, hs⟩
      some ((G.succ l (st.2 u) u).1, G.flip l u st.2)
    else
      match st.1 with
      | .callPort b =>
        @dite _ (G.CompTerminates (G.boxLabel l b)) (Classical.propDecidable _)
          (fun hc => some (.retPort b (G.exitOf hc), st.2)) (fun _ => none)
      | _ => none := rfl

/-- Along any prefix of a component flow `x` matching `n` steps of `compSummaryStep l` from
`(entryVertex l, initSwitch l)`, the switch bit `q u` tracks `x(u, s⁰) ≠ x(u, s¹)` and
`nextSwitchDest l x u = (succ l (q u) u).1`. -/
@[expose] def SwitchMatchesFlow (l : Fin k) (x : G.CompFlow l) (q : G.SwitchPos l) : Prop :=
  ∀ u : G.Source l, (G.s0 l u).1 ≠ (G.s1 l u).1 →
    (if q u = false then x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1)
     else x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1)

omit [NeZero k] in
theorem nextSwitchDest_of_switchMatchesFlow {l : Fin k} {x : G.CompFlow l}
    {q : G.SwitchPos l} (hm : G.SwitchMatchesFlow l x q) (u : G.Source l) :
    G.nextSwitchDest l x u = (G.succ l (q u) u).1 := by
  simp only [nextSwitchDest_apply]
  by_cases hsame : (G.s0 l u).1 = (G.s1 l u).1
  · rw [hsame, ite_eq_left rfl]
    cases q u <;> [exact hsame.symm; rfl]
  · have hu := hm u hsame
    cases hqu : q u <;> rw [hqu] at hu
    · simp only [↓reduceIte] at hu; rw [ite_eq_left hu]; rfl
    · simp only [Bool.true_eq_false, ↓reduceIte] at hu; rw [ite_eq_right (by omega)]; rfl

omit [NeZero k] in
theorem switchMatchesFlow_step_source {l : Fin k} {x : G.CompFlow l} {q : G.SwitchPos l}
    (hm : G.SwitchMatchesFlow l x q) (u : G.Source l) :
    G.SwitchMatchesFlow l (G.addCompFlow x (G.unitCompFlow l (u.1, (G.succ l (q u) u).1)))
      (G.flip l u q) := by
  intro u' hne
  by_cases hu : u' = u
  · subst hu
    have h0 := hm u' hne
    rw [flip_self]
    cases hqu : q u' <;> rw [hqu] at h0
    · simp only [↓reduceIte, Bool.not_false, Bool.true_eq_false, succ_false, addCompFlow_apply,
        unitCompFlow_apply] at h0 ⊢
      have hn1 : (u'.1, (G.s1 l u').1) ≠ (u'.1, (G.s0 l u').1) :=
        fun h => hne (Prod.mk.inj h).2.symm
      simp only [hn1, ↓reduceIte, add_zero, h0]
    · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true, succ_true, addCompFlow_apply,
        unitCompFlow_apply] at h0 ⊢
      have hn0 : (u'.1, (G.s0 l u').1) ≠ (u'.1, (G.s1 l u').1) := fun h => hne (Prod.mk.inj h).2
      simp only [hn0, ↓reduceIte, add_zero, h0]
  · rw [G.flip_of_ne l hu]
    have hn0 : (u'.1, (G.s0 l u').1) ≠ (u.1, (G.succ l (q u) u).1) :=
      fun h => hu (Subtype.ext (Prod.mk.inj h).1)
    have hn1 : (u'.1, (G.s1 l u').1) ≠ (u.1, (G.succ l (q u) u).1) :=
      fun h => hu (Subtype.ext (Prod.mk.inj h).1)
    simpa only [addCompFlow_apply, unitCompFlow_apply, hn0, hn1, ↓reduceIte,
      add_zero] using hm u' hne

/-- Combined milestone invariant linking step `m` of `recFlowLine` to a global run time `τ` with
`recRunProfile τ = X`. -/
structure LineRunMilestone (m τ : ℕ) (X : G.RecFlow) : Prop where
  /-- `recFlowLine m = some X`. -/
  line_eq : G.recFlowLine m = some X
  /-- `recRunProfile τ = X`. -/
  profile_eq : G.recRunProfile τ = X
  /-- Unentered components have zero flow. -/
  unvisited_zero : ∀ l : Fin k, (τ : ℕ∞) < G.firstEntryTime l → X l = G.zeroCompFlow l
  /-- Entered components track their latest first-visit time `a ≤ τ` and `compSummaryStep`. -/
  visited_sync : ∀ (l : Fin k) (s : ℕ), G.firstEntryTime l = s → s ≤ τ →
    ∃ (a : ℕ) (β : G.CallStack 0 l) (q : G.SwitchPos l),
      s ≤ a ∧ a ≤ τ ∧ G.ActiveStack β ∧
      G.mainRun s = G.pushPrefix β (G.initState l) ∧
      G.IsFirstVisitTime l a ∧
      (∀ n, a < n → n ≤ τ → ¬G.IsFirstVisitTime l n) ∧
      (∀ u < a - s, ¬(G.compRun l u).IsRootExit) ∧
      G.compRun l (a - s) = ⟨l, .nil, G.currVertex l (X l), q⟩ ∧
      G.mainRun a = ⟨l, β, G.currVertex l (X l), q⟩ ∧
      G.SwitchMatchesFlow l (X l) q ∧
      FuncDigraph.iter (G.compSummaryStep l) (G.compFlowVal l (X l))
        (G.entryVertex l, G.initSwitch l) = some (G.currVertex l (X l), q)
  /-- Active cursor synchronization linking `mainRun τ` to `c = activeComp X` or
  `i = prevPendingComp X`. -/
  cursor_sync :
    let c := G.activeComp X
    if G.IsCompleteRSF X then
      (G.mainRun τ).IsRootExit
    else if c ∈ G.completeComps X then
      (∃ s : ℕ, G.firstEntryTime c = s ∧ s ≤ τ ∧ G.IsFirstVisitTime c τ) ∨
      (∃ s : ℕ, G.firstEntryTime (G.prevPendingComp X) = s ∧ s ≤ τ ∧
        G.IsFirstVisitTime (G.prevPendingComp X) τ)
    else if (τ : ℕ∞) < G.firstEntryTime c ∨ G.IsLassoedRSF X then
      ∃ s : ℕ, G.firstEntryTime (G.prevPendingComp X) = s ∧ s ≤ τ ∧
        G.IsFirstVisitTime (G.prevPendingComp X) τ
    else
      ∃ s : ℕ, G.firstEntryTime c = s ∧ s ≤ τ ∧ G.IsFirstVisitTime c τ

theorem milestone_zero : G.LineRunMilestone 0 0 G.zeroFlow where
  line_eq := rfl
  profile_eq := by
    funext l e
    by_cases he : e ∈ G.flowEdges l <;> simp only [recRunProfile, he, ↓reduceIte, zeroFlow_apply,
      zeroCompFlow_apply, compVisitTimes]
    have : List.range 1 = [0] := rfl; rw [this, List.filter_singleton]
    cases @decide (G.IsFirstVisitTime l 0) (Classical.propDecidable _) <;> rfl
  unvisited_zero _ _ := rfl
  visited_sync l s hs hs0 := by
    have hs_eq : s = 0 := by omega
    subst hs_eq
    obtain ⟨β, hact, h0, -⟩ := G.firstEntryTime_spec hs
    have hl0 : l = 0 := by
      have hc : (G.mainRun 0).curr = l := by rw [h0]; rfl
      exact hc.symm
    subst hl0
    have hβ : β = .nil := by
      have hd := congrArg (fun st : G.State 0 => st.stack.depth) h0
      simp only [mainRun_eq_compRun, compRun_zero, initState_eq_mk, pushPrefix_mk,
        CallStack.append_nil,
        CallStack.depth_nil] at hd
      obtain ⟨_, h⟩ := CallStack.eq_nil_of_depth_eq_zero β hd.symm; exact h
    subst hβ
    have hfv0 : G.IsFirstVisitTime 0 0 :=
      (G.isFirstVisitTime_iff hs h0 0).mpr ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
    refine ⟨0, .nil, G.initSwitch 0, le_rfl, le_rfl, .nil 0, rfl, hfv0,
      fun _ h1 h2 => by omega, fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ?_,
      fun _ _ => by simp only [initSwitch_apply, ↓reduceIte]; rfl, ?_⟩
    · simp only [zeroFlow_apply, currVertex_zeroCompFlow]; rfl
    · simp only [zeroFlow_apply, currVertex_zeroCompFlow]; rfl
    · simp only [zeroFlow_apply, compFlowVal_eq_sum, zeroCompFlow_apply, Finset.sum_const_zero,
      FuncDigraph.iter_zero,
        currVertex_zeroCompFlow]
  cursor_sync := by
    have hS0 : G.firstEntryTime 0 = ((0 : ℕ) : ℕ∞) :=
      le_antisymm (sInf_le ⟨0, rfl, rfl, rfl⟩) zero_le
    have hact0 : G.activeComp G.zeroFlow = 0 := by
      obtain ⟨j, hj⟩ := G.zeroFlow_isRunLikeRSF.pendingChain
      have hJ : G.pendingComps G.zeroFlow = ∅ := by
        ext l; simp only [mem_pendingComps_iff, zeroFlow_apply, currVertex_zeroCompFlow,
          entryVertex_eq_node, CompVertex.not_isCall_node, Finset.notMem_empty]
      rw [hj.activeComp_eq, ← hj.2.1]; congr 1
      exact Fin.ext (Finset.card_eq_zero.mpr hJ)
    have hfv0 : G.IsFirstVisitTime 0 0 :=
      (G.isFirstVisitTime_iff hS0 (β := .nil) rfl 0).mpr
        ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
    dsimp only
    rw [hact0]
    split_ifs with hc hcc h2
    · refine ⟨rfl, ?_⟩
      change (G.entryVertex 0).IsExit
      simpa only [isCompleteRSF_iff, mem_completeComps_iff, zeroFlow_apply,
        currVertex_zeroCompFlow] using hc
    · exact (hc hcc).elim
    · exfalso
      rcases h2 with hlt | hlasso
      · rw [hS0] at hlt; exact lt_irrefl _ hlt
      · rw [isLassoedRSF_iff, hact0, mem_pendingComps_iff, zeroFlow_apply,
        currVertex_zeroCompFlow] at hlasso
        exact hlasso
    · exact ⟨0, hS0, le_rfl, hfv0⟩

end SingleLine

end RecArrivalGraph

end Papers.arxiv_2310_01004
