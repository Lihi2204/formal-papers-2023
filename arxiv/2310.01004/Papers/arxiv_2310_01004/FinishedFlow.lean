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

public import Papers.arxiv_2310_01004.RunLikeFlow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part 2c): Finished Flows, Termination Certification, `Adv`/`Prev`, and Overflow Note

Formalizes overflowing, just-overflowing, post-overflowing, and finished run-like recursive
switching flows (`local-rec-arrival.tex:336-359`), existence and uniqueness of a finished run-like
recursive switching flow (`existsUnique_finished_runLikeRSF`), termination certification, the
Unique-EOPL local-search operators `advFlow` (`Adv`) and `prevFlow` (`Prev`) with potential
`flowVal` (`Val`) (`local-rec-arrival.tex:374-407`), and the public 5-node counterexample
`literal_justOverflowing_counterexample` to the literal wording of `just-overflowing` /
`post-overflowing` (`local-rec-arrival.tex:340-345`).
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

private theorem ff_indicator_eq {V : Type*} [DecidableEq V] (a b : V) :
    SwitchGraph.indicator a b = if a = b then 1 else 0 := rfl

universe u

namespace RecArrivalGraph

section SingleLine

variable {k : ℕ} (G : RecArrivalGraph.{u} k) [NeZero k]

/-! ### 3. Overflowing, Finished Run-Like Flows, Termination Certification, and `Adv`/`Prev` -/

/-- Per-component overflow threshold `2 ^ (2 * |V_l|) = 2 ^ p(|V_l|)` (`p(n) = 2n`,
`local-rec-arrival.tex:336-343`). -/
@[expose, nolint defsWithUnderscore] def compOverflowBound (l : Fin k) : ℕ :=
  2 ^ (2 * Fintype.card (G.Vertex l))

omit [NeZero k] in
theorem compOverflowBound_eq (l : Fin k) :
    G.compOverflowBound l = 2 ^ (2 * Fintype.card (G.Vertex l)) := rfl

/-- Maximum component vertex count `max_{l ∈ [k]} |V_l|`. -/
@[expose, nolint defsWithUnderscore] def maxVertexCard : ℕ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun l : Fin k => Fintype.card (G.Vertex l)

/-- Global coordinate cap `N = 2 ^ (2 * max_l |V_l|) + 1` defining the bounded domain `ℱ^N`
(`local-rec-arrival.tex:347`). -/
@[expose, nolint defsWithUnderscore] def maxFlowBound : ℕ :=
  2 ^ (2 * G.maxVertexCard) + 1

theorem maxFlowBound_eq : G.maxFlowBound = 2 ^ (2 * G.maxVertexCard) + 1 := rfl

theorem compOverflowBound_add_one_le_maxFlowBound (l : Fin k) :
    G.compOverflowBound l + 1 ≤ G.maxFlowBound := by
  apply Nat.add_le_add_right
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_left
  exact Finset.le_sup' (fun j : Fin k => Fintype.card (G.Vertex j)) (Finset.mem_univ l)

/-- Shared pigeonhole helper on `compSummaryStep`: if `compFlowVal l (X l) > |V_l| · 2^{|Sor_l|}`,
then component `l` cannot terminate (`¬G.CompTerminates l`), has an active call stack `β_l`, and
the current summary state `(d^l_X, q_l)` has a defined next `compSummaryStep`. -/
private theorem milestone_compFlowVal_gt_spec {G : RecArrivalGraph.{u} k} {X : G.RecFlow}
    {m τ : ℕ} (hm : G.LineRunMilestone m τ X) {l : Fin k}
    (hgt : Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) < G.compFlowVal l (X l)) :
    ¬G.CompTerminates l ∧
      ∃ (β_l : G.CallStack 0 l) (q_l : G.SwitchPos l),
        G.ActiveStack β_l ∧ G.compSummaryStep l (G.currVertex l (X l), q_l) ≠ none := by
  have hl_nz : X l ≠ G.zeroCompFlow l := fun hz => by
    simp only [hz, compFlowVal_eq_sum, zeroCompFlow_apply, Finset.sum_const_zero] at hgt; omega
  obtain ⟨s_l, hs_l, hsl_le⟩ : ∃ s_l : ℕ, G.firstEntryTime l = s_l ∧ s_l ≤ τ := by
    have hle : G.firstEntryTime l ≤ (τ : ℕ∞) := by
      by_contra h; exact hl_nz (hm.unvisited_zero l (lt_of_not_ge h))
    cases hz : G.firstEntryTime l with
    | top => rw [hz] at hle; exact (ENat.natCast_ne_top τ (top_le_iff.mp hle)).elim
    | coe sl => exact ⟨sl, rfl, Nat.cast_le.mp (hz ▸ hle)⟩
  obtain ⟨_, β_l, q_l, _, _, hact_bl, -, _, _, _, _, _, _, hiter⟩ :=
    hm.visited_sync l s_l hs_l hsl_le
  set S := G.compFlowVal l (X l)
  let N := Fintype.card (G.Vertex l × G.SwitchPos l)
  have hN : N = Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) := by
    simp only [N, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  have hdef : ∀ idx : Fin (N + 1),
      ∃ st, FuncDigraph.iter (G.compSummaryStep l) idx.val (G.entryVertex l, G.initSwitch l) =
        some st := by
    intro idx
    cases hz : FuncDigraph.iter (G.compSummaryStep l) idx.val (G.entryVertex l, G.initSwitch l) with
    | none =>
      have hadd := FuncDigraph.iter_add (G.compSummaryStep l) idx.val (S - idx.val)
        (G.entryVertex l, G.initSwitch l)
      rw [Nat.add_sub_cancel' (by omega), hiter, hz, Option.bind_none] at hadd; cases hadd
    | some st => exact ⟨st, rfl⟩
  choose f hf using hdef
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega)
  have hpair : ∃ a b : ℕ, a < b ∧ b < S ∧
      FuncDigraph.iter (G.compSummaryStep l) a (G.entryVertex l, G.initSwitch l) = some (f i₁) ∧
      FuncDigraph.iter (G.compSummaryStep l) b (G.entryVertex l, G.initSwitch l) = some (f i₁) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨i₁.val, i₂.val, h, by omega, hf i₁, heq ▸ hf i₂⟩
    · exact ⟨i₂.val, i₁.val, h, by omega, heq ▸ hf i₂, hf i₁⟩
  obtain ⟨a, b, hab, hbS, ha_eq, hb_eq⟩ := hpair
  have hcyc : FuncDigraph.iter (G.compSummaryStep l) (b - a) (f i₁) = some (f i₁) := by
    have hadd := FuncDigraph.iter_add (G.compSummaryStep l) a (b - a)
      (G.entryVertex l, G.initSwitch l)
    rw [Nat.add_sub_cancel' hab.le, hb_eq, ha_eq, Option.bind_some] at hadd
    exact hadd.symm
  have hsim : ∀ st st', G.compSummaryStep l st = some st' →
      ∃ d ≥ 1, G.step^[d] (⟨l, .nil, st.1, st.2⟩ : G.State l) = ⟨l, .nil, st'.1, st'.2⟩ ∧
        ∀ u < d, ¬(G.step^[u] (⟨l, .nil, st.1, st.2⟩ : G.State l)).IsRootExit := by
    rintro ⟨v, q⟩ st' hst
    by_cases hs : v.IsSource
    · simp only [compSummaryStep_apply, hs, ↓reduceDIte, Option.some.injEq] at hst
      subst hst
      refine ⟨1, le_rfl, ?_, fun u hu => by
        obtain rfl : u = 0 := by omega
        exact fun h => CompVertex.not_isExit_of_isSource hs h.2⟩
      cases v with
      | node n =>
        have hn : n ∉ G.exits l := hs
        simp only [Function.iterate_one, step_apply, hn, ↓reduceDIte]
      | callPort _ => exact hs.elim
      | retPort _ _ => rfl
    · cases v with
      | node _ => simp only [compSummaryStep_apply, hs, ↓reduceDIte] at hst; cases hst
      | retPort _ _ => exact (hs trivial).elim
      | callPort b' =>
        simp only [compSummaryStep_apply, hs, ↓reduceDIte] at hst
        split_ifs at hst with hc
        simp only [Option.some.injEq] at hst; subst hst
        obtain ⟨hret, hpos⟩ := G.step_iter_callPort_return .nil b' q hc
        refine ⟨G.firstExitTime hc + 2, by omega, hret, fun u hu => ?_⟩
        rcases Nat.eq_zero_or_pos u with rfl | hup
        · exact fun h => h.2
        · have hp : 0 < (G.step^[u] ⟨l, .nil, .callPort b', q⟩).stack.depth :=
            hpos u hup (by omega)
          exact fun h => not_lt_of_ge (le_of_eq h.1) hp
  have hsim_iter : ∀ n st₀ st₁, FuncDigraph.iter (G.compSummaryStep l) n st₀ = some st₁ →
      ∃ t ≥ n, G.step^[t] (⟨l, .nil, st₀.1, st₀.2⟩ : G.State l) = ⟨l, .nil, st₁.1, st₁.2⟩ ∧
        ∀ u < t, ¬(G.step^[u] (⟨l, .nil, st₀.1, st₀.2⟩ : G.State l)).IsRootExit := by
    intro n
    induction n with
    | zero =>
      intro st₀ st₁ h; cases Option.some_injective _ h
      exact ⟨0, le_rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      intro st₀ st₁ h
      rw [FuncDigraph.iter_succ, Option.bind_eq_some_iff] at h
      obtain ⟨stm, hm0, hm1⟩ := h
      obtain ⟨t0, ht0, heq0, hno0⟩ := ih st₀ stm hm0
      obtain ⟨d, hd, heqd, hnod⟩ := hsim stm st₁ hm1
      refine ⟨t0 + d, by omega, by rw [Nat.add_comm, Function.iterate_add_apply, heq0, heqd],
        fun u hu => ?_⟩
      rcases lt_or_ge u t0 with hlt | hge
      · exact hno0 u hlt
      · rw [show u = (u - t0) + t0 by omega, Function.iterate_add_apply, heq0]
        exact hnod (u - t0) (by omega)
  have hnl_term : ¬G.CompTerminates l := by
    intro hlt
    let M := G.firstExitTime hlt + 1
    have hall : FuncDigraph.iter (G.compSummaryStep l) (a + (b - a) * M)
        (G.entryVertex l, G.initSwitch l) = some (f i₁) := by
      have hmul : ∀ q_n, FuncDigraph.iter (G.compSummaryStep l) ((b - a) * q_n) (f i₁) =
          some (f i₁) := by
        intro q_n
        induction q_n with
        | zero => rfl
        | succ q_n ihq => rw [Nat.mul_succ, FuncDigraph.iter_add, ihq, Option.bind_some, hcyc]
      rw [FuncDigraph.iter_add, ha_eq, Option.bind_some, hmul M]
    obtain ⟨t, ht, -, hnot⟩ := hsim_iter _ _ _ hall
    have hM_le : M ≤ (b - a) * M := Nat.le_mul_of_pos_left M (by omega)
    exact hnot (G.firstExitTime hlt) (by omega) (G.firstExitTime_isRootExit hlt)
  refine ⟨hnl_term, β_l, q_l, hact_bl, ?_⟩
  let r_rem := (S - a) % (b - a)
  have hr_lt : r_rem < b - a := Nat.mod_lt _ (by omega)
  have hS_mod : FuncDigraph.iter (G.compSummaryStep l) S (G.entryVertex l, G.initSwitch l) =
      FuncDigraph.iter (G.compSummaryStep l) r_rem (f i₁) := by
    have hadd := FuncDigraph.iter_add (G.compSummaryStep l) a (S - a)
      (G.entryVertex l, G.initSwitch l)
    rw [Nat.add_sub_cancel' (by omega), ha_eq, Option.bind_some] at hadd
    rw [hadd, FuncDigraph.iter_mod_of_period hcyc (S - a)]
  have hrem_some : ∃ st',
      FuncDigraph.iter (G.compSummaryStep l) (a + (r_rem + 1))
        (G.entryVertex l, G.initSwitch l) = some st' := by
    cases hz : FuncDigraph.iter (G.compSummaryStep l) (a + (r_rem + 1))
        (G.entryVertex l, G.initSwitch l) with
    | some st' => exact ⟨st', rfl⟩
    | none =>
      have hadd := FuncDigraph.iter_add (G.compSummaryStep l) (a + (r_rem + 1))
        (S - (a + (r_rem + 1))) (G.entryVertex l, G.initSwitch l)
      rw [Nat.add_sub_cancel' (by omega), hiter, hz, Option.bind_none] at hadd; cases hadd
  obtain ⟨st', hst'⟩ := hrem_some
  have hstep_eq : G.compSummaryStep l (G.currVertex l (X l), q_l) = some st' := by
    have h1 : FuncDigraph.iter (G.compSummaryStep l) (a + (r_rem + 1))
        (G.entryVertex l, G.initSwitch l) =
        (FuncDigraph.iter (G.compSummaryStep l) (r_rem + 1) (f i₁)) := by
      rw [FuncDigraph.iter_add, ha_eq, Option.bind_some]
    rw [FuncDigraph.iter_succ, ← hS_mod, hiter, Option.bind_some] at h1
    exact h1.symm.trans hst'
  rw [hstep_eq]; exact Option.some_ne_none _

/-- Component state-space pigeonhole lemma: if a run-like flow `X ∈ 𝒳` has `compFlowVal l (X l) >
|V_l| · 2^{|Sor_l|}` (in particular, if any coordinate exceeds `2 ^ (2 * |V_l|)`), then `G` does
not terminate. -/
theorem IsRunLikeRSF.not_terminates_of_compFlowVal_gt {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) {l : Fin k}
    (hgt : Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) < G.compFlowVal l (X l)) :
    ¬G.Terminates := by
  obtain ⟨τ, hm⟩ := G.exists_milestone_of_recFlowLine (G.isRunLikeRSF_iff_recFlowLine.mp hX)
  obtain ⟨hnl_term, β_l, -, hact_bl, -⟩ := milestone_compFlowVal_gt_spec hm hgt
  intro h0_term
  have hprop : ∀ {z : Fin k} {p : G.CallStack 0 z}, G.ActiveStack p → G.CompTerminates z := by
    intro z p hp
    induction hp with
    | nil => exact h0_term
    | @snoc j0 p0 b0 q0 _ hcall ih =>
      obtain ⟨sc0, hpr0, hsc0⟩ := hcall
      exact (G.firstExitTime_callee_lt hsc0 hpr0 ih).1
  exact hnl_term (hprop hact_bl)

/-- A flow tuple `X` is *overflowing* if some edge `e ∈ E_l ∪ F_l` has coordinate
`x^l_e ≥ 2 ^ (2 * |V_l|) + 1`. -/
@[expose, nolint defsWithUnderscore] def IsOverflowing (X : G.RecFlow) : Prop :=
  ∃ l : Fin k, ∃ e ∈ G.flowEdges l, G.compOverflowBound l + 1 ≤ X l e

omit [NeZero k] in
theorem isOverflowing_iff (X : G.RecFlow) :
    G.IsOverflowing X ↔ ∃ l : Fin k, ∃ e ∈ G.flowEdges l, G.compOverflowBound l + 1 ≤ X l e :=
  Iff.rfl

instance instDecidableIsOverflowing (X : G.RecFlow) : Decidable (G.IsOverflowing X) :=
  inferInstanceAs (Decidable (∃ l : Fin k, ∃ e ∈ G.flowEdges l, G.compOverflowBound l + 1 ≤ X l e))

theorem IsRunLikeRSF.not_terminates_of_isOverflowing {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hov : G.IsOverflowing X) : ¬G.Terminates := by
  obtain ⟨l, e, he, hle⟩ := hov
  apply hX.not_terminates_of_compFlowVal_gt (l := l)
  have hval : G.compOverflowBound l + 1 ≤ G.compFlowVal l (X l) :=
    hle.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
  have hsrc_le : Fintype.card (G.Source l) ≤ Fintype.card (G.Vertex l) :=
    Fintype.card_subtype_le _
  have hpow_le : 2 ^ Fintype.card (G.Source l) ≤ 2 ^ Fintype.card (G.Vertex l) :=
    Nat.pow_le_pow_right (by omega) hsrc_le
  have hcard_le : Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) ≤
      G.compOverflowBound l :=
    (Nat.mul_le_mul_left _ hpow_le).trans
      (SwitchGraph.card_state_le_two_pow_witnessPoly (Fintype.card (G.Vertex l)))
  omega

/-- Every complete run-like flow certifies termination at its current exit node `d^1_X ∈ Ex_1`. -/
theorem IsRunLikeRSF.terminates_of_isCompleteRSF {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hc : G.IsCompleteRSF X) :
    ∃ d : G.ExitNode 0, G.currVertex 0 (X 0) = .node d.1 ∧ G.TerminatesAt d.1 := by
  obtain ⟨τ, hm⟩ := G.exists_milestone_of_recFlowLine (G.isRunLikeRSF_iff_recFlowLine.mp hX)
  have hS0 : G.firstEntryTime 0 = ((0 : ℕ) : ℕ∞) :=
    le_antisymm (sInf_le ⟨0, rfl, rfl, rfl⟩) zero_le
  obtain ⟨a, β, q, -, -, -, hms, -, _, _, hcr, -, _, _⟩ :=
    hm.visited_sync 0 0 hS0 (Nat.zero_le τ)
  have hex := G.mem_completeComps_iff.mp hc
  rcases hv0 : G.currVertex 0 (X 0) with d | _ | _
  · have hd : d ∈ G.exits 0 := by rwa [hv0] at hex
    rw [hv0, Nat.sub_zero] at hcr
    have hre : (G.compRun 0 a).IsRootExit := by rw [hcr]; exact ⟨rfl, hd⟩
    exact ⟨⟨d, hd⟩, rfl, hd, a, fun i hi => ⟨q, (G.compRun_eq_of_isRootExit hre hi).trans hcr⟩⟩
  · rw [hv0] at hex; exact hex.elim
  · rw [hv0] at hex; exact hex.elim

/-- Every lassoed run-like flow certifies non-termination of `G`. -/
theorem IsRunLikeRSF.not_terminates_of_isLassoedRSF {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hl : G.IsLassoedRSF X) : ¬G.Terminates := by
  obtain ⟨τ, hm⟩ := G.exists_milestone_of_recFlowLine (G.isRunLikeRSF_iff_recFlowLine.mp hX)
  have hstay := ((G.milestone_advance hm).1 (.inr hl)).2
  rintro ⟨d, hd, t, ht⟩
  let T := max τ t
  obtain ⟨q, hq⟩ := ht T (le_max_right _ _)
  have hS0 : G.firstEntryTime 0 = ((0 : ℕ) : ℕ∞) :=
    le_antisymm (sInf_le ⟨0, rfl, rfl, rfl⟩) zero_le
  have h0_term : G.CompTerminates 0 := ⟨d, hd, t, ht⟩
  have hT0_le : G.firstExitTime h0_term ≤ T := by
    by_contra hgt
    exact G.not_isRootExit_of_lt_firstExitTime h0_term (s := T) (by omega)
      (by rw [hq]; exact ⟨rfl, hd⟩)
  -- At time `T`, `0` has already reached its exit `firstExitTime h0_term ≤ T`, so `d^0_X ∈ Ex_0`!
  have hnc : ¬G.IsCompleteRSF X := fun hc => hX.not_complete_and_lassoed ⟨hc, hl⟩
  obtain ⟨a0, _, _, _, ha0_τ, _, hms0, _, hgap0, hpre0, hcr0, _, _, _⟩ :=
    hm.visited_sync 0 0 hS0 (Nat.zero_le τ)
  have hex0 := G.firstExitTime_isRootExit h0_term
  have hfv_ex : G.IsFirstVisitTime 0 (G.firstExitTime h0_term) :=
    (G.isFirstVisitTime_iff hS0 (β := .nil) rfl _).mpr
      ⟨Nat.zero_le _, fun u hu => G.not_isRootExit_of_lt_firstExitTime h0_term (by omega),
       by rw [Nat.sub_zero]; exact hex0.1⟩
  rcases le_or_gt (G.firstExitTime h0_term) τ with hle_τ | hgt_τ
  · have ha_eq : a0 = G.firstExitTime h0_term := by
      apply le_antisymm
      · by_contra h; exact hpre0 _ (by omega) hex0
      · by_contra h; exact hgap0 _ (by omega) hle_τ hfv_ex
    rw [ha_eq, Nat.sub_zero] at hcr0
    rw [hcr0] at hex0
    exact hnc (G.mem_completeComps_iff.mpr hex0.2)
  · -- First visit to `0`'s exit at `t_ex = firstExitTime h0_term > τ` increments `recRunProfile`!
    set t_ex := G.firstExitTime h0_term with ht_ex_def
    have hpos_ex : 0 < t_ex := by omega
    -- Find largest `a < t_ex` with `IsFirstVisitTime 0 a` (exists since `0` has `IsFirstVisitTime 0
    -- 0`).
    have hex_prev : ∃ a < t_ex, G.IsFirstVisitTime 0 a ∧
        ∀ n, a < n → n < t_ex → ¬G.IsFirstVisitTime 0 n := by
      classical
      let S := (Finset.range t_ex).filter fun n => G.IsFirstVisitTime 0 n
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos_ex,
        (G.isFirstVisitTime_iff hS0 (β := .nil) rfl 0).mpr
          ⟨le_rfl, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩⟩
      refine ⟨S.max' ⟨0, h0S⟩, Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem _)).1,
        (Finset.mem_filter.mp (S.max'_mem _)).2, fun n h1 h2 hf => ?_⟩
      have := S.le_max' n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hf⟩)
      omega
    obtain ⟨ap, hap_lt, hfv_ap, hgap_ap⟩ := hex_prev
    have hdep_ap : (G.compRun 0 ap).stack.depth = 0 := by
      have := (G.isFirstVisitTime_iff hS0 (β := .nil) rfl ap).mp hfv_ap
      simpa only [Nat.sub_zero] using this.2.2
    rcases hcap : G.compRun 0 ap with ⟨_, stp, vp, qp⟩
    rw [hcap] at hdep_ap
    cases stp with
    | snoc _ _ _ => simp only [CallStack.depth_snoc, Nat.add_one_ne_zero] at hdep_ap
    | nil =>
    obtain ⟨qE, hqE⟩ := G.compRun_firstExitTime h0_term
    rw [← ht_ex_def] at hqE
    have hstep_ex : ∃ e ∈ G.flowEdges 0,
        G.recRunProfile t_ex = G.addFlow (G.recRunProfile (t_ex - 1)) (G.unitFlow 0 e) := by
      cases vp with
      | node np =>
        by_cases hnp : np ∈ G.exits 0
        · exact (G.not_isRootExit_of_lt_firstExitTime h0_term hap_lt
            (by rw [hcap]; exact ⟨rfl, hnp⟩)).elim
        · have hap1 : ap + 1 = t_ex := by
            by_contra hne
            have hlt1 : ap + 1 < t_ex := by omega
            refine hgap_ap (ap + 1) (by omega) hlt1 ?_
            rw [G.isFirstVisitTime_iff hS0 (β := .nil) rfl (ap + 1)]
            refine ⟨Nat.zero_le _, fun u hu =>
              G.not_isRootExit_of_lt_firstExitTime h0_term (by omega), ?_⟩
            rw [Nat.sub_zero, compRun_succ, hcap, G.step_node_of_notMem _ hnp]; rfl
          let up : G.Source 0 := ⟨.node np, hnp⟩
          have hmem : (up.1, (G.succ 0 (qp up) up).1) ∈ G.flowEdges 0 := by
            cases qp up <;> [exact G.s0_mem_flowEdges 0 up; exact G.s1_mem_flowEdges 0 up]
          have hw_eq : (G.succ 0 (qp up) up).1 = .node (G.exitOf h0_term).1 := by
            have h1 := G.compRun_succ 0 ap
            rw [hap1, hqE, hcap, G.step_node_of_notMem _ hnp] at h1
            injection h1 with _ _ hv _; exact hv.symm
          refine ⟨(up.1, .node (G.exitOf h0_term).1), hw_eq ▸ hmem, ?_⟩
          rw [show t_ex = (t_ex - 1) + 1 by omega]
          apply G.recRunProfile_succ_step (a := ap) (by omega) hfv_ap
            (fun n h1 h2 => hgap_ap n h1 (by omega))
            (by rwa [show t_ex - 1 + 1 = t_ex by omega])
          · rw [runVertexAt_apply, (G.mainRun_eq_compRun ap).trans hcap]; exact dite_eq_left rfl
          · rw [show t_ex - 1 + 1 = t_ex by omega, runVertexAt_apply,
              (G.mainRun_eq_compRun t_ex).trans hqE]; exact dite_eq_left rfl
          · exact hw_eq ▸ hmem
      | callPort bp =>
        obtain ⟨hbc, _⟩ := G.firstExitTime_callee_lt hcap
          (fun u hu => G.not_isRootExit_of_lt_firstExitTime h0_term (by omega)) h0_term
        obtain ⟨hret, hpos⟩ := G.step_iter_callPort_return .nil bp qp hbc
        have hland : G.compRun 0 (ap + (G.firstExitTime hbc + 2)) =
            ⟨0, .nil, .retPort bp (G.exitOf hbc), qp⟩ := by
          rw [compRun_eq_iterate, Nat.add_comm, Function.iterate_add_apply, ← compRun_eq_iterate,
            hcap, hret]
        rcases lt_trichotomy (ap + (G.firstExitTime hbc + 2)) t_ex with hlt | heq | hgt
        · exact (hgap_ap _ (by omega) hlt
            ((G.isFirstVisitTime_iff hS0 (β := .nil) rfl _).mpr
              ⟨Nat.zero_le _, fun u hu => G.not_isRootExit_of_lt_firstExitTime h0_term (by omega),
               by rw [Nat.sub_zero, hland]; rfl⟩)).elim
        · rw [heq, hqE] at hland; injection hland with _ _ hv _; cases hv
        · let δ := t_ex - ap
          have hp : 0 < (G.step^[δ] ⟨0, .nil, .callPort bp, qp⟩).stack.depth :=
            hpos δ (by omega) (by omega)
          have hst : G.compRun 0 t_ex = G.step^[δ] ⟨0, .nil, .callPort bp, qp⟩ := by
            rw [show t_ex =
              δ + ap by omega, compRun_eq_iterate, Function.iterate_add_apply, ← compRun_eq_iterate,
                hcap]
          rw [← hst, hqE] at hp; exact (Nat.lt_irrefl 0 hp).elim
      | retPort bp dp =>
        have hap1 : ap + 1 = t_ex := by
          by_contra hne
          refine hgap_ap (ap + 1) (by omega) (by omega) ?_
          rw [G.isFirstVisitTime_iff hS0 (β := .nil) rfl (ap + 1)]
          exact ⟨Nat.zero_le _, fun u hu => G.not_isRootExit_of_lt_firstExitTime h0_term (by omega),
            by rw [Nat.sub_zero, compRun_succ, hcap]; rfl⟩
        let up : G.Source 0 := ⟨.retPort bp dp, trivial⟩
        have hmem : (up.1, (G.succ 0 (qp up) up).1) ∈ G.flowEdges 0 := by
          cases qp up <;> [exact G.s0_mem_flowEdges 0 up; exact G.s1_mem_flowEdges 0 up]
        have hw_eq : (G.succ 0 (qp up) up).1 = .node (G.exitOf h0_term).1 := by
          have h1 := G.compRun_succ 0 ap
          rw [hap1, hqE, hcap] at h1; dsimp only [step_apply] at h1
          injection h1 with _ _ hv _; exact hv.symm
        refine ⟨(up.1, .node (G.exitOf h0_term).1), hw_eq ▸ hmem, ?_⟩
        rw [show t_ex = (t_ex - 1) + 1 by omega]
        apply G.recRunProfile_succ_step (a := ap) (by omega) hfv_ap
          (fun n h1 h2 => hgap_ap n h1 (by omega))
          (by rwa [show t_ex - 1 + 1 = t_ex by omega])
        · rw [runVertexAt_apply, (G.mainRun_eq_compRun ap).trans hcap]; exact dite_eq_left rfl
        · rw [show t_ex - 1 + 1 = t_ex by omega, runVertexAt_apply,
            (G.mainRun_eq_compRun t_ex).trans hqE]; exact dite_eq_left rfl
        · exact hw_eq ▸ hmem
    obtain ⟨e, he, hprof_ex⟩ := hstep_ex
    rw [hstay t_ex (by omega), hstay (t_ex - 1) (by omega)] at hprof_ex
    have := G.flowVal_add_unit X he
    rw [← hprof_ex] at this; omega

/-- Every lassoed run-like flow is non-overflowing (`X ∈ 𝒳` cannot simultaneously reach a
pending-call lasso and overflow a component flow bound). -/
theorem IsRunLikeRSF.not_isOverflowing_of_isLassoedRSF {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hl : G.IsLassoedRSF X) : ¬G.IsOverflowing X := by
  intro hov
  obtain ⟨l, e, he, hle⟩ := hov
  have hval : G.compOverflowBound l + 1 ≤ G.compFlowVal l (X l) :=
    hle.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
  have hcard_le : Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) ≤
      G.compOverflowBound l :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Fintype.card_subtype_le _))).trans
      (SwitchGraph.card_state_le_two_pow_witnessPoly (Fintype.card (G.Vertex l)))
  have hgt : Fintype.card (G.Vertex l) * 2 ^ Fintype.card (G.Source l) < G.compFlowVal l (X l) :=
    by omega
  obtain ⟨τ, hm⟩ := G.exists_milestone_of_recFlowLine (G.isRunLikeRSF_iff_recFlowLine.mp hX)
  obtain ⟨-, -, q_l, -, hstep_some⟩ := milestone_compFlowVal_gt_spec hm hgt
  have hl_nz : X l ≠ G.zeroCompFlow l := fun hz => by
    simp only [hz, compFlowVal_eq_sum, zeroCompFlow_apply, Finset.sum_const_zero] at hgt; omega
  have hl_mem : l ∈ G.pendingComps X ∨ l ∈ G.completeComps X := by
    rcases hX.compStatus l with hp | hc | hz | ha_eq
    · exact .inl hp
    · exact .inr hc
    · exact (hl_nz hz).elim
    · exact .inl (ha_eq ▸ hl)
  rcases hl_mem with hl_pend | hl_comp
  · rcases hcv : G.currVertex l (X l) with _ | b' | _
    · have hp := G.mem_pendingComps_iff.mp hl_pend; rw [hcv] at hp; exact hp.elim
    · have hterm_callee : G.CompTerminates (G.boxLabel l b') := by
        rw [compSummaryStep_apply, hcv] at hstep_some
        dsimp only at hstep_some
        have hns : ¬(CompVertex.callPort b' : G.Vertex l).IsSource := id
        by_contra hnt
        simp only [hns, ↓reduceDIte, hnt] at hstep_some
        exact hstep_some rfl
      let r := (G.pendingComps X).card
      obtain ⟨j, hj⟩ := hX.pendingChain
      let eq_term : ∀ {c₁ c₂ : Fin k} (_ : c₁ = c₂) (h : G.CompTerminates c₁),
          Σ' h' : G.CompTerminates c₂, G.firstExitTime h' = G.firstExitTime h :=
        fun heq h => ⟨heq ▸ h, by cases heq; rfl⟩
      have hpend_step : ∀ m : Fin r,
          ∀ hcur : G.CompTerminates (j m.castSucc),
            ∃ hnext : G.CompTerminates (j m.succ),
              G.firstExitTime hnext < G.firstExitTime hcur := by
        intro m hcur
        have hm_pend : j m.castSucc ∈ G.pendingComps X := (hj.2.2.2.1 _).mpr ⟨m, rfl⟩
        have hm_nz : X (j m.castSucc) ≠ G.zeroCompFlow (j m.castSucc) := by
          intro hz
          have hp := G.mem_pendingComps_iff.mp hm_pend
          rw [hz, G.currVertex_zeroCompFlow] at hp; exact hp.elim
        obtain ⟨sm, hsm, hsm_le⟩ :
            ∃ sm : ℕ, G.firstEntryTime (j m.castSucc) = sm ∧ sm ≤ τ := by
          have hle' : G.firstEntryTime (j m.castSucc) ≤ (τ : ℕ∞) := by
            by_contra h; exact hm_nz (hm.unvisited_zero _ (lt_of_not_ge h))
          cases hz : G.firstEntryTime (j m.castSucc) with
          | top => rw [hz] at hle'; exact (ENat.natCast_ne_top τ (top_le_iff.mp hle')).elim
          | coe sm => exact ⟨sm, rfl, Nat.cast_le.mp (hz ▸ hle')⟩
        obtain ⟨am, -, qm, -, _, _, _, _, _, hpre_m, hcr_m, _, _⟩ :=
          hm.visited_sync _ sm hsm hsm_le
        have hjm_call := G.mem_pendingComps_iff.mp hm_pend
        rcases hcv_m : G.currVertex (j m.castSucc) (X (j m.castSucc)) with _ | bm | _
        · rw [hcv_m] at hjm_call; exact hjm_call.elim
        · have hbm_lbl : G.boxLabel (j m.castSucc) bm = j m.succ := by
            have hpn := hj.step_eq m
            rw [pendingNext_apply, hcv_m, Option.some.injEq] at hpn
            exact hpn
          rw [hcv_m] at hcr_m
          obtain ⟨hnext, hlt⟩ := G.firstExitTime_callee_lt hcr_m hpre_m hcur
          obtain ⟨hnext', heq_t⟩ := eq_term hbm_lbl hnext
          exact ⟨hnext', heq_t ▸ Nat.lt_of_lt_of_le (by omega) hlt⟩
        · rw [hcv_m] at hjm_call; exact hjm_call.elim
      have hdesc : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d ≤ r)
          (hstart : G.CompTerminates (j ⟨a, by omega⟩)),
          ∃ hsub : G.CompTerminates (j ⟨a + d, by omega⟩),
            d = 0 ∨ G.firstExitTime hsub < G.firstExitTime hstart := by
        intro d
        induction d with
        | zero => intro a _ hstart; exact ⟨hstart, .inl rfl⟩
        | succ d ih =>
          intro a ha hstart
          obtain ⟨hprev, hlt⟩ := ih a (by omega) hstart
          obtain ⟨hcur, hlt_cur⟩ := hpend_step ⟨a + d, by omega⟩ hprev
          exact ⟨hcur, .inr (hlt.elim (fun h0 => by subst h0; exact hlt_cur)
            (fun h => hlt_cur.trans h))⟩
      obtain ⟨m₀, hm₀⟩ := (hj.2.2.2.1 l).mp hl_pend
      have hsucc_term : G.CompTerminates (j m₀.succ) := by
        have hpn := hj.step_eq m₀
        rw [hm₀, pendingNext_apply, hcv, Option.some.injEq] at hpn
        exact (eq_term hpn hterm_callee).1
      have hlast_term : G.CompTerminates (j (Fin.last r)) := by
        have hfin : (⟨(m₀.val + 1) + (r - (m₀.val + 1)), by omega⟩ : Fin (r + 1)) =
            Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
        obtain ⟨hsub, -⟩ := hdesc (r - (m₀.val + 1)) (m₀.val + 1) (by omega) hsucc_term
        exact (eq_term (congrArg j hfin) hsub).1
      have hlast_mem : j (Fin.last r) ∈ G.pendingComps X := by rwa [← hj.activeComp_eq]
      obtain ⟨m₁, hm₁⟩ := (hj.2.2.2.1 _).mp hlast_mem
      have hfin1 : (⟨m₁.val + (r - m₁.val), by omega⟩ : Fin (r + 1)) = Fin.last r :=
        Fin.ext (by simp [Fin.val_last]; omega)
      have hstart₁ : G.CompTerminates (j ⟨m₁.val, by omega⟩) := (eq_term hm₁.symm hlast_term).1
      have hstart₁_eq : G.firstExitTime hstart₁ = G.firstExitTime hlast_term :=
        (eq_term hm₁.symm hlast_term).2
      obtain ⟨hsub₁, hlt₁⟩ := hdesc (r - m₁.val) m₁.val (by omega) hstart₁
      have hlt_strict : G.firstExitTime hsub₁ < G.firstExitTime hstart₁ :=
        hlt₁.resolve_left (by omega)
      have hsub₁_eq : G.firstExitTime hsub₁ = G.firstExitTime hlast_term := by
        obtain ⟨hlast'', heq''⟩ := eq_term (congrArg j hfin1) hsub₁
        exact heq''.symm.trans (congrArg G.firstExitTime (Subsingleton.elim hlast'' hlast_term))
      omega
    · have hp := G.mem_pendingComps_iff.mp hl_pend; rw [hcv] at hp; exact hp.elim
  · rcases hcv : G.currVertex l (X l) with d | _ | _
    · have hd := G.mem_completeComps_iff.mp hl_comp
      rw [hcv] at hd
      rw [compSummaryStep_apply, hcv] at hstep_some
      have hns : ¬(CompVertex.node d : G.Vertex l).IsSource := fun hs => hs hd
      simp only [hns, ↓reduceDIte] at hstep_some
      exact hstep_some rfl
    · have hd := G.mem_completeComps_iff.mp hl_comp; rw [hcv] at hd; exact hd.elim
    · have hd := G.mem_completeComps_iff.mp hl_comp; rw [hcv] at hd; exact hd.elim

/-- A run-like flow `X` is **just-overflowing** (`local-rec-arrival.tex:340-343`, sharpened so the
unique newly overflowing coordinate is the unique last-used decrement edge `(i, e)` of Lemma 4.2):
`1 ∉ K_X`, `X` is overflowing, and `X - U_{i, e}` is not overflowing (equivalently, `X i e =
2^{2|V_i|} + 1` and `X l e' ≤ 2^{2|V_l|}` for every other `(l, e') ≠ (i, e)`). -/
@[expose, nolint defsWithUnderscore] def IsJustOverflowing (X : G.RecFlow) : Prop :=
  ¬G.IsCompleteRSF X ∧ G.IsOverflowing X ∧
    match G.computeDecPair X with
    | some p => ¬G.IsOverflowing (G.subUnitFlow X p.1 p.2)
    | none => False

theorem isJustOverflowing_iff (X : G.RecFlow) :
    G.IsJustOverflowing X ↔ ¬G.IsCompleteRSF X ∧ G.IsOverflowing X ∧
      match G.computeDecPair X with
      | some p => ¬G.IsOverflowing (G.subUnitFlow X p.1 p.2)
      | none => False := Iff.rfl

/-- Explicit single-edge characterization of `IsJustOverflowing` matching the shape of
`local-rec-arrival.tex:340-343`: `computeDecPair X = some ⟨i, e⟩` (with `e.2 = d^i_X`),
`X i e = 2^{2|V_i|} + 1`, and every other coordinate satisfies `X l e' ≤ 2^{2|V_l|}`. -/
theorem IsRunLikeRSF.isJustOverflowing_iff_decEdge {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) :
    G.IsJustOverflowing X ↔
      ¬G.IsCompleteRSF X ∧
        ∃ p, G.computeDecPair X = some p ∧
          p.2 ∈ G.flowEdges p.1 ∧
          p.2.2 = G.currVertex p.1 (X p.1) ∧
          X p.1 p.2 = G.compOverflowBound p.1 + 1 ∧
          ∀ (l : Fin k), ∀ e ∈ G.flowEdges l,
            (⟨l, e⟩ : Σ j, G.Vertex j × G.Vertex j) ≠ p → X l e ≤ G.compOverflowBound l := by
  constructor
  · rintro ⟨hnc, hov, hdec⟩
    have hnz : X ≠ G.zeroFlow := by
      rintro rfl; obtain ⟨l, e, -, hle⟩ :=
        hov; simp only [zeroFlow_apply, zeroCompFlow_apply] at hle; omega
    obtain ⟨⟨i, e⟩, hcd, hem, hep, hpr, -⟩ := hX.computeDecPair_spec.2 hnz
    rw [hcd] at hdec; dsimp only at hcd hem hep hpr hdec
    simp only [IsOverflowing, not_exists, not_and, not_le] at hdec
    have hcurr : e.2 = G.currVertex i (X i) := by
      rw [computeDecPair_apply] at hcd
      split at hcd
      · cases hcd
      · dsimp only at hcd; split at hcd
        · simp only [Option.some.injEq] at hcd
          injection hcd with hi he_eq; subst hi
          exact congrArg Prod.snd (eq_of_heq he_eq).symm
        · cases hcd
    have hother : ∀ (l : Fin k), ∀ e' ∈ G.flowEdges l,
        (⟨l, e'⟩ : Σ j, G.Vertex j × G.Vertex j) ≠ ⟨i, e⟩ → X l e' ≤ G.compOverflowBound l := by
      intro l e' he' hne
      have hsub := Nat.lt_succ_iff.mp (hdec l e' he')
      by_cases hl : l = i
      · subst hl
        have hnee : e' ≠ e := fun h => hne (h ▸ rfl)
        simpa only [subUnitFlow_apply, unitFlow_self, subCompFlow_apply, unitCompFlow_apply, hnee,
          ↓reduceIte,
          Nat.sub_zero] using hsub
      · simpa only [subUnitFlow_apply, G.unitFlow_of_ne e hl, subCompFlow_apply, zeroCompFlow_apply,
        Nat.sub_zero]
          using hsub
    have hie_eq : X i e = G.compOverflowBound i + 1 := by
      have hle_sub := Nat.lt_succ_iff.mp (hdec i e hem)
      simp only [subUnitFlow_apply, unitFlow_self, subCompFlow_apply, unitCompFlow_apply,
        ↓reduceIte] at hle_sub
      obtain ⟨l, e', he', hge⟩ := hov
      by_cases hsame : (⟨l, e'⟩ : Σ j, G.Vertex j × G.Vertex j) = ⟨i, e⟩
      · injection hsame with hl heq; subst hl; cases eq_of_heq heq; omega
      · have := hother l e' he' hsame; omega
    exact ⟨hnc, ⟨i, e⟩, hcd, hem, hcurr, hie_eq, hother⟩
  · rintro ⟨hnc, ⟨i, e⟩, hcd, hem, -, hie, hother⟩
    dsimp only at hem hie
    refine ⟨hnc, ⟨i, e, hem, by omega⟩, ?_⟩
    rw [hcd]; dsimp only
    rintro ⟨l, e', he', hge⟩
    by_cases hsame : (⟨l, e'⟩ : Σ j, G.Vertex j × G.Vertex j) = ⟨i, e⟩
    · injection hsame with hl heq; subst hl; cases eq_of_heq heq
      simp only [subUnitFlow_apply, unitFlow_self, subCompFlow_apply, unitCompFlow_apply,
        ↓reduceIte, hie,
        Nat.add_sub_cancel] at hge
      omega
    · have hle : G.subUnitFlow X i e l e' ≤ X l e' := Nat.sub_le _ _
      have := hother l e' he' hsame; omega

/-- A flow `X` is **post-overflowing** (`local-rec-arrival.tex:344-345`) if `1 ∉ K_X`, `X` is
overflowing, and `X` is not just-overflowing (i.e., `X - U_{i, e}` was already overflowing). -/
@[expose, nolint defsWithUnderscore] def IsPostOverflowing (X : G.RecFlow) : Prop :=
  ¬G.IsCompleteRSF X ∧ G.IsOverflowing X ∧ ¬G.IsJustOverflowing X

theorem isPostOverflowing_iff (X : G.RecFlow) :
    G.IsPostOverflowing X ↔ ¬G.IsCompleteRSF X ∧ G.IsOverflowing X ∧ ¬G.IsJustOverflowing X :=
  Iff.rfl

/-- A run-like flow `X ∈ 𝒳` is **finished** (`local-rec-arrival.tex:336-343`) if it is (1) complete,
(2) lassoed, or (3) just-overflowing. -/
@[expose, nolint defsWithUnderscore] def IsFinishedRSF (X : G.RecFlow) : Prop :=
  G.IsCompleteRSF X ∨ G.IsLassoedRSF X ∨ G.IsJustOverflowing X

theorem isFinishedRSF_iff (X : G.RecFlow) :
    G.IsFinishedRSF X ↔
      G.IsCompleteRSF X ∨ G.IsLassoedRSF X ∨ G.IsJustOverflowing X :=
  Iff.rfl

omit [NeZero k] in
theorem not_isOverflowing_zeroFlow : ¬G.IsOverflowing G.zeroFlow := by
  rintro ⟨l, e, -, hle⟩; simp only [zeroFlow_apply, zeroCompFlow_apply] at hle; omega

theorem IsRunLikeRSF.isBoundedFlow_of_not_isOverflowing {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hno : ¬G.IsOverflowing X) :
    G.IsBoundedFlow (G.maxFlowBound - 1) X := by
  refine ⟨fun l e he => (hX.rsf.comp l).spec.supported e he, fun l e he => ?_⟩
  have hlt : X l e ≤ G.compOverflowBound l := by
    by_contra hgt; exact hno ⟨l, e, he, by omega⟩
  have hcap := G.compOverflowBound_add_one_le_maxFlowBound l
  omega

theorem IsRunLikeRSF.isBoundedFlow_of_isFinishedRSF {G : RecArrivalGraph.{u} k}
    {X : G.RecFlow} (hX : G.IsRunLikeRSF X) (hf : G.IsFinishedRSF X) :
    G.IsBoundedFlow G.maxFlowBound X := by
  have hmono : G.IsBoundedFlow (G.maxFlowBound - 1) X → G.IsBoundedFlow G.maxFlowBound X :=
    fun ⟨hs, hb⟩ => ⟨hs, fun l e he => (hb l e he).trans (Nat.sub_le _ _)⟩
  rcases hf with hc | hl | hjo
  · apply hmono (hX.isBoundedFlow_of_not_isOverflowing fun hov => ?_)
    obtain ⟨d, -, hterm⟩ := hX.terminates_of_isCompleteRSF hc
    exact hX.not_terminates_of_isOverflowing hov (Exists.intro d.1 hterm)
  · exact hmono (hX.isBoundedFlow_of_not_isOverflowing (hX.not_isOverflowing_of_isLassoedRSF hl))
  · obtain ⟨-, ⟨i, e⟩, -, -, -, hie, hother⟩ := hX.isJustOverflowing_iff_decEdge.mp hjo
    dsimp only at hie
    refine ⟨fun l e' he' => (hX.rsf.comp l).spec.supported e' he', fun l e' he' => ?_⟩
    have hcap := G.compOverflowBound_add_one_le_maxFlowBound l
    by_cases hsame : (⟨l, e'⟩ : Σ j, G.Vertex j × G.Vertex j) = ⟨i, e⟩
    · injection hsame with hl heq; subst hl; cases eq_of_heq heq; omega
    · have := hother l e' he' hsame; omega

/-- **Existence and uniqueness of a finished run-like recursive switching flow**
(`local-rec-arrival.tex:355, 406`): every Recursive Arrival graph `G` possesses a unique `X* ∈ 𝒳`
with `IsFinishedRSF X*`; moreover `X* ∈ ℱ^N` (`N = maxFlowBound`), and the three finishing modes are
mutually exclusive. -/
theorem existsUnique_finished_runLikeRSF :
    ∃! X : G.RecFlow, G.IsRunLikeRSF X ∧ G.IsFinishedRSF X := by
  classical
  let active (m : ℕ) : Prop :=
    ∃ X, G.recFlowLine m = some X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧ ¬G.IsOverflowing X
  have hex_stop : ∃ m : ℕ, ¬active m := by
    let B := ∑ l : Fin k, (G.flowEdges l).card * G.compOverflowBound l
    refine ⟨B + 1, ?_⟩
    rintro ⟨X, hline, -, -, hno⟩
    have hval := (G.recFlowLine_isRunLikeRSF hline).2
    have hle : G.flowVal X ≤ B := by
      apply Finset.sum_le_sum fun l _ => ?_
      simpa only [compFlowVal_eq_sum, Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun e he => show X l e ≤ G.compOverflowBound l by
          by_contra hgt; exact hno ⟨l, e, he, by omega⟩
    omega
  let m₀ := Nat.find hex_stop
  have hm₀_not : ¬active m₀ := Nat.find_spec hex_stop
  have hm₀_prev : ∀ m < m₀, active m := fun m hm => of_not_not (Nat.find_min hex_stop hm)
  have hm₀_def : ∃ X₀, G.recFlowLine m₀ = some X₀ ∧ G.IsFinishedRSF X₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · refine ⟨G.zeroFlow, by simp only [h0, recFlowLine_zero], ?_⟩
      have hna : ¬active 0 := h0 ▸ hm₀_not
      by_cases hc : G.IsCompleteRSF G.zeroFlow
      · exact .inl hc
      · by_cases hl : G.IsLassoedRSF G.zeroFlow
        · exact .inr (.inl hl)
        · exact (hna ⟨G.zeroFlow, rfl, hc, hl, G.not_isOverflowing_zeroFlow⟩).elim
    · obtain ⟨Y, hY, hncY, hnlY, hnoY⟩ := hm₀_prev (m₀ - 1) (by omega)
      have hY_rl := (G.recFlowLine_isRunLikeRSF hY).1
      obtain ⟨p, hp, hpm, hXr, -⟩ := hY_rl.computeIncPair_spec.2 ⟨hncY, hnlY⟩
      set X₀ := G.addFlow Y (G.unitFlow p.1 p.2)
      have hline₀ : G.recFlowLine m₀ = some X₀ := by
        rw [show m₀ = (m₀ - 1) + 1 by omega, recFlowLine_succ, hY, Option.bind_some, hp,
          Option.map_some]
      refine ⟨X₀, hline₀, ?_⟩
      by_cases hc : G.IsCompleteRSF X₀
      · exact .inl hc
      · by_cases hov : G.IsOverflowing X₀
        · right; right
          have hnz : X₀ ≠ G.zeroFlow := fun hz => G.not_isOverflowing_zeroFlow (hz ▸ hov)
          obtain ⟨q, hq, -, -, -, huniq⟩ := hXr.computeDecPair_spec.2 hnz
          have hpos_p : 0 < X₀ p.1 p.2 := by
            simp only [X₀, addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
              ↓reduceIte]; omega
          have hsub : G.subUnitFlow X₀ p.1 p.2 = Y := G.subUnitFlow_addFlow_cancel Y p.1 p.2
          have hpq : p = q := huniq p hpm hpos_p (hsub ▸ hY_rl)
          subst hpq
          exact ⟨hc, hov, by rw [hq]; dsimp only; rwa [hsub]⟩
        · by_cases hl : G.IsLassoedRSF X₀
          · exact .inr (.inl hl)
          · exact (hm₀_not ⟨X₀, hline₀, hc, hl, hov⟩).elim
  obtain ⟨X₀, hline₀, hfin₀⟩ := hm₀_def
  have hrl₀ := (G.recFlowLine_isRunLikeRSF hline₀).1
  refine ⟨X₀, ⟨hrl₀, hfin₀⟩, fun X ⟨hX, hfX⟩ => ?_⟩
  set m := G.flowVal X
  have hlineX : G.recFlowLine m = some X := G.isRunLikeRSF_iff_recFlowLine.mp hX
  rcases lt_trichotomy m m₀ with hlt | heq | hgt
  · exfalso
    obtain ⟨X', hline', hnc, hnl, hno⟩ := hm₀_prev m hlt
    cases Option.some_injective _ (hlineX.symm.trans hline')
    rcases hfX with hc | hl | ⟨-, hov, -⟩
    · exact hnc hc
    · exact hnl hl
    · exact hno hov
  · exact Option.some_injective _ (hlineX.symm.trans (heq ▸ hline₀))
  · exfalso
    -- Since `recFlowLine m` is defined for `m > m₀`, `recFlowLine (m₀ + 1)` is defined, so `X₀` is
    -- neither complete nor lassoed; hence `X₀` is overflowing, and so are `X_{m - 1}` and `X`!
    have hcl₀ : ¬(G.IsCompleteRSF X₀ ∨ G.IsLassoedRSF X₀) := by
      intro hcl
      have hnone : ∀ n ≥ m₀ + 1, G.recFlowLine n = none := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          simp only [recFlowLine_succ, hline₀, Option.bind_some, hrl₀.computeIncPair_spec.1 hcl,
            Option.map_none]
        | succ n _ ih => simp only [recFlowLine_succ, ih, Option.bind_none]
      rw [hnone m (by omega)] at hlineX; cases hlineX
    have hov₀ : G.IsOverflowing X₀ := by
      rcases hfin₀ with hc | hl | ⟨-, hov, -⟩
      · exact (hcl₀ (.inl hc)).elim
      · exact (hcl₀ (.inr hl)).elim
      · exact hov
    have hprev_def : ∃ Y p, G.recFlowLine (m - 1) = some Y ∧ G.computeIncPair Y = some p ∧
        X = G.addFlow Y (G.unitFlow p.1 p.2) := by
      have hm_eq : G.recFlowLine ((m - 1) + 1) = some X := by
        rwa [show m - 1 + 1 = m by omega]
      simp only [recFlowLine_succ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm_eq
      obtain ⟨Y, hY, p, hp, heq⟩ := hm_eq
      exact ⟨Y, p, hY, hp, heq.symm⟩
    obtain ⟨Y, p, hlineY, hp, hXY⟩ := hprev_def
    have hovY : G.IsOverflowing Y := by
      obtain ⟨l, e, he, hle⟩ := hov₀
      exact ⟨l, e, he, hle.trans (G.recFlowLine_mono (by omega) hline₀ hlineY l e)⟩
    have hovX : G.IsOverflowing X := by
      obtain ⟨l, e, he, hle⟩ := hov₀
      exact ⟨l, e, he, hle.trans (G.recFlowLine_mono (by omega) hline₀ hlineX l e)⟩
    rcases hfX with hc | hl | ⟨-, -, hdec⟩
    · obtain ⟨d, -, hterm⟩ := hX.terminates_of_isCompleteRSF hc
      exact hX.not_terminates_of_isOverflowing hovX (Exists.intro d.1 hterm)
    · exact hX.not_isOverflowing_of_isLassoedRSF hl hovX
    · have hnz : X ≠ G.zeroFlow := fun hz => G.not_isOverflowing_zeroFlow (hz ▸ hovX)
      obtain ⟨q, hq, -, -, -, huniq⟩ := hX.computeDecPair_spec.2 hnz
      have hY_rl := (G.recFlowLine_isRunLikeRSF hlineY).1
      have hpm : p.2 ∈ G.flowEdges p.1 := by
        have hncY : ¬G.IsCompleteRSF Y ∧ ¬G.IsLassoedRSF Y := by
          by_contra hc
          have hor : G.IsCompleteRSF Y ∨ G.IsLassoedRSF Y :=
            if h1 : G.IsCompleteRSF Y then Or.inl h1
            else Or.inr (by by_contra h2; exact hc ⟨h1, h2⟩)
          rw [hY_rl.computeIncPair_spec.1 hor] at hp; cases hp
        obtain ⟨p', hp', hpm', -⟩ := hY_rl.computeIncPair_spec.2 hncY
        cases Option.some_injective _ (hp.symm.trans hp'); exact hpm'
      have hsub : G.subUnitFlow X p.1 p.2 = Y := by
        rw [hXY]; exact G.subUnitFlow_addFlow_cancel Y p.1 p.2
      have hpos_p : 0 < X p.1 p.2 := by
        rw [hXY]; simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
          ↓reduceIte]; omega
      have hpq : p = q := huniq p hpm hpos_p (hsub ▸ hY_rl)
      subst hpq; rw [hq] at hdec; dsimp only at hdec; rw [hsub] at hdec; exact hdec hovY

/-- **Termination certification theorem (`local-rec-arrival.tex:355-359`):** `G` terminates at exit
`d ∈ Ex_1` if and only if there exists a finished run-like flow `X ∈ 𝒳 ∩ ℱ^N` which is complete
with `d^1_X = d`; and `G` fails to terminate if and only if the unique finished run-like flow
`X ∈ 𝒳 ∩ ℱ^N` is lassoed or just-overflowing. -/
theorem terminatesAt_iff_exists_finished_complete (d : G.Node 0) (hd : d ∈ G.exits 0) :
    G.TerminatesAt d ↔
      ∃ X : G.RecFlow, G.IsBoundedFlow G.maxFlowBound X ∧ G.IsRunLikeRSF X ∧ G.IsFinishedRSF X ∧
        G.IsCompleteRSF X ∧ G.currVertex 0 (X 0) = .node d := by
  obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, _⟩ := G.existsUnique_finished_runLikeRSF
  constructor
  · intro hterm
    refine ⟨X₀, hrl₀.isBoundedFlow_of_isFinishedRSF hfin₀, hrl₀, hfin₀, ?_⟩
    rcases hfin₀ with hc | hl | ⟨-, hov, -⟩
    · obtain ⟨d₀, hv₀, hterm₀⟩ := hrl₀.terminates_of_isCompleteRSF hc
      have heq := G.compTerminatesAt_unique hterm₀ hterm
      exact ⟨hc, heq ▸ hv₀⟩
    · exact (hrl₀.not_terminates_of_isLassoedRSF hl (Exists.intro d hterm)).elim
    · exact (hrl₀.not_terminates_of_isOverflowing hov (Exists.intro d hterm)).elim
  · rintro ⟨X, -, hrl, -, hc, hv⟩
    obtain ⟨d₀, hv₀, hterm₀⟩ := hrl.terminates_of_isCompleteRSF hc
    cases CompVertex.node.inj (hv₀.symm.trans hv)
    exact hterm₀

theorem not_terminates_iff_exists_finished_noncomplete :
    ¬G.Terminates ↔
      ∃ X : G.RecFlow, G.IsBoundedFlow G.maxFlowBound X ∧ G.IsRunLikeRSF X ∧ G.IsFinishedRSF X ∧
        ¬G.IsCompleteRSF X := by
  obtain ⟨X₀, ⟨hrl₀, hfin₀⟩, _⟩ := G.existsUnique_finished_runLikeRSF
  constructor
  · intro hnt
    refine ⟨X₀, hrl₀.isBoundedFlow_of_isFinishedRSF hfin₀, hrl₀, hfin₀, fun hc => ?_⟩
    obtain ⟨d₀, -, hterm₀⟩ := hrl₀.terminates_of_isCompleteRSF hc
    exact hnt (Exists.intro d₀.1 hterm₀)
  · rintro ⟨X, -, hrl, hfin, hnc⟩ hterm
    rcases hfin with hc | hl | ⟨-, hov, -⟩
    · exact hnc hc
    · exact hrl.not_terminates_of_isLassoedRSF hl hterm
    · exact hrl.not_terminates_of_isOverflowing hov hterm

/-- Local-search successor **`Adv : ℱ → ℱ`** (`local-rec-arrival.tex:377-386`): returns
`X + U_{i,e}` for the unique increment `(i, e)` of Lemma 4.1 when `X ∈ 𝒳` is neither finished nor
post-overflowing (i.e. neither complete, lassoed, nor overflowing), and returns `X` (self-loop)
otherwise. -/
@[expose, nolint defsWithUnderscore] noncomputable def advFlow (X : G.RecFlow) : G.RecFlow :=
  by classical exact
    if G.IsRunLikeRSF X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧ ¬G.IsOverflowing X then
      match G.computeIncPair X with
      | some p => G.addFlow X (G.unitFlow p.1 p.2)
      | none => X
    else
      X

theorem advFlow_apply (X : G.RecFlow) :
    G.advFlow X =
    by classical exact
      if G.IsRunLikeRSF X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧ ¬G.IsOverflowing X then
        match G.computeIncPair X with
        | some p => G.addFlow X (G.unitFlow p.1 p.2)
        | none => X
      else
        X := rfl

/-- Local-search predecessor **`Prev : ℱ → ℱ`** (`local-rec-arrival.tex:387-395`): returns
`X - U_{i,e}` for the unique decrement `(i, e)` of Lemma 4.2 when `X ∈ 𝒳` is non-zero and not
post-overflowing, and returns `X` (self-loop) otherwise. -/
@[expose, nolint defsWithUnderscore] noncomputable def prevFlow (X : G.RecFlow) : G.RecFlow :=
  by classical exact
    if G.IsRunLikeRSF X ∧ ¬G.IsPostOverflowing X ∧ X ≠ G.zeroFlow then
      match G.computeDecPair X with
      | some p => G.subUnitFlow X p.1 p.2
      | none => X
    else
      X

theorem prevFlow_apply (X : G.RecFlow) :
    G.prevFlow X =
    by classical exact
      if G.IsRunLikeRSF X ∧ ¬G.IsPostOverflowing X ∧ X ≠ G.zeroFlow then
        match G.computeDecPair X with
        | some p => G.subUnitFlow X p.1 p.2
        | none => X
      else
        X := rfl

/-- `advFlow` preserves the bounded domain `ℱ^N` (`N = maxFlowBound`). -/
theorem advFlow_isBoundedFlow {X : G.RecFlow} (hb : G.IsBoundedFlow G.maxFlowBound X) :
    G.IsBoundedFlow G.maxFlowBound (G.advFlow X) := by
  classical
  unfold advFlow
  split_ifs with h
  · obtain ⟨hX, hnc, hnl, hno⟩ := h
    obtain ⟨p, hp, hpm, hXr, -⟩ := hX.computeIncPair_spec.2 ⟨hnc, hnl⟩
    rw [hp]
    have hb0 := hX.isBoundedFlow_of_not_isOverflowing hno
    refine ⟨fun l e he => (hXr.rsf.comp l).spec.supported e he, fun l e he => ?_⟩
    have hle := hb0.2 l e he
    have hpos : 1 ≤ G.maxFlowBound := Nat.le_add_left 1 _
    by_cases hl : l = p.1
    · subst hl
      simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply]
      split_ifs <;> omega
    · simp only [addFlow_apply, G.unitFlow_of_ne p.2 hl, addCompFlow_apply, zeroCompFlow_apply,
      add_zero]
      omega
  · exact hb

/-- `prevFlow` preserves the bounded domain `ℱ^N` (`N = maxFlowBound`). -/
theorem prevFlow_isBoundedFlow {X : G.RecFlow} (hb : G.IsBoundedFlow G.maxFlowBound X) :
    G.IsBoundedFlow G.maxFlowBound (G.prevFlow X) := by
  classical
  unfold prevFlow
  split_ifs with h
  · cases G.computeDecPair X with
    | none => exact hb
    | some p =>
      exact ⟨fun l e he => by simp only [subUnitFlow_apply, subCompFlow_apply, hb.1 l e he,
        Nat.zero_sub],
        fun l e he => (Nat.sub_le _ _).trans (hb.2 l e he)⟩
  · exact hb

/-- `prevFlow 0 = 0`. -/
@[simp]
theorem prevFlow_zeroFlow : G.prevFlow G.zeroFlow = G.zeroFlow := by
  classical simp only [prevFlow, ne_eq, not_true_eq_false, and_false, ↓reduceIte]

/-- Potential increase along every nontrivial `Adv` edge (`local-rec-arrival.tex:403`). -/
theorem flowVal_advFlow_of_ne {X : G.RecFlow} (hne : G.advFlow X ≠ X) :
    G.flowVal (G.advFlow X) = G.flowVal X + 1 := by
  classical
  unfold advFlow at hne ⊢
  split_ifs at hne ⊢ with h
  · obtain ⟨hX, hnc, hnl, -⟩ := h
    obtain ⟨p, hp, hpm, -⟩ := hX.computeIncPair_spec.2 ⟨hnc, hnl⟩
    rw [hp]; exact G.flowVal_add_unit X hpm
  · exact (hne rfl).elim

/-- **No spurious `(UV2)` solutions (`local-rec-arrival.tex:404`):** `Adv(Prev(X)) = X` for every
`X ≠ 0`! -/
theorem advFlow_prevFlow_eq_self {X : G.RecFlow} (hnz : X ≠ G.zeroFlow) :
    G.advFlow (G.prevFlow X) = X := by
  classical
  by_cases hcond : G.IsRunLikeRSF X ∧ ¬G.IsPostOverflowing X ∧ X ≠ G.zeroFlow
  · obtain ⟨hX, hnpo, -⟩ := hcond
    obtain ⟨p, hp, hpm, hpp, hYr, -⟩ := hX.computeDecPair_spec.2 hnz
    set Y := G.subUnitFlow X p.1 p.2
    have hprev : G.prevFlow X = Y := by
      unfold prevFlow; rw [ite_eq_left ⟨hX, hnpo, hnz⟩, hp]
    rw [hprev]
    have hadd : G.addFlow Y (G.unitFlow p.1 p.2) = X := G.addFlow_subUnitFlow_cancel hpp
    have hncY : ¬G.IsCompleteRSF Y ∧ ¬G.IsLassoedRSF Y := by
      by_contra hc
      have hor : G.IsCompleteRSF Y ∨ G.IsLassoedRSF Y :=
        if h1 : G.IsCompleteRSF Y then Or.inl h1
        else Or.inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      exact (G.unique_inc_rsf hYr).2 hor ⟨p, hpm, hadd ▸ hX⟩
    have hnoY : ¬G.IsOverflowing Y := by
      by_cases hovX : G.IsOverflowing X
      · by_cases hcX : G.IsCompleteRSF X
        · obtain ⟨d, -, hterm⟩ := hX.terminates_of_isCompleteRSF hcX
          exact (hX.not_terminates_of_isOverflowing hovX (Exists.intro d.1 hterm)).elim
        · have hjo : G.IsJustOverflowing X := by
            by_contra hnjo; exact hnpo ⟨hcX, hovX, hnjo⟩
          have hd := hjo.2.2; rwa [hp] at hd
      · rintro ⟨l, e, he, hle⟩
        exact hovX ⟨l, e, he, hle.trans (Nat.sub_le _ _)⟩
    obtain ⟨q, hq, -, -, huniq⟩ := hYr.computeIncPair_spec.2 hncY
    have hpq : p = q := huniq p hpm (hadd ▸ hX)
    subst hpq
    unfold advFlow
    rw [ite_eq_left ⟨hYr, hncY.1, hncY.2, hnoY⟩, hq]; exact hadd
  · have hprev : G.prevFlow X = X := by unfold prevFlow; rw [ite_eq_right hcond]
    rw [hprev]
    have hna : ¬(G.IsRunLikeRSF X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧
        ¬G.IsOverflowing X) := by
      rintro ⟨hX, _, _, hno⟩
      exact hcond ⟨hX, fun ⟨_, hov, _⟩ => hno hov, hnz⟩
    unfold advFlow; rw [ite_eq_right hna]

/-- **Exact `(UV1)` solution characterization (`local-rec-arrival.tex:405-406`):** for every
`X ≠ 0`, `Prev(Adv(X)) ≠ X` if and only if `X` is a finished run-like recursive switching flow!
(When `X = 0` is itself finished, i.e. `o_1 ∈ Ex_1`, we have `Adv(0) = 0` and `Prev(0) = 0`.) -/
theorem prevFlow_advFlow_ne_iff {X : G.RecFlow} :
    G.prevFlow (G.advFlow X) ≠ X ↔ X ≠ G.zeroFlow ∧ G.IsRunLikeRSF X ∧ G.IsFinishedRSF X := by
  classical
  constructor
  · intro hne
    by_cases ha : G.IsRunLikeRSF X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧ ¬G.IsOverflowing X
    · exfalso; apply hne
      obtain ⟨hX, hnc, hnl, hno⟩ := ha
      obtain ⟨p, hp, hpm, hZr, -⟩ := hX.computeIncPair_spec.2 ⟨hnc, hnl⟩
      set Z := G.addFlow X (G.unitFlow p.1 p.2)
      have hadv : G.advFlow X = Z := by unfold advFlow; rw [ite_eq_left ⟨hX, hnc, hnl, hno⟩, hp]
      rw [hadv]
      have hZnz : Z ≠ G.zeroFlow := fun hz => by
        have hv : G.flowVal Z = G.flowVal X + 1 := G.flowVal_add_unit X hpm
        rw [hz, G.flowVal_zeroFlow] at hv; omega
      have hpos : 0 < Z p.1 p.2 := by
        simp only [Z, addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply,
          ↓reduceIte]; omega
      have hsub : G.subUnitFlow Z p.1 p.2 = X := G.subUnitFlow_addFlow_cancel X p.1 p.2
      obtain ⟨q, hq, -, -, -, huniq⟩ := hZr.computeDecPair_spec.2 hZnz
      have hpq : p = q := huniq p hpm hpos (hsub ▸ hX)
      subst hpq
      have hnpoZ : ¬G.IsPostOverflowing Z := fun ⟨hncZ, hovZ, hnjoZ⟩ =>
        hnjoZ ⟨hncZ, hovZ, by rw [hq]; dsimp only; rwa [hsub]⟩
      unfold prevFlow; rw [ite_eq_left ⟨hZr, hnpoZ, hZnz⟩, hq]; exact hsub
    · have hadv : G.advFlow X = X := by unfold advFlow; rw [ite_eq_right ha]
      rw [hadv] at hne
      have hp : G.IsRunLikeRSF X ∧ ¬G.IsPostOverflowing X ∧ X ≠ G.zeroFlow := by
        by_contra hnp
        have : G.prevFlow X = X := by unfold prevFlow; rw [ite_eq_right hnp]
        exact hne this
      obtain ⟨hX, hnpo, hnz⟩ := hp
      refine ⟨hnz, hX, ?_⟩
      by_cases hc : G.IsCompleteRSF X
      · exact .inl hc
      · by_cases hov : G.IsOverflowing X
        · exact .inr (.inr (by by_contra hnjo; exact hnpo ⟨hc, hov, hnjo⟩))
        · by_cases hl : G.IsLassoedRSF X
          · exact .inr (.inl hl)
          · exact (ha ⟨hX, hc, hl, hov⟩).elim
  · rintro ⟨hnz, hX, hfin⟩
    have hna : ¬(G.IsRunLikeRSF X ∧ ¬G.IsCompleteRSF X ∧ ¬G.IsLassoedRSF X ∧
        ¬G.IsOverflowing X) := by
      rintro ⟨-, hnc, hnl, hno⟩
      rcases hfin with hc | hl | ⟨-, hov, -⟩
      · exact hnc hc
      · exact hnl hl
      · exact hno hov
    have hadv : G.advFlow X = X := by unfold advFlow; rw [ite_eq_right hna]
    rw [hadv]
    have hnpo : ¬G.IsPostOverflowing X := by
      rintro ⟨hnc, hov, hnjo⟩
      rcases hfin with hc | hl | hjo
      · exact hnc hc
      · exact hX.not_isOverflowing_of_isLassoedRSF hl hov
      · exact hnjo hjo
    obtain ⟨p, hp, hpm, hpp, -⟩ := hX.computeDecPair_spec.2 hnz
    unfold prevFlow; rw [ite_eq_left ⟨hX, hnpo, hnz⟩, hp]; dsimp only
    intro heq
    have := G.flowVal_sub_unit X hpm hpp
    rw [heq] at this; omega

/-- Every non-isolated vertex (`prevFlow X ≠ X ∨ advFlow X ≠ X`) lies on the single `advFlow` line
starting from `zeroFlow` (`local-rec-arrival.tex:400-406`). -/
theorem advFlow_single_line :
    ∀ X : G.RecFlow, ¬(G.prevFlow X = X ∧ G.advFlow X = X) →
      G.advFlow^[G.flowVal X] G.zeroFlow = X := by
  classical
  have hreach : ∀ (m : ℕ) {Y : G.RecFlow}, G.IsRunLikeRSF Y → ¬G.IsPostOverflowing Y →
      G.flowVal Y = m → G.advFlow^[m] G.zeroFlow = Y := by
    intro m
    induction m with
    | zero =>
      intro Y hY _ hv; exact (hY.eq_zeroFlow_iff_flowVal_eq_zero.mpr hv).symm
    | succ m ih =>
      intro Y hY hnpo hv
      have hnz : Y ≠ G.zeroFlow := fun h => by rw [h, G.flowVal_zeroFlow] at hv; omega
      obtain ⟨p, hp, hpm, hpp, hZr, -⟩ := hY.computeDecPair_spec.2 hnz
      set Z := G.subUnitFlow Y p.1 p.2
      have hprev : G.prevFlow Y = Z := by unfold prevFlow; rw [ite_eq_left ⟨hY, hnpo, hnz⟩, hp]
      have hvZ : G.flowVal Z = m := by
        have hfv : G.flowVal Z + 1 = G.flowVal Y := G.flowVal_sub_unit Y hpm hpp
        omega
      have hnoZ : ¬G.IsOverflowing Z := by
        by_cases hovY : G.IsOverflowing Y
        · by_cases hcY : G.IsCompleteRSF Y
          · obtain ⟨d, -, ht⟩ := hY.terminates_of_isCompleteRSF hcY
            exact (hY.not_terminates_of_isOverflowing hovY (Exists.intro d.1 ht)).elim
          · have hjo : G.IsJustOverflowing Y := by by_contra h; exact hnpo ⟨hcY, hovY, h⟩
            have hd := hjo.2.2; rwa [hp] at hd
        · rintro ⟨l, e, he, hle⟩; exact hovY ⟨l, e, he, hle.trans (Nat.sub_le _ _)⟩
      rw [Function.iterate_succ_apply', ih hZr (fun ⟨_, hov, _⟩ => hnoZ hov) hvZ, ← hprev,
        G.advFlow_prevFlow_eq_self hnz]
  intro X hni
  have hgood : G.IsRunLikeRSF X ∧ ¬G.IsPostOverflowing X := by
    by_contra hbad
    apply hni
    have hp : G.prevFlow X = X := by
      unfold prevFlow; rw [ite_eq_right fun ⟨h1, h2, _⟩ => hbad ⟨h1, h2⟩]
    have ha : G.advFlow X = X := by
      unfold advFlow
      rw [ite_eq_right fun ⟨h1, _, _, hno⟩ => hbad ⟨h1, fun ⟨_, hov, _⟩ => hno hov⟩]
    exact ⟨hp, ha⟩
  exact hreach (G.flowVal X) hgood.1 hgood.2 rfl

end SingleLine

/-! ### 4. Public Counterexample to Literal `just-overflowing` / `post-overflowing` Wording -/

/-- Literal `just-overflowing` predicate of `local-rec-arrival.tex:340-343` parameterized by an
arbitrary bound function `p : ℕ → ℕ`: `1 ∉ K_X` and there exists a unique pair `(l, e)` with
`e = (u, d^l_X) ∈ E_l ∪ F_l` and `x^l_e = 2^{p(|V_l|)} + 1`. -/
@[nolint defsWithUnderscore] def IsLiteralJustOverflowing {k : ℕ} [NeZero k]
    (G : RecArrivalGraph k) (p : ℕ → ℕ) (X : G.RecFlow) : Prop :=
  ¬G.IsCompleteRSF X ∧
    ∃! q : Σ l : Fin k, G.Vertex l × G.Vertex l,
      q.2 ∈ G.flowEdges q.1 ∧ q.2.2 = G.currVertex q.1 (X q.1) ∧
        X q.1 q.2 = 2 ^ p (Fintype.card (G.Vertex q.1)) + 1

/-- Literal `post-overflowing` predicate of `local-rec-arrival.tex:344` parameterized by
`p : ℕ → ℕ`: `1 ∉ K_X` and there exists `(l, e)` (`e = (u, v) ∈ E_l ∪ F_l`) with either
(A) `x^l_e = 2^{p(|V_l|)} + 1 ∧ v ≠ d^l_X`, or (B) `x^l_e > 2^{p(|V_l|)} + 1`. -/
@[nolint defsWithUnderscore] def IsLiteralPostOverflowing {k : ℕ} [NeZero k]
    (G : RecArrivalGraph k) (p : ℕ → ℕ) (X : G.RecFlow) : Prop :=
  ¬G.IsCompleteRSF X ∧
    ∃ (l : Fin k), ∃ e ∈ G.flowEdges l,
      (X l e = 2 ^ p (Fintype.card (G.Vertex l)) + 1 ∧ e.2 ≠ G.currVertex l (X l)) ∨
        2 ^ p (Fintype.card (G.Vertex l)) + 1 < X l e

/-- Five-node 1-component Recursive Arrival instance witnessing the last-used-edge subtlety in
`IsLiteralJustOverflowing` / `IsLiteralPostOverflowing`:
`N_1 = {0 (o_1), 1 (a), 2 (b_1), 3 (b_2), 4 (d_1)}`, `Ex_1 = {4}`, `B_1 = ∅`, with `o_1 → b_1`,
`b_1 → a`, `a →(s⁰) b_1`, `a →(s¹) b_2`, `b_2 → a`. The run alternates round trips
`a → b_1 → a → b_2 → a` forever, so `(b_1, a)` reaches `M + 1` at step `4M` and stays equal to
`M + 1` (still ending at `d^1_X =
  a`!) when the run returns to `a` via `(b_2, a)` at step `4M + 2`. -/
@[nolint defsWithUnderscore] abbrev overflowNoteGraph : RecArrivalGraph 1 where
  Node _ := Fin 5
  Box _ := Empty
  boxLabel _ b := b.elim
  entry _ := 0
  exits _ := {4}
  s0 _ u := match u.1 with
    | .node 0 | .node 1 => ⟨.node 2, fun h => by cases h⟩
    | .node 2 | .node 3 | .node 4 => ⟨.node 1, fun h => by cases h⟩
    | .callPort b | .retPort b _ => b.elim
  s1 _ u := match u.1 with
    | .node 0 => ⟨.node 2, fun h => by cases h⟩
    | .node 1 => ⟨.node 3, fun h => by cases h⟩
    | .node 2 | .node 3 | .node 4 => ⟨.node 1, fun h => by cases h⟩
    | .callPort b | .retPort b _ => b.elim

private def ofnFlow (c1 c2 c3 c4 c5 : ℕ) : overflowNoteGraph.RecFlow := fun _ e =>
  match e with
  | (.node a, .node b) =>
    if a.val = 0 ∧ b.val = 2 then c1
    else if a.val = 2 ∧ b.val = 1 then c2
    else if a.val = 1 ∧ b.val = 2 then c3
    else if a.val = 1 ∧ b.val = 3 then c4
    else if a.val = 3 ∧ b.val = 1 then c5
    else 0
  | _ => 0

/-- **Public counterexample to the literal `just-overflowing`/`post-overflowing` wording
(`local-rec-arrival.tex:340-345, 355, 395, 406`):** for *every* bound function `p : ℕ → ℕ`, letting
`M = 2 ^ p(|V_1|)` and `N = M + 1` on `overflowNoteGraph`, there exist three consecutive run-like
flows `X₁, Y, X₂ ∈ 𝒳 ∩ ℱ^N` (`Y = X₁ + U_{e₁}`, `X₂ = Y + U_{e₂}`, so `X₁ ≠ X₂` and `X₂ ≠ 0`) such
that:
1. both `X₁` and `X₂` are literally just-overflowing (and not literally post-overflowing), so the
   literal finished flow in `𝒳 ∩ ℱ^N` is *not* unique; and
2. the unique Lemma 4.2 predecessor `Y` of `X₂` *is* literally post-overflowing (so under the
   literal `Adv`/`Prev` rules of lines 377–395, `Prev_lit(X₂) = Y` while `Adv_lit(Y) = Y ≠ X₂`,
   creating a spurious `(UV2)` fixed point at `X₂ ≠ 0`). -/
theorem literal_justOverflowing_counterexample (p : ℕ → ℕ) :
    let G := overflowNoteGraph
    let N := 2 ^ p (Fintype.card (G.Vertex 0)) + 1
    ∃ X₁ Y X₂ : G.RecFlow,
      X₁ ≠ X₂ ∧ X₂ ≠ G.zeroFlow ∧
      G.IsBoundedFlow N X₁ ∧ G.IsBoundedFlow N Y ∧ G.IsBoundedFlow N X₂ ∧
      G.IsRunLikeRSF X₁ ∧ G.IsRunLikeRSF Y ∧ G.IsRunLikeRSF X₂ ∧
      IsLiteralJustOverflowing G p X₁ ∧ ¬IsLiteralPostOverflowing G p X₁ ∧
      IsLiteralPostOverflowing G p Y ∧
      IsLiteralJustOverflowing G p X₂ ∧ ¬IsLiteralPostOverflowing G p X₂ ∧
      (∃ e ∈ G.flowEdges 0, 0 < X₂ 0 e ∧ G.subUnitFlow X₂ 0 e = Y) := by
  suffices ∀ (M : ℕ), 1 ≤ M →
      let G := overflowNoteGraph
      ∃ X₁ Y X₂ : G.RecFlow,
        X₁ ≠ X₂ ∧ X₂ ≠ G.zeroFlow ∧
        G.IsBoundedFlow (M + 1) X₁ ∧ G.IsBoundedFlow (M + 1) Y ∧ G.IsBoundedFlow (M + 1) X₂ ∧
        G.IsRunLikeRSF X₁ ∧ G.IsRunLikeRSF Y ∧ G.IsRunLikeRSF X₂ ∧
        (¬G.IsCompleteRSF X₁ ∧ ∃! q : Σ l : Fin 1, G.Vertex l × G.Vertex l,
          q.2 ∈ G.flowEdges q.1 ∧ q.2.2 = G.currVertex q.1 (X₁ q.1) ∧ X₁ q.1 q.2 = M + 1) ∧
        ¬(¬G.IsCompleteRSF X₁ ∧ ∃ (l : Fin 1), ∃ e ∈ G.flowEdges l,
          (X₁ l e = M + 1 ∧ e.2 ≠ G.currVertex l (X₁ l)) ∨ M + 1 < X₁ l e) ∧
        (¬G.IsCompleteRSF Y ∧ ∃ (l : Fin 1), ∃ e ∈ G.flowEdges l,
          (Y l e = M + 1 ∧ e.2 ≠ G.currVertex l (Y l)) ∨ M + 1 < Y l e) ∧
        (¬G.IsCompleteRSF X₂ ∧ ∃! q : Σ l : Fin 1, G.Vertex l × G.Vertex l,
          q.2 ∈ G.flowEdges q.1 ∧ q.2.2 = G.currVertex q.1 (X₂ q.1) ∧ X₂ q.1 q.2 = M + 1) ∧
        ¬(¬G.IsCompleteRSF X₂ ∧ ∃ (l : Fin 1), ∃ e ∈ G.flowEdges l,
          (X₂ l e = M + 1 ∧ e.2 ≠ G.currVertex l (X₂ l)) ∨ M + 1 < X₂ l e) ∧
        (∃ e ∈ G.flowEdges 0, 0 < X₂ 0 e ∧ G.subUnitFlow X₂ 0 e = Y) by
    obtain ⟨X₁, Y, X₂, h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9a, ⟨l1, e1⟩, h9b, h9c⟩, h10,
      ⟨h11a, l11, e11, h11b, h11c⟩, ⟨h12a, ⟨l2, e2⟩, h12b, h12c⟩, h13, h14⟩ :=
      this (2 ^ p (Fintype.card (overflowNoteGraph.Vertex 0))) Nat.one_le_two_pow
    obtain rfl := Subsingleton.elim l1 0; obtain rfl := Subsingleton.elim l11 0
    obtain rfl := Subsingleton.elim l2 0
    exact ⟨X₁, Y, X₂, h1, h2, h3, h4, h5, h6, h7, h8,
      ⟨h9a, ⟨0, e1⟩, h9b, fun ⟨lr, er⟩ hr => by
        obtain rfl := Subsingleton.elim lr 0; exact h9c ⟨0, er⟩ hr⟩,
      fun ⟨ha, l, e, hb, hc⟩ => by
        obtain rfl := Subsingleton.elim l 0; exact h10 ⟨ha, 0, e, hb, hc⟩,
      ⟨h11a, 0, e11, h11b, h11c⟩,
      ⟨h12a, ⟨0, e2⟩, h12b, fun ⟨lr, er⟩ hr => by
        obtain rfl := Subsingleton.elim lr 0; exact h12c ⟨0, er⟩ hr⟩,
      fun ⟨ha, l, e, hb, hc⟩ => by
        obtain rfl := Subsingleton.elim l 0; exact h13 ⟨ha, 0, e, hb, hc⟩,
      h14⟩
  intro M hM_pos
  dsimp only
  let G := overflowNoteGraph
  have hne_nd : ∀ {x y : Fin 5}, x.val ≠ y.val →
      (CompVertex.node x : G.Vertex 0) ≠ CompVertex.node y :=
    fun h he => h (congrArg Fin.val (CompVertex.node.inj he))
  have hne_e : ∀ (x₁ y₁ x₂ y₂ : Fin 5), x₁.val ≠ x₂.val ∨ y₁.val ≠ y₂.val →
      ((CompVertex.node x₁, CompVertex.node y₁) : G.Vertex 0 × G.Vertex 0) ≠
        (.node x₂, .node y₂) := by
    rintro x₁ y₁ x₂ y₂ (h | h) he
    · exact hne_nd h (Prod.mk.inj he).1
    · exact hne_nd h (Prod.mk.inj he).2
  have hnsrc : ∀ (x : Fin 5), x.val ≠ 4 → (CompVertex.node x : G.Vertex 0).IsSource :=
    fun _ h hx => h (congrArg Fin.val (Finset.mem_singleton.mp hx))
  let e02 : G.Vertex 0 × G.Vertex 0 := (.node 0, .node 2)
  let e21 : G.Vertex 0 × G.Vertex 0 := (.node 2, .node 1)
  let e12 : G.Vertex 0 × G.Vertex 0 := (.node 1, .node 2)
  let e13 : G.Vertex 0 × G.Vertex 0 := (.node 1, .node 3)
  let e31 : G.Vertex 0 × G.Vertex 0 := (.node 3, .node 1)
  let u0 : G.Source 0 := ⟨.node 0, hnsrc 0 (by decide)⟩
  let u1 : G.Source 0 := ⟨.node 1, hnsrc 1 (by decide)⟩
  let u2 : G.Source 0 := ⟨.node 2, hnsrc 2 (by decide)⟩
  let u3 : G.Source 0 := ⟨.node 3, hnsrc 3 (by decide)⟩
  have hfe : G.flowEdges 0 = {e02, e21, e12, e13, e31} := by
    ext e; rw [mem_flowEdges_iff, mem_internalEdges_iff, mem_potentialEdges_iff]
    simp only [IsEmpty.exists_iff, or_false, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨uv, huv⟩, rfl | rfl⟩ <;> cases uv with
        | callPort b => exact b.elim
        | retPort b _ => exact b.elim
        | node n => fin_cases n <;> first
          | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl))
          | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr rfl)))
          | exact (huv (Finset.mem_singleton_self _)).elim
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨u0, .inl rfl⟩, ⟨u2, .inl rfl⟩, ⟨u1, .inl rfl⟩, ⟨u1, .inr rfl⟩, ⟨u3, .inl rfl⟩]
  have hsupp (c1 c2 c3 c4 c5 : ℕ) (e : G.Vertex 0 × G.Vertex 0) (he : e ∉ G.flowEdges 0) :
      ofnFlow c1 c2 c3 c4 c5 0 e = 0 := by
    rw [hfe] at he; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rcases e with ⟨a, b⟩
    cases a with
    | callPort x | retPort x _ => exact x.elim
    | node a =>
      cases b with
      | callPort y | retPort y _ => exact y.elim
      | node b =>
        have hmk (p q : Fin 5) (hx : a.val = p.val) (hy : b.val = q.val) :
            ((CompVertex.node a, CompVertex.node b) : G.Vertex 0 × G.Vertex 0) =
              (.node p, .node q) :=
          Prod.ext (congrArg CompVertex.node (Fin.ext hx)) (congrArg CompVertex.node (Fin.ext hy))
        dsimp only [ofnFlow]; split_ifs with g1 g2 g3 g4 g5
        exacts [(he.1 (hmk 0 2 g1.1 g1.2)).elim, (he.2.1 (hmk 2 1 g2.1 g2.2)).elim,
          (he.2.2.1 (hmk 1 2 g3.1 g3.2)).elim, (he.2.2.2.1 (hmk 1 3 g4.1 g4.2)).elim,
          (he.2.2.2.2 (hmk 3 1 g5.1 g5.2)).elim, rfl]
  have hsum5 (f : G.Vertex 0 × G.Vertex 0 → ℕ) :
      ∑ e ∈ G.flowEdges 0, f e = f e02 + f e21 + f e12 + f e13 + f e31 := by
    have hn1 : e02 ∉ ({e21, e12, e13, e31} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_e 0 2 2 1 (by decide), hne_e 0 2 1 2 (by decide), hne_e 0 2 1 3 (by decide),
        hne_e 0 2 3 1 (by decide)⟩
    have hn2 : e21 ∉ ({e12, e13, e31} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_e 2 1 1 2 (by decide), hne_e 2 1 1 3 (by decide), hne_e 2 1 3 1 (by decide)⟩
    have hn3 : e12 ∉ ({e13, e31} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_e 1 2 1 3 (by decide), hne_e 1 2 3 1 (by decide)⟩
    have hn4 : e13 ∉ ({e31} : Finset _) := by
      rw [Finset.mem_singleton]; exact hne_e 1 3 3 1 (by decide)
    rw [hfe, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_insert hn4, Finset.sum_singleton]; omega
  have hcur_mk (c2 c3 c4 c5 : ℕ) (v : Fin 5) (vn : ℕ) (hvn : v.val = vn)
      (h1 : (c2 + c5 : ℤ) - (c3 + c4) = if vn = 1 then 1 else 0)
      (h2 : (1 + c3 : ℤ) - c2 = if vn = 2 then 1 else 0)
      (h3 : (c4 : ℤ) - c5 = if vn = 3 then 1 else 0)
      (hsw : c4 = c3 ∨ c3 = c4 + 1) :
      G.currVertex 0 (ofnFlow 1 c2 c3 c4 c5 0) = .node v := by
    apply IsCompSwitchingFlowTo.currVertex_eq
    refine ⟨hsupp 1 c2 c3 c4 c5, fun w => ?_, fun u hne => ?_, fun b => b.elim, fun h0 => by
      have : vn = 0 := hvn ▸ congrArg Fin.val (CompVertex.node.inj h0)
      exfalso; omega⟩
    · cases w with
      | callPort b | retPort b _ => exact b.elim
      | node nw =>
        have hnd_eq (x y : Fin 5) :
            ((CompVertex.node x : G.Vertex 0) = .node y) ↔ x.val = y.val :=
          ⟨fun h => congrArg Fin.val (CompVertex.node.inj h),
           fun h => congrArg CompVertex.node (Fin.ext h)⟩
        have hin : G.compInFlow 0 (ofnFlow 1 c2 c3 c4 c5 0) (.node nw) =
            (if 2 = nw.val then 1 else 0) + (if 1 = nw.val then c2 else 0) +
            (if 2 = nw.val then c3 else 0) + (if 3 = nw.val then c4 else 0) +
            (if 1 = nw.val then c5 else 0) := by
          rw [compInFlow_eq_sum, Finset.sum_filter, hsum5]
          simp only [e02, e21, e12, e13, e31, hnd_eq]; rfl
        have hout : G.compOutFlow 0 (ofnFlow 1 c2 c3 c4 c5 0) (.node nw) =
            (if 0 = nw.val then 1 else 0) + (if 2 = nw.val then c2 else 0) +
            (if 1 = nw.val then c3 else 0) + (if 1 = nw.val then c4 else 0) +
            (if 3 = nw.val then c5 else 0) := by
          rw [compOutFlow_eq_sum, Finset.sum_filter, hsum5]
          simp only [e02, e21, e12, e13, e31, hnd_eq]; rfl
        have hind (y : Fin 5) :
            SwitchGraph.indicator (CompVertex.node nw : G.Vertex 0) (.node y) =
              if nw.val = y.val then 1 else 0 := by
          simp only [ff_indicator_eq, hnd_eq]
        rw [hin, hout, hind v, show G.entryVertex 0 = .node 0 from rfl, hind 0, hvn]
        have h0v : (0 : Fin 5).val = 0 := rfl
        have hnw := nw.isLt; have hv : vn < 5 := hvn ▸ v.isLt
        rw [h0v]; split_ifs at h1 h2 h3 ⊢ <;> omega
    · rcases u with ⟨nu | b | b, huv⟩ <;> try exact b.elim
      fin_cases nu <;> first | exact (hne rfl).elim | exact hsw
  have hstep_ln {n : ℕ} {F : G.RecFlow} (u : G.Source 0) (w : G.Vertex 0)
      (hln : G.recFlowLine n = some F) (hcv : G.currVertex 0 (F 0) = u.1)
      (hns : G.nextSwitchDest 0 (F 0) u = w) :
      G.recFlowLine (n + 1) = some (G.addFlow F (G.unitFlow 0 (u.1, w))) := by
    have hact0 : G.activeComp F = 0 := Subsingleton.elim _ _
    have hnc : ¬G.IsCompleteRSF F := by
      rw [isCompleteRSF_iff, mem_completeComps_iff,
        hcv]; exact CompVertex.not_isExit_of_isSource u.2
    have hnl : ¬G.IsLassoedRSF F := by
      rw [isLassoedRSF_iff, hact0, mem_pendingComps_iff, hcv]
      exact CompVertex.not_isCall_of_isSource u.2
    have hsc : (G.currVertex (G.activeComp F) (F (G.activeComp F))).IsSource :=
      hact0.symm ▸ (hcv ▸ u.2)
    have hci : G.computeIncPair F = some ⟨0, (u.1, w)⟩ := by
      simp only [computeIncPair_apply]; rw [ite_eq_right (not_or.mpr ⟨hnc, hnl⟩)]
      rw [dite_eq_left hsc, Option.some.injEq]
      exact (fun c (hc : c = 0) (hs' : (G.currVertex c (F c)).IsSource) =>
        show (⟨c, (G.currVertex c (F c),
            G.nextSwitchDest c (F c) ⟨G.currVertex c (F c), hs'⟩)⟩ : Σ l, G.Vertex l × G.Vertex l) =
            ⟨0, (u.1, w)⟩ by
          subst hc; refine Sigma.ext rfl (heq_of_eq (Prod.ext hcv ?_))
          exact (congrArg (G.nextSwitchDest 0 (F 0)) (Subtype.ext hcv)).trans hns) _ hact0 hsc
    simp only [recFlowLine_succ, hln, Option.bind_some, hci, Option.map_some]
  have hadd_e (c1 c2 c3 c4 c5 : ℕ) (a b : Fin 5)
      (hmem : (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨
        (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1)) :
      G.addFlow (ofnFlow c1 c2 c3 c4 c5) (G.unitFlow 0 (.node a, .node b)) =
        ofnFlow (c1 + if a.val = 0 ∧ b.val = 2 then 1 else 0)
          (c2 + if a.val = 2 ∧ b.val = 1 then 1 else 0)
          (c3 + if a.val = 1 ∧ b.val = 2 then 1 else 0)
          (c4 + if a.val = 1 ∧ b.val = 3 then 1 else 0)
          (c5 + if a.val = 3 ∧ b.val = 1 then 1 else 0) := by
    funext l e; obtain rfl := Subsingleton.elim l 0
    simp only [addFlow_apply, unitFlow_self, addCompFlow_apply, unitCompFlow_apply]
    rcases e with ⟨v1, v2⟩
    cases v1 with
    | callPort x | retPort x _ => exact x.elim
    | node x =>
      cases v2 with
      | callPort y | retPort y _ => exact y.elim
      | node y =>
        have hpeq : ((CompVertex.node x, CompVertex.node y) : G.Vertex 0 × G.Vertex 0) =
            (.node a, .node b) ↔ x.val = a.val ∧ y.val = b.val :=
          ⟨fun h => ⟨congrArg Fin.val (CompVertex.node.inj (Prod.mk.inj h).1),
                     congrArg Fin.val (CompVertex.node.inj (Prod.mk.inj h).2)⟩,
           fun h => Prod.ext (congrArg CompVertex.node (Fin.ext h.1))
                     (congrArg CompVertex.node (Fin.ext h.2))⟩
        simp only [hpeq, ofnFlow]
        by_cases hxy : x.val = a.val ∧ y.val = b.val
        · rw [ite_eq_left hxy, hxy.1, hxy.2]
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2]
        · rw [ite_eq_right hxy, add_zero]
          split_ifs <;> first | rfl | exact False.elim (hxy ⟨by omega, by omega⟩)
  have hns_u0 (F : G.RecFlow) : G.nextSwitchDest 0 (F 0) u0 = .node 2 := by
    simp only [nextSwitchDest_apply]; split_ifs <;> rfl
  have hns_u2 (F : G.RecFlow) : G.nextSwitchDest 0 (F 0) u2 = .node 1 := by
    simp only [nextSwitchDest_apply]; split_ifs <;> rfl
  have hns_u3 (F : G.RecFlow) : G.nextSwitchDest 0 (F 0) u3 = .node 1 := by
    simp only [nextSwitchDest_apply]; split_ifs <;> rfl
  have hns_u1_eq (c1 c2 c c5) : G.nextSwitchDest 0 (ofnFlow c1 c2 c c c5 0) u1 = .node 2 := by
    simp only [nextSwitchDest_apply]
    change (if c = c then (CompVertex.node 2 : G.Vertex 0) else .node 3) = .node 2
    exact ite_eq_left rfl
  have hns_u1_ne (c1 c2 c c5) :
      G.nextSwitchDest 0 (ofnFlow c1 c2 (c + 1) c c5 0) u1 = .node 3 := by
    simp only [nextSwitchDest_apply]
    change (if c + 1 = c then (CompVertex.node 2 : G.Vertex 0) else .node 3) = .node 3
    exact ite_eq_right (by omega)
  have hcyc (n a : ℕ) (h0 : G.recFlowLine n = some (ofnFlow 1 (a + 2) (a + 1) a a)) :
      G.recFlowLine (n + 1) = some (ofnFlow 1 (a + 2) (a + 1) (a + 1) a) ∧
      G.recFlowLine (n + 2) = some (ofnFlow 1 (a + 2) (a + 1) (a + 1) (a + 1)) ∧
      G.recFlowLine (n + 4) = some (ofnFlow 1 (a + 3) (a + 2) (a + 1) (a + 1)) := by
    have hm1 : G.currVertex 0 (ofnFlow 1 (a + 2) (a + 1) a a 0) = .node 1 :=
      hcur_mk _ _ _ _ 1 1 rfl (by omega) (by omega) (by omega) (by omega)
    have h1 : G.recFlowLine (n + 1) = some (ofnFlow 1 (a + 2) (a + 1) (a + 1) a) := by
      rw [hstep_ln u1 (.node 3) h0 hm1 (hns_u1_ne _ _ _ _)]
      exact congrArg some (hadd_e _ _ _ _ _ 1 3 (by decide))
    have h2 : G.recFlowLine (n + 2) = some (ofnFlow 1 (a + 2) (a + 1) (a + 1) (a + 1)) := by
      rw [show n + 2 = (n + 1) + 1 by omega, hstep_ln u3 (.node 1) h1
        (hcur_mk _ _ _ _ 3 3 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u3 _)]
      exact congrArg some (hadd_e _ _ _ _ _ 3 1 (by decide))
    have h3 : G.recFlowLine (n + 3) = some (ofnFlow 1 (a + 2) (a + 2) (a + 1) (a + 1)) := by
      rw [show n + 3 = (n + 2) + 1 by omega, hstep_ln u1 (.node 2) h2
        (hcur_mk _ _ _ _ 1 1 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u1_eq _ _ _ _)]
      exact congrArg some (hadd_e _ _ _ _ _ 1 2 (by decide))
    have h4 : G.recFlowLine (n + 4) = some (ofnFlow 1 (a + 3) (a + 2) (a + 1) (a + 1)) := by
      rw [show n + 4 = (n + 3) + 1 by omega, hstep_ln u2 (.node 1) h3
        (hcur_mk _ _ _ _ 2 2 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u2 _)]
      exact congrArg some (hadd_e _ _ _ _ _ 2 1 (by decide))
    exact ⟨h1, h2, h4⟩
  have h4a : ∀ a : ℕ, G.recFlowLine (4 * a + 4) = some (ofnFlow 1 (a + 2) (a + 1) a a) := by
    intro a; induction a with
    | zero =>
      have hz : G.zeroFlow = ofnFlow 0 0 0 0 0 := by
        funext l ⟨v1, v2⟩
        cases v1 <;> cases v2 <;> dsimp only [zeroFlow_apply, zeroCompFlow_apply, ofnFlow]
        split_ifs <;> rfl
      have l1 : G.recFlowLine 1 = some (ofnFlow 1 0 0 0 0) := by
        rw [hstep_ln u0 (.node 2) rfl (G.currVertex_zeroCompFlow 0) (hns_u0 _)]
        change some (G.addFlow G.zeroFlow (G.unitFlow 0 (u0.1, .node 2))) = _
        rw [hz]; exact congrArg some (hadd_e 0 0 0 0 0 0 2 (by decide))
      have l2 : G.recFlowLine 2 = some (ofnFlow 1 1 0 0 0) := by
        rw [hstep_ln u2 (.node 1) l1
          (hcur_mk _ _ _ _ 2 2 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u2 _)]
        exact congrArg some (hadd_e _ _ _ _ _ 2 1 (by decide))
      have l3 : G.recFlowLine 3 = some (ofnFlow 1 1 1 0 0) := by
        rw [hstep_ln u1 (.node 2) l2
          (hcur_mk _ _ _ _ 1 1 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u1_eq _ _ _ _)]
        exact congrArg some (hadd_e _ _ _ _ _ 1 2 (by decide))
      rw [show 4 * 0 + 4 = 3 + 1 by omega, hstep_ln u2 (.node 1) l3
        (hcur_mk _ _ _ _ 2 2 rfl (by omega) (by omega) (by omega) (by omega)) (hns_u2 _)]
      exact congrArg some (hadd_e _ _ _ _ _ 2 1 (by decide))
    | succ a ih =>
      simpa only [show 4 * (a + 1) + 4 = (4 * a + 4) + 4 by omega] using (hcyc _ a ih).2.2
  let a := M - 1
  have ha2 : a + 2 = M + 1 := by omega
  have ha1 : a + 1 = M := by omega
  let X₁ := ofnFlow 1 (M + 1) M a a; let Y := ofnFlow 1 (M + 1) M M a
  let X₂ := ofnFlow 1 (M + 1) M M M
  have hlX₁ : G.recFlowLine (4 * a + 4) = some X₁ := by simpa only [X₁, ha2, ha1] using h4a a
  obtain ⟨hlY, hlX₂, -⟩ := hcyc (4 * a + 4) a (h4a a)
  simp only [ha2, ha1] at hlY hlX₂
  have hcvX₁ : G.currVertex 0 (X₁ 0) = .node 1 :=
    hcur_mk _ _ _ _ 1 1 rfl (by omega) (by omega) (by omega) (by omega)
  have hcvY : G.currVertex 0 (Y 0) = .node 3 :=
    hcur_mk _ _ _ _ 3 3 rfl (by omega) (by omega) (by omega) (by omega)
  have hcvX₂ : G.currVertex 0 (X₂ 0) = .node 1 :=
    hcur_mk _ _ _ _ 1 1 rfl (by omega) (by omega) (by omega) (by omega)
  have hbnd (c2 c3 c4 c5) (h2 : c2 ≤ M + 1) (h3 : c3 ≤ M + 1) (h4 : c4 ≤ M + 1) (h5 : c5 ≤ M + 1) :
      G.IsBoundedFlow (M + 1) (ofnFlow 1 c2 c3 c4 c5) :=
    ⟨fun l e he => by obtain rfl := Subsingleton.elim l 0; exact hsupp 1 c2 c3 c4 c5 e he,
     fun _ ⟨v1, v2⟩ _ => by
       cases v1 <;> cases v2 <;> dsimp only [ofnFlow] <;> try omega
       split_ifs <;> omega⟩
  have hmem21 : e21 ∈ G.flowEdges 0 := by rw [hfe]; simp
  have hmem31 : e31 ∈ G.flowEdges 0 := by rw [hfe]; simp
  have hlit_jo (c4 c5 : ℕ) (hc4 : c4 ≤ M) (hc5 : c5 ≤ M)
      (hcv : G.currVertex 0 (ofnFlow 1 (M + 1) M c4 c5 0) = .node 1) :
      let F := ofnFlow 1 (M + 1) M c4 c5
      (¬G.IsCompleteRSF F ∧ ∃! q : Σ l : Fin 1, G.Vertex l × G.Vertex l,
        q.2 ∈ G.flowEdges q.1 ∧ q.2.2 = G.currVertex q.1 (F q.1) ∧ F q.1 q.2 = M + 1) ∧
      ¬(¬G.IsCompleteRSF F ∧ ∃ (l : Fin 1), ∃ e ∈ G.flowEdges l,
        (F l e = M + 1 ∧ e.2 ≠ G.currVertex l (F l)) ∨ M + 1 < F l e) := by
    intro F
    have hnc : ¬G.IsCompleteRSF F := by
      rw [isCompleteRSF_iff, mem_completeComps_iff, hcv]; exact hnsrc 1 (by decide)
    refine ⟨⟨hnc, ⟨0, e21⟩, ⟨hmem21, hcv.symm, rfl⟩, fun ⟨l, e⟩ ⟨hem, _, hval⟩ => ?_⟩,
      fun ⟨_, l, e, hem, hpost⟩ => ?_⟩
    · obtain rfl := Subsingleton.elim l 0; dsimp only at hem hval; rw [hfe] at hem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hem
      rcases hem with rfl | rfl | rfl | rfl | rfl
      · change 1 = M + 1 at hval; omega
      · rfl
      · change M = M + 1 at hval; omega
      · change c4 = M + 1 at hval; omega
      · change c5 = M + 1 at hval; omega
    · obtain rfl := Subsingleton.elim l 0; rw [hcv] at hpost; rw [hfe] at hem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hem
      rcases hpost with ⟨h1, h2⟩ | hlt
      · rcases hem with rfl | rfl | rfl | rfl | rfl
        · change 1 = M + 1 at h1; omega
        · exact h2 rfl
        · change M = M + 1 at h1; omega
        · change c4 = M + 1 at h1; omega
        · change c5 = M + 1 at h1; omega
      · rcases hem with rfl | rfl | rfl | rfl | rfl <;>
          first | (change M + 1 < 1 at hlt; omega) | (change M + 1 < M + 1 at hlt; omega) |
            (change M + 1 < M at hlt; omega) | (change M + 1 < c4 at hlt; omega) |
            (change M + 1 < c5 at hlt; omega)
  have hY_po : ¬G.IsCompleteRSF Y ∧ ∃ (l : Fin 1), ∃ e ∈ G.flowEdges l,
      (Y l e = M + 1 ∧ e.2 ≠ G.currVertex l (Y l)) ∨ M + 1 < Y l e :=
    ⟨by rw [isCompleteRSF_iff, mem_completeComps_iff, hcvY]; exact hnsrc 3 (by decide),
      0, e21, hmem21, .inl ⟨rfl, by rw [hcvY]; exact hne_nd (by decide)⟩⟩
  have hX₁_ne_X₂ : X₁ ≠ X₂ := fun h => by have : a = M := congrFun (congrFun h 0) e31; omega
  have hX₂_nz : X₂ ≠ G.zeroFlow := fun h => Nat.one_ne_zero (congrFun (congrFun h 0) e02)
  have hsub : G.subUnitFlow X₂ 0 e31 = Y := by
    have hYX : G.addFlow Y (G.unitFlow 0 e31) = ofnFlow 1 (M + 1) M M (a + 1) :=
      hadd_e 1 (M + 1) M M a 3 1 (by decide)
    rw [ha1] at hYX; dsimp only [X₂]; rw [← hYX]; exact G.subUnitFlow_addFlow_cancel Y 0 e31
  exact ⟨X₁, Y, X₂, hX₁_ne_X₂, hX₂_nz, hbnd _ _ _ _ le_rfl (by omega) (by omega) (by omega),
    hbnd _ _ _ _ le_rfl (by omega) (by omega) (by omega),
    hbnd _ _ _ _ le_rfl (by omega) (by omega) (by omega),
    (G.recFlowLine_isRunLikeRSF hlX₁).1, (G.recFlowLine_isRunLikeRSF hlY).1,
    (G.recFlowLine_isRunLikeRSF hlX₂).1,
    (hlit_jo a a (by omega) (by omega) hcvX₁).1, (hlit_jo a a (by omega) (by omega) hcvX₁).2,
    hY_po, (hlit_jo M M le_rfl le_rfl hcvX₂).1, (hlit_jo M M le_rfl le_rfl hcvX₂).2,
    ⟨e31, hmem31, show 0 < M by omega, hsub⟩⟩
attribute [nolint defsWithUnderscore] instDecidableIsOverflowing
end RecArrivalGraph
end Papers.arxiv_2310_01004
