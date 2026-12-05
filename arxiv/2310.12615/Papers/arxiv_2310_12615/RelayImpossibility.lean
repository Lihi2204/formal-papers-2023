module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Rincon Galeana, Ulrich Schmid,
   "Network Abstractions for Characterizing Communication Requirements in Asynchronous
   Distributed Systems", arXiv:2310.12615, https://arxiv.org/abs/2310.12615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12615.MengerRelayProtocol
import Mathlib.Data.Finset.Max

/-!
# Impossibility Results and Sharp Characterization for Firing Rebels with Relay

Formalization of the sound impossibility theorems of Section 3.1 (`main.tex:559-592`) and the true
sharp characterization of Firing Rebels with Relay in asynchronous uniform Byzantine systems:

## Main results
- `exists_run_not_relay_of_finite_commAbstraction` (**Lemma `lem:infinity`**, `main.tex:561-578`):
  No finite graph sequence `G₁ ⋯ Gₖ` suffices for Firing Rebels with Relay whenever `1 ≤ f` and
  `2f + 1 ≤ |P|`.
- `not_solvesFiringRebelsWithRelay_of_card_le_three_mul`: Classical `n ≤ 3f` impossibility for
  Firing Rebels with Relay on any fixed message fragment `F` (when `1 ≤ f` and `2f + 1 ≤ n ≤ 3f`).
- `exists_run_not_relay_of_not_infConnected` (**Lemma `lem:infconnected`**, `main.tex:582-591`):
  If a message fragment `F` admits no dynamic network abstraction `G^ω` with `G` `(2f + 1)`-strongly
  vertex-connected, then no protocol solves Firing Rebels with Relay over `F` (proved directly via
  `infOftenDigraph` and vertex-cut indistinguishability, without depending on the refuted
  `lem:frimp`).
- `firingRebelsWithRelay_solvable_iff`: True sharp biconditional characterization of Firing Rebels
  with Relay solvability on schedule-determined uniform Byzantine systems (`3f + 1 ≤ |P|` and
  `(2f + 1)`-strong vertex connectivity of a repeating dynamic network abstraction `G^ω`).
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset

universe u v w

/-! ### Lemma `lem:infinity` (`main.tex:561-578`) -/

section LemInfinity

variable {P : Type u}

/-- Length and distinct-endpoint bound for `IsCommWalk` over `.event .start :: Gs.map .network`. -/
private theorem isCommWalk_network_steps_bound [Fintype P]
    {Fr : RunFragment P SystemEvent ℕ} :
    ∀ (Gs : List (Digraph P)) (u v : P) (ws : List (CommWalkStep P SystemEvent)),
      IsCommWalk Fr (Gs.map CommStep.network) u v ws →
      ws.length ≤ Gs.length * Fintype.card P ∧
        ∀ s ∈ ws, ∃ a b : P, a ≠ b ∧ s = CommWalkStep.msg a b := by
  intro Gs
  induction Gs with
  | nil =>
    intro u v ws hwalk
    cases hwalk
    exact ⟨by simp, fun _ h ↦ by simp at h⟩
  | cons G rest ih =>
    intro u v ws hwalk
    cases hwalk with
    | @network _ _ _ mid _ p ws' hp hws' =>
      obtain ⟨hlen', hmsg'⟩ := ih mid v ws' hws'
      have hplen : p.length ≤ Fintype.card P := hp.1.length_le_card
      have hdlen : (dipathToMsgSteps (E := SystemEvent) p).length ≤ Fintype.card P := by
        rw [length_dipathToMsgSteps]
        omega
      refine ⟨?_, fun s hs ↦ ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · rcases List.mem_append.mp hs with hs₁ | hs₂
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs₁
          rw [getElem_dipathToMsgSteps p i hi]
          have hplen' : i + 1 < p.length := by rw [length_dipathToMsgSteps] at hi; omega
          have hne : p[i]'(by omega) ≠ p[i + 1]'hplen' := by
            intro heq
            have := (List.Nodup.getElem_inj_iff hp.1).mp heq
            omega
          exact ⟨p[i]'(by omega), p[i + 1]'hplen', hne, rfl⟩
        · exact hmsg' s hs₂

/-- Any discrete fragment containing all non-loop pairs `(u, v)` at ticks `T₀..T₀ + 2*(|Gs|*|P|+1)`
with delivery delay `+1`, paired with a `START` schedule whose participants finish strictly before
`T₀`, admits `ST · G₁ ⋯ Gₖ` as a finite communication abstraction. -/
private theorem isFiniteCommAbstraction_of_complete_burst [Fintype P]
    (env : CommEnv P) {Gs : List (Digraph P)} {T₀ : ℕ}
    (hstart_lt : ∀ p t₁ t₂, env.startSched.timing p = some (t₁, t₂) → t₂ < T₀)
    (hburst : ∀ u v t, u ≠ v → T₀ ≤ t → t ≤ T₀ + 2 * (Gs.length * Fintype.card P + 1) →
      (u, v, t) ∈ env.messages.domain ∧
      env.messages.schedule.deliver u v t = ((t + 1 : ℕ) : WithTop ℕ)) :
    IsFiniteCommAbstraction env.toRunFragment (.event .start :: Gs.map .network) := by
  rw [isFiniteCommAbstraction_iff]
  refine ⟨fun G hG ↦ ?_, fun u v ws hwalk ↦ ?_⟩
  · rw [isStaticNetworkAbstraction_iff]
    intro a b p hp
    rw [hasCausalChain_iff]
    have hplen : p.length ≤ Fintype.card P := hp.1.length_le_card
    have hGpos : 1 ≤ Gs.length := by
      rcases List.mem_cons.mp hG with h1 | h2
      · cases h1
      · cases Gs with
        | nil => simp at h2
        | cons _ _ => simp
    let ts : Fin (p.length - 1) → ℕ := fun i ↦ T₀ + 2 * i.1
    have hne_i : ∀ i : Fin (p.length - 1), p[i.1]'(by omega) ≠ p[i.1 + 1]'(by omega) := by
      intro i heq
      have := (List.Nodup.getElem_inj_iff hp.1).mp heq
      omega
    have hlo_i : ∀ i : Fin (p.length - 1), T₀ ≤ ts i := fun i ↦ by dsimp only [ts]; omega
    have hbd_i : ∀ i : Fin (p.length - 1),
        ts i ≤ T₀ + 2 * (Gs.length * Fintype.card P + 1) := by
      intro i
      have hmul : Fintype.card P ≤ Gs.length * Fintype.card P :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [ts]
      omega
    refine ⟨ts, fun i ↦ ?_, fun i hi ↦ ?_, fun h0 ↦ ?_⟩
    · rw [CommEnv.toRunFragment_messages]
      exact (hburst _ _ (ts i) (hne_i i) (hlo_i i) (hbd_i i)).1
    · rw [CommEnv.toRunFragment_messages,
        (hburst _ _ (ts i) (hne_i i) (hlo_i i) (hbd_i i)).2]
      exact WithTop.coe_lt_coe.mpr (show ts i + 1 < ts ⟨i.1 + 1, hi⟩ by dsimp only [ts]; omega)
    · have hidx : p.length - 2 + 1 = p.length - 1 := by omega
      have hne_l : p[p.length - 2]'(by omega) ≠ p[p.length - 1]'(by omega) := by
        simpa [hidx] using hne_i ⟨p.length - 2, by omega⟩
      rw [CommEnv.toRunFragment_messages,
        (hburst _ _ (ts ⟨p.length - 2, by omega⟩) hne_l (hlo_i ⟨p.length - 2, by omega⟩)
          (hbd_i ⟨p.length - 2, by omega⟩)).2]
      exact WithTop.coe_lt_top _
  · rw [hasCommRealization_iff]
    cases hwalk with
    | eventSkip hnet =>
      obtain ⟨hlen, hmsgs⟩ := isCommWalk_network_steps_bound Gs u v ws hnet
      let t : Fin ws.length → ℕ := fun i ↦ T₀ + 2 * i.1
      refine ⟨t, fun i ↦ ?_⟩
      obtain ⟨a, b, hab, hstep⟩ := hmsgs ws[i.1] (List.getElem_mem _)
      rw [hstep]
      have hlo : T₀ ≤ t i := by dsimp only [t]; omega
      have hbd : t i ≤ T₀ + 2 * (Gs.length * Fintype.card P + 1) := by dsimp only [t]; omega
      have hb := hburst a b (t i) hab hlo hbd
      rw [CommEnv.toRunFragment_messages]
      refine ⟨hb.1, fun hi ↦ ?_, fun _ ↦ ?_⟩
      · rw [hb.2]
        exact WithTop.coe_lt_coe.mpr (show t i + 1 < t ⟨i.1 + 1, hi⟩ by dsimp only [t]; omega)
      · rw [hb.2]; exact WithTop.coe_lt_top _
    | @eventLoop _ _ _ _ ws' hu hnet =>
      obtain ⟨hlen, hmsgs⟩ := isCommWalk_network_steps_bound Gs u v ws' hnet
      obtain ⟨t₁, t₂, htim⟩ := (EventSchedule.mem_participating_iff _ _).mp hu
      rw [CommEnv.toRunFragment_events] at htim
      have ht₂_lt : t₂ < T₀ := hstart_lt u t₁ t₂ htim
      let t : Fin (ws'.length + 1) → ℕ := fun i ↦
        if i.1 = 0 then t₁ else T₀ + 2 * (i.1 - 1)
      refine ⟨t, fun i ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · have h0 : (CommWalkStep.evt SystemEvent.start u :: ws')[i.1] =
            CommWalkStep.evt SystemEvent.start u := by
          have : i.1 = 0 := hi0
          simp [this]
        rw [h0]
        refine ⟨t₂, ?_, fun hi ↦ ?_⟩
        · simp only [t, hi0, ↓reduceIte, CommEnv.toRunFragment_events]; exact htim
        · have hne : i.1 + 1 ≠ 0 := by omega
          simp only [t, hne, ↓reduceIte]
          omega
      · have hi_lt : i.1 - 1 < ws'.length := by
          have := i.2
          simp only [List.length_cons] at this
          omega
        have hstep_eq : (CommWalkStep.evt SystemEvent.start u :: ws')[i.1] =
            ws'[i.1 - 1]'hi_lt := by
          rcases Nat.exists_eq_succ_of_ne_zero hi0 with ⟨m, hm⟩
          simp [hm]
        obtain ⟨a, b, hab, hstep⟩ := hmsgs (ws'[i.1 - 1]'hi_lt) (List.getElem_mem _)
        rw [hstep_eq, hstep]
        have hti_eq : t i = T₀ + 2 * (i.1 - 1) := by simp only [t, hi0, ↓reduceIte]
        have hbd : t i ≤ T₀ + 2 * (Gs.length * Fintype.card P + 1) := by rw [hti_eq]; omega
        have hb := hburst a b (t i) hab (by rw [hti_eq]; omega) hbd
        rw [CommEnv.toRunFragment_messages]
        refine ⟨hb.1, fun hi ↦ ?_, fun _ ↦ ?_⟩
        · rw [hb.2]
          have hti1 : t ⟨i.1 + 1, hi⟩ = T₀ + 2 * i.1 := by simp [t]
          rw [hti1]
          exact WithTop.coe_lt_coe.mpr (show t i + 1 < T₀ + 2 * i.1 by rw [hti_eq]; omega)
        · rw [hb.2]; exact WithTop.coe_lt_top _

/-- **Lemma `lem:infinity` (`main.tex:561-578`)**:
For any finite graph sequence `Gs = G₁ ⋯ Gₖ`, fault threshold `f ≥ 1` with `2f + 1 ≤ |P|`, and
any protocol `proto` satisfying Correctness and Unforgeability on all runs admitting
`ST · G₁ ⋯ Gₖ` (with `#byz ≤ f` and `wakeTime = 0`), there exists an admissible run `cfg'`
admitting `ST · G₁ ⋯ Gₖ` (Zeno-free, awake before communication, `#cfg'.byz ≤ f`) on which
`proto` violates Relay. -/
theorem exists_run_not_relay_of_finite_commAbstraction [Fintype P]
    {S : Type v} {Msg : Type w} (f : ℕ) (hf : 1 ≤ f) (hcard : 2 * f + 1 ≤ Fintype.card P)
    (Gs : List (Digraph P)) (proto : AsyncProtocol P S Msg)
    (hsolve : ∀ cfg : RunConfig P Msg,
      #cfg.byz ≤ f →
      cfg.env.wakeTime = (fun _ ↦ 0) →
      IsFiniteCommAbstraction cfg.env.toRunFragment (.event .start :: Gs.map .network) →
      SatisfiesCorrectness proto cfg f ∧ SatisfiesUnforgeability proto cfg) :
    ∃ cfg' : RunConfig P Msg,
      #cfg'.byz ≤ f ∧
      cfg'.env.wakeTime = (fun _ ↦ 0) ∧
      cfg'.env.messages.IsZenoFree ∧
      cfg'.env.IsAwakeBeforeComm ∧
      IsFiniteCommAbstraction cfg'.env.toRunFragment (.event .start :: Gs.map .network) ∧
      ¬ SatisfiesRelay proto cfg' := by
  classical
  -- Pick `a₀`, `B` (`#B = f`), `C` (`#C = f`) pairwise disjoint inside `P`.
  have hposP : 0 < Fintype.card P := by omega
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hposP
  have hcard_ea : f ≤ #(Finset.univ.erase a₀) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard_ea
  have ha₀B : a₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hcard_rem : f ≤ #((Finset.univ.erase a₀) \ B) := by
    have := Finset.card_sdiff_add_card_eq_card hBsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ] at this
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcard_rem
  have ha₀C : a₀ ∉ C := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hCsub h)).1).1 rfl
  have hdisjBC : Disjoint B C := Finset.disjoint_sdiff.mono_right hCsub
  obtain ⟨w₀, hw₀C⟩ := Finset.card_pos.mp (by omega : 0 < #C)
  let L : ℕ := Gs.length * Fintype.card P + 1
  let T₁ : ℕ := 2 * L + 2
  -- Shared `+1` delivery schedule on `ℕ` (every non-loop pair delivers at `t + 1`).
  let sched1 : MessageSchedule P ℕ :=
    { deliver := fun _ _ t ↦ ((t + 1 : ℕ) : WithTop ℕ)
      lt_deliver := fun _ _ t ↦ WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t) }
  -- Fragments `F_burst`, `F_full`, and `F_cut` (disconnecting `C` after `T₁`).
  let F_burst : DiscreteFragment P ℕ :=
    ⟨sched1, {e | e.1 ≠ e.2.1 ∧ 1 ≤ e.2.2 ∧ e.2.2 ≤ T₁}, Set.to_countable _⟩
  let F_full : DiscreteFragment P ℕ :=
    ⟨sched1, {e | e.1 ≠ e.2.1 ∧ ((1 ≤ e.2.2 ∧ e.2.2 ≤ T₁) ∨ T₁ + 3 ≤ e.2.2)}, Set.to_countable _⟩
  let F_cut : DiscreteFragment P ℕ :=
    ⟨sched1, {e | e.1 ≠ e.2.1 ∧
      ((1 ≤ e.2.2 ∧ e.2.2 ≤ T₁) ∨ (T₁ + 3 ≤ e.2.2 ∧ e.1 ∉ C ∧ e.2.1 ∉ C))},
      Set.to_countable _⟩
  -- `START` schedules: `{a₀}` at `0`, and `{a₀}` at `0` plus `B ∪ C` at `T₁ + 2`.
  let st_a₀ : EventSchedule P ℕ := EventSchedule.constAt {a₀} 0
  let st_2f1 : EventSchedule P ℕ :=
    { timing := fun p ↦
        if p = a₀ then some (0, 0)
        else if p ∈ B ∪ C then some (T₁ + 2, T₁ + 2)
        else none
      start_le_finish := fun p t₁ t₂ h ↦ by
        split_ifs at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact le_refl 0
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact le_refl _ }
  -- Run `r₀`: `{a₀}` sees `START` at `0`, `F_burst`, all correct (`byz = ∅`).
  let r₀ : RunConfig P Msg := ⟨⟨F_burst, st_a₀, fun _ ↦ 0⟩, ∅, fun _ _ _ ↦ none⟩
  -- Run `r₀_byz`: no `START`, `F_burst`, `byz = {a₀}` simulating `r₀`.
  let r₀_byz : RunConfig P Msg :=
    ⟨⟨F_burst, EventSchedule.empty, fun _ ↦ 0⟩, {a₀}, fun s q t ↦ sentAt proto r₀ t s q⟩
  -- Run `r₂`: `st_2f1` (`2f+1` witnesses), `F_full`, `byz = C` mimics `r₀` up to `T₁`, then silent.
  let r₂ : RunConfig P Msg :=
    ⟨⟨F_full, st_2f1, fun _ ↦ 0⟩, C,
      fun s q t ↦ if t ≤ T₁ then sentAt proto r₀ t s q else none⟩
  -- Run `r'`: `st_a₀`, `F_cut`, `byz = B` simulating `r₂`.
  let r' : RunConfig P Msg :=
    ⟨⟨F_cut, st_a₀, fun _ ↦ 0⟩, B, fun s q t ↦ sentAt proto r₂ t s q⟩
  -- Step 1: Verify finite communication abstractions for `r₀_byz`, `r₂`, `r'`.
  have habs_r0b : IsFiniteCommAbstraction r₀_byz.env.toRunFragment
      (.event .start :: Gs.map .network) :=
    isFiniteCommAbstraction_of_complete_burst r₀_byz.env (T₀ := 1)
      (fun _ _ _ h ↦ by simp [r₀_byz] at h)
      (fun u v t huv h1 h2 ↦ ⟨⟨huv, h1, by dsimp only; omega⟩, rfl⟩)
  have habs_r2 : IsFiniteCommAbstraction r₂.env.toRunFragment
      (.event .start :: Gs.map .network) :=
    isFiniteCommAbstraction_of_complete_burst r₂.env (T₀ := T₁ + 3)
      (fun p t₁ t₂ h ↦ by
        simp only [r₂, st_2f1] at h
        split_ifs at h
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); omega
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); omega)
      (fun u v t huv h1 _ ↦ ⟨⟨huv, Or.inr h1⟩, rfl⟩)
  have habs_r' : IsFiniteCommAbstraction r'.env.toRunFragment
      (.event .start :: Gs.map .network) :=
    isFiniteCommAbstraction_of_complete_burst r'.env (T₀ := 1)
      (fun p t₁ t₂ h ↦ by
        simp only [r', st_a₀, EventSchedule.timing_constAt] at h
        split_ifs at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); omega)
      (fun u v t huv h1 h2 ↦ ⟨⟨huv, Or.inl ⟨h1, by dsimp only; omega⟩⟩, rfl⟩)
  -- Step 2: In `r₀`, NO process `q ≠ a₀` ever fires (by indistinguishability with `r₀_byz`).
  have hr0_eq_r0b : ∀ t : ℕ, ∀ q : P, q ≠ a₀ →
      runState proto r₀ t q = runState proto r₀_byz t q := by
    intro t q hq
    exact runState_eq_on_subset proto r₀ r₀_byz {x | x ≠ a₀} t
      (fun _ _ ↦ Finset.notMem_empty _)
      (fun x hx hmem ↦ hx (Finset.mem_singleton.mp hmem))
      (fun _ _ ↦ rfl)
      (fun x hx k _ ↦ by
        have hx' : x ≠ a₀ := hx
        have h1 : r₀.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
          simp [r₀, st_a₀, hx'] at htim
        have h2 : r₀_byz.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
          simp [r₀_byz] at htim
        rw [h1, h2])
      (fun _ _ _ _ _ _ _ _ ↦ Iff.rfl)
      (fun p _ k _ s hs m ↦ by
        have hsa : s = a₀ := not_ne_iff.mp hs
        subst s
        constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
        · exact ⟨t_s, hts, hdom, hdel, by
            rw [sentAt_of_mem_byz proto r₀_byz (Finset.mem_singleton_self a₀)]; exact hsent⟩
        · rw [sentAt_of_mem_byz proto r₀_byz (Finset.mem_singleton_self a₀)] at hsent
          exact ⟨t_s, hts, hdom, hdel, hsent⟩)
      t (le_refl t) q hq
  have hr0_not_fired : ∀ q : P, q ≠ a₀ → ¬ fired proto r₀ q := by
    intro q hq hfq
    have hfqb : fired proto r₀_byz q := by
      obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp hfq
      refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
      rw [← hr0_eq_r0b t q hq]
      exact (firedAt_iff _ _ _ _).mp ht
    have hunf := (hsolve r₀_byz (by simp [r₀_byz]; omega) rfl habs_r0b).2
    obtain ⟨u, -, huS⟩ := (satisfiesUnforgeability_iff _ _).mp hunf
      ⟨q, fun hm ↦ hq (Finset.mem_singleton.mp hm), hfqb⟩
    simp [r₀_byz] at huS
  -- Step 3: Up to tick `T₁ + 2`, `r₂` agrees with `r₀` on `P \ C` (`r₂` matches `r₀` on `t ≤ T₁`).
  have hr2_eq_r0_early : ∀ t ≤ T₁ + 2, ∀ q : P, q ∉ C →
      runState proto r₂ t q = runState proto r₀ t q := by
    intro t ht q hqC
    exact runState_eq_on_subset proto r₂ r₀ {x | x ∉ C} (T₁ + 2)
      (fun _ hx ↦ hx) (fun _ _ ↦ Finset.notMem_empty _) (fun _ _ ↦ rfl)
      (fun x _ k hk ↦ by
        by_cases hxa : x = a₀
        · subst x
          by_cases hk0 : k = 0
          · subst hk0
            have h1 : r₂.env.witnessStartAt 0 a₀ = true :=
              (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨0, by simp [r₂, st_2f1]⟩
            have h2 : r₀.env.witnessStartAt 0 a₀ = true :=
              (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨0, by simp [r₀, st_a₀]⟩
            rw [h1, h2]
          · have h1 : r₂.env.witnessStartAt k a₀ = false := Bool.eq_false_iff.mpr fun h ↦ by
              obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
              simp only [r₂, st_2f1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htim
              exact hk0 htim.2.symm
            have h2 : r₀.env.witnessStartAt k a₀ = false := Bool.eq_false_iff.mpr fun h ↦ by
              obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
              simp only [r₀, st_a₀, EventSchedule.timing_constAt, Finset.mem_singleton_self,
                ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htim
              exact hk0 htim.2.symm
            rw [h1, h2]
        · have h1 : r₂.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
            simp only [r₂, st_2f1, hxa, ↓reduceIte] at htim
            split_ifs at htim
            have := (Prod.mk.inj (Option.some.inj htim)).2; omega
          have h2 : r₀.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
            simp [r₀, st_a₀, hxa] at htim
          rw [h1, h2])
      (fun s _ p _ k hk t_s hts ↦ by
        simp only [r₂, r₀, F_full, F_burst, sched1, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨⟨hne, hdom⟩, hdel⟩
        · have hts_le : t_s ≤ T₁ := by
            have := WithTop.coe_eq_coe.mp hdel; omega
          rcases hdom with h1 | h2
          · exact ⟨⟨hne, h1⟩, hdel⟩
          · omega
        · exact ⟨⟨hne, Or.inl hdom⟩, hdel⟩)
      (fun p _ k hk s hs m ↦ by
        have hsC : s ∈ C := not_not.mp hs
        constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
        · have hts_le : t_s ≤ T₁ := by
            have : t_s + 1 = k := WithTop.coe_eq_coe.mp hdel; omega
          rw [sentAt_of_mem_byz proto r₂ hsC] at hsent
          simp only [r₂, hts_le, ↓reduceIte] at hsent
          have hdom0 : (s, p, t_s) ∈ F_burst.domain := by
            rcases hdom with ⟨hne, h1 | h2⟩
            · exact ⟨hne, h1⟩
            · dsimp only at h2; omega
          exact ⟨t_s, hts, hdom0, hdel, hsent⟩
        · have hts_le : t_s ≤ T₁ := by
            have : t_s + 1 = k := WithTop.coe_eq_coe.mp hdel; omega
          refine ⟨t_s, hts, ⟨hdom.1, Or.inl hdom.2⟩, hdel, ?_⟩
          rw [sentAt_of_mem_byz proto r₂ hsC]
          simp only [r₂, hts_le, ↓reduceIte]
          exact hsent)
      t ht q hqC
  -- Step 4: On `C`, `r'` agrees with `r₀` at ALL ticks `t : ℕ` (so `w₀ ∈ C` NEVER fires in `r'`)!
  have hwit_r'_r0 : ∀ (k : ℕ) (x : P), r'.env.witnessStartAt k x = r₀.env.witnessStartAt k x := by
    intro k x
    exact Bool.eq_iff_iff.mpr <| by
      rw [CommEnv.witnessStartAt_eq_true_iff, CommEnv.witnessStartAt_eq_true_iff]
  have hr'_eq_r0_early : ∀ t ≤ T₁ + 2, ∀ q : P, q ∉ B →
      runState proto r' t q = runState proto r₀ t q := by
    intro t ht q hqB
    exact runState_eq_on_subset proto r' r₀ {x | x ∉ B} (T₁ + 2)
      (fun _ hx ↦ hx) (fun _ _ ↦ Finset.notMem_empty _) (fun _ _ ↦ rfl)
      (fun x _ k _ ↦ hwit_r'_r0 k x)
      (fun s _ p _ k hk t_s hts ↦ by
        simp only [r', r₀, F_cut, F_burst, sched1, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨⟨hne, hdom⟩, hdel⟩
        · have hts_le : t_s ≤ T₁ := by have := WithTop.coe_eq_coe.mp hdel; omega
          rcases hdom with h1 | h2
          · exact ⟨⟨hne, h1⟩, hdel⟩
          · omega
        · exact ⟨⟨hne, Or.inl hdom⟩, hdel⟩)
      (fun p _ k hk s hs m ↦ by
        have hsB : s ∈ B := not_not.mp hs
        have hsC : s ∉ C := Finset.disjoint_left.mp hdisjBC hsB
        have hsent_eq : ∀ t_s ≤ T₁, sentAt proto r' t_s s p = sentAt proto r₀ t_s s p := by
          intro t_s hts_le
          rw [sentAt_of_mem_byz proto r' hsB]
          change sentAt proto r₂ t_s s p = sentAt proto r₀ t_s s p
          rw [sentAt_of_not_mem_byz_of_le proto r₂ hsC (Nat.zero_le _),
            sentAt_of_not_mem_byz_of_le proto r₀ (Finset.notMem_empty s) (Nat.zero_le _),
            hr2_eq_r0_early t_s (by omega) s hsC]
        constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
        · have hts_le : t_s ≤ T₁ := by have : t_s + 1 = k := WithTop.coe_eq_coe.mp hdel; omega
          rw [hsent_eq t_s hts_le] at hsent
          have hdom0 : (s, p, t_s) ∈ F_burst.domain := by
            rcases hdom with ⟨hne, h1 | h2⟩
            · exact ⟨hne, h1⟩
            · dsimp only at h2; omega
          exact ⟨t_s, hts, hdom0, hdel, hsent⟩
        · have hts_le : t_s ≤ T₁ := by have : t_s + 1 = k := WithTop.coe_eq_coe.mp hdel; omega
          exact ⟨t_s, hts, ⟨hdom.1, Or.inl hdom.2⟩, hdel, by rw [hsent_eq t_s hts_le]; exact hsent⟩)
      t ht q hqB
  have hr'_eq_r0_on_C : ∀ t : ℕ, ∀ c ∈ C, runState proto r' t c = runState proto r₀ t c := by
    intro t
    induction t with
    | zero => intro c _; simp [runState_zero]
    | succ t ih =>
      intro c hcC
      by_cases ht : t + 1 ≤ T₁ + 2
      · exact hr'_eq_r0_early (t + 1) ht c (Finset.disjoint_right.mp hdisjBC hcC)
      · have hgt : T₁ + 2 ≤ t := by omega
        rw [runState_succ, runState_succ]
        have hdel_eq : deliveredAt proto r' t c = deliveredAt proto r₀ t c := by
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff, mem_deliveredAt_iff]
          constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
          · have hts_eq : t_s + 1 = t := WithTop.coe_eq_coe.mp hdel
            exfalso
            rcases hdom with ⟨-, ⟨-, hle⟩ | ⟨-, -, hcnot⟩⟩
            · dsimp only at hle; omega
            · exact hcnot hcC
          · have hts_eq : t_s + 1 = t := WithTop.coe_eq_coe.mp hdel
            exfalso
            have hle := hdom.2.2
            dsimp only at hle
            omega
        have hnw1 : ¬ t < r'.env.wakeTime c := Nat.not_lt_zero t
        have hnw2 : ¬ t < r₀.env.wakeTime c := Nat.not_lt_zero t
        simp only [hnw1, hnw2, ↓reduceIte]
        rw [ih c hcC, hdel_eq, hwit_r'_r0 t c]
  have hw₀_not_fired_r' : ¬ fired proto r' w₀ := by
    intro hfw
    apply hr0_not_fired w₀ (fun h ↦ ha₀C (h ▸ hw₀C))
    obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp hfw
    refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
    rw [← hr'_eq_r0_on_C t w₀ hw₀C]
    exact (firedAt_iff _ _ _ _).mp ht
  -- Step 5: On `P \ (B ∪ C)` (which contains `a₀`), `r'` agrees with `r₂` at ALL ticks `t : ℕ`!
  have hr'_eq_r2_on_A : ∀ t : ℕ, ∀ p : P, p ∉ B ∪ C →
      runState proto r' t p = runState proto r₂ t p := by
    intro t p hp
    exact runState_eq_on_subset proto r' r₂ {x | x ∉ B ∪ C} t
      (fun x hx hB ↦ hx (Finset.mem_union_left C hB))
      (fun x hx hC ↦ hx (Finset.mem_union_right B hC))
      (fun _ _ ↦ rfl)
      (fun x hx k _ ↦ by
        have hxBC : x ∉ B ∪ C := hx
        by_cases hxa : x = a₀
        · subst x
          by_cases hk0 : k = 0
          · subst hk0
            have h1 : r'.env.witnessStartAt 0 a₀ = true :=
              (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨0, by simp [r', st_a₀]⟩
            have h2 : r₂.env.witnessStartAt 0 a₀ = true :=
              (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨0, by simp [r₂, st_2f1]⟩
            rw [h1, h2]
          · have h1 : r'.env.witnessStartAt k a₀ = false := Bool.eq_false_iff.mpr fun h ↦ by
              obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
              simp only [r', st_a₀, EventSchedule.timing_constAt, Finset.mem_singleton_self,
                ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htim
              exact hk0 htim.2.symm
            have h2 : r₂.env.witnessStartAt k a₀ = false := Bool.eq_false_iff.mpr fun h ↦ by
              obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
              simp only [r₂, st_2f1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htim
              exact hk0 htim.2.symm
            rw [h1, h2]
        · have h1 : r'.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
            simp [r', st_a₀, hxa] at htim
          have h2 : r₂.env.witnessStartAt k x = false := Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
            simp [r₂, st_2f1, hxa, hxBC] at htim
          rw [h1, h2])
      (fun s hs p hp' k _ t_s _ ↦ by
        have hsC : s ∉ C := fun h ↦ hs (Finset.mem_union_right B h)
        have hpC : p ∉ C := fun h ↦ hp' (Finset.mem_union_right B h)
        simp only [r', r₂, F_cut, F_full, sched1, Set.mem_ofPred_eq, hsC, hpC,
          not_false_eq_true, and_true])
      (fun p hp' k _ s hs m ↦ by
        have hpC : p ∉ C := fun h ↦ hp' (Finset.mem_union_right B h)
        have hsBC : s ∈ B ∪ C := not_not.mp hs
        rcases Finset.mem_union.mp hsBC with hsB | hsC
        · have hsnotC : s ∉ C := Finset.disjoint_left.mp hdisjBC hsB
          constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
          · rw [sentAt_of_mem_byz proto r' hsB] at hsent
            exact ⟨t_s, hts, ⟨hdom.1, hdom.2.imp id fun h ↦ h.1⟩, hdel, hsent⟩
          · refine ⟨t_s, hts, ⟨hdom.1, hdom.2.imp id fun h ↦ ⟨h, hsnotC, hpC⟩⟩, hdel, ?_⟩
            rw [sentAt_of_mem_byz proto r' hsB]; exact hsent
        · have hsnotB : s ∉ B := Finset.disjoint_right.mp hdisjBC hsC
          constructor <;> rintro ⟨t_s, hts, hdom, hdel, hsent⟩
          · rcases hdom with ⟨hne, ⟨h1, hle⟩ | ⟨-, hbad, -⟩⟩
            · rw [sentAt_of_not_mem_byz_of_le proto r' hsnotB (Nat.zero_le _),
                hr'_eq_r0_on_C t_s s hsC] at hsent
              refine ⟨t_s, hts, ⟨hne, Or.inl ⟨h1, hle⟩⟩, hdel, ?_⟩
              rw [sentAt_of_mem_byz proto r₂ hsC]
              simp only [r₂, hle, ↓reduceIte]
              rw [sentAt_of_not_mem_byz_of_le proto r₀ (Finset.notMem_empty s) (Nat.zero_le _)]
              exact hsent
            · exact absurd hsC hbad
          · rw [sentAt_of_mem_byz proto r₂ hsC] at hsent
            simp only [r₂] at hsent
            split_ifs at hsent with hle
            rcases hdom with ⟨hne, h1 | h2⟩
            · refine ⟨t_s, hts, ⟨hne, Or.inl h1⟩, hdel, ?_⟩
              rw [sentAt_of_not_mem_byz_of_le proto r' hsnotB (Nat.zero_le _),
                hr'_eq_r0_on_C t_s s hsC]
              rw [sentAt_of_not_mem_byz_of_le proto r₀ (Finset.notMem_empty s)
                (Nat.zero_le _)] at hsent
              exact hsent
            · dsimp only at h2; omega)
      t (le_refl t) p hp
  -- Step 6: By Correctness on `r₂`, `a₀` fires in `r₂`, hence also in `r'`!
  have hr2_part : r₂.env.startSched.participating = ((insert a₀ (B ∪ C) : Finset P) : Set P) := by
    ext x
    rw [EventSchedule.mem_participating_iff]
    simp only [r₂, st_2f1, Finset.mem_coe, Finset.mem_insert]
    by_cases hxa : x = a₀
    · simp [hxa]
    · by_cases hxBC : x ∈ B ∪ C
      · simp [hxa, hxBC]
      · simp [hxa, hxBC]
  have hr2_card : 2 * f + 1 ≤ r₂.env.startSched.participating.ncard := by
    rw [hr2_part, Set.ncard_coe_finset,
      Finset.card_insert_of_notMem (by simp [ha₀B, ha₀C]),
      Finset.card_union_of_disjoint hdisjBC, hBcard, hCcard]
    omega
  have ha₀_fired_r2 : fired proto r₂ a₀ :=
    (satisfiesCorrectness_iff _ _ _).mp (hsolve r₂ (le_of_eq hCcard) rfl habs_r2).1
      hr2_card a₀ ha₀C
  have ha₀_fired_r' : fired proto r' a₀ := by
    obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp ha₀_fired_r2
    refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
    rw [hr'_eq_r2_on_A t a₀ (by simp [ha₀B, ha₀C])]
    exact (firedAt_iff _ _ _ _).mp ht
  -- Step 7: Conclude Relay fails on `r'` (`a₀ ∉ B` fires while `w₀ ∈ C` (`∉ B`) never fires)!
  refine ⟨r', le_of_eq hBcard, rfl, F_cut.isZenoFree_nat, ?_, habs_r', ?_⟩
  · rw [CommEnv.isAwakeBeforeComm_iff]
    exact ⟨fun _ _ _ _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ ⟨Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩⟩
  · intro hrel
    exact hw₀_not_fired_r' ((satisfiesRelay_iff _ _).mp hrel ⟨a₀, ha₀B, ha₀_fired_r'⟩
      w₀ (Finset.disjoint_right.mp hdisjBC hw₀C))

end LemInfinity

/-! ### Classical `n ≤ 3f` impossibility for Firing Rebels with Relay -/

section CardLeThreeMul

variable {P : Type u} {S : Type v} {Msg : Type w}

/-- 4-component simultaneous simulation `(xw, yw, zn, yn)` over a fixed message fragment `F`
and partition `(X, Y, Z)` of `P`. -/
private noncomputable def sim4 [DecidableEq P] (proto : AsyncProtocol P S Msg)
    (F : DiscreteFragment P ℕ) (X Y : Finset P) :
    ℕ → (P → S) × (P → S) × (P → S) × (P → S)
  | 0 => (proto.init, proto.init, proto.init, proto.init)
  | t + 1 =>
      let prev := sim4 proto F X Y t
      let st0 : Bool := decide (t = 0)
      let inboxW (p : P) : Set (P × Msg) :=
        {sm | ∃ (t_s : ℕ) (_ : t_s < t),
          (sm.1, p, t_s) ∈ F.domain ∧
          F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
          proto.send sm.1
            (if sm.1 ∈ X then (sim4 proto F X Y t_s).1 sm.1
             else if sm.1 ∈ Y then (sim4 proto F X Y t_s).2.1 sm.1
             else (sim4 proto F X Y t_s).2.2.1 sm.1) p = some sm.2}
      let inboxN (p : P) : Set (P × Msg) :=
        {sm | ∃ (t_s : ℕ) (_ : t_s < t),
          (sm.1, p, t_s) ∈ F.domain ∧
          F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
          proto.send sm.1
            (if sm.1 ∈ X then (sim4 proto F X Y t_s).1 sm.1
             else if sm.1 ∈ Y then (sim4 proto F X Y t_s).2.2.2 sm.1
             else (sim4 proto F X Y t_s).2.2.1 sm.1) p = some sm.2}
      (fun p ↦ proto.step p (prev.1 p) st0 (inboxW p),
       fun p ↦ proto.step p (prev.2.1 p) st0 (inboxW p),
       fun p ↦ proto.step p (prev.2.2.1 p) false (inboxN p),
       fun p ↦ proto.step p (prev.2.2.2 p) false (inboxN p))
termination_by t => t

/-- **Impossibility for `n ≤ 3f`**: whenever `1 ≤ f` and `2f + 1 ≤ |P| ≤ 3f`, no protocol solves
Firing Rebels with Relay on all `START` schedules over any fixed message fragment `F`. -/
theorem not_solvesFiringRebelsWithRelay_of_card_le_three_mul [Fintype P]
    (f : ℕ) (hf : 1 ≤ f) (hlo : 2 * f + 1 ≤ Fintype.card P) (hhi : Fintype.card P ≤ 3 * f)
    (F : DiscreteFragment P ℕ) (proto : AsyncProtocol P S Msg) :
    ¬ ∀ cfg : RunConfig P Msg,
        cfg.env.messages = F → cfg.env.wakeTime = (fun _ ↦ 0) → #cfg.byz ≤ f →
        SatisfiesCorrectness proto cfg f ∧
        SatisfiesUnforgeability proto cfg ∧
        SatisfiesRelay proto cfg := by
  classical
  intro hsolve
  -- Partition `P` into `X, Y, Z` with `#X = f`, `#Y = f`, `1 ≤ #Z ≤ f`.
  obtain ⟨X, -, hXcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P))
    (by rw [Finset.card_univ]; omega : f ≤ #Finset.univ)
  have hcompl1 : f ≤ #(Finset.univ \ X) := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    rw [Finset.card_univ, hXcard] at this; omega
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hcompl1
  have hdisjXY : Disjoint X Y := Finset.disjoint_sdiff.mono_right hYsub
  let Z : Finset P := Finset.univ \ (X ∪ Y)
  have hZcard : #Z = Fintype.card P - 2 * f := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (X ∪ Y))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisjXY, hXcard, hYcard] at this
    dsimp only [Z]; omega
  have hZle : #Z ≤ f := by omega
  obtain ⟨x₀, hx₀X⟩ := Finset.card_pos.mp (by omega : 0 < #X)
  obtain ⟨z₀, hz₀Z⟩ := Finset.card_pos.mp (by omega : 0 < #Z)
  have hdisjXZ : Disjoint X Z :=
    Finset.disjoint_left.mpr fun p hpX hpZ ↦
      (Finset.mem_sdiff.mp hpZ).2 (Finset.mem_union_left Y hpX)
  have hdisjYZ : Disjoint Y Z :=
    Finset.disjoint_left.mpr fun p hpY hpZ ↦
      (Finset.mem_sdiff.mp hpZ).2 (Finset.mem_union_right X hpY)
  -- Define the three real runs `r₁` (`byz = Z`), `r₂` (`byz = Y`), `r₃` (`byz = X`).
  let r₁ : RunConfig P Msg :=
    ⟨⟨F, EventSchedule.constAt Finset.univ 0, fun _ ↦ 0⟩, Z,
      fun s q t ↦ proto.send s ((sim4 proto F X Y t).2.2.1 s) q⟩
  let r₂ : RunConfig P Msg :=
    ⟨⟨F, EventSchedule.constAt X 0, fun _ ↦ 0⟩, Y,
      fun s q t ↦
        if q ∈ X then proto.send s ((sim4 proto F X Y t).2.1 s) q
        else proto.send s ((sim4 proto F X Y t).2.2.2 s) q⟩
  let r₃ : RunConfig P Msg :=
    ⟨⟨F, EventSchedule.empty, fun _ ↦ 0⟩, X,
      fun s q t ↦ proto.send s ((sim4 proto F X Y t).1 s) q⟩
  -- Helper: `witnessStartAt` for `constAt A 0`.
  have hwit_constAt : ∀ (A : Finset P) (t : ℕ) (p : P),
      (⟨F, EventSchedule.constAt A 0, fun _ ↦ 0⟩ : CommEnv P).witnessStartAt t p =
        if p ∈ A then decide (t = 0) else false := by
    intro A t p
    by_cases hpA : p ∈ A
    · simp only [hpA, ↓reduceIte]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [decide_true]
        exact (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨0, by simp [hpA]⟩
      · simp only [decide_eq_false ht0]
        exact Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
          simp only [EventSchedule.timing_constAt, hpA, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at htim
          exact ht0 htim.2.symm
    · simp only [hpA, ↓reduceIte]
      exact Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
        simp [hpA] at htim
  have hwit_empty : ∀ (t : ℕ) (p : P),
      (⟨F, EventSchedule.empty, fun _ ↦ 0⟩ : CommEnv P).witnessStartAt t p = false := by
    intro t p
    exact Bool.eq_false_iff.mpr fun h ↦ by
      obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
      simp at htim
  -- Match `r₁` to `(xw, yw)` on `X ∪ Y`.
  have hr₁_match : ∀ t : ℕ,
      (∀ p ∈ X, runState proto r₁ t p = (sim4 proto F X Y t).1 p) ∧
      (∀ p ∈ Y, runState proto r₁ t p = (sim4 proto F X Y t).2.1 p) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;> rw [runState_zero, sim4]
      | succ t =>
        have hdel_eq : ∀ p : P, deliveredAt proto r₁ t p =
            {sm | ∃ (t_s : ℕ) (_ : t_s < t),
              (sm.1, p, t_s) ∈ F.domain ∧
              F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
              proto.send sm.1
                (if sm.1 ∈ X then (sim4 proto F X Y t_s).1 sm.1
                 else if sm.1 ∈ Y then (sim4 proto F X Y t_s).2.1 sm.1
                 else (sim4 proto F X Y t_s).2.2.1 sm.1) p = some sm.2} := by
          intro p
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsX : s ∈ X
          · have hsZ : s ∉ Z := Finset.disjoint_left.mp hdisjXZ hsX
            rw [sentAt_of_not_mem_byz_of_le proto r₁ hsZ (Nat.zero_le _),
              (ih t_s (by omega)).1 s hsX]
            simp [hsX]
          · by_cases hsY : s ∈ Y
            · have hsZ : s ∉ Z := Finset.disjoint_left.mp hdisjYZ hsY
              rw [sentAt_of_not_mem_byz_of_le proto r₁ hsZ (Nat.zero_le _),
                (ih t_s (by omega)).2 s hsY]
              simp [hsX, hsY]
            · have hsZ : s ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, by simp [hsX, hsY]⟩
              rw [sentAt_of_mem_byz proto r₁ hsZ]
              simp [r₁, hsX, hsY]
        refine ⟨fun p hpX ↦ ?_, fun p hpY ↦ ?_⟩
        · rw [runState_succ, sim4]
          simp only [r₁, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_constAt Finset.univ t p]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [(ih t (Nat.lt_succ_self t)).1 p hpX]
          congr 1
          exact hdel_eq p
        · rw [runState_succ, sim4]
          simp only [r₁, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_constAt Finset.univ t p]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [(ih t (Nat.lt_succ_self t)).2 p hpY]
          congr 1
          exact hdel_eq p
  -- Match `r₃` to `(zn, yn)` on `Z ∪ Y`.
  have hr₃_match : ∀ t : ℕ,
      (∀ p ∈ Z, runState proto r₃ t p = (sim4 proto F X Y t).2.2.1 p) ∧
      (∀ p ∈ Y, runState proto r₃ t p = (sim4 proto F X Y t).2.2.2 p) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;> rw [runState_zero, sim4]
      | succ t =>
        have hdel_eq : ∀ p : P, deliveredAt proto r₃ t p =
            {sm | ∃ (t_s : ℕ) (_ : t_s < t),
              (sm.1, p, t_s) ∈ F.domain ∧
              F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
              proto.send sm.1
                (if sm.1 ∈ X then (sim4 proto F X Y t_s).1 sm.1
                 else if sm.1 ∈ Y then (sim4 proto F X Y t_s).2.2.2 sm.1
                 else (sim4 proto F X Y t_s).2.2.1 sm.1) p = some sm.2} := by
          intro p
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsX : s ∈ X
          · rw [sentAt_of_mem_byz proto r₃ hsX]; simp [r₃, hsX]
          · by_cases hsY : s ∈ Y
            · rw [sentAt_of_not_mem_byz_of_le proto r₃ hsX (Nat.zero_le _),
                (ih t_s (by omega)).2 s hsY]
              simp [hsX, hsY]
            · have hsZ : s ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, by simp [hsX, hsY]⟩
              rw [sentAt_of_not_mem_byz_of_le proto r₃ hsX (Nat.zero_le _),
                (ih t_s (by omega)).1 s hsZ]
              simp [hsX, hsY]
        refine ⟨fun p hpZ ↦ ?_, fun p hpY ↦ ?_⟩
        · rw [runState_succ, sim4]
          simp only [r₃, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_empty t p, (ih t (Nat.lt_succ_self t)).1 p hpZ]
          congr 1
          exact hdel_eq p
        · rw [runState_succ, sim4]
          simp only [r₃, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_empty t p, (ih t (Nat.lt_succ_self t)).2 p hpY]
          congr 1
          exact hdel_eq p
  -- Match `r₂` to `(xw, zn)` on `X ∪ Z`!
  have hr₂_match : ∀ t : ℕ,
      (∀ p ∈ X, runState proto r₂ t p = (sim4 proto F X Y t).1 p) ∧
      (∀ p ∈ Z, runState proto r₂ t p = (sim4 proto F X Y t).2.2.1 p) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;> rw [runState_zero, sim4]
      | succ t =>
        refine ⟨fun p hpX ↦ ?_, fun p hpZ ↦ ?_⟩
        · rw [runState_succ, sim4]
          simp only [r₂, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_constAt X t p]
          simp only [hpX, ↓reduceIte]
          rw [(ih t (Nat.lt_succ_self t)).1 p hpX]
          congr 1
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsX : s ∈ X
          · have hsY : s ∉ Y := Finset.disjoint_left.mp hdisjXY hsX
            rw [sentAt_of_not_mem_byz_of_le proto r₂ hsY (Nat.zero_le _),
              (ih t_s (by omega)).1 s hsX]
            simp [hsX]
          · by_cases hsY : s ∈ Y
            · rw [sentAt_of_mem_byz proto r₂ hsY]; simp [r₂, hsX, hsY, hpX]
            · have hsZ : s ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, by simp [hsX, hsY]⟩
              rw [sentAt_of_not_mem_byz_of_le proto r₂ hsY (Nat.zero_le _),
                (ih t_s (by omega)).2 s hsZ]
              simp [hsX, hsY]
        · have hpnotX : p ∉ X := Finset.disjoint_right.mp hdisjXZ hpZ
          rw [runState_succ, sim4]
          simp only [r₂, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_constAt X t p]
          simp only [hpnotX, ↓reduceIte]
          rw [(ih t (Nat.lt_succ_self t)).2 p hpZ]
          congr 1
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsX : s ∈ X
          · have hsY : s ∉ Y := Finset.disjoint_left.mp hdisjXY hsX
            rw [sentAt_of_not_mem_byz_of_le proto r₂ hsY (Nat.zero_le _),
              (ih t_s (by omega)).1 s hsX]
            simp [hsX]
          · by_cases hsY : s ∈ Y
            · rw [sentAt_of_mem_byz proto r₂ hsY]; simp [r₂, hsX, hsY, hpnotX]
            · have hsZ : s ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, by simp [hsX, hsY]⟩
              rw [sentAt_of_not_mem_byz_of_le proto r₂ hsY (Nat.zero_le _),
                (ih t_s (by omega)).2 s hsZ]
              simp [hsX, hsY]
  -- Correctness on `r₁` forces `x₀ ∈ X` to fire; hence `x₀` fires in `r₂`!
  have hr₁_card : 2 * f + 1 ≤ r₁.env.startSched.participating.ncard := by
    change 2 * f + 1 ≤ (EventSchedule.constAt (Finset.univ : Finset P) 0).participating.ncard
    rw [EventSchedule.participating_constAt, Set.ncard_coe_finset, Finset.card_univ]
    exact hlo
  have hx₀_r1 : fired proto r₁ x₀ :=
    (satisfiesCorrectness_iff _ _ _).mp (hsolve r₁ rfl rfl hZle).1 hr₁_card x₀
      (Finset.disjoint_left.mp hdisjXZ hx₀X)
  have hx₀_r2 : fired proto r₂ x₀ := by
    obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp hx₀_r1
    refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
    rw [(hr₂_match t).1 x₀ hx₀X, ← (hr₁_match t).1 x₀ hx₀X]
    exact (firedAt_iff _ _ _ _).mp ht
  -- Relay on `r₂` forces `z₀ ∈ Z` to fire in `r₂`, hence also in `r₃`!
  have hz₀_r2 : fired proto r₂ z₀ :=
    (satisfiesRelay_iff _ _).mp (hsolve r₂ rfl rfl (le_of_eq hYcard)).2.2
      ⟨x₀, Finset.disjoint_left.mp hdisjXY hx₀X, hx₀_r2⟩
      z₀ (Finset.disjoint_right.mp hdisjYZ hz₀Z)
  have hz₀_r3 : fired proto r₃ z₀ := by
    obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp hz₀_r2
    refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
    rw [(hr₃_match t).1 z₀ hz₀Z, ← (hr₂_match t).2 z₀ hz₀Z]
    exact (firedAt_iff _ _ _ _).mp ht
  -- Unforgeability on `r₃` (`START = empty`) yields immediate contradiction!
  obtain ⟨q, -, hqS⟩ := (satisfiesUnforgeability_iff _ _).mp
    (hsolve r₃ rfl rfl (le_of_eq hXcard)).2.1
    ⟨z₀, Finset.disjoint_right.mp hdisjXZ hz₀Z, hz₀_r3⟩
  simp [r₃] at hqS

end CardLeThreeMul

/-! ### Lemma `lem:infconnected` (`main.tex:582-591`) and true sharp iff characterization -/

section LemInfConnected

variable {P : Type u} {S : Type v} {Msg : Type w}

/-- 2-component simultaneous simulation `(sA, sB)` across a vertex cut `W' = B₁ ⊔ B₂`
with `START` at tick `Tstar` on `S_A` in run `A` (`byz = B₁`) and no `START` in run `B`
(`byz = B₂`). -/
private noncomputable def simCut [DecidableEq P] (proto : AsyncProtocol P S Msg)
    (F : DiscreteFragment P ℕ) (B₁ B₂ S_A : Finset P) (Tstar : ℕ) :
    ℕ → (P → S) × (P → S)
  | 0 => (proto.init, proto.init)
  | t + 1 =>
      let prev := simCut proto F B₁ B₂ S_A Tstar t
      let inboxA (p : P) : Set (P × Msg) :=
        {sm | ∃ (t_s : ℕ) (_ : t_s < t),
          (sm.1, p, t_s) ∈ F.domain ∧
          F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
          proto.send sm.1
            (if sm.1 ∈ B₁ then (simCut proto F B₁ B₂ S_A Tstar t_s).2 sm.1
             else (simCut proto F B₁ B₂ S_A Tstar t_s).1 sm.1) p = some sm.2}
      let inboxB (p : P) : Set (P × Msg) :=
        {sm | ∃ (t_s : ℕ) (_ : t_s < t),
          (sm.1, p, t_s) ∈ F.domain ∧
          F.schedule.deliver sm.1 p t_s = (t : WithTop ℕ) ∧
          proto.send sm.1
            (if sm.1 ∈ B₂ then (simCut proto F B₁ B₂ S_A Tstar t_s).1 sm.1
             else (simCut proto F B₁ B₂ S_A Tstar t_s).2 sm.1) p = some sm.2}
      (fun p ↦
        proto.step p (prev.1 p) (if p ∈ S_A then decide (t = Tstar) else false) (inboxA p),
       fun p ↦ proto.step p (prev.2 p) false (inboxB p))
termination_by t => t

/-- **Lemma `lem:infconnected` (`main.tex:582-591`)**:
If a message fragment `F` over a finite process set `P` (`1 ≤ f`, `2f + 1 ≤ |P|`) does NOT admit
a dynamic network abstraction `G^ω` for any `(2f + 1)`-strongly vertex-connected digraph `G`,
then no protocol solves Firing Rebels with Relay on all runs over `F` (`wakeTime = 0`, `#byz ≤ f`).
Proved directly via `infOftenDigraph` and vertex-cut indistinguishability (independent of the
refuted `lem:frimp`). -/
theorem exists_run_not_relay_of_not_infConnected [Fintype P]
    (f : ℕ) (hf : 1 ≤ f) (hlo : 2 * f + 1 ≤ Fintype.card P)
    (F : DiscreteFragment P ℕ)
    (hnot : ¬ ∃ G : Digraph P,
      IsStronglyVertexConnected G (2 * f + 1) ∧ IsDynamicNetworkAbstraction F (fun _ ↦ G))
    (proto : AsyncProtocol P S Msg) :
    ∃ cfg : RunConfig P Msg,
      cfg.env.messages = F ∧
      cfg.env.wakeTime = (fun _ ↦ 0) ∧
      #cfg.byz ≤ f ∧
      ¬ (SatisfiesCorrectness proto cfg f ∧
        SatisfiesUnforgeability proto cfg ∧
        SatisfiesRelay proto cfg) := by
  classical
  by_contra hall
  push Not at hall
  -- Case 1: `n ≤ 3f` (including `n = 2f + 1`): apply `n ≤ 3f` impossibility.
  by_cases hle3 : Fintype.card P ≤ 3 * f
  · exact not_solvesFiringRebelsWithRelay_of_card_le_three_mul f hf hlo hle3 F proto hall
  -- Case 2: `3f + 1 ≤ n` (in particular `2f + 1 < n`).
  have hgt : 2 * f + 1 < Fintype.card P := by omega
  have hGinf_not : ¬ IsStronglyVertexConnected (infOftenDigraph F) (2 * f + 1) :=
    fun hconn ↦ hnot ⟨infOftenDigraph F, hconn, isDynamicNetworkAbstraction_infOftenDigraph F⟩
  obtain ⟨L, R, W, x, y, hWlt, hxL, hyR, hdisjLR, hdisjLW, hdisjRW, hpart, hnoEdge⟩ :=
    exists_cut_partition_of_not_isStronglyVertexConnected hgt hGinf_not
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisjLR hxL (h ▸ hyR)
  have hxW : x ∉ W := Finset.disjoint_left.mp hdisjLW hxL
  have hyW : y ∉ W := Finset.disjoint_left.mp hdisjRW hyR
  -- Extend `W` (`#W ≤ 2f`) inside `(univ.erase x).erase y` to `W'` of size exactly `2f`.
  let U : Finset P := (Finset.univ.erase x).erase y
  have hWsubU : W ⊆ U := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hyW (h ▸ hz),
      Finset.mem_erase.mpr ⟨fun h ↦ hxW (h ▸ hz), Finset.mem_univ z⟩⟩
  have hUcard : #U = Fintype.card P - 2 := by
    have hy_in : y ∈ Finset.univ.erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    dsimp only [U]
    rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    omega
  have hdiff : 2 * f - #W ≤ #(U \ W) := by
    have := Finset.card_sdiff_add_card_eq_card hWsubU
    omega
  obtain ⟨Wadd, hWadd_sub, hWadd_card⟩ := Finset.exists_subset_card_eq hdiff
  let W' : Finset P := W ∪ Wadd
  have hW'card : #W' = 2 * f := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hWadd_sub), hWadd_card]
    omega
  have hW'subU : W' ⊆ U := Finset.union_subset hWsubU (hWadd_sub.trans Finset.sdiff_subset)
  have hxW' : x ∉ W' := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hW'subU h)).2).1 rfl
  have hyW' : y ∉ W' := fun h ↦ (Finset.mem_erase.mp (hW'subU h)).1 rfl
  -- Split `W'` into disjoint `B₁, B₂` of size `f` each.
  obtain ⟨B₁, hB₁sub, hB₁card⟩ := Finset.exists_subset_card_eq (by omega : f ≤ #W')
  let B₂ : Finset P := W' \ B₁
  have hB₂card : #B₂ = f := by
    have := Finset.card_sdiff_add_card_eq_card hB₁sub; dsimp only [B₂]; omega
  have hdisjB₁₂ : Disjoint B₁ B₂ := Finset.disjoint_sdiff
  have hW'_eq : B₁ ∪ B₂ = W' := Finset.union_sdiff_of_subset hB₁sub
  let L' : Finset P := L \ W'
  let R' : Finset P := R \ W'
  have hxL' : x ∈ L' := Finset.mem_sdiff.mpr ⟨hxL, hxW'⟩
  have hyR' : y ∈ R' := Finset.mem_sdiff.mpr ⟨hyR, hyW'⟩
  -- Cutoff `Tstar`: no arc from `L'` to `R'` is delivered when sent at tick `≥ Tstar`.
  obtain ⟨Tstar, hTstar⟩ := exists_cutoff_infOftenDigraph F
  have hnoDeliv : ∀ u ∈ L', ∀ v ∈ R', ∀ t ≥ Tstar,
      (u, v, t) ∈ F.domain → ¬ (F.schedule.deliver u v t < ⊤) := by
    intro u huL' v hvR' t ht hdom hfin
    have huL : u ∈ L := (Finset.mem_sdiff.mp huL').1
    have hvR : v ∈ R := (Finset.mem_sdiff.mp hvR').1
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisjLR huL (h ▸ hvR)
    exact hnoEdge u huL v hvR (hTstar u v t huv ht hdom hfin)
  let S_A : Finset P := insert x W'
  have hS_A_card : #S_A = 2 * f + 1 := by
    rw [Finset.card_insert_of_notMem hxW', hW'card]
  -- Define runs `r_A` (`constAt S_A Tstar`, `byz = B₁`) and `r_B` (`empty`, `byz = B₂`).
  let r_A : RunConfig P Msg :=
    ⟨⟨F, EventSchedule.constAt S_A Tstar, fun _ ↦ 0⟩, B₁,
      fun s q t ↦ proto.send s ((simCut proto F B₁ B₂ S_A Tstar t).2 s) q⟩
  let r_B : RunConfig P Msg :=
    ⟨⟨F, EventSchedule.empty, fun _ ↦ 0⟩, B₂,
      fun s q t ↦ proto.send s ((simCut proto F B₁ B₂ S_A Tstar t).1 s) q⟩
  have hwit_SA : ∀ (t : ℕ) (p : P),
      (⟨F, EventSchedule.constAt S_A Tstar, fun _ ↦ 0⟩ : CommEnv P).witnessStartAt t p =
        if p ∈ S_A then decide (t = Tstar) else false := by
    intro t p
    by_cases hp : p ∈ S_A
    · simp only [hp, ↓reduceIte]
      by_cases ht : t = Tstar
      · subst ht
        simp only [decide_true]
        exact (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨t, by simp [hp]⟩
      · simp only [decide_eq_false ht]
        exact Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
          simp only [EventSchedule.timing_constAt, hp, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at htim
          exact ht htim.2.symm
    · simp only [hp, ↓reduceIte]
      exact Bool.eq_false_iff.mpr fun h ↦ by
        obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
        simp [hp] at htim
  have hwit_emp : ∀ (t : ℕ) (p : P),
      (⟨F, EventSchedule.empty, fun _ ↦ 0⟩ : CommEnv P).witnessStartAt t p = false := by
    intro t p
    exact Bool.eq_false_iff.mpr fun h ↦ by
      obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp h
      simp at htim
  -- Match `r_A` to `simCut.1` on `P \ B₁` and `r_B` to `simCut.2` on `P \ B₂`.
  have hmatch : ∀ t : ℕ,
      (∀ p, p ∉ B₁ → runState proto r_A t p = (simCut proto F B₁ B₂ S_A Tstar t).1 p) ∧
      (∀ p, p ∉ B₂ → runState proto r_B t p = (simCut proto F B₁ B₂ S_A Tstar t).2 p) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero =>
        refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;> rw [runState_zero, simCut]
      | succ t =>
        refine ⟨fun p hpB₁ ↦ ?_, fun p hpB₂ ↦ ?_⟩
        · rw [runState_succ, simCut]
          simp only [r_A, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_SA t p, (ih t (Nat.lt_succ_self t)).1 p hpB₁]
          congr 1
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsB₁ : s ∈ B₁
          · rw [sentAt_of_mem_byz proto r_A hsB₁]; simp [r_A, hsB₁]
          · rw [sentAt_of_not_mem_byz_of_le proto r_A hsB₁ (Nat.zero_le _),
              (ih t_s (by omega)).1 s hsB₁]
            simp [hsB₁]
        · rw [runState_succ, simCut]
          simp only [r_B, Nat.not_lt_zero, ↓reduceIte]
          rw [hwit_emp t p, (ih t (Nat.lt_succ_self t)).2 p hpB₂]
          congr 1
          ext ⟨s, m⟩
          rw [mem_deliveredAt_iff]
          simp only [Set.mem_ofPred_eq, exists_prop]
          refine exists_congr fun t_s ↦ and_congr_right fun hts ↦ and_congr Iff.rfl <|
            and_congr Iff.rfl ?_
          by_cases hsB₂ : s ∈ B₂
          · rw [sentAt_of_mem_byz proto r_B hsB₂]; simp [r_B, hsB₂]
          · rw [sentAt_of_not_mem_byz_of_le proto r_B hsB₂ (Nat.zero_le _),
              (ih t_s (by omega)).2 s hsB₂]
            simp [hsB₂]
  -- Before `Tstar`, no process sees `START`, so `simCut.1 t p = simCut.2 t p` for `t ≤ Tstar`!
  have hsim_early : ∀ t ≤ Tstar, ∀ p : P,
      (simCut proto F B₁ B₂ S_A Tstar t).1 p = (simCut proto F B₁ B₂ S_A Tstar t).2 p := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht p
      cases t with
      | zero => simp [simCut]
      | succ t =>
        rw [simCut]
        have hne : t ≠ Tstar := by omega
        have hst : (if p ∈ S_A then decide (t = Tstar) else false) = false := by
          simp [hne]
        dsimp only
        rw [hst, ih t (Nat.lt_succ_self t) (by omega) p]
        congr 1
        ext ⟨s, m⟩
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun t_s ↦ exists_congr fun hts ↦ and_congr Iff.rfl <|
          and_congr Iff.rfl ?_
        have heq := ih t_s (by omega) (by omega) s
        by_cases hs1 : s ∈ B₁ <;> by_cases hs2 : s ∈ B₂ <;> simp [hs1, hs2, heq]
  -- On `R'`, `simCut.1 t p = simCut.2 t p` at ALL ticks `t : ℕ`!
  have hsim_R' : ∀ t : ℕ, ∀ p ∈ R',
      (simCut proto F B₁ B₂ S_A Tstar t).1 p = (simCut proto F B₁ B₂ S_A Tstar t).2 p := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro p hpR'
      cases t with
      | zero => simp [simCut]
      | succ t =>
        have hpW' : p ∉ W' := (Finset.mem_sdiff.mp hpR').2
        have hpx : p ≠ x := fun h ↦ Finset.disjoint_left.mp hdisjLR hxL
          (h ▸ (Finset.mem_sdiff.mp hpR').1)
        have hpSA : p ∉ S_A := by simp [S_A, hpx, hpW']
        rw [simCut]
        dsimp only
        simp only [hpSA, ↓reduceIte]
        rw [ih t (Nat.lt_succ_self t) p hpR']
        congr 1
        ext ⟨s, m⟩
        simp only [Set.mem_ofPred_eq]
        refine exists_congr fun t_s ↦ exists_congr fun hts ↦ ?_
        by_cases hsB₁ : s ∈ B₁
        · have hsB₂ : s ∉ B₂ := Finset.disjoint_left.mp hdisjB₁₂ hsB₁
          simp [hsB₁, hsB₂]
        · by_cases hsB₂ : s ∈ B₂
          · simp [hsB₁, hsB₂]
          · have hsW' : s ∉ W' := fun h ↦ by
              rw [← hW'_eq, Finset.mem_union] at h
              exact h.elim hsB₁ hsB₂
            have hsW : s ∉ W := fun h ↦ hsW' (Finset.mem_union_left Wadd h)
            have hsLR : s ∈ L ∨ s ∈ R := by
              rcases hpart s with hsL | hsR | hsW'
              · exact Or.inl hsL
              · exact Or.inr hsR
              · exact absurd hsW' hsW
            rcases hsLR with hsL | hsR
            · have hsL' : s ∈ L' := Finset.mem_sdiff.mpr ⟨hsL, hsW'⟩
              -- For `s ∈ L'` and `p ∈ R'`, any delivered message MUST have `t_s ≤ Tstar`!
              by_cases hts_lt : t_s ≤ Tstar
              · simp [hsB₁, hsB₂, hsim_early t_s hts_lt s]
              · constructor <;> rintro ⟨hdom, hdel, _⟩ <;>
                  exact absurd (hdel.symm ▸ WithTop.coe_lt_top t)
                    (hnoDeliv s hsL' p hpR' t_s (by omega) hdom)
            · have hsR' : s ∈ R' := Finset.mem_sdiff.mpr ⟨hsR, hsW'⟩
              simp [hsB₁, hsB₂, ih t_s (by omega) s hsR']
  have hy_rA : fired proto r_A y := by
    have hpartA : r_A.env.startSched.participating = (S_A : Set P) :=
      EventSchedule.participating_constAt S_A Tstar
    have hcardA : 2 * f + 1 ≤ r_A.env.startSched.participating.ncard := by
      rw [hpartA, Set.ncard_coe_finset, hS_A_card]
    exact (satisfiesCorrectness_iff _ _ _).mp
      (hall r_A rfl rfl (le_of_eq hB₁card)).1 hcardA y
      (fun h ↦ hyW' (hW'_eq ▸ Finset.mem_union_left B₂ h))
  have hy_rB : fired proto r_B y := by
    obtain ⟨t, ht⟩ := (fired_iff _ _ _).mp hy_rA
    refine (fired_iff _ _ _).mpr ⟨t, (firedAt_iff _ _ _ _).mpr ?_⟩
    have hyB₁ : y ∉ B₁ := fun h ↦ hyW' (hW'_eq ▸ Finset.mem_union_left B₂ h)
    have hyB₂ : y ∉ B₂ := fun h ↦ hyW' (hW'_eq ▸ Finset.mem_union_right B₁ h)
    rw [(hmatch t).2 y hyB₂, ← hsim_R' t y hyR', ← (hmatch t).1 y hyB₁]
    exact (firedAt_iff _ _ _ _).mp ht
  obtain ⟨q, -, hqS⟩ := (satisfiesUnforgeability_iff _ _).mp
    (hall r_B rfl rfl (le_of_eq hB₂card)).2.1
    ⟨y, fun h ↦ hyW' (hW'_eq ▸ Finset.mem_union_right B₁ h), hy_rB⟩
  simp [r_B] at hqS

/-- **True sharp biconditional characterization of Firing Rebels with Relay**:
On a schedule-determined uniform Byzantine system `sys` (`1 ≤ f`, `2f + 1 ≤ |P|`,
`envs = {e | e.messages ∈ Frags ∧ e.wakeTime = 0}` with `Frags.Nonempty`), Firing Rebels with
Relay is solvable **iff** `3f + 1 ≤ |P|` and every admissible message fragment `F ∈ Frags` admits
a dynamic network abstraction `G^ω` for some `(2f + 1)`-strongly vertex-connected digraph `G`
(requiring **no** `(2f + 1)`-co-roots!). -/
theorem firingRebelsWithRelay_solvable_iff [Fintype P]
    (sys : UniformByzantineSystem P) (hf : 1 ≤ sys.f) (hlo : 2 * sys.f + 1 ≤ Fintype.card P)
    (Frags : Set (DiscreteFragment P ℕ)) (hFne : Frags.Nonempty)
    (hsys : sys.envs = {e | e.messages ∈ Frags ∧ e.wakeTime = fun _ ↦ 0}) :
    IsFiringRebelsWithRelaySolvable sys ↔
      3 * sys.f + 1 ≤ Fintype.card P ∧
      ∀ F ∈ Frags, ∃ G : Digraph P,
        IsStronglyVertexConnected G (2 * sys.f + 1) ∧
        IsDynamicNetworkAbstraction F (fun _ ↦ G) := by
  constructor
  · intro hsolv
    obtain ⟨S, Msg, proto, hproto⟩ := (isFiringRebelsWithRelaySolvable_iff _).mp hsolv
    have hproto' := (solvesFiringRebelsWithRelay_iff _ _).mp hproto
    refine ⟨?_, fun F hF ↦ ?_⟩
    · by_contra hle
      obtain ⟨F₀, hF₀⟩ := hFne
      exact not_solvesFiringRebelsWithRelay_of_card_le_three_mul sys.f hf hlo (by omega) F₀ proto
        fun cfg hF hw hbyz ↦ hproto' cfg (hsys ▸ ⟨hF ▸ hF₀, hw⟩) hbyz
    · by_contra hnot
      obtain ⟨cfg, hFc, hwc, hbyzc, hfail⟩ :=
        exists_run_not_relay_of_not_infConnected sys.f hf hlo F hnot proto
      exact hfail (hproto' cfg (hsys ▸ ⟨hFc ▸ hF, hwc⟩) hbyzc)
  · rintro ⟨h3f, hconn⟩
    refine (isFiringRebelsWithRelaySolvable_iff _).mpr
      ⟨MengerFRRState P, MengerFRRMsg P, mengerFRR sys.f, ?_⟩
    refine mengerFRR_solvesFiringRebelsWithRelay sys h3f (fun env henv ↦ ?_) (fun env henv ↦ ?_)
    · rw [hsys] at henv
      rw [CommEnv.isAwakeBeforeComm_iff]
      simp [henv.2]
    · rw [hsys] at henv
      exact hconn env.messages henv.1

end LemInfConnected

end Papers.arxiv_2310_12615

end
