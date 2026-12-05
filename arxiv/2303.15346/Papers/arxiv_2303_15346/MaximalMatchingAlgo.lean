module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.MaximalMatchingDefs
import Mathlib.Data.Finset.Card

/-!
# Deterministic Correctness and Per-Iteration Analysis of Algorithm `alg:bcongestMM`

This module proves the per-iteration invariant, deterministic correctness (**Lemma `lem:maxmatch`**,
`main.tex:584`), local-minimum edge removal (`main.tex:613`), and prefix weight-congruence of
Algorithm `alg:bcongestMM` (`bcongestMMProtocol`) from Section 6 of Peter Davies, *"Optimal
Message-Passing with Noisy Beeps"* (`arXiv:2303.15346`).

## Main results

* `bcongestMM_iter_step`: one complete 4-subround iteration preserves `MMIterInv`, shrinks the
  active vertex set monotonically, and removes every active edge adjacent to any strict local
  minimum of the iteration's sampled edge weights.
* `bcongestMM_iter_inv`: by induction over `k ≤ mmNumIters n`, `MMIterInv` holds at every
  iteration boundary `1 + 4 * k`.
* `lem_maxmatch`: **Lemma `lem:maxmatch`** (`main.tex:584`) — if Algorithm `alg:bcongestMM`
  terminates (every node ceases participation), it outputs a valid maximal matching
  (deterministically for every randomness table, even with weight ties).
* `isMaximalMatchingOutput_of_activeEdgeFinset_empty`: empty final `activeEdgeFinset` implies
  termination and hence a valid maximal matching output.
* `bcongestMM_iter_congr`: public execution state (`active`, `matched`, `nbrs`) after `k`
  iterations depends only on edge weights assigned to edges of `G` in iterations `0, ..., k - 1`.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset

section MMIterationAnalysis

/-- One complete 4-subround iteration (`k → k + 1`) of Algorithm `alg:bcongestMM`:
1. Preserves `MMIterInv`;
2. Is monotonic (`active` only turns from `true` to `false`, so `activeEdgeFinset` shrinks);
3. Removes every active edge adjacent to any strict local minimum of iteration `k`'s edge
   weights. -/
theorem bcongestMM_iter_step {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (k : ℕ) (hk : k < mmNumIters (Fintype.card V))
    (hinv : MMIterInv G nodeID r
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r (1 + 4 * k)
        (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega))) :
    let P := bcongestMMProtocol V
    let hk0 : 1 + 4 * k ≤ P.rounds := by
      change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk4 : 1 + 4 * (k + 1) ≤ P.rounds := by
      change 1 + 4 * (k + 1) ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let st₀ := execBroadcastCongestState G P nodeID r (1 + 4 * k) hk0
    let st₄ := execBroadcastCongestState G P nodeID r (1 + 4 * (k + 1)) hk4
    MMIterInv G nodeID r st₄ ∧
    (∀ v : V, (st₄ v).active = true → (st₀ v).active = true) ∧
    (∀ e ∈ activeEdgeFinset G st₀,
      IsLocalMin (activeEdgeFinset G st₀) (edgeWeightOfRand nodeID r ⟨k, hk⟩) e →
      ∀ e' ∈ activeEdgeFinset G st₀, edgeAdj e e' → e' ∉ activeEdgeFinset G st₄) := by
  classical
  let n := Fintype.card V
  let P := bcongestMMProtocol V
  let hk0 : 1 + 4 * k ≤ P.rounds := by
    change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
  let hk1 : 1 + 4 * k + 1 ≤ P.rounds := by
    change 1 + 4 * k + 1 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
  let hk2 : 1 + 4 * k + 2 ≤ P.rounds := by
    change 1 + 4 * k + 2 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
  let hk3 : 1 + 4 * k + 3 ≤ P.rounds := by
    change 1 + 4 * k + 3 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
  let hk4 : 1 + 4 * (k + 1) ≤ P.rounds := by
    change 1 + 4 * (k + 1) ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
  let st₀ := execBroadcastCongestState G P nodeID r (1 + 4 * k) hk0
  let st₁ := execBroadcastCongestState G P nodeID r (1 + 4 * k + 1) hk1
  let st₂ := execBroadcastCongestState G P nodeID r (1 + 4 * k + 2) hk2
  let st₃ := execBroadcastCongestState G P nodeID r (1 + 4 * k + 3) hk3
  let st₄ := execBroadcastCongestState G P nodeID r (1 + 4 * (k + 1)) hk4
  have hinv₀ : MMIterInv G nodeID r st₀ := hinv
  let i : Fin (mmNumIters (Fintype.card V)) := ⟨k, hk⟩
  -- Helper characterization of `mmHigherNbrs (st₀ v)`.
  have hH_mem : ∀ (v : V), (st₀ v).active = true → ∀ idU : Fin (n ^ 4),
      idU ∈ mmHigherNbrs (st₀ v) ↔
        ∃ u : V, G.Adj v u ∧ (st₀ u).active = true ∧ nodeID u = idU ∧ nodeID u < nodeID v := by
    intro v hv idU
    simp only [mem_mmHigherNbrs, hinv₀.nbrs_eq v hv, hinv₀.myID_eq v,
      Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨u, ⟨hadj, hu⟩, rfl⟩, hlt⟩
      exact ⟨u, hadj, hu, rfl, hlt⟩
    · rintro ⟨u, hadj, hu, rfl, hlt⟩
      exact ⟨⟨u, ⟨hadj, hu⟩, rfl⟩, hlt⟩
  -- Subround 0: Broadcasts and transitions.
  have hbc0 : ∀ v : V, P.broadcast v ⟨1 + 4 * k, hk1⟩ (st₀ v) =
      if (st₀ v).active then
        match mmUniqueMinHigher (st₀ v) i with
        | some (loID, w) => packMMMsg (n := n) (.propose (nodeID v) loID w)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
    intro v
    change mmBroadcast v ⟨1 + 4 * k, hk1⟩ (st₀ v) = _
    rw [mmBroadcast_sub0 v hk hk1 (st₀ v), hinv₀.myID_eq v]
    cases (st₀ v).active
    · rfl
    · cases mmUniqueMinHigher (st₀ v) i <;> rfl
  let rec₀ (v : V) := (G.neighborFinset v).val.map fun u ↦ P.broadcast u ⟨1 + 4 * k, hk1⟩ (st₀ u)
  have hst1_eq : ∀ v : V, st₁ v =
      if (st₀ v).active then
        let prop := mmUniqueMinHigher (st₀ v) i
        let rep : Option (Fin (n ^ 4)) :=
          match mmBestIncomingPropose (n := n) (nodeID v) (rec₀ v) with
          | some (hiID, w) =>
            match prop with
            | some (_, wSelf) => if w < wSelf then some hiID else none
            | none => some hiID
          | none => none
        { st₀ v with proposed := prop, replied := rep, confirmToSend := none, pendingRemove := ∅ }
      else st₀ v := by
    intro v
    change execBroadcastCongestState G P nodeID r (1 + 4 * k + 1) hk1 v = _
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    change mmTransition v ⟨1 + 4 * k, hk1⟩ (st₀ v) (rec₀ v) = _
    rw [mmTransition_sub0 v hk hk1 (st₀ v) (rec₀ v)]
    cases hact : (st₀ v).active
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [hact, ↓reduceIte, hinv₀.myID_eq v]
      congr 1
      cases mmBestIncomingPropose (n := n) (nodeID v) (rec₀ v) with
      | none => rfl
      | some p =>
        cases mmUniqueMinHigher (st₀ v) i with
        | none => rfl
        | some q => dsimp only
  have hst1_pres : ∀ v : V, (st₁ v).myID = nodeID v ∧ (st₁ v).rand = r v ∧
      (st₁ v).active = (st₀ v).active ∧ (st₁ v).matched = (st₀ v).matched ∧
      (st₁ v).nbrs = (st₀ v).nbrs := by
    intro v
    rw [hst1_eq v]
    cases hact : (st₀ v).active <;> simp [hinv₀.myID_eq v, hinv₀.rand_eq v, hact]
  have hrec0_propose : ∀ (v : V) (hiID loID : Fin (n ^ 4)) (w : Fin (n ^ 9)),
      packMMMsg (n := n) (.propose hiID loID w) ∈ rec₀ v ↔
        ∃ u : V, G.Adj v u ∧ (st₀ u).active = true ∧ nodeID u = hiID ∧
          mmUniqueMinHigher (st₀ u) i = some (loID, w) := by
    intro v hiID loID w
    simp only [rec₀, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, hbc0]
    constructor
    · rintro ⟨u, hadj, heq⟩
      cases hact : (st₀ u).active with
      | false =>
        simp only [hact, Bool.false_eq_true, ↓reduceIte] at heq
        exact absurd (packMMMsg_injective hn heq) (by simp)
      | true =>
        simp only [hact, ↓reduceIte] at heq
        cases hmin : mmUniqueMinHigher (st₀ u) i with
        | none =>
          simp only [hmin] at heq
          exact absurd (packMMMsg_injective hn heq) (by simp)
        | some p =>
          simp only [hmin] at heq
          have hmsg := packMMMsg_injective hn heq
          rcases p with ⟨l', w'⟩
          obtain ⟨h1, h2, h3⟩ := MMMessage.propose.inj hmsg
          subst h1 h2 h3
          exact ⟨u, hadj, hact, rfl, hmin⟩
    · rintro ⟨u, hadj, hact, rfl, hmin⟩
      exact ⟨u, hadj, by simp [hact, hmin]⟩
  -- Subround 1: Broadcasts and transitions.
  have hbc1 : ∀ v : V, P.broadcast v ⟨1 + 4 * k + 1, hk2⟩ (st₁ v) =
      if (st₀ v).active then
        match (st₁ v).replied with
        | some hiID => packMMMsg (n := n) (.reply hiID (nodeID v))
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
    intro v
    change mmBroadcast v ⟨1 + 4 * k + 1, hk2⟩ (st₁ v) = _
    rw [mmBroadcast_sub1 v hk hk2 (st₁ v), (hst1_pres v).1, (hst1_pres v).2.2.1]
    cases (st₀ v).active
    · rfl
    · cases (st₁ v).replied <;> rfl
  let rec₁ (v : V) :=
    (G.neighborFinset v).val.map fun u ↦ P.broadcast u ⟨1 + 4 * k + 1, hk2⟩ (st₁ u)
  have hst2_eq : ∀ v : V, st₂ v =
      if (st₀ v).active then
        let confLo : Option (Fin (n ^ 4)) :=
          if (st₁ v).replied.isNone then
            match (st₁ v).proposed with
            | some (loID, _) =>
              if packMMMsg (n := n) (.reply (nodeID v) loID) ∈ rec₁ v then some loID else none
            | none => none
          else none
        { st₁ v with confirmToSend := confLo }
      else st₁ v := by
    intro v
    change execBroadcastCongestState G P nodeID r (1 + 4 * k + 2) hk2 v = _
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    change mmTransition v ⟨1 + 4 * k + 1, hk2⟩ (st₁ v) (rec₁ v) = _
    rw [mmTransition_sub1 v hk hk2 (st₁ v) (rec₁ v)]
    cases hact : (st₀ v).active
    · simp only [hact, (hst1_pres v).2.2.1, Bool.false_eq_true, ↓reduceIte]
    · simp only [hact, (hst1_pres v).1, (hst1_pres v).2.2.1, ↓reduceIte]
      congr 1
      cases (st₁ v).replied.isNone
      · rfl
      · simp only [↓reduceIte]
        cases (st₁ v).proposed with
        | none => rfl
        | some p => dsimp only
  have hst2_pres : ∀ v : V, (st₂ v).myID = nodeID v ∧ (st₂ v).rand = r v ∧
      (st₂ v).active = (st₀ v).active ∧ (st₂ v).matched = (st₀ v).matched ∧
      (st₂ v).nbrs = (st₀ v).nbrs ∧ (st₂ v).proposed = (st₁ v).proposed ∧
      (st₂ v).replied = (st₁ v).replied := by
    intro v
    rw [hst2_eq v]
    cases hact : (st₀ v).active <;>
      simp [hact, (hst1_pres v).1, (hst1_pres v).2.1, (hst1_pres v).2.2.1,
        (hst1_pres v).2.2.2.1, (hst1_pres v).2.2.2.2]
  have hrec1_reply : ∀ (u : V) (hiID loID : Fin (n ^ 4)),
      packMMMsg (n := n) (.reply hiID loID) ∈ rec₁ u ↔
        ∃ v : V, G.Adj u v ∧ (st₀ v).active = true ∧ nodeID v = loID ∧
          (st₁ v).replied = some hiID := by
    intro u hiID loID
    simp only [rec₁, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, hbc1]
    constructor
    · rintro ⟨v, hadj, heq⟩
      cases hact : (st₀ v).active with
      | false =>
        simp only [hact, Bool.false_eq_true, ↓reduceIte] at heq
        exact absurd (packMMMsg_injective hn heq) (by simp)
      | true =>
        simp only [hact, ↓reduceIte] at heq
        cases hrep : (st₁ v).replied with
        | none =>
          simp only [hrep] at heq
          exact absurd (packMMMsg_injective hn heq) (by simp)
        | some h' =>
          simp only [hrep] at heq
          obtain ⟨h1, h2⟩ := MMMessage.reply.inj (packMMMsg_injective hn heq)
          subst h1 h2
          exact ⟨v, hadj, hact, rfl, hrep⟩
    · rintro ⟨v, hadj, hact, rfl, hrep⟩
      exact ⟨v, hadj, by simp [hact, hrep]⟩
  -- Winning edges confirmed in this iteration.
  let matchedPair (u v : V) : Prop :=
    (st₀ u).active = true ∧ (st₀ v).active = true ∧ G.Adj u v ∧
      (st₂ u).confirmToSend = some (nodeID v)
  have hconf2_iff : ∀ (u : V) (loID : Fin (n ^ 4)),
      (st₀ u).active = true →
      ((st₂ u).confirmToSend = some loID ↔
        ∃ v : V, matchedPair u v ∧ nodeID v = loID) := by
    intro u loID hu
    constructor
    · intro hc
      have hc' := hc
      rw [hst2_eq u] at hc'
      simp only [hu, ↓reduceIte] at hc'
      cases hrep : (st₁ u).replied with
      | some _ => simp [hrep] at hc'
      | none =>
        simp only [hrep, Option.isNone_none, ↓reduceIte] at hc'
        cases hprop : (st₁ u).proposed with
        | none => simp [hprop] at hc'
        | some p =>
          rcases p with ⟨l', w'⟩
          simp only [hprop] at hc'
          by_cases hmem : packMMMsg (n := n) (.reply (nodeID u) l') ∈ rec₁ u
          · simp only [hmem, ↓reduceIte, Option.some.injEq] at hc'
            subst hc'
            obtain ⟨v, hadj, hv, hvid, _⟩ := (hrec1_reply u (nodeID u) l').mp hmem
            exact ⟨v, ⟨hu, hv, hadj, by rw [hvid]; exact hc⟩, hvid⟩
          · simp [hmem] at hc'
    · rintro ⟨v, hmp, rfl⟩
      exact hmp.2.2.2
  have hmp_props : ∀ {u v : V}, matchedPair u v →
      (st₁ u).replied = none ∧
      (∃ w, (st₁ u).proposed = some (nodeID v, w)) ∧
      (st₁ v).replied = some (nodeID u) := by
    intro u v hmp
    rcases hmp with ⟨hu, _, _, hc⟩
    rw [hst2_eq u] at hc
    simp only [hu, ↓reduceIte] at hc
    cases hrep : (st₁ u).replied with
    | some _ => simp [hrep] at hc
    | none =>
      simp only [hrep, Option.isNone_none, ↓reduceIte] at hc
      cases hprop : (st₁ u).proposed with
      | none => simp [hprop] at hc
      | some p =>
        rcases p with ⟨l', w'⟩
        simp only [hprop] at hc
        by_cases hmem : packMMMsg (n := n) (.reply (nodeID u) l') ∈ rec₁ u
        · simp only [hmem, ↓reduceIte, Option.some.injEq] at hc
          rw [hc] at hmem hprop
          obtain ⟨v', _, _, hvid, hv'rep⟩ := (hrec1_reply u (nodeID u) (nodeID v)).mp hmem
          have hv'eq : v' = v := hinj hvid
          subst v'
          exact ⟨rfl, ⟨w', by rw [hc]⟩, hv'rep⟩
        · simp [hmem] at hc
  -- Four exclusion properties (`main.tex:593-598`).
  have hmp_disjoint_roles : ∀ {x y z : V}, matchedPair x y → ¬ matchedPair z x := by
    intro x y z h1 h2
    have hnone := (hmp_props h1).1
    have hsome := (hmp_props h2).2.2
    rw [hnone] at hsome
    exact absurd hsome (by simp)
  -- Subround 2: Broadcasts and transitions.
  have hbc2 : ∀ u : V, P.broadcast u ⟨1 + 4 * k + 2, hk3⟩ (st₂ u) =
      if (st₀ u).active then
        match (st₂ u).confirmToSend with
        | some loID => packMMMsg (n := n) (.confirm (nodeID u) loID)
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
    intro u
    change mmBroadcast u ⟨1 + 4 * k + 2, hk3⟩ (st₂ u) = _
    rw [mmBroadcast_sub2 u hk hk3 (st₂ u), (hst2_pres u).1, (hst2_pres u).2.2.1]
    cases (st₀ u).active
    · rfl
    · cases (st₂ u).confirmToSend <;> rfl
  let rec₂ (w : V) :=
    (G.neighborFinset w).val.map fun u ↦ P.broadcast u ⟨1 + 4 * k + 2, hk3⟩ (st₂ u)
  have hrec2_confirm : ∀ (w : V) (a b : Fin (n ^ 4)),
      packMMMsg (n := n) (.confirm a b) ∈ rec₂ w ↔
        ∃ u v : V, G.Adj w u ∧ matchedPair u v ∧ nodeID u = a ∧ nodeID v = b := by
    intro w a b
    simp only [rec₂, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, hbc2]
    constructor
    · rintro ⟨u, hadj, heq⟩
      cases hact : (st₀ u).active with
      | false =>
        simp only [hact, Bool.false_eq_true, ↓reduceIte] at heq
        exact absurd (packMMMsg_injective hn heq) (by simp)
      | true =>
        simp only [hact, ↓reduceIte] at heq
        cases hc : (st₂ u).confirmToSend with
        | none =>
          simp only [hc] at heq
          exact absurd (packMMMsg_injective hn heq) (by simp)
        | some loID =>
          simp only [hc] at heq
          obtain ⟨h1, h2⟩ := MMMessage.confirm.inj (packMMMsg_injective hn heq)
          subst h1 h2
          obtain ⟨v, hmp, hvid⟩ := (hconf2_iff u loID hact).mp hc
          exact ⟨u, v, hadj, hmp, rfl, hvid⟩
    · rintro ⟨u, v, hadj, hmp, rfl, rfl⟩
      exact ⟨u, hadj, by simp [hmp.1, hmp.2.2.2]⟩
  have hst3_eq : ∀ w : V, st₃ w =
      if (st₀ w).active then
        match (st₂ w).confirmToSend with
        | some loID =>
          { st₂ w with
            matched := some loID, active := false,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
        | none =>
          let confHi : Option (Fin (n ^ 4)) :=
            match (st₁ w).replied with
            | some hiID =>
              if packMMMsg (n := n) (.confirm hiID (nodeID w)) ∈ rec₂ w then some hiID else none
            | none => none
          let rem2 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ nodeID w ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ nodeID w ∧ b ≠ nodeID w ∧
                    packMMMsg (n := n) (.confirm a b) ∈ rec₂ w
          { st₂ w with confirmToSend := confHi, pendingRemove := rem2 }
      else st₂ w := by
    intro w
    change execBroadcastCongestState G P nodeID r (1 + 4 * k + 3) hk3 w = _
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    change mmTransition w ⟨1 + 4 * k + 2, hk3⟩ (st₂ w) (rec₂ w) = _
    rw [mmTransition_sub2 w hk hk3 (st₂ w) (rec₂ w)]
    cases hact : (st₀ w).active
    · simp only [hact, (hst2_pres w).2.2.1, Bool.false_eq_true, ↓reduceIte]
    · simp only [hact, (hst2_pres w).1, (hst2_pres w).2.2.1, (hst2_pres w).2.2.2.2.2.2, ↓reduceIte]
      cases (st₂ w).confirmToSend with
      | some _ => rfl
      | none =>
        dsimp only
        congr 1
        cases (st₁ w).replied with
        | none => rfl
        | some _ => dsimp only
  have hst3_proposer : ∀ {u v : V}, matchedPair u v →
      (st₃ u).active = false ∧ (st₃ u).matched = some (nodeID v) ∧
      (st₃ u).myID = nodeID u ∧ (st₃ u).rand = r u := by
    intro u v hmp
    rw [hst3_eq u]
    simp [hmp.1, hmp.2.2.2, (hst2_pres u).1, (hst2_pres u).2.1]
  have hst3_nonproposer : ∀ {w : V}, (st₀ w).active = true → (¬ ∃ v, matchedPair w v) →
      (st₃ w).active = true ∧ (st₃ w).matched = (st₀ w).matched ∧
      (st₃ w).nbrs = (st₀ w).nbrs ∧ (st₃ w).myID = nodeID w ∧ (st₃ w).rand = r w ∧
      (∀ hiID, (st₃ w).confirmToSend = some hiID ↔ ∃ u, matchedPair u w ∧ nodeID u = hiID) ∧
      (∀ idX, idX ∈ (st₃ w).pendingRemove ↔
        idX ≠ nodeID w ∧ ∃ u v : V, G.Adj w u ∧ matchedPair u v ∧
          (idX = nodeID u ∨ idX = nodeID v) ∧ u ≠ w ∧ v ≠ w) := by
    intro w hw hnp
    have hconf_none : (st₂ w).confirmToSend = none := by
      cases hc : (st₂ w).confirmToSend with
      | none => rfl
      | some loID =>
        obtain ⟨v, hmp, _⟩ := (hconf2_iff w loID hw).mp hc
        exact absurd ⟨v, hmp⟩ hnp
    rw [hst3_eq w]
    simp only [hw, ↓reduceIte, hconf_none, (hst2_pres w).1, (hst2_pres w).2.1,
      (hst2_pres w).2.2.1, (hst2_pres w).2.2.2.1, (hst2_pres w).2.2.2.2.1]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
    · intro hiID
      constructor
      · intro h
        cases hrep : (st₁ w).replied with
        | none => simp [hrep] at h
        | some h' =>
          simp only [hrep] at h
          by_cases hmem : packMMMsg (n := n) (.confirm h' (nodeID w)) ∈ rec₂ w
          · simp only [hmem, ↓reduceIte, Option.some.injEq] at h
            subst h
            obtain ⟨u, v, _, hmp, huid, hvid⟩ := (hrec2_confirm w h' (nodeID w)).mp hmem
            have hvw : v = w := hinj hvid
            subst hvw
            exact ⟨u, hmp, huid⟩
          · simp [hmem] at h
      · rintro ⟨u, hmp, rfl⟩
        have hrep : (st₁ w).replied = some (nodeID u) := (hmp_props hmp).2.2
        have hmem : packMMMsg (n := n) (.confirm (nodeID u) (nodeID w)) ∈ rec₂ w :=
          (hrec2_confirm w (nodeID u) (nodeID w)).mpr ⟨u, w, hmp.2.2.1.symm, hmp, rfl, rfl⟩
        simp [hrep, hmem]
    · intro idX
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrec2_confirm]
      constructor
      · rintro ⟨hne, a, b, hor, ha, hb, u, v, hadj, hmp, rfl, rfl⟩
        exact ⟨hne, u, v, hadj, hmp, hor, fun h ↦ ha (congrArg nodeID h),
          fun h ↦ hb (congrArg nodeID h)⟩
      · rintro ⟨hne, u, v, hadj, hmp, hor, huw, hvw⟩
        exact ⟨hne, nodeID u, nodeID v, hor, fun h ↦ huw (hinj h), fun h ↦ hvw (hinj h),
          u, v, hadj, hmp, rfl, rfl⟩
  -- Subround 3: Broadcasts and transitions.
  have hst3_myID : ∀ v : V, (st₃ v).myID = nodeID v := by
    intro v
    rw [hst3_eq v]
    cases hact : (st₀ v).active
    · simp [(hst2_pres v).1]
    · cases (st₂ v).confirmToSend <;> simp [(hst2_pres v).1]
  have hbc3 : ∀ v : V, P.broadcast v ⟨1 + 4 * k + 3, hk4⟩ (st₃ v) =
      if (st₃ v).active then
        match (st₃ v).confirmToSend with
        | some hiID => packMMMsg (n := n) (.confirm hiID (nodeID v))
        | none => packMMMsg (n := n) .silent
      else packMMMsg (n := n) .silent := by
    intro v
    change mmBroadcast v ⟨1 + 4 * k + 3, hk4⟩ (st₃ v) = _
    rw [mmBroadcast_sub3 v hk hk4 (st₃ v), hst3_myID v]
    cases (st₃ v).active
    · rfl
    · cases (st₃ v).confirmToSend <;> rfl
  let rec₃ (w : V) :=
    (G.neighborFinset w).val.map fun v ↦ P.broadcast v ⟨1 + 4 * k + 3, hk4⟩ (st₃ v)
  have hrec3_confirm : ∀ (w : V) (a b : Fin (n ^ 4)),
      packMMMsg (n := n) (.confirm a b) ∈ rec₃ w ↔
        ∃ u v : V, G.Adj w v ∧ matchedPair u v ∧ nodeID u = a ∧ nodeID v = b := by
    intro w a b
    simp only [rec₃, Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, hbc3]
    constructor
    · rintro ⟨v, hadj, heq⟩
      cases hact3 : (st₃ v).active with
      | false =>
        simp only [hact3, Bool.false_eq_true, ↓reduceIte] at heq
        exact absurd (packMMMsg_injective hn heq) (by simp)
      | true =>
        simp only [hact3, ↓reduceIte] at heq
        have hv0 : (st₀ v).active = true := by
          by_contra h0
          have h0f : (st₀ v).active = false := Bool.eq_false_iff.mpr h0
          rw [hst3_eq v] at hact3
          simp [h0f, (hst2_pres v).2.2.1] at hact3
        have hnp : ¬ ∃ z, matchedPair v z := by
          rintro ⟨z, hmp⟩
          rw [(hst3_proposer hmp).1] at hact3
          exact absurd hact3 (by decide)
        cases hc : (st₃ v).confirmToSend with
        | none =>
          simp only [hc] at heq
          exact absurd (packMMMsg_injective hn heq) (by simp)
        | some hiID =>
          simp only [hc] at heq
          obtain ⟨h1, h2⟩ := MMMessage.confirm.inj (packMMMsg_injective hn heq)
          subst h1 h2
          obtain ⟨u, hmp, huid⟩ := (hst3_nonproposer hv0 hnp).2.2.2.2.2.1 hiID |>.mp hc
          exact ⟨u, v, hadj, hmp, huid, rfl⟩
    · rintro ⟨u, v, hadj, hmp, rfl, rfl⟩
      have hnp : ¬ ∃ z, matchedPair v z := fun ⟨z, hz⟩ ↦ hmp_disjoint_roles hz hmp
      have h3 := hst3_nonproposer hmp.2.1 hnp
      have hconf : (st₃ v).confirmToSend = some (nodeID u) :=
        (h3.2.2.2.2.2.1 (nodeID u)).mpr ⟨u, hmp, rfl⟩
      exact ⟨v, hadj, by simp [h3.1, hconf]⟩
  have hst4_eq : ∀ w : V, st₄ w =
      if (st₃ w).active then
        match (st₃ w).confirmToSend with
        | some hiID =>
          { st₃ w with
            matched := some hiID, active := false,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
        | none =>
          let rem3 : Finset (Fin (n ^ 4)) :=
            Finset.univ.filter fun idX ↦
              idX ≠ nodeID w ∧
                ∃ a b : Fin (n ^ 4),
                  (idX = a ∨ idX = b) ∧ a ≠ nodeID w ∧ b ≠ nodeID w ∧
                    packMMMsg (n := n) (.confirm a b) ∈ rec₃ w
          let newNbrs := (st₃ w).nbrs \ ((st₃ w).pendingRemove ∪ rem3)
          { st₃ w with
            nbrs := newNbrs, active := decide newNbrs.Nonempty,
            proposed := none, replied := none, confirmToSend := none, pendingRemove := ∅ }
      else st₃ w := by
    intro w
    change execBroadcastCongestState G P nodeID r (1 + 4 * k + 3 + 1) hk4 w = _
    rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
    change mmTransition w ⟨1 + 4 * k + 3, hk4⟩ (st₃ w) (rec₃ w) = _
    rw [mmTransition_sub3 w hk hk4 (st₃ w) (rec₃ w)]
    cases hact : (st₃ w).active
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [hst3_myID w, ↓reduceIte]
      cases (st₃ w).confirmToSend with
      | some _ => rfl
      | none =>
        dsimp only
  -- Classify every vertex's state at `st₄` cleanly into 4 disjoint cases.
  let matchedInIter (w : V) : Prop := (∃ v, matchedPair w v) ∨ (∃ u, matchedPair u w)
  have hst4_inactive : ∀ {w : V}, (st₀ w).active = false → st₄ w = st₀ w := by
    intro w hw
    have h1 : st₁ w = st₀ w := by rw [hst1_eq w]; simp [hw]
    have h2 : st₂ w = st₀ w := by rw [hst2_eq w]; simp [hw, h1]
    have h3 : st₃ w = st₀ w := by rw [hst3_eq w]; simp [hw, h2]
    rw [hst4_eq w, h3]
    simp [hw]
  have hst4_proposer : ∀ {u v : V}, matchedPair u v →
      (st₄ u).active = false ∧ (st₄ u).matched = some (nodeID v) ∧
      (st₄ u).myID = nodeID u ∧ (st₄ u).rand = r u := by
    intro u v hmp
    have h3 := hst3_proposer hmp
    rw [hst4_eq u]
    simp [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
  have hst4_replier : ∀ {u v : V}, matchedPair u v →
      (st₄ v).active = false ∧ (st₄ v).matched = some (nodeID u) ∧
      (st₄ v).myID = nodeID v ∧ (st₄ v).rand = r v := by
    intro u v hmp
    have hnp : ¬ ∃ z, matchedPair v z := fun ⟨z, hz⟩ ↦ hmp_disjoint_roles hz hmp
    have h3 := hst3_nonproposer hmp.2.1 hnp
    have hconf : (st₃ v).confirmToSend = some (nodeID u) :=
      (h3.2.2.2.2.2.1 (nodeID u)).mpr ⟨u, hmp, rfl⟩
    rw [hst4_eq v]
    simp [h3.1, hconf, h3.2.2.2.1, h3.2.2.2.2.1]
  have hst4_survivor : ∀ {w : V}, (st₀ w).active = true → ¬ matchedInIter w →
      (st₄ w).myID = nodeID w ∧ (st₄ w).rand = r w ∧ (st₄ w).matched = (st₀ w).matched ∧
      (st₄ w).nbrs =
        ((G.neighborFinset w).filter fun z ↦
          (st₀ z).active = true ∧ ¬ matchedInIter z).image nodeID ∧
      (st₄ w).active = decide ((st₄ w).nbrs.Nonempty) := by
    intro w hw hnm
    have hnp : ¬ ∃ v, matchedPair w v := fun h ↦ hnm (Or.inl h)
    have hnr : ¬ ∃ u, matchedPair u w := fun h ↦ hnm (Or.inr h)
    have h3 := hst3_nonproposer hw hnp
    have hconf_none : (st₃ w).confirmToSend = none := by
      cases hc : (st₃ w).confirmToSend with
      | none => rfl
      | some hiID =>
        obtain ⟨u, hmp, _⟩ := (h3.2.2.2.2.2.1 hiID).mp hc
        exact absurd ⟨u, hmp⟩ hnr
    rw [hst4_eq w]
    simp only [h3.1, ↓reduceIte, hconf_none, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1]
    refine ⟨trivial, trivial, trivial, ?_, trivial⟩
    ext idZ
    simp only [Finset.mem_sdiff, Finset.mem_union, hinv₀.nbrs_eq w hw, Finset.mem_image,
      Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and,
      h3.2.2.2.2.2.2, hrec3_confirm]
    constructor
    · rintro ⟨⟨z, ⟨hadj, hz0⟩, rfl⟩, hnotrem⟩
      refine ⟨z, ⟨hadj, hz0, ?_⟩, rfl⟩
      rintro (⟨x, hmp⟩ | ⟨x, hmp⟩)
      · apply hnotrem
        refine Or.inl ⟨fun heq ↦ G.loopless.irrefl w (hinj heq ▸ hadj), z, x, hadj, hmp,
          Or.inl rfl, fun heq ↦ G.loopless.irrefl w (heq ▸ hadj),
          fun heq ↦ hnr ⟨z, heq ▸ hmp⟩⟩
      · apply hnotrem
        refine Or.inr ⟨fun heq ↦ G.loopless.irrefl w (hinj heq ▸ hadj),
          nodeID x, nodeID z, Or.inr rfl,
          fun heq ↦ hnp ⟨z, (hinj heq) ▸ hmp⟩,
          fun heq ↦ G.loopless.irrefl w ((hinj heq) ▸ hadj),
          x, z, hadj, hmp, rfl, rfl⟩
    · rintro ⟨z, ⟨hadj, hz0, hznm⟩, rfl⟩
      refine ⟨⟨z, ⟨hadj, hz0⟩, rfl⟩, ?_⟩
      rintro (⟨_, u, v, _, hmp, hor, _, _⟩ | ⟨_, a, b, hor, _, _, u, v, _, hmp, rfl, rfl⟩)
      · rcases hor with hzu | hzv
        · exact hznm (Or.inl ⟨v, hinj hzu ▸ hmp⟩)
        · exact hznm (Or.inr ⟨u, hinj hzv ▸ hmp⟩)
      · rcases hor with hzu | hzv
        · exact hznm (Or.inl ⟨v, hinj hzu ▸ hmp⟩)
        · exact hznm (Or.inr ⟨u, hinj hzv ▸ hmp⟩)
  have hact4_imp : ∀ {w : V}, (st₄ w).active = true →
      (st₀ w).active = true ∧ ¬ matchedInIter w := by
    intro w hw4
    by_cases hw0 : (st₀ w).active = true
    · refine ⟨hw0, ?_⟩
      rintro (⟨v, hmp⟩ | ⟨u, hmp⟩)
      · rw [(hst4_proposer hmp).1] at hw4; exact absurd hw4 (by decide)
      · rw [(hst4_replier hmp).1] at hw4; exact absurd hw4 (by decide)
    · have hw0f : (st₀ w).active = false := Bool.eq_false_iff.mpr hw0
      rw [hst4_inactive hw0f, hw0f] at hw4
      exact absurd hw4 (by decide)
  have hsurvive_edge : ∀ {w z : V}, G.Adj w z →
      (st₀ w).active = true → (st₀ z).active = true →
      ¬ matchedInIter w → ¬ matchedInIter z →
      (st₄ w).active = true ∧ (st₄ z).active = true := by
    intro w z hadj hw0 hz0 hwnm hznm
    have hsw := hst4_survivor hw0 hwnm
    have hsz := hst4_survivor hz0 hznm
    refine ⟨?_, ?_⟩
    · rw [hsw.2.2.2.2, decide_eq_true_eq, hsw.2.2.2.1]
      exact ⟨nodeID z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G w z).mpr hadj, hz0, hznm⟩, rfl⟩⟩
    · rw [hsz.2.2.2.2, decide_eq_true_eq, hsz.2.2.2.1]
      exact ⟨nodeID w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G z w).mpr hadj.symm, hw0, hwnm⟩, rfl⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun v hv ↦ (hact4_imp hv).1, ?_⟩
  · -- `myID_eq`
    intro w
    by_cases hw0 : (st₀ w).active = true
    · by_cases hwm : matchedInIter w
      · rcases hwm with ⟨v, hmp⟩ | ⟨u, hmp⟩
        · exact (hst4_proposer hmp).2.2.1
        · exact (hst4_replier hmp).2.2.1
      · exact (hst4_survivor hw0 hwm).1
    · change (st₄ w).myID = nodeID w
      rw [hst4_inactive (Bool.eq_false_iff.mpr hw0)]; exact hinv₀.myID_eq w
  · -- `rand_eq`
    intro w
    by_cases hw0 : (st₀ w).active = true
    · by_cases hwm : matchedInIter w
      · rcases hwm with ⟨v, hmp⟩ | ⟨u, hmp⟩
        · exact (hst4_proposer hmp).2.2.2
        · exact (hst4_replier hmp).2.2.2
      · exact (hst4_survivor hw0 hwm).2.1
    · change (st₄ w).rand = r w
      rw [hst4_inactive (Bool.eq_false_iff.mpr hw0)]; exact hinv₀.rand_eq w
  · -- `matched_symm`
    intro w idZ hm
    by_cases hw0 : (st₀ w).active = true
    · by_cases hwm : matchedInIter w
      · rcases hwm with ⟨v, hmp⟩ | ⟨u, hmp⟩
        · have hp := hst4_proposer hmp
          have hr := hst4_replier hmp
          rw [hp.2.1] at hm
          exact ⟨v, hmp.2.2.1, Option.some.inj hm, hr.2.1, hp.1, hr.1⟩
        · have hp := hst4_proposer hmp
          have hr := hst4_replier hmp
          rw [hr.2.1] at hm
          exact ⟨u, hmp.2.2.1.symm, Option.some.inj hm, hp.2.1, hr.1, hp.1⟩
      · have hs := hst4_survivor hw0 hwm
        rw [hs.2.2.1] at hm
        obtain ⟨u, _, _, _, hw_f, _⟩ := hinv₀.matched_symm w idZ hm
        rw [hw0] at hw_f
        exact absurd hw_f (by decide)
    · have hw0f : (st₀ w).active = false := Bool.eq_false_iff.mpr hw0
      change (st₄ w).matched = some idZ at hm
      rw [hst4_inactive hw0f] at hm
      obtain ⟨u, hadj, huid, hum, _, hu0f⟩ := hinv₀.matched_symm w idZ hm
      exact ⟨u, hadj, huid, by change (st₄ u).matched = _; rw [hst4_inactive hu0f]; exact hum,
        by change (st₄ w).active = _; rw [hst4_inactive hw0f]; exact hw0f,
        by change (st₄ u).active = _; rw [hst4_inactive hu0f]; exact hu0f⟩
  · -- `unmatched_edge_active`
    intro u v hadj hu4m hv4m
    have hnm_u : ¬ matchedInIter u := by
      rintro (⟨x, hmp⟩ | ⟨x, hmp⟩)
      · rw [(hst4_proposer hmp).2.1] at hu4m; exact absurd hu4m (by simp)
      · rw [(hst4_replier hmp).2.1] at hu4m; exact absurd hu4m (by simp)
    have hnm_v : ¬ matchedInIter v := by
      rintro (⟨x, hmp⟩ | ⟨x, hmp⟩)
      · rw [(hst4_proposer hmp).2.1] at hv4m; exact absurd hv4m (by simp)
      · rw [(hst4_replier hmp).2.1] at hv4m; exact absurd hv4m (by simp)
    have hu0m : (st₀ u).matched = none := by
      by_cases hu0 : (st₀ u).active = true
      · rw [← (hst4_survivor hu0 hnm_u).2.2.1]; exact hu4m
      · rw [← hst4_inactive (Bool.eq_false_iff.mpr hu0)]; exact hu4m
    have hv0m : (st₀ v).matched = none := by
      by_cases hv0 : (st₀ v).active = true
      · rw [← (hst4_survivor hv0 hnm_v).2.2.1]; exact hv4m
      · rw [← hst4_inactive (Bool.eq_false_iff.mpr hv0)]; exact hv4m
    obtain ⟨hu0, hv0⟩ := hinv₀.unmatched_edge_active u v hadj hu0m hv0m
    exact hsurvive_edge hadj hu0 hv0 hnm_u hnm_v
  · -- `nbrs_eq`
    intro w hw4
    obtain ⟨hw0, hwnm⟩ := hact4_imp hw4
    have hsw := hst4_survivor hw0 hwnm
    rw [hsw.2.2.2.1]
    congr 1
    ext z
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hz0, hznm⟩
      exact ⟨hadj, (hsurvive_edge hadj hw0 hz0 hwnm hznm).2⟩
    · rintro ⟨hadj, hz4⟩
      exact ⟨hadj, (hact4_imp hz4).1, (hact4_imp hz4).2⟩
  · -- `active_nonempty`
    intro w hw4
    obtain ⟨hw0, hwnm⟩ := hact4_imp hw4
    have hsw := hst4_survivor hw0 hwnm
    rw [hsw.2.2.2.2, decide_eq_true_eq] at hw4
    exact hw4
  · -- Local-min removal.
    intro e he hmin e' _ hadj_ee' he'4
    induction e using Sym2.ind with
    | _ a b =>
      have hab_edge : s(a, b) ∈ G.edgeFinset := (mem_activeEdgeFinset.mp he).1
      have hab_adj : G.Adj a b :=
        (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mp hab_edge
      have hab_ne : a ≠ b := G.ne_of_adj hab_adj
      have hab_id_ne : nodeID a ≠ nodeID b := fun h ↦ hab_ne (hinj h)
      have ha0 : (st₀ a).active = true := (mem_activeEdgeFinset.mp he).2 a (Sym2.mem_mk_left a b)
      have hb0 : (st₀ b).active = true := (mem_activeEdgeFinset.mp he).2 b (Sym2.mem_mk_right a b)
      have horient : ∃ u v : V, s(u, v) = s(a, b) ∧ G.Adj u v ∧
          (st₀ u).active = true ∧ (st₀ v).active = true ∧ nodeID v < nodeID u := by
        rcases lt_or_gt_of_ne hab_id_ne with hlt | hgt
        · exact ⟨b, a, Sym2.eq_swap, hab_adj.symm, hb0, ha0, hlt⟩
        · exact ⟨a, b, rfl, hab_adj, ha0, hb0, hgt⟩
      rcases horient with ⟨u, v, huv_eq, huv_adj, hu0, hv0, hlt_vu⟩
      have hmin_uv : IsLocalMin (activeEdgeFinset G st₀) (edgeWeightOfRand nodeID r i) s(u, v) :=
        huv_eq.symm ▸ hmin
      -- Step 1: `u` uniquely proposes `(nodeID v, w_e)`.
      have hu_prop : mmUniqueMinHigher (st₀ u) i = some (nodeID v, r u i (nodeID v)) := by
        rw [mmUniqueMinHigher_eq_some_iff]
        refine ⟨(hH_mem u hu0 (nodeID v)).mpr ⟨v, huv_adj, hv0, rfl, hlt_vu⟩,
          (hinv₀.rand_eq u).symm ▸ rfl, ?_⟩
        intro idX hidX hne_id
        obtain ⟨x, hux, hx0, rfl, hlt_xu⟩ := (hH_mem u hu0 idX).mp hidX
        have hxv : x ≠ v := fun h ↦ hne_id (congrArg nodeID h)
        have hux_mem : s(u, x) ∈ activeEdgeFinset G st₀ := by
          refine mem_activeEdgeFinset.mpr
            ⟨(SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hux, ?_⟩
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
        have hne_edge : s(u, x) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, hxv'⟩ | ⟨hxu', _⟩
          · exact hxv hxv'
          · exact ne_of_lt hlt_vu (congrArg nodeID hxu'.symm)
        have hlt_w := hmin_uv.2 s(u, x) hux_mem
          ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u x⟩ hne_edge
        rw [edgeWeightOfRand_mk_of_lt hlt_vu, edgeWeightOfRand_mk_of_lt hlt_xu] at hlt_w
        rw [hinv₀.rand_eq u]
        exact hlt_w
      -- Step 2: `v` replies `some (nodeID u)`.
      have hv_rep : (st₁ v).replied = some (nodeID u) := by
        rw [hst1_eq v]
        simp only [hv0, ↓reduceIte]
        have hbest : mmBestIncomingPropose (n := n) (nodeID v) (rec₀ v) =
            some (nodeID u, r u i (nodeID v)) := by
          refine mmBestIncomingPropose_eq_some_of_unique_lt ?_ ?_
          · exact (hrec0_propose v (nodeID u) (nodeID v) (r u i (nodeID v))).mpr
              ⟨u, huv_adj.symm, hu0, rfl, hu_prop⟩
          · intro hi' w' hmem' hne'
            obtain ⟨x, hvx, hx0, rfl, hx_prop⟩ := (hrec0_propose v hi' (nodeID v) w').mp hmem'
            obtain ⟨hxH, rfl, _⟩ := mmUniqueMinHigher_eq_some_iff.mp hx_prop
            obtain ⟨v', _, _, hvid', hlt_vx⟩ := (hH_mem x hx0 (nodeID v)).mp hxH
            have hv'eq : v' = v := hinj hvid'
            subst v'
            have hxu : x ≠ u := by
              rintro rfl
              rw [hinv₀.rand_eq x] at hne'
              rcases hne' with h1 | h2
              · exact h1 rfl
              · exact h2 rfl
            have hxv_mem : s(x, v) ∈ activeEdgeFinset G st₀ := by
              refine mem_activeEdgeFinset.mpr
                ⟨(SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hvx.symm, ?_⟩
              intro z hz
              rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
            have hne_edge : s(x, v) ≠ s(u, v) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨hxu', _⟩ | ⟨hxv', _⟩
              · exact hxu hxu'
              · exact G.ne_of_adj hvx hxv'.symm
            have hlt_w := hmin_uv.2 s(x, v) hxv_mem
              ⟨v, Sym2.mem_mk_right u v, Sym2.mem_mk_right x v⟩ hne_edge
            rw [edgeWeightOfRand_mk_of_lt hlt_vu, edgeWeightOfRand_mk_of_lt hlt_vx] at hlt_w
            rw [hinv₀.rand_eq x]
            exact hlt_w
        rw [hbest]
        cases hv_prop : mmUniqueMinHigher (st₀ v) i with
        | none => rfl
        | some p =>
          rcases p with ⟨l', w'⟩
          obtain ⟨hvH, rfl, _⟩ := mmUniqueMinHigher_eq_some_iff.mp hv_prop
          obtain ⟨y, hvy, hy0, rfl, hlt_yv⟩ := (hH_mem v hv0 l').mp hvH
          have hvy_mem : s(v, y) ∈ activeEdgeFinset G st₀ := by
            refine mem_activeEdgeFinset.mpr
              ⟨(SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hvy, ?_⟩
            intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          have hne_edge : s(v, y) ≠ s(u, v) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨hvu', _⟩ | ⟨_, hyu'⟩
            · exact G.ne_of_adj huv_adj hvu'.symm
            · rw [hyu'] at hlt_yv
              exact lt_asymm hlt_vu hlt_yv
          have hlt_w := hmin_uv.2 s(v, y) hvy_mem
            ⟨v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v y⟩ hne_edge
          rw [edgeWeightOfRand_mk_of_lt hlt_vu, edgeWeightOfRand_mk_of_lt hlt_yv] at hlt_w
          rw [hinv₀.rand_eq v]
          simp [hlt_w]
      -- Step 3: `u` does NOT reply (`(st₁ u).replied = none`).
      have hu_norep : (st₁ u).replied = none := by
        rw [hst1_eq u]
        simp only [hu0, ↓reduceIte, hu_prop]
        cases hbest : mmBestIncomingPropose (n := n) (nodeID u) (rec₀ u) with
        | none => rfl
        | some p =>
          rcases p with ⟨hi', w'⟩
          obtain ⟨hmem', _⟩ := mmBestIncomingPropose_eq_some_iff hbest
          obtain ⟨x, hux, hx0, rfl, hx_prop⟩ := (hrec0_propose u hi' (nodeID u) w').mp hmem'
          obtain ⟨hxH, rfl, _⟩ := mmUniqueMinHigher_eq_some_iff.mp hx_prop
          obtain ⟨u', _, _, huid', hlt_ux⟩ := (hH_mem x hx0 (nodeID u)).mp hxH
          have hu'eq : u' = u := hinj huid'
          subst u'
          have hxu_mem : s(x, u) ∈ activeEdgeFinset G st₀ := by
            refine mem_activeEdgeFinset.mpr
              ⟨(SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hux.symm, ?_⟩
            intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          have hne_edge : s(x, u) ≠ s(u, v) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨hxu', _⟩ | ⟨hxv', _⟩
            · exact G.ne_of_adj hux hxu'.symm
            · rw [hxv'] at hlt_ux
              exact lt_asymm hlt_vu hlt_ux
          have hlt_w := hmin_uv.2 s(x, u) hxu_mem
            ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_right x u⟩ hne_edge
          rw [edgeWeightOfRand_mk_of_lt hlt_vu, edgeWeightOfRand_mk_of_lt hlt_ux] at hlt_w
          rw [hinv₀.rand_eq x]
          have hnotlt : ¬ r x i (nodeID u) < r u i (nodeID v) := not_lt_of_gt hlt_w
          simp [hnotlt]
      -- Step 4: Therefore `matchedPair u v`, so both `u` and `v` are inactive in `st₄`.
      have hmp_uv : matchedPair u v := by
        refine ⟨hu0, hv0, huv_adj, ?_⟩
        rw [hst2_eq u]
        have hu_prop1 : (st₁ u).proposed = some (nodeID v, r u i (nodeID v)) := by
          rw [hst1_eq u]
          simp [hu0, hu_prop]
        have hmem_rep : packMMMsg (n := n) (.reply (nodeID u) (nodeID v)) ∈ rec₁ u :=
          (hrec1_reply u (nodeID u) (nodeID v)).mpr ⟨v, huv_adj, hv0, rfl, hv_rep⟩
        simp [hu0, hu_norep, hu_prop1, hmem_rep]
      have hu4_f : (st₄ u).active = false := (hst4_proposer hmp_uv).1
      have hv4_f : (st₄ v).active = false := (hst4_replier hmp_uv).1
      rcases hadj_ee' with ⟨z, hz_e, hz_e'⟩
      rw [← huv_eq] at hz_e
      have hz4_t : (st₄ z).active = true := (mem_activeEdgeFinset.mp he'4).2 z hz_e'
      rcases Sym2.mem_iff.mp hz_e with rfl | rfl
      · rw [hu4_f] at hz4_t; exact absurd hz4_t (by decide)
      · rw [hv4_f] at hz4_t; exact absurd hz4_t (by decide)

/-- By induction over iterations `k ≤ mmNumIters n`, `MMIterInv` holds at every iteration boundary
`1 + 4 * k`. -/
theorem bcongestMM_iter_inv {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (k : ℕ) (hk : k ≤ mmNumIters (Fintype.card V)) :
    MMIterInv G nodeID r
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r (1 + 4 * k)
        (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega)) := by
  induction k with
  | zero => exact bcongestMM_setup_inv hn G nodeID r
  | succ k ih =>
    have hk' : k < mmNumIters (Fintype.card V) := by omega
    exact (bcongestMM_iter_step hn G nodeID hinj r k hk' (ih (Nat.le_of_lt hk'))).1

/-- **Lemma `lem:maxmatch`** (`main.tex:584`): if Algorithm `alg:bcongestMM` terminates (i.e., every
node has ceased participation at the final round), its output is a valid maximal matching.
Holds deterministically for every randomness table `r`, even when sampled weights have ties. -/
theorem lem_maxmatch {V : Type*} [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (hterm : ∀ v : V,
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r
        (bcongestMMProtocol V).rounds le_rfl v).active = false) :
    IsMaximalMatchingOutput G nodeID
      (execBroadcastCongest G (bcongestMMProtocol V) nodeID r) := by
  classical
  have hinv := bcongestMM_iter_inv hn G nodeID hinj r (mmNumIters (Fintype.card V)) le_rfl
  constructor
  · intro v idU hv
    rw [execBroadcastCongest_apply] at hv
    obtain ⟨u, hadj, huid, hum, _, _⟩ := hinv.matched_symm v idU hv
    exact ⟨u, hadj, huid, by rw [execBroadcastCongest_apply]; exact hum⟩
  · intro u v hadj ⟨hu, hv⟩
    rw [execBroadcastCongest_apply] at hu hv
    have hact := (hinv.unmatched_edge_active u v hadj hu hv).1
    have hrr : 1 + 4 * mmNumIters (Fintype.card V) ≤ (bcongestMMProtocol V).rounds := le_rfl
    have hu_f : (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r
        (1 + 4 * mmNumIters (Fintype.card V)) hrr u).active = false := hterm u
    rw [hu_f] at hact
    exact absurd hact (by decide)

/-- Empty `activeEdgeFinset` at the end of Algorithm `alg:bcongestMM` implies all nodes have ceased
participation, and hence the output is a valid maximal matching. -/
theorem isMaximalMatchingOutput_of_activeEdgeFinset_empty {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (hempty : activeEdgeFinset G
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r
        (bcongestMMProtocol V).rounds le_rfl) = ∅) :
    IsMaximalMatchingOutput G nodeID
      (execBroadcastCongest G (bcongestMMProtocol V) nodeID r) := by
  refine lem_maxmatch hn G nodeID hinj r fun v ↦ ?_
  by_contra hact
  have hvt : (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r
      (bcongestMMProtocol V).rounds le_rfl v).active = true := Bool.eq_true_of_not_eq_false hact
  have hinv := bcongestMM_iter_inv hn G nodeID hinj r (mmNumIters (Fintype.card V)) le_rfl
  obtain ⟨idU, hidU⟩ := hinv.active_nonempty v hvt
  rw [hinv.nbrs_eq v hvt, Finset.mem_image] at hidU
  rcases hidU with ⟨u, hu_filt, _⟩
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu_filt
  have he_mem : s(v, u) ∈ activeEdgeFinset G
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r
        (bcongestMMProtocol V).rounds le_rfl) := by
    refine mem_activeEdgeFinset.mpr
      ⟨(SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hu_filt.1, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hvt
    · exact hu_filt.2
  rw [hempty] at he_mem
  exact Finset.notMem_empty _ he_mem

/-- Prefix-congruence of Algorithm `alg:bcongestMM`: the public execution state (`active`,
`matched`, `nbrs`) at the start of iteration `k` depends ONLY on the edge weights assigned to edges
of `G` during iterations `0, ..., k - 1`. -/
theorem bcongestMM_iter_congr {V : Type*} [Fintype V] [Nonempty V]
    (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (nodeID : V → Fin ((Fintype.card V) ^ 4)) (hinj : Function.Injective nodeID)
    (r₁ r₂ : ∀ v : V, (bcongestMMProtocol V).Rand v)
    (k : ℕ) (hk : k ≤ mmNumIters (Fintype.card V))
    (hprefix : ∀ (j : Fin (mmNumIters (Fintype.card V))), j.1 < k → ∀ e ∈ G.edgeFinset,
      edgeWeightOfRand nodeID r₁ j e = edgeWeightOfRand nodeID r₂ j e) :
    ∀ v : V,
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₁ (1 + 4 * k)
        (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).active =
        (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₂ (1 + 4 * k)
          (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).active ∧
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₁ (1 + 4 * k)
        (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).matched =
        (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₂ (1 + 4 * k)
          (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).matched ∧
      (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₁ (1 + 4 * k)
        (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).nbrs =
        (execBroadcastCongestState G (bcongestMMProtocol V) nodeID r₂ (1 + 4 * k)
          (by change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega) v).nbrs := by
  classical
  let n := Fintype.card V
  let P := bcongestMMProtocol V
  revert hprefix hk
  induction k with
  | zero =>
    intro _ _ v
    have h1 : 1 ≤ P.rounds := by change 1 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    have hstep : ∀ r : ∀ u : V, P.Rand u,
        execBroadcastCongestState G P nodeID r 1 h1 v =
          mmTransition v ⟨0, h1⟩ (mmInit v (nodeID v) (r v))
            ((G.neighborFinset v).val.map fun u ↦ packMMMsg (n := n) (.intro (nodeID u))) := by
      intro r
      rw [execBroadcastCongestState_succ, broadcastCongestStep_apply]
      have hbc : ∀ u : V, P.broadcast u ⟨0, h1⟩ (P.init u (nodeID u) (r u)) =
          packMMMsg (n := n) (.intro (nodeID u)) := by
        intro u
        change mmBroadcast u ⟨0, h1⟩ (mmInit u (nodeID u) (r u)) = _
        rw [mmBroadcast_zero u ⟨0, h1⟩ rfl]
        rfl
      simp only [execBroadcastCongestState_zero, hbc]
      rfl
    change (execBroadcastCongestState G P nodeID r₁ 1 h1 v).active =
        (execBroadcastCongestState G P nodeID r₂ 1 h1 v).active ∧
      (execBroadcastCongestState G P nodeID r₁ 1 h1 v).matched =
        (execBroadcastCongestState G P nodeID r₂ 1 h1 v).matched ∧
      (execBroadcastCongestState G P nodeID r₁ 1 h1 v).nbrs =
        (execBroadcastCongestState G P nodeID r₂ 1 h1 v).nbrs
    rw [hstep r₁, hstep r₂, mmTransition_zero_mmInit v ⟨0, h1⟩ rfl,
      mmTransition_zero_mmInit v ⟨0, h1⟩ rfl]
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    intro hk hprefix
    have hk_lt : k < mmNumIters (Fintype.card V) := by omega
    have hk_le : k ≤ mmNumIters (Fintype.card V) := Nat.le_of_lt hk_lt
    have hprev := ih hk_le fun j hj e he ↦ hprefix j (Nat.lt_succ_of_lt hj) e he
    let hk0 : 1 + 4 * k ≤ P.rounds := by
      change 1 + 4 * k ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk1 : 1 + 4 * k + 1 ≤ P.rounds := by
      change 1 + 4 * k + 1 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk2 : 1 + 4 * k + 2 ≤ P.rounds := by
      change 1 + 4 * k + 2 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk3 : 1 + 4 * k + 3 ≤ P.rounds := by
      change 1 + 4 * k + 3 ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let hk4 : 1 + 4 * (k + 1) ≤ P.rounds := by
      change 1 + 4 * (k + 1) ≤ 1 + 4 * mmNumIters (Fintype.card V); omega
    let st0₁ := execBroadcastCongestState G P nodeID r₁ (1 + 4 * k) hk0
    let st0₂ := execBroadcastCongestState G P nodeID r₂ (1 + 4 * k) hk0
    have hinv₁ : MMIterInv G nodeID r₁ st0₁ := bcongestMM_iter_inv hn G nodeID hinj r₁ k hk_le
    have hinv₂ : MMIterInv G nodeID r₂ st0₂ := bcongestMM_iter_inv hn G nodeID hinj r₂ k hk_le
    have hprev' : ∀ v : V, (st0₁ v).active = (st0₂ v).active ∧
        (st0₁ v).matched = (st0₂ v).matched ∧ (st0₁ v).nbrs = (st0₂ v).nbrs := hprev
    let i : Fin (mmNumIters (Fintype.card V)) := ⟨k, hk_lt⟩
    -- Key step: `mmUniqueMinHigher` agrees for `r₁` and `r₂` on all active nodes.
    have hmin_eq : ∀ u : V, (st0₁ u).active = true →
        mmUniqueMinHigher (st0₁ u) i = mmUniqueMinHigher (st0₂ u) i := by
      intro u hu1
      have hH_eq : mmHigherNbrs (st0₁ u) = mmHigherNbrs (st0₂ u) := by
        ext idW
        simp only [mem_mmHigherNbrs, (hprev' u).2.2, hinv₁.myID_eq u, hinv₂.myID_eq u]
      have hrand_eq : ∀ idW ∈ mmHigherNbrs (st0₁ u),
          (st0₁ u).rand i idW = (st0₂ u).rand i idW := by
        intro idW hidW
        simp only [mem_mmHigherNbrs, hinv₁.nbrs_eq u hu1, hinv₁.myID_eq u,
          Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hidW
        rcases hidW with ⟨⟨w, ⟨hadj, _⟩, rfl⟩, hlt⟩
        rw [hinv₁.rand_eq u, hinv₂.rand_eq u,
          ← edgeWeightOfRand_mk_of_lt (r := r₁) hlt, ← edgeWeightOfRand_mk_of_lt (r := r₂) hlt]
        exact hprefix i (Nat.lt_succ_self k) s(u, w)
          ((SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet G)).mpr hadj)
      cases h1 : mmUniqueMinHigher (st0₁ u) i with
      | some p =>
        rcases p with ⟨loID, w⟩
        obtain ⟨hmem, hw, hlt⟩ := mmUniqueMinHigher_eq_some_iff.mp h1
        symm
        rw [mmUniqueMinHigher_eq_some_iff]
        refine ⟨hH_eq ▸ hmem, by rw [hw, hrand_eq loID hmem], fun idW' hidW' hne ↦ ?_⟩
        rw [← hrand_eq loID hmem, ← hrand_eq idW' (hH_eq.symm ▸ hidW')]
        exact hlt idW' (hH_eq.symm ▸ hidW') hne
      | none =>
        symm
        cases h2 : mmUniqueMinHigher (st0₂ u) i with
        | none => rfl
        | some p =>
          rcases p with ⟨loID, w⟩
          obtain ⟨hmem, hw, hlt⟩ := mmUniqueMinHigher_eq_some_iff.mp h2
          have hmem1 : loID ∈ mmHigherNbrs (st0₁ u) := hH_eq.symm ▸ hmem
          have h1' : mmUniqueMinHigher (st0₁ u) i = some (loID, (st0₁ u).rand i loID) := by
            rw [mmUniqueMinHigher_eq_some_iff]
            refine ⟨hmem1, rfl, fun idW' hidW' hne ↦ ?_⟩
            rw [hrand_eq loID hmem1, hrand_eq idW' hidW']
            exact hlt idW' (hH_eq ▸ hidW') hne
          rw [h1] at h1'
          exact absurd h1' (by simp)
    -- Propagate equality of all non-`rand` fields through all 4 subrounds.
    let SameFields (s₁ s₂ : MMState n) : Prop :=
      s₁.myID = s₂.myID ∧ s₁.active = s₂.active ∧ s₁.matched = s₂.matched ∧ s₁.nbrs = s₂.nbrs ∧
      (s₁.active = true → s₁.proposed = s₂.proposed ∧ s₁.replied = s₂.replied ∧
        s₁.confirmToSend = s₂.confirmToSend ∧ s₁.pendingRemove = s₂.pendingRemove)
    have hstep0 : ∀ u : V,
        P.broadcast u ⟨1 + 4 * k, hk1⟩ (st0₁ u) = P.broadcast u ⟨1 + 4 * k, hk1⟩ (st0₂ u) := by
      intro u
      change mmBroadcast u ⟨1 + 4 * k, hk1⟩ (st0₁ u) = mmBroadcast u ⟨1 + 4 * k, hk1⟩ (st0₂ u)
      rw [mmBroadcast_sub0 u hk_lt hk1, mmBroadcast_sub0 u hk_lt hk1,
        hinv₁.myID_eq u, hinv₂.myID_eq u, (hprev' u).1]
      cases hact : (st0₂ u).active
      · rfl
      · simp only [↓reduceIte]
        have hm := hmin_eq u ((hprev' u).1.trans hact)
        dsimp only [i] at hm
        rw [hm]
    have hsame1 : ∀ v : V, SameFields
        (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 1) hk1 v)
        (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 1) hk1 v) := by
      intro v
      rw [execBroadcastCongestState_succ G P nodeID r₁ (1 + 4 * k) hk1,
        execBroadcastCongestState_succ G P nodeID r₂ (1 + 4 * k) hk1,
        broadcastCongestStep_apply, broadcastCongestStep_apply]
      dsimp only [st0₁, st0₂] at hstep0
      simp only [hstep0]
      change SameFields (mmTransition v ⟨1 + 4 * k, hk1⟩ (st0₁ v) _)
        (mmTransition v ⟨1 + 4 * k, hk1⟩ (st0₂ v) _)
      rw [mmTransition_sub0 v hk_lt hk1, mmTransition_sub0 v hk_lt hk1,
        hinv₁.myID_eq v, hinv₂.myID_eq v, (hprev' v).1]
      cases hact : (st0₂ v).active with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv₁.myID_eq v |>.trans (hinv₂.myID_eq v).symm, (hprev' v).1, (hprev' v).2.1,
          (hprev' v).2.2, fun h ↦ absurd ((hprev' v).1.symm.trans h) (by rw [hact]; decide)⟩
      | true =>
        simp only [↓reduceIte]
        have hm := hmin_eq v ((hprev' v).1.trans hact)
        dsimp only [i] at hm
        rw [hm]
        exact ⟨rfl, rfl, (hprev' v).2.1, (hprev' v).2.2, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
    have hsame2 : ∀ v : V, SameFields
        (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 2) hk2 v)
        (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 2) hk2 v) := by
      intro v
      rw [execBroadcastCongestState_succ G P nodeID r₁ (1 + 4 * k + 1) hk2,
        execBroadcastCongestState_succ G P nodeID r₂ (1 + 4 * k + 1) hk2,
        broadcastCongestStep_apply, broadcastCongestStep_apply]
      have hbc : ∀ u : V, P.broadcast u ⟨1 + 4 * k + 1, hk2⟩
            (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 1) hk1 u) =
          P.broadcast u ⟨1 + 4 * k + 1, hk2⟩
            (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 1) hk1 u) := by
        intro u
        obtain ⟨hmy, hact, _, _, hact_imp⟩ := hsame1 u
        change mmBroadcast u ⟨1 + 4 * k + 1, hk2⟩ _ = mmBroadcast u ⟨1 + 4 * k + 1, hk2⟩ _
        rw [mmBroadcast_sub1 u hk_lt hk2, mmBroadcast_sub1 u hk_lt hk2, hmy, hact]
        cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 1) hk1 u).active
        · rfl
        · rw [(hact_imp (hact.trans hb)).2.1]
      simp only [hbc]
      obtain ⟨hmy, hact, hmat, hnbr, hact_imp⟩ := hsame1 v
      change SameFields (mmTransition v ⟨1 + 4 * k + 1, hk2⟩ _ _)
        (mmTransition v ⟨1 + 4 * k + 1, hk2⟩ _ _)
      rw [mmTransition_sub1 v hk_lt hk2, mmTransition_sub1 v hk_lt hk2, hact]
      cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 1) hk1 v).active
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmy, hact, hmat, hnbr, fun h ↦ absurd (hact.symm.trans h) (by rw [hb]; decide)⟩
      · obtain ⟨hprop, hrep, _, hpend⟩ := hact_imp (hact.trans hb)
        simp only [↓reduceIte]
        refine ⟨hmy, rfl, hmat, hnbr, fun _ ↦ ⟨hprop, hrep, ?_, hpend⟩⟩
        simp only [hmy, hprop, hrep]
    have hsame3 : ∀ v : V, SameFields
        (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 3) hk3 v)
        (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3) hk3 v) := by
      intro v
      rw [execBroadcastCongestState_succ G P nodeID r₁ (1 + 4 * k + 2) hk3,
        execBroadcastCongestState_succ G P nodeID r₂ (1 + 4 * k + 2) hk3,
        broadcastCongestStep_apply, broadcastCongestStep_apply]
      have hbc : ∀ u : V, P.broadcast u ⟨1 + 4 * k + 2, hk3⟩
            (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 2) hk2 u) =
          P.broadcast u ⟨1 + 4 * k + 2, hk3⟩
            (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 2) hk2 u) := by
        intro u
        obtain ⟨hmy, hact, _, _, hact_imp⟩ := hsame2 u
        change mmBroadcast u ⟨1 + 4 * k + 2, hk3⟩ _ = mmBroadcast u ⟨1 + 4 * k + 2, hk3⟩ _
        rw [mmBroadcast_sub2 u hk_lt hk3, mmBroadcast_sub2 u hk_lt hk3, hmy, hact]
        cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 2) hk2 u).active
        · rfl
        · rw [(hact_imp (hact.trans hb)).2.2.1]
      simp only [hbc]
      obtain ⟨hmy, hact, hmat, hnbr, hact_imp⟩ := hsame2 v
      change SameFields (mmTransition v ⟨1 + 4 * k + 2, hk3⟩ _ _)
        (mmTransition v ⟨1 + 4 * k + 2, hk3⟩ _ _)
      rw [mmTransition_sub2 v hk_lt hk3, mmTransition_sub2 v hk_lt hk3, hact]
      cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 2) hk2 v).active
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmy, hact, hmat, hnbr, fun h ↦ absurd (hact.symm.trans h) (by rw [hb]; decide)⟩
      · obtain ⟨hprop, hrep, hconf, _⟩ := hact_imp (hact.trans hb)
        simp only [↓reduceIte, hmy, hmat, hnbr, hprop, hrep, hconf]
        cases (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 2) hk2 v).confirmToSend <;>
          simp [SameFields]
    have hsame4 : ∀ v : V, SameFields
        (execBroadcastCongestState G P nodeID r₁ (1 + 4 * (k + 1)) hk4 v)
        (execBroadcastCongestState G P nodeID r₂ (1 + 4 * (k + 1)) hk4 v) := by
      intro v
      change SameFields
        (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 3 + 1) hk4 v)
        (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3 + 1) hk4 v)
      rw [execBroadcastCongestState_succ G P nodeID r₁ (1 + 4 * k + 3) hk4,
        execBroadcastCongestState_succ G P nodeID r₂ (1 + 4 * k + 3) hk4,
        broadcastCongestStep_apply, broadcastCongestStep_apply]
      have hbc : ∀ u : V, P.broadcast u ⟨1 + 4 * k + 3, hk4⟩
            (execBroadcastCongestState G P nodeID r₁ (1 + 4 * k + 3) hk3 u) =
          P.broadcast u ⟨1 + 4 * k + 3, hk4⟩
            (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3) hk3 u) := by
        intro u
        obtain ⟨hmy, hact, _, _, hact_imp⟩ := hsame3 u
        change mmBroadcast u ⟨1 + 4 * k + 3, hk4⟩ _ = mmBroadcast u ⟨1 + 4 * k + 3, hk4⟩ _
        rw [mmBroadcast_sub3 u hk_lt hk4, mmBroadcast_sub3 u hk_lt hk4, hmy, hact]
        cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3) hk3 u).active
        · rfl
        · rw [(hact_imp (hact.trans hb)).2.2.1]
      simp only [hbc]
      obtain ⟨hmy, hact, hmat, hnbr, hact_imp⟩ := hsame3 v
      change SameFields (mmTransition v ⟨1 + 4 * k + 3, hk4⟩ _ _)
        (mmTransition v ⟨1 + 4 * k + 3, hk4⟩ _ _)
      rw [mmTransition_sub3 v hk_lt hk4, mmTransition_sub3 v hk_lt hk4, hact]
      cases hb : (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3) hk3 v).active
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hmy, hact, hmat, hnbr, fun h ↦ absurd (hact.symm.trans h) (by rw [hb]; decide)⟩
      · obtain ⟨_, _, hconf, hpend⟩ := hact_imp (hact.trans hb)
        simp only [↓reduceIte, hmy, hmat, hnbr, hconf, hpend]
        cases (execBroadcastCongestState G P nodeID r₂ (1 + 4 * k + 3) hk3 v).confirmToSend <;>
          simp [SameFields]
    intro v
    exact ⟨(hsame4 v).2.1, (hsame4 v).2.2.1, (hsame4 v).2.2.2.1⟩

end MMIterationAnalysis

end Papers.arxiv_2303_15346
