module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11734.TemporalReachability

/-!
# Journey Reconstruction with Successor Pointers and Figure 1 Witness

This module formalizes `reconstruct_journey(u, v, t₁, t₂)` (`main.tex:327, 343-344`) on top of
`CompactTTC` by maintaining a first-hop successor pointer per minimal interval, and verifies
the concrete 4-vertex temporal graph and Timed Transitive Closure of **Figure 1**
(`fig:timed-transitive-closure`, `main.tex:274-310`).

## Main definitions

- `CompactTTCWithSucc`, `CompactTTCWithSucc.SuccInvariant`, `CompactTTCWithSucc.addContactM`,
  `CompactTTCWithSucc.reconstructJourneyM`.
- `fig1Graph`, `fig1TTC`: Figure 1 temporal graph and TTC built via unsorted `addContactM`.

## Main results

- `CompactTTCWithSucc.addContactM_spec`: preserves both `CompactTTC.Invariant` and
  `SuccInvariant` in `O(n² log τ)` worst-case time under unsorted contact insertions.
- `CompactTTCWithSucc.reconstructJourneyM_spec`: returns a verified temporal journey of length
  `k` within `[t₁, t₂]` iff one exists, in `O(k log τ)` worst-case time.
- `figure1_witness`: non-degenerate witness verifying Figure 1 (`main.tex:274-310`).
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

/-! ### Journey Reconstruction with Successor Pointers (`main.tex:327, 343-344`) -/

/-- Compact TTC augmented with a first-hop successor pointer per minimal interval for
`reconstruct_journey(u, v, t₁, t₂)` (`main.tex:343-344`). `succ u v I = none` indicates a
direct contact `(u, v, I.dep)` with `I.arr = I.dep + δ`; `succ u v I = some w` indicates a
first hop `(u, w, I.dep)` followed by reachability from `w` to `v` within `[I.dep + δ, I.arr]`. -/
@[ext]
structure CompactTTCWithSucc (n : ℕ) where
  /-- Underlying compact timed transitive closure. -/
  ttc : CompactTTC n
  /-- Successor pointer for each interval stored at `(u, v)`. -/
  succ : Fin n → Fin n → TimeInterval → Option (Fin n)

namespace CompactTTCWithSucc

/-- Empty compact TTC with successor pointers. -/
@[expose] def empty (n : ℕ) : CompactTTCWithSucc n :=
  ⟨CompactTTC.empty n, fun _ _ _ => none⟩

/-- Validity of the successor pointers with respect to `G`: every minimal interval `I` stored
in `T.ttc.table u v` has a valid first-hop witness. -/
@[expose] def SuccInvariant {n : ℕ} (G : TemporalGraph (Fin n)) (T : CompactTTCWithSucc n) :
    Prop :=
  ∀ (u v : Fin n) (I : TimeInterval), I ∈ (T.ttc.table u v).intervals →
    match T.succ u v I with
    | none => ⟨u, v, I.dep⟩ ∈ G.contacts ∧ I.arr = I.dep + G.latency
    | some w =>
        ⟨u, w, I.dep⟩ ∈ G.contacts ∧ ReachableWithin G w v (I.dep + G.latency) I.arr

theorem succInvariant_empty {n : ℕ} (τ δ : ℕ) :
    SuccInvariant (TemporalGraph.empty (V := Fin n) τ δ) (empty n) := by
  intro u v I hI
  simp [empty, CompactTTC.empty_table, CompactIntervalSet.intervals_empty] at hI

/-- Successor table update matching `candidateInterval` when inserting `(u, v, t)`. -/
@[expose] def updateSucc {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval)
    (oldSucc : Fin n → Fin n → TimeInterval → Option (Fin n)) :
    Fin n → Fin n → TimeInterval → Option (Fin n) :=
  fun x y I =>
    match CompactTTC.candidateInterval u v t δ prevs nexts x y with
    | some Ic =>
        if I = Ic then
          if x = u then
            if y = v then none else some v
          else
            match prevs x with
            | some Ix =>
                match oldSucc x u Ix with
                | none => some u
                | some w => some w
            | none => oldSucc x y I
        else oldSucc x y I
    | none => oldSucc x y I

/-- Unsorted `add_contact(u, v, t)` updating both `ttc` and `succ` in `O(n² log τ)` worst-case
time (`main.tex:334-338, 343`). -/
@[expose] def addContactM {n : ℕ} (m l δ : ℕ) (T : CompactTTCWithSucc n)
    (u v : Fin n) (t : ℕ) : TimeM ℕ (CompactTTCWithSucc n) := do
  let prevs ← T.ttc.computePrevsM u t
  let nexts ← T.ttc.computeNextsM v (t + δ)
  let ttc' ← T.ttc.applyCandidateUpdatesM m l u v t δ prevs nexts
  pure ⟨ttc', updateSucc u v t δ prevs nexts T.succ⟩

/-- Correctness, successor-invariant preservation, and `O(n² log τ)` worst-case time bound for
`CompactTTCWithSucc.addContactM`. -/
theorem addContactM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hG : G.Valid) {T : CompactTTCWithSucc n}
    (hT : CompactTTC.Invariant m l G T.ttc) (hS : SuccInvariant G T)
    (u v : Fin n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.lifetime) :
    CompactTTC.Invariant m l (G.addContact u v t)
      (T.addContactM m l G.latency u v t).ret.ttc ∧
    SuccInvariant (G.addContact u v t) (T.addContactM m l G.latency u v t).ret ∧
    (T.addContactM m l G.latency u v t).time ≤
      (131 * m + 107 * l + 125) * n * n * (Nat.log 2 G.lifetime + 1) := by
  have hp := CompactTTC.computePrevsM_spec hm hl hT u t
  have hn := CompactTTC.computeNextsM_spec hm hl hT v (t + G.latency)
  have ha := CompactTTC.applyCandidateUpdatesM_spec hm hl hG hT u v ht1 ht2 hp.1 hn.1
  have hbase := CompactTTC.addContactM_spec hm hl hG hT u v ht1 ht2
  unfold addContactM
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
  have htime : (T.ttc.computePrevsM u t).time +
      ((T.ttc.computeNextsM v (t + G.latency)).time +
        (T.ttc.applyCandidateUpdatesM m l u v t G.latency (T.ttc.computePrevsM u t).ret
          (T.ttc.computeNextsM v (t + G.latency)).ret).time) ≤
      (131 * m + 107 * l + 125) * n * n * (Nat.log 2 G.lifetime + 1) := by
    rw [← CompactTTC.addContactM_time]; exact hbase.2
  refine ⟨ha.1, ?_, htime⟩
  set prevs := (T.ttc.computePrevsM u t).ret
  set nexts := (T.ttc.computeNextsM v (t + G.latency)).ret
  have hsub : G.contacts ⊆ (G.addContact u v t).contacts :=
    fun c hc => Finset.mem_insert_of_mem hc
  have hcmem : (⟨u, v, t⟩ : Contact (Fin n)) ∈ (G.addContact u v t).contacts :=
    Finset.mem_insert_self _ _
  have hold_valid : ∀ (x y : Fin n) (I : TimeInterval), I ∈ (T.ttc.table x y).intervals →
      match T.succ x y I with
      | none => ⟨x, y, I.dep⟩ ∈ (G.addContact u v t).contacts ∧ I.arr = I.dep + G.latency
      | some w => ⟨x, w, I.dep⟩ ∈ (G.addContact u v t).contacts ∧
          ReachableWithin (G.addContact u v t) w y (I.dep + G.latency) I.arr := by
    intro x y I hI
    have hs := hS x y I hI
    cases hsu : T.succ x y I with
    | none =>
        simp only [hsu] at hs
        exact ⟨hsub hs.1, hs.2⟩
    | some w =>
        simp only [hsu] at hs
        exact ⟨hsub hs.1, hs.2.mono_contacts hsub rfl⟩
  intro x y I hI
  rw [ha.2.1 x y] at hI
  dsimp only [updateSucc]
  cases hcand : CompactTTC.candidateInterval u v t G.latency prevs nexts x y with
  | none =>
      simp only [hcand] at hI ⊢
      exact hold_valid x y I hI
  | some Ic =>
      simp only [hcand] at hI ⊢
      by_cases hIeq : I = Ic
      · subst hIeq
        simp only [↓reduceIte]
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte]
          by_cases hyv : y = v
          · subst hyv
            rw [CompactTTC.candidateInterval_self] at hcand
            simp only [↓reduceIte, Option.some.injEq] at hcand ⊢
            subst hcand
            exact ⟨hcmem, rfl⟩
          · rw [CompactTTC.candidateInterval_left_eq _ _ _ _ _ _ hyv] at hcand
            simp only [hyv, ↓reduceIte]
            cases hny : nexts y with
            | none => simp [hny] at hcand
            | some Iy =>
                simp only [hny, Option.map_some, Option.some.injEq] at hcand
                subst hcand
                have hreach : ReachableWithin G v y (t + G.latency) Iy.arr :=
                  (CompactTTC.nexts_reach_iff hm hl hT hn.1 y Iy.arr).mpr ⟨Iy, hny, le_rfl⟩
                exact ⟨hcmem, hreach.mono_contacts hsub rfl⟩
        · simp only [hxu, ↓reduceIte]
          by_cases hyv : y = v
          · subst hyv
            rw [CompactTTC.candidateInterval_right_eq _ _ _ _ _ _ hxu] at hcand
            cases hpx : prevs x with
            | none => simp [hpx] at hcand
            | some Ix =>
                simp only [hpx, Option.map_some, Option.some.injEq] at hcand ⊢
                subst hcand
                have hIx_fp := (CompactIntervalSet.findPrevM_spec hm hl (hT x u).1
                  (hT.card_le_lifetime x u) t).2.2.1 Ix |>.mp (hp.1 x ▸ hpx)
                have hIx_succ := hS x u Ix hIx_fp.1
                have hrest_reach : ReachableWithin (G.addContact u y t) u y t (t + G.latency) :=
                  ReachableWithin.single hcmem
                cases hsu : T.succ x u Ix with
                | none =>
                    simp only [hsu] at hIx_succ
                    refine ⟨hsub hIx_succ.1, hrest_reach.weaken ?_ le_rfl⟩
                    change Ix.dep + G.latency ≤ t
                    have : Ix.dep + G.latency = Ix.arr := hIx_succ.2.symm
                    have := hIx_fp.2.1; omega
                | some w =>
                    simp only [hsu] at hIx_succ
                    refine ⟨hsub hIx_succ.1, ?_⟩
                    exact ((hIx_succ.2.weaken le_rfl hIx_fp.2.1).mono_contacts hsub rfl).trans
                      hrest_reach
          · rw [CompactTTC.candidateInterval_ne _ _ _ _ _ _ hxu hyv] at hcand
            cases hpx : prevs x with
            | none => simp [hpx] at hcand
            | some Ix =>
                cases hny : nexts y with
                | none => simp [hpx, hny] at hcand
                | some Iy =>
                    simp only [hpx, hny, Option.some.injEq] at hcand ⊢
                    subst hcand
                    have hIx_fp := (CompactIntervalSet.findPrevM_spec hm hl (hT x u).1
                      (hT.card_le_lifetime x u) t).2.2.1 Ix |>.mp (hp.1 x ▸ hpx)
                    have hIx_succ := hS x u Ix hIx_fp.1
                    have hvy : ReachableWithin G v y (t + G.latency) Iy.arr :=
                      (CompactTTC.nexts_reach_iff hm hl hT hn.1 y Iy.arr).mpr ⟨Iy, hny, le_rfl⟩
                    have hrest_reach : ReachableWithin (G.addContact u v t) u y t Iy.arr :=
                      (ReachableWithin.single hcmem).trans (hvy.mono_contacts hsub rfl)
                    cases hsu : T.succ x u Ix with
                    | none =>
                        simp only [hsu] at hIx_succ
                        refine ⟨hsub hIx_succ.1, hrest_reach.weaken ?_ le_rfl⟩
                        change Ix.dep + G.latency ≤ t
                        have : Ix.dep + G.latency = Ix.arr := hIx_succ.2.symm
                        have := hIx_fp.2.1; omega
                    | some w =>
                        simp only [hsu] at hIx_succ
                        refine ⟨hsub hIx_succ.1, ?_⟩
                        exact ((hIx_succ.2.weaken le_rfl hIx_fp.2.1).mono_contacts hsub rfl).trans
                          hrest_reach
      · simp only [hIeq, ↓reduceIte]
        exact hold_valid x y I (mem_insertNonNested_of_ne hI hIeq)

/-- Unfold successor pointers hop by hop using `findNextM` (`main.tex:343-344`). -/
@[expose] def reconstructFromM {n : ℕ} (T : CompactTTCWithSucc n) (δ : ℕ) (v : Fin n) :
    ℕ → Fin n → ℕ → ℕ → TimeM ℕ (Option (List (Contact (Fin n))))
  | 0, _, _, _ => pure none
  | fuel + 1, cur, dep, arr => do
      TimeM.tick 1
      match T.succ cur v ⟨dep, arr⟩ with
      | none => pure (some [⟨cur, v, dep⟩])
      | some w => do
          let optI ← (T.ttc.table w v).findNextM (dep + δ)
          match optI with
          | none => pure none
          | some I' =>
              if I'.arr ≤ arr then do
                let rest ← reconstructFromM T δ v fuel w I'.dep I'.arr
                pure (rest.map (⟨cur, w, dep⟩ :: ·))
              else
                pure none

/-- `reconstruct_journey(u, v, t₁, t₂)` (`main.tex:327, 343-344`): returns a valid temporal
journey from `u` to `v` within `[t₁, t₂]` iff one exists, in `O(k log τ)` worst-case time
where `k` is the length of the reconstructed journey. -/
@[expose] def reconstructJourneyM {n : ℕ} (T : CompactTTCWithSucc n) (δ : ℕ)
    (u v : Fin n) (t₁ t₂ : ℕ) : TimeM ℕ (Option (List (Contact (Fin n)))) := do
  let optI ← (T.ttc.table u v).findNextM t₁
  match optI with
  | none => pure none
  | some I =>
      if I.arr ≤ t₂ then
        reconstructFromM T δ v (I.arr - I.dep + 1) u I.dep I.arr
      else
        pure none

private theorem reconstructFromM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hδ : 1 ≤ G.latency) {T : CompactTTCWithSucc n}
    (hT : CompactTTC.Invariant m l G T.ttc) (hS : SuccInvariant G T) (v : Fin n) :
    ∀ (fuel : ℕ) (cur : Fin n) (dep arr : ℕ),
      (⟨dep, arr⟩ : TimeInterval) ∈ (T.ttc.table cur v).intervals →
      arr - dep < fuel →
      ∃ J, (reconstructFromM T G.latency v fuel cur dep arr).ret = some J ∧
        IsJourney G cur v J ∧
        journeyDeparture J = dep ∧
        journeyArrival G.latency J ≤ arr ∧
        1 ≤ J.length ∧
        (reconstructFromM T G.latency v fuel cur dep arr).time ≤
          (J.length - 1) * ((4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) + 1) + 1
  | 0, _, _, _, _, hfuel => by omega
  | fuel + 1, cur, dep, arr, hI, hfuel => by
      have hs := hS cur v ⟨dep, arr⟩ hI
      unfold reconstructFromM
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      cases hsu : T.succ cur v ⟨dep, arr⟩ with
      | none =>
          simp only [hsu] at hs
          simp only [TimeM.ret_pure, TimeM.time_pure]
          refine ⟨[⟨cur, v, dep⟩], rfl, ⟨List.cons_ne_nil _ _, rfl, rfl, ?_, trivial⟩,
            rfl, ?_, le_rfl, by simp⟩
          · intro c hc; simp only [List.mem_singleton] at hc; rw [hc]; exact hs.1
          · rw [journeyArrival_singleton, hs.2]
      | some w =>
          simp only [hsu] at hs
          have hfn := CompactIntervalSet.findNextM_spec hm hl (hT w v).1
            (hT.card_le_lifetime w v) (dep + G.latency)
          have hex := CompactIntervalSet.exists_subInterval_iff_findNextM hm hl (hT w v).1
            (hT.card_le_lifetime w v) (dep + G.latency) arr
          have hexI : ∃ I', ((T.ttc.table w v).findNextM (dep + G.latency)).ret = some I' ∧
              I'.arr ≤ arr := hex.mp (((hT w v).2.2 (dep + G.latency) arr).mp hs.2)
          rcases hexI with ⟨I', hopt, hI'arr⟩
          have hI'sp := (hfn.2.2.1 I').mp hopt
          have hI'le := hT.dep_le_arr w v hI'sp.1
          have hfuel' : I'.arr - I'.dep < fuel := by
            have := hI'sp.2.1; omega
          have hrec := reconstructFromM_spec hm hl hδ hT hS v fuel w I'.dep I'.arr hI'sp.1 hfuel'
          rcases hrec with ⟨rest, hret, hJrest, hdep_r, harr_r, hlen_r, htime_r⟩
          simp only [hopt, hI'arr, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hret,
            Option.map_some, TimeM.time_bind, TimeM.time_pure]
          rcases hJrest with ⟨hne_r, hw_r, hv_r, hmem_r, hch_r⟩
          refine ⟨⟨cur, w, dep⟩ :: rest, rfl, ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩,
            rfl, ?_, by simp, ?_⟩
          · rw [List.getLast_cons hne_r]; exact hv_r
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact hs.1
            · exact hmem_r c hc
          · cases rest with
            | nil => exact absurd rfl hne_r
            | cons c₂ rest' =>
                simp only [List.head_cons] at hw_r
                rw [journeyDeparture_cons] at hdep_r
                exact ⟨hw_r.symm, by dsimp only; have := hI'sp.2.1; omega, hch_r⟩
          · rw [journeyArrival_eq_getLast G.latency (List.cons_ne_nil _ _),
              List.getLast_cons hne_r, ← journeyArrival_eq_getLast G.latency hne_r]
            exact harr_r.trans hI'arr
          · set C := (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) + 1
            have hstep : rest.length * C + 1 = (rest.length - 1) * C + C + 1 := by
              cases hr : rest.length with
              | zero => omega
              | succ k => simp [Nat.add_mul]
            simp only [List.length_cons, Nat.add_sub_cancel]
            have hfn_t := hfn.2.2.2
            omega

/-- **Correctness and `O(k log τ)` worst-case time bound for `reconstruct_journey`**
(`main.tex:327, 343-344`). -/
theorem reconstructJourneyM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hδ : 1 ≤ G.latency) {T : CompactTTCWithSucc n}
    (hT : CompactTTC.Invariant m l G T.ttc) (hS : SuccInvariant G T)
    (u v : Fin n) (t₁ t₂ : ℕ) :
    ((T.reconstructJourneyM G.latency u v t₁ t₂).ret = none ↔
      ¬ ReachableWithin G u v t₁ t₂) ∧
    (∀ J, (T.reconstructJourneyM G.latency u v t₁ t₂).ret = some J →
      IsJourney G u v J ∧
      t₁ ≤ journeyDeparture J ∧
      journeyArrival G.latency J ≤ t₂ ∧
      1 ≤ J.length ∧
      (T.reconstructJourneyM G.latency u v t₁ t₂).time ≤
        J.length * ((4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) + 1)) ∧
    ((T.reconstructJourneyM G.latency u v t₁ t₂).ret = none →
      (T.reconstructJourneyM G.latency u v t₁ t₂).time ≤
        (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1)) := by
  have hfn := CompactIntervalSet.findNextM_spec hm hl (hT u v).1 (hT.card_le_lifetime u v) t₁
  have hex := CompactIntervalSet.exists_subInterval_iff_findNextM hm hl (hT u v).1
    (hT.card_le_lifetime u v) t₁ t₂
  unfold reconstructJourneyM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  cases hopt : ((T.ttc.table u v).findNextM t₁).ret with
  | none =>
      simp only [TimeM.ret_pure, TimeM.time_pure, true_iff, reduceCtorEq, false_imp_iff,
        implies_true, true_and]
      refine ⟨?_, fun _ => hfn.2.2.2⟩
      rw [(hT u v).2.2 t₁ t₂, hex, hopt]
      rintro ⟨I, hcontra, _⟩; cases hcontra
  | some I =>
      by_cases hle : I.arr ≤ t₂
      · have hIsp := (hfn.2.2.1 I).mp hopt
        have hrec := reconstructFromM_spec hm hl hδ hT hS v (I.arr - I.dep + 1) u I.dep I.arr
          hIsp.1 (by omega)
        rcases hrec with ⟨J, hret, hJ, hdep, harr, hlen, htime⟩
        simp only [hle, ↓reduceIte, hret, reduceCtorEq, false_iff, not_not, Option.some.injEq]
        refine ⟨?_, ?_, fun h => False.elim h⟩
        · exact ⟨J, hJ, hdep ▸ hIsp.2.1, harr.trans hle⟩
        · intro J' hEq; subst hEq
          refine ⟨hJ, hdep ▸ hIsp.2.1, harr.trans hle, hlen, ?_⟩
          set C := (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) + 1
          have hmul : J.length * C = (J.length - 1) * C + C := by
            cases hj : J.length with
            | zero => omega
            | succ k => simp [Nat.add_mul]
          have hfn_t := hfn.2.2.2
          omega
      · simp only [hle, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, true_iff,
          reduceCtorEq, false_imp_iff, implies_true, true_and]
        refine ⟨?_, fun _ => hfn.2.2.2⟩
        rw [(hT u v).2.2 t₁ t₂, hex, hopt]
        rintro ⟨I', heq, hI'le⟩; cases heq; exact hle hI'le

end CompactTTCWithSucc

/-! ### Non-Degenerate Witness: Figure 1 (`fig:timed-transitive-closure`, `main.tex:274-310`) -/

/-- The 4-vertex temporal graph of Figure 1 (`main.tex:276-291`) with `a = 0, b = 1, c = 2, d = 3`,
`τ = 5`, `δ = 1`, built by inserting its 5 contacts in **unsorted** timestamp order
`5, 3, 1, 4, 2`. -/
@[expose] def fig1Graph : TemporalGraph (Fin 4) :=
  (((((TemporalGraph.empty 5 1).addContact 2 3 5).addContact 1 3 3).addContact 0 1 1).addContact
    2 0 4).addContact 0 1 2

/-- Compact TTC with successor pointers for Figure 1 constructed by 5 unsorted `addContactM`
calls (`m = 4, l = 4`). -/
@[expose] def fig1TTC : CompactTTCWithSucc 4 :=
  let T₁ := ((CompactTTCWithSucc.empty 4).addContactM 4 4 1 2 3 5).ret
  let T₂ := (T₁.addContactM 4 4 1 1 3 3).ret
  let T₃ := (T₂.addContactM 4 4 1 0 1 1).ret
  let T₄ := (T₃.addContactM 4 4 1 2 0 4).ret
  (T₄.addContactM 4 4 1 0 1 2).ret

private theorem fig1_mem_contacts_iff (c : Contact (Fin 4)) :
    c ∈ fig1Graph.contacts ↔
      c = ⟨0, 1, 2⟩ ∨ c = ⟨2, 0, 4⟩ ∨ c = ⟨0, 1, 1⟩ ∨ c = ⟨1, 3, 3⟩ ∨ c = ⟨2, 3, 5⟩ := by
  simp [fig1Graph, TemporalGraph.addContact_contacts, TemporalGraph.empty_contacts]

private theorem fig1_latency : fig1Graph.latency = 1 := rfl

private theorem fig1_journey_0_3_cases {J : List (Contact (Fin 4))}
    (hJ : IsJourney fig1Graph 0 3 J) :
    J = [⟨0, 1, 2⟩, ⟨1, 3, 3⟩] ∨ J = [⟨0, 1, 1⟩, ⟨1, 3, 3⟩] := by
  rcases hJ with ⟨hne, hsrc, hdst, hmem, hch⟩
  cases J with
  | nil => exact absurd rfl hne
  | cons c₁ rest =>
      simp only [List.head_cons] at hsrc
      have hc1 := (fig1_mem_contacts_iff c₁).mp (hmem c₁ List.mem_cons_self)
      rcases hc1 with rfl | rfl | rfl | rfl | rfl
      · cases rest with
        | nil => simp at hdst
        | cons c₂ rest₂ =>
            have hc2 := (fig1_mem_contacts_iff c₂).mp
              (hmem c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
            rcases hc2 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hch.1 (by decide)
            · exact absurd hch.1 (by decide)
            · exact absurd hch.1 (by decide)
            · cases rest₂ with
              | nil => exact Or.inl rfl
              | cons c₃ _ =>
                  have hc3 := (fig1_mem_contacts_iff c₃).mp
                    (hmem c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  rcases hc3 with rfl | rfl | rfl | rfl | rfl <;>
                    exact absurd hch.2.2.1 (by decide)
            · exact absurd hch.1 (by decide)
      · exact absurd hsrc (by decide)
      · cases rest with
        | nil => simp at hdst
        | cons c₂ rest₂ =>
            have hc2 := (fig1_mem_contacts_iff c₂).mp
              (hmem c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
            rcases hc2 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hch.1 (by decide)
            · exact absurd hch.1 (by decide)
            · exact absurd hch.1 (by decide)
            · cases rest₂ with
              | nil => exact Or.inr rfl
              | cons c₃ _ =>
                  have hc3 := (fig1_mem_contacts_iff c₃).mp
                    (hmem c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  rcases hc3 with rfl | rfl | rfl | rfl | rfl <;>
                    exact absurd hch.2.2.1 (by decide)
            · exact absurd hch.1 (by decide)
      · exact absurd hsrc (by decide)
      · exact absurd hsrc (by decide)

private theorem fig1_reach_0_3_iff (t₁ t₂ : ℕ) :
    ReachableWithin fig1Graph 0 3 t₁ t₂ ↔ t₁ ≤ 2 ∧ 4 ≤ t₂ := by
  constructor
  · rintro ⟨J, hJ, hd, ha⟩
    rcases fig1_journey_0_3_cases hJ with rfl | rfl
    · rw [journeyDeparture_cons] at hd
      rw [fig1_latency, journeyArrival_cons_cons, journeyArrival_singleton] at ha
      exact ⟨hd, ha⟩
    · rw [journeyDeparture_cons] at hd
      rw [fig1_latency, journeyArrival_cons_cons, journeyArrival_singleton] at ha
      dsimp only at hd
      exact ⟨by omega, ha⟩
  · rintro ⟨ht1, ht2⟩
    refine ⟨[⟨0, 1, 2⟩, ⟨1, 3, 3⟩], ⟨List.cons_ne_nil _ _, rfl, rfl, ?_, ?_⟩, ht1, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rw [fig1_mem_contacts_iff]
      rcases hc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact ⟨rfl, by rw [fig1_latency], trivial⟩
    · rw [fig1_latency, journeyArrival_cons_cons, journeyArrival_singleton]
      exact ht2

/-- Non-degenerate witness verifying **Figure 1** (`fig:timed-transitive-closure`,
`main.tex:274-310`): unsorted insertion of the 5 contacts preserves `CompactTTC.Invariant` and
`SuccInvariant`, discards `[1, 4]` in favor of `[2, 4]` on `(a, d)`, answers `can_reach` and
`is_connected` faithfully, and reconstructs the concrete 2-hop journey
`⟨(a, b, 2), (b, d, 3)⟩`. -/
theorem figure1_witness :
    fig1Graph.Valid ∧
    CompactTTC.Invariant 4 4 fig1Graph fig1TTC.ttc ∧
    CompactTTCWithSucc.SuccInvariant fig1Graph fig1TTC ∧
    (fig1TTC.ttc.table 0 3).intervals = {⟨2, 4⟩} ∧
    (fig1TTC.ttc.canReachM 0 3 1 4).ret = true ∧
    (fig1TTC.ttc.canReachM 0 3 3 4).ret = false ∧
    (fig1TTC.ttc.isConnectedM 1 6).ret = false ∧
    (fig1TTC.reconstructJourneyM 1 0 3 1 4).ret = some [⟨0, 1, 2⟩, ⟨1, 3, 3⟩] := by
  let G0 : TemporalGraph (Fin 4) := TemporalGraph.empty 5 1
  let G1 := G0.addContact 2 3 5
  let G2 := G1.addContact 1 3 3
  let G3 := G2.addContact 0 1 1
  let G4 := G3.addContact 2 0 4
  have hG0 : G0.Valid := TemporalGraph.valid_empty (by omega)
  have hG1 : G1.Valid := hG0.addContact 2 3 (by omega) (show 5 ≤ 5 from le_rfl)
  have hG2 : G2.Valid := hG1.addContact 1 3 (by omega) (show 3 ≤ 5 from by omega)
  have hG3 : G3.Valid := hG2.addContact 0 1 (by omega) (show 1 ≤ 5 from by omega)
  have hG4 : G4.Valid := hG3.addContact 2 0 (by omega) (show 4 ≤ 5 from by omega)
  have hG5 : fig1Graph.Valid := hG4.addContact 0 1 (by omega) (show 2 ≤ 5 from by omega)
  have hI0 : CompactTTC.Invariant 4 4 G0 (CompactTTCWithSucc.empty 4).ttc :=
    CompactTTC.invariant_empty 4 4 5 1
  have hS0 : CompactTTCWithSucc.SuccInvariant G0 (CompactTTCWithSucc.empty 4) :=
    CompactTTCWithSucc.succInvariant_empty 5 1
  have h1 := CompactTTCWithSucc.addContactM_spec (m := 4) (l := 4) (by omega) (by omega)
    hG0 hI0 hS0 2 3 (t := 5) (by omega) (show 5 ≤ 5 from le_rfl)
  have h2 := CompactTTCWithSucc.addContactM_spec (m := 4) (l := 4) (by omega) (by omega)
    hG1 h1.1 h1.2.1 1 3 (t := 3) (by omega) (show 3 ≤ 5 from by omega)
  have h3 := CompactTTCWithSucc.addContactM_spec (m := 4) (l := 4) (by omega) (by omega)
    hG2 h2.1 h2.2.1 0 1 (t := 1) (by omega) (show 1 ≤ 5 from by omega)
  have h4 := CompactTTCWithSucc.addContactM_spec (m := 4) (l := 4) (by omega) (by omega)
    hG3 h3.1 h3.2.1 2 0 (t := 4) (by omega) (show 4 ≤ 5 from by omega)
  have h5 := CompactTTCWithSucc.addContactM_spec (m := 4) (l := 4) (by omega) (by omega)
    hG4 h4.1 h4.2.1 0 1 (t := 2) (by omega) (show 2 ≤ 5 from by omega)
  have hInv : CompactTTC.Invariant 4 4 fig1Graph fig1TTC.ttc := h5.1
  have hSucc : CompactTTCWithSucc.SuccInvariant fig1Graph fig1TTC := h5.2.1
  have h03_int : (fig1TTC.ttc.table 0 3).intervals = {⟨2, 4⟩} := by
    have hmem24 : (⟨2, 4⟩ : TimeInterval) ∈ (fig1TTC.ttc.table 0 3).intervals := by
      have hr : ReachableWithin fig1Graph 0 3 2 4 := (fig1_reach_0_3_iff 2 4).mpr ⟨le_rfl, le_rfl⟩
      rcases ((hInv 0 3).2.2 2 4).mp hr with ⟨I, hI, hsub⟩
      have hrI : ReachableWithin fig1Graph 0 3 I.dep I.arr :=
        ((hInv 0 3).2.2 I.dep I.arr).mpr ⟨I, hI, TimeInterval.subInterval_refl I⟩
      have hbd := (fig1_reach_0_3_iff I.dep I.arr).mp hrI
      have hEq : I = ⟨2, 4⟩ := TimeInterval.ext
        (by have := hsub.1; dsimp only at this ⊢; omega)
        (by have := hsub.2; dsimp only at this ⊢; omega)
      rwa [← hEq]
    ext I
    simp only [Finset.mem_singleton]
    constructor
    · intro hI
      have hrI : ReachableWithin fig1Graph 0 3 I.dep I.arr :=
        ((hInv 0 3).2.2 I.dep I.arr).mpr ⟨I, hI, TimeInterval.subInterval_refl I⟩
      have hbd := (fig1_reach_0_3_iff I.dep I.arr).mp hrI
      exact ((hInv 0 3).1.isNonNested ⟨2, 4⟩ hmem24 I hI ⟨hbd.1, hbd.2⟩).symm
    · rintro rfl; exact hmem24
  have hcr14 : (fig1TTC.ttc.canReachM 0 3 1 4).ret = true :=
    ((CompactTTC.canReachM_spec (by omega) (by omega) hInv 0 3 1 4).1).mpr
      ((fig1_reach_0_3_iff 1 4).mpr ⟨by omega, le_rfl⟩)
  have hcr34 : (fig1TTC.ttc.canReachM 0 3 3 4).ret = false := by
    cases hb : (fig1TTC.ttc.canReachM 0 3 3 4).ret with
    | false => rfl
    | true =>
        have hr := ((CompactTTC.canReachM_spec (by omega) (by omega) hInv 0 3 3 4).1).mp hb
        have hbd := (fig1_reach_0_3_iff 3 4).mp hr
        omega
  have hisc : (fig1TTC.ttc.isConnectedM 1 6).ret = false := by
    cases hb : (fig1TTC.ttc.isConnectedM 1 6).ret with
    | false => rfl
    | true =>
        have hc := ((CompactTTC.isConnectedM_spec (by omega) (by omega) hInv 1 6).1).mp hb
        rcases hc 3 0 (by decide) with ⟨J, ⟨hne, hsrc, _, hmem, _⟩, _, _⟩
        have hfirst := (fig1_mem_contacts_iff (J.head hne)).mp (hmem _ (List.head_mem hne))
        rcases hfirst with heq | heq | heq | heq | heq <;>
          (rw [heq] at hsrc; exact absurd hsrc (by decide))
  have hrec : (fig1TTC.reconstructJourneyM 1 0 3 1 4).ret = some [⟨0, 1, 2⟩, ⟨1, 3, 3⟩] := by
    have hsp := CompactTTCWithSucc.reconstructJourneyM_spec (by omega) (by omega) hG5.1
      hInv hSucc 0 3 1 4
    have hfn := CompactIntervalSet.findNextM_spec (by omega) (by omega) (hInv 0 3).1
      (hInv.card_le_lifetime 0 3) 1
    have hfn24 : ((fig1TTC.ttc.table 0 3).findNextM 1).ret = some ⟨2, 4⟩ := by
      rw [hfn.2.2.1 ⟨2, 4⟩, h03_int]
      exact ⟨Finset.mem_singleton_self _, by decide, fun I' hI' _ => by
        rw [Finset.mem_singleton.mp hI']; exact ⟨le_rfl, le_rfl⟩⟩
    have hnotnone : (fig1TTC.reconstructJourneyM 1 0 3 1 4).ret ≠ none := by
      intro hnone
      exact (hsp.1.mp hnone) ((fig1_reach_0_3_iff 1 4).mpr ⟨by omega, le_rfl⟩)
    cases hret : (fig1TTC.reconstructJourneyM 1 0 3 1 4).ret with
    | none => exact absurd hret hnotnone
    | some J =>
        have hJ := hsp.2.1 J hret
        have hdep2 : journeyDeparture J = 2 := by
          unfold CompactTTCWithSucc.reconstructJourneyM at hret
          simp only [TimeM.ret_bind, hfn24, show (4 : ℕ) ≤ 4 from le_rfl, ↓reduceIte] at hret
          have hrf := CompactTTCWithSucc.reconstructFromM_spec (by omega) (by omega) hG5.1
            hInv hSucc 3 (4 - 2 + 1) 0 2 4 (by rw [h03_int]; exact Finset.mem_singleton_self _)
            (by omega)
          rcases hrf with ⟨J', hret', _, hdep', _, _, _⟩
          have heqJ : J' = J := Option.some.inj (hret'.symm.trans hret)
          rw [← heqJ]; exact hdep'
        rcases fig1_journey_0_3_cases hJ.1 with rfl | rfl
        · rfl
        · rw [journeyDeparture_cons] at hdep2; simp at hdep2
  exact ⟨hG5, hInv, hSucc, h03_int, hcr14, hcr34, hisc, hrec⟩

end Papers.arxiv_2308_11734
