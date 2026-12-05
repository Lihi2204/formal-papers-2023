module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.GossipBase

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Flattening Gossip Rounds into FLP Execution Segments

Flattens per-round simulated FLP batches of `gossipCompile` into valid finite FLP execution
segments for Section 3.2.2 (`FLP ≤ fail-to-receive`, `main.tex:357-366`) of Eli Gafni and
Giuliano Losa, *"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`).

## Main definitions

- `gossipActivePool`, `activeGossipState`, `activeMask`, `roundFlpConfig`: boundary FLP
  configurations under an optional single-process crash mask.

## Main results

- `gossip_round_segment`: flattens one round of active processes' simulated FLP steps.
- `gossip_finite_prefix`: flattens any finite prefix of `T` rounds into a valid FLP prefix.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Flattening Gossip Round Batches into Genuine FLP Executions -/

/-- Exact pool of in-flight simulated FLP messages for a finite active-process execution up to
round `r`, where `active : ℕ → Finset P` is antitone (`active (r + 1) ⊆ active r`). -/
@[expose] noncomputable def gossipActivePool {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (active : ℕ → Finset P) (delivAt : P → Finset (MsgId P)) (r : ℕ) :
    Multiset (FlpMsg P M) :=
  ((List.range r).foldl (fun acc r' =>
    acc + ((active r').val.bind fun s =>
      Multiset.ofList ((roundCreated A inp adv r' s).filter
        fun tm => decide (tm.id ∉ delivAt tm.dest)))
  ) 0).map TaggedMsg.toFlpMsg

/-- At round `0`, `gossipActivePool` is empty. -/
@[simp] theorem gossipActivePool_zero {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (active : ℕ → Finset P) (delivAt : P → Finset (MsgId P)) :
    gossipActivePool A inp adv active delivAt 0 = 0 := rfl

/-- Membership characterization for `gossipActivePool`. -/
theorem mem_gossipActivePool_iff {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] {A : FlpAlg P V S M} {inp : P → V} {adv : FtrAdv P}
    {active : ℕ → Finset P} {delivAt : P → Finset (MsgId P)} {R : ℕ} {m : FlpMsg P M} :
    m ∈ gossipActivePool A inp adv active delivAt R ↔
      ∃ tm, tm.toFlpMsg = m ∧ ∃ r₁ < R, ∃ s ∈ active r₁,
        tm ∈ roundCreated A inp adv r₁ s ∧ tm.id ∉ delivAt tm.dest := by
  unfold gossipActivePool
  rw [Multiset.mem_map]
  have hFold : ∀ k (tm : TaggedMsg P M),
      tm ∈ (List.range k).foldl (fun acc r' =>
        acc + ((active r').val.bind fun s =>
          Multiset.ofList ((roundCreated A inp adv r' s).filter
            fun x => decide (x.id ∉ delivAt x.dest)))) 0 ↔
      ∃ r₁ < k, ∃ s ∈ active r₁, tm ∈ roundCreated A inp adv r₁ s ∧ tm.id ∉ delivAt tm.dest := by
    intro k tm
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Multiset.mem_add,
        ihk, Multiset.mem_bind]
      constructor
      · rintro (⟨r₁, hr₁, s, hs, hcr, hnd⟩ | ⟨s, hs, hFilt⟩)
        · exact ⟨r₁, Nat.lt_succ_of_lt hr₁, s, hs, hcr, hnd⟩
        · rw [Multiset.mem_coe, List.mem_filter] at hFilt
          exact ⟨k, Nat.lt_succ_self k, s, hs, hFilt.1, of_decide_eq_true hFilt.2⟩
      · rintro ⟨r₁, hr₁, s, hs, hcr, hnd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr₁ with hlt | rfl
        · exact Or.inl ⟨r₁, hlt, s, hs, hcr, hnd⟩
        · right
          exact ⟨s, hs, Multiset.mem_coe.mpr (List.mem_filter.mpr ⟨hcr, decide_eq_true hnd⟩)⟩
  constructor
  · rintro ⟨tm, htm, rfl⟩; exact ⟨tm, rfl, (hFold R tm).mp htm⟩
  · rintro ⟨tm, rfl, h⟩; exact ⟨tm, (hFold R tm).mpr h, rfl⟩

/-- Effective `GossipState` of process `p` at round `r` under an antitone active-process mask
`active`: equals `(c r p).internal` while active, frozen at its crash round otherwise. -/
@[expose] noncomputable def activeGossipState {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (crash : Option (P × ℕ)) (r : ℕ) (p : P) : GossipState P V S M :=
  match crash with
  | none => ((gossipCompile A).ftrExec inp adv r p).internal
  | some (f, cR) =>
    if p = f then ((gossipCompile A).ftrExec inp adv (min r cR) p).internal
    else ((gossipCompile A).ftrExec inp adv r p).internal

/-- `activeGossipState` with no crash equals the underlying gossip state. -/
@[simp] theorem activeGossipState_none {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (r : ℕ) (p : P) :
    activeGossipState A inp adv none r p = ((gossipCompile A).ftrExec inp adv r p).internal := rfl

/-- `activeGossipState` for a non-crashed process `p ≠ f`. -/
theorem activeGossipState_some_ne {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    {f p : P} (cR r : ℕ) (hne : p ≠ f) :
    activeGossipState A inp adv (some (f, cR)) r p =
      ((gossipCompile A).ftrExec inp adv r p).internal := by
  simp [activeGossipState, hne]

/-- `activeGossipState` for the crashed process `f` freezes at `min r cR`. -/
theorem activeGossipState_some_self {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (f : P) (cR r : ℕ) :
    activeGossipState A inp adv (some (f, cR)) r f =
      ((gossipCompile A).ftrExec inp adv (min r cR) f).internal := by
  simp [activeGossipState]

/-- Active process set at round `r` given an optional single crash `(f, cR)`: all processes in
rounds `< cR`, and `univ.erase f` in rounds `≥ cR`. -/
@[expose] def activeMask {P : Type u} [Fintype P] [DecidableEq P]
    (crash : Option (P × ℕ)) (r : ℕ) : Finset P :=
  match crash with
  | none => Finset.univ
  | some (f, cR) => if r < cR then Finset.univ else Finset.univ.erase f

/-- With no crash, every process is active in every round. -/
@[simp] theorem activeMask_none {P : Type u} [Fintype P] [DecidableEq P] (r : ℕ) :
    activeMask (P := P) none r = Finset.univ := rfl

/-- Before the crash round (`r < cR`), all processes are active. -/
theorem activeMask_some_lt {P : Type u} [Fintype P] [DecidableEq P] {f : P} {cR r : ℕ}
    (h : r < cR) : activeMask (some (f, cR)) r = Finset.univ := by
  simp [activeMask, h]

/-- At or after the crash round (`cR ≤ r`), all processes except `f` are active. -/
theorem activeMask_some_ge {P : Type u} [Fintype P] [DecidableEq P] {f : P} {cR r : ℕ}
    (h : cR ≤ r) : activeMask (some (f, cR)) r = Finset.univ.erase f := by
  simp [activeMask, Nat.not_lt.mpr h]

/-- Any process `p ≠ f` is active in every round under `some (f, cR)`. -/
theorem mem_activeMask_some_of_ne {P : Type u} [Fintype P] [DecidableEq P] {f p : P}
    (cR r : ℕ) (hne : p ≠ f) : p ∈ activeMask (some (f, cR)) r := by
  by_cases h : r < cR
  · rw [activeMask_some_lt h]; exact Finset.mem_univ p
  · rw [activeMask_some_ge (Nat.le_of_not_lt h)]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩

/-- Single-process batch execution helper: executes `acts` of process `p` starting from FLP config
`cfg₀` whose pool contains all delivered tagged messages as distinct elements, yielding a finite
list of FLP configurations and actions ending with `cfg₁`. -/
private theorem exec_batch_flp {P : Type u} {V : Type v} {S M : Type*}
    [DecidableEq P] (A : FlpAlg P V S M) (p : P) (v : V)
    (acts : List (Option (TaggedMsg P M)))
    (st : GossipState P V S M)
    (cfg₀ : FlpConfig P V S M) (remPool : Multiset (TaggedMsg P M))
    (hProc : cfg₀.proc p = ⟨v, st.sim, st.nativeOut⟩)
    (hPool : cfg₀.pool = (remPool + Multiset.ofList (acts.filterMap id)).map TaggedMsg.toFlpMsg)
    (hDest : ∀ tm, some tm ∈ acts → tm.dest = p) :
    ∃ (cs : Fin (acts.length + 1) → FlpConfig P V S M)
      (as : Fin acts.length → FlpAction P M),
      cs 0 = cfg₀ ∧
      (∀ i : Fin acts.length, A.Step (as i) (cs i.castSucc) (cs i.succ)) ∧
      (∀ i : Fin acts.length, (as i).1 = p ∧
        (as i).2 = (acts[i.val]).map TaggedMsg.toFlpMsg) ∧
      (cs (Fin.last acts.length)).proc =
        Function.update cfg₀.proc p
          ⟨v, (acts.foldl (gossipExecOne A p v) st).sim,
            (acts.foldl (gossipExecOne A p v) st).nativeOut⟩ ∧
      (cs (Fin.last acts.length)).pool =
        (remPool + Multiset.ofList (foldCreated A p v acts st)).map TaggedMsg.toFlpMsg := by
  induction acts generalizing st cfg₀ remPool with
  | nil =>
    refine ⟨fun _ => cfg₀, fun i => Fin.elim0 i, rfl, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, ?_, ?_⟩
    · funext q
      by_cases hq : q = p
      · subst hq; rw [Function.update_self, hProc]; rfl
      · rw [Function.update_of_ne hq]
    · simpa using hPool
  | cons a tl ih =>
    let res := A.step p v st.sim (a.map TaggedMsg.toFlpMsg)
    let newT := tagOutgoing p st.stepCount res.outgoing
    let st₁ := gossipExecOne A p v st a
    let cfg₁ : FlpConfig P V S M :=
      ⟨Function.update cfg₀.proc p ⟨v, res.nextInternal, writeOnce st.nativeOut res.nextOut⟩,
        (remPool + Multiset.ofList newT + Multiset.ofList (tl.filterMap id)).map
          TaggedMsg.toFlpMsg⟩
    have hStep0 : A.Step (p, a.map TaggedMsg.toFlpMsg) cfg₀ cfg₁ := by
      refine ⟨by simp [cfg₁, hProc, res], ?_⟩
      cases ha : a with
      | none =>
        dsimp only [cfg₁, newT, res]
        rw [hPool, hProc, ha]
        simp only [Option.map_none, List.filterMap_cons, id_eq, Multiset.map_add,
          multiset_map_tagOutgoing]
        ac_rfl
      | some tm =>
        have htmD : tm.dest = p := hDest tm (by rw [ha]; exact List.mem_cons_self ..)
        dsimp only [cfg₁, newT, res]
        simp only [Option.map_some]
        refine ⟨htmD, (remPool + Multiset.ofList (tl.filterMap id)).map TaggedMsg.toFlpMsg, ?_, ?_⟩
        · rw [hPool, ha]
          have hFM : List.filterMap id (some tm :: tl) = tm :: List.filterMap id tl := rfl
          rw [hFM]
          change Multiset.map TaggedMsg.toFlpMsg
            (remPool + (tm ::ₘ Multiset.ofList (tl.filterMap id))) = _
          rw [Multiset.add_cons, Multiset.map_cons, Multiset.map_add]
        · rw [hProc, ha]
          simp only [Option.map_some, Multiset.map_add, multiset_map_tagOutgoing]
          ac_rfl
    have hProc₁ : cfg₁.proc p = ⟨v, st₁.sim, st₁.nativeOut⟩ := by
      simp [cfg₁, st₁, res]
    rcases ih st₁ cfg₁ (remPool + Multiset.ofList newT) hProc₁ rfl
      (fun tm htm => hDest tm (List.mem_cons_of_mem _ htm)) with
      ⟨csTail, asTail, h0, hSteps, hActs, hEndProc, hEndPool⟩
    refine ⟨Fin.cons cfg₀ csTail, Fin.cons (p, a.map TaggedMsg.toFlpMsg) asTail, rfl, ?_, ?_, ?_,
      ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [Fin.cons_zero, Fin.cons_succ, h0] using hStep0
      · intro j
        simpa [Fin.cons_succ] using hSteps j
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [Fin.cons_zero]
      · intro j
        simpa [Fin.cons_succ] using hActs j
    · change (csTail (Fin.last tl.length)).proc = _
      rw [hEndProc]
      funext q
      by_cases hq : q = p
      · subst hq; simp [cfg₁, st₁]
      · simp [cfg₁, hq]
    · change (csTail (Fin.last tl.length)).pool = _
      rw [hEndPool, foldCreated_cons]
      simp only [Multiset.coe_add, add_assoc]
      rfl

/-- Concatenate two finite FLP execution segments sharing an endpoint. -/
private theorem concat_flp_segments {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    {A : FlpAlg P V S M} {n₁ n₂ : ℕ}
    {cs₁ : Fin (n₁ + 1) → FlpConfig P V S M} {as₁ : Fin n₁ → FlpAction P M}
    {cs₂ : Fin (n₂ + 1) → FlpConfig P V S M} {as₂ : Fin n₂ → FlpAction P M}
    (h₁ : ∀ i : Fin n₁, A.Step (as₁ i) (cs₁ i.castSucc) (cs₁ i.succ))
    (h₂ : ∀ i : Fin n₂, A.Step (as₂ i) (cs₂ i.castSucc) (cs₂ i.succ))
    (hJoin : cs₁ (Fin.last n₁) = cs₂ 0) :
    ∃ (cs : Fin (n₁ + n₂ + 1) → FlpConfig P V S M) (as : Fin (n₁ + n₂) → FlpAction P M),
      cs 0 = cs₁ 0 ∧
      cs (Fin.last (n₁ + n₂)) = cs₂ (Fin.last n₂) ∧
      (∀ i : Fin (n₁ + n₂), A.Step (as i) (cs i.castSucc) (cs i.succ)) ∧
      (∀ (act : FlpAction P M), (∃ i, as i = act) ↔ (∃ i, as₁ i = act) ∨ (∃ j, as₂ j = act)) := by
  let cs : Fin (n₁ + n₂ + 1) → FlpConfig P V S M := fun k =>
    if h : k.val < n₁ then cs₁ ⟨k.val, by omega⟩
    else cs₂ ⟨k.val - n₁, by omega⟩
  let as : Fin (n₁ + n₂) → FlpAction P M := fun k =>
    if h : k.val < n₁ then as₁ ⟨k.val, h⟩
    else as₂ ⟨k.val - n₁, by omega⟩
  refine ⟨cs, as, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : 0 < n₁
    · simp [cs, h0]
    · have hn1 : n₁ = 0 := by omega
      simp only [cs, Fin.val_zero, h0, ↓reduceDIte]
      have h0eq : (⟨0 - n₁, by omega⟩ : Fin (n₂ + 1)) = 0 := by ext; simp [hn1]
      rw [h0eq, ← hJoin]
      congr 1; ext; simp [hn1]
  · simp only [cs, Fin.val_last]
    have hNot : ¬ (n₁ + n₂ < n₁) := by omega
    rw [dite_eq_right hNot]
    congr 1; ext; simp
  · intro i
    by_cases hlt : i.val < n₁
    · have ha : as i = as₁ ⟨i.val, hlt⟩ := by simp [as, hlt]
      have hc1 : cs i.castSucc = cs₁ ⟨i.val, by omega⟩ := by simp [cs, hlt]
      have hc2 : cs i.succ = cs₁ ⟨i.val + 1, by omega⟩ := by
        by_cases hlt' : i.val + 1 < n₁
        · simp [cs, hlt']
        · have hEq : i.val + 1 = n₁ := by omega
          simp only [cs, Fin.val_succ, hlt', ↓reduceDIte]
          have hZ : (⟨i.val + 1 - n₁, by omega⟩ : Fin (n₂ + 1)) = 0 := by ext; dsimp; omega
          rw [hZ, ← hJoin]
          congr 1; ext; simp [hEq]
      rw [ha, hc1, hc2]
      exact h₁ ⟨i.val, hlt⟩
    · have hge : n₁ ≤ i.val := Nat.le_of_not_lt hlt
      have ha : as i = as₂ ⟨i.val - n₁, by omega⟩ := by simp [as, hlt]
      have hc1 : cs i.castSucc = cs₂ ⟨i.val - n₁, by omega⟩ := by simp [cs, hlt]
      have hc2 : cs i.succ = cs₂ ⟨i.val - n₁ + 1, by omega⟩ := by
        have hNot' : ¬ (i.val + 1 < n₁) := by omega
        simp only [cs, Fin.val_succ, hNot', ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [ha, hc1, hc2]
      exact h₂ ⟨i.val - n₁, by omega⟩
  · intro act
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < n₁
      · left; exact ⟨⟨i.val, hlt⟩, by simpa [as, hlt] using hi⟩
      · right; exact ⟨⟨i.val - n₁, by omega⟩, by simpa [as, hlt] using hi⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨⟨i.val, by omega⟩, by simpa [as, i.isLt] using hi⟩
      · refine ⟨⟨n₁ + j.val, by omega⟩, ?_⟩
        have hNot : ¬ (n₁ + j.val < n₁) := by omega
        simp only [as, hNot, ↓reduceDIte]
        convert hj using 2; ext; simp

/-- Soundness of one simulated round `r` under optional crash `crash`: assuming every message
delivered by an active process `p ∈ activeMask crash r` in round `r` was created by an active
process in some earlier round `< r`, all active processes' batches in round `r` flatten into a
single valid finite FLP segment from round `r`'s active FLP configuration to round `r + 1`'s! -/
@[expose] noncomputable def roundFlpConfig {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (crash : Option (P × ℕ)) (r : ℕ) : FlpConfig P V S M :=
  ⟨fun p =>
      let st := activeGossipState A inp adv crash r p
      ⟨inp p, st.sim, st.nativeOut⟩,
    gossipActivePool A inp adv (activeMask crash)
      (fun q => (activeGossipState A inp adv crash r q).delivered) r⟩

/-- Process state projection of `roundFlpConfig`. -/
@[simp] theorem roundFlpConfig_proc {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (crash : Option (P × ℕ)) (r : ℕ) (p : P) :
    (roundFlpConfig A inp adv crash r).proc p =
      ⟨inp p, (activeGossipState A inp adv crash r p).sim,
        (activeGossipState A inp adv crash r p).nativeOut⟩ := rfl

/-- Message pool projection of `roundFlpConfig`. -/
@[simp] theorem roundFlpConfig_pool {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (crash : Option (P × ℕ)) (r : ℕ) :
    (roundFlpConfig A inp adv crash r).pool =
      gossipActivePool A inp adv (activeMask crash)
        (fun q => (activeGossipState A inp adv crash r q).delivered) r := rfl

/-- Flattens one round of active processes' gossip batches into a valid finite FLP segment. -/
theorem gossip_round_segment {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P)
    (crash : Option (P × ℕ)) (r : ℕ)
    (hNoLeak : ∀ p ∈ activeMask crash r, ∀ tm,
      some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
      ∃ r' < r, tm.id.src ∈ activeMask crash r' ∧ tm ∈ roundCreated A inp adv r' tm.id.src) :
    ∃ (len : ℕ) (cs : Fin (len + 1) → FlpConfig P V S M) (as : Fin len → FlpAction P M),
      cs 0 = roundFlpConfig A inp adv crash r ∧
      cs (Fin.last len) = roundFlpConfig A inp adv crash (r + 1) ∧
      (∀ i : Fin len, A.Step (as i) (cs i.castSucc) (cs i.succ)) ∧
      (∀ i : Fin len, (as i).1 ∈ activeMask crash r) ∧
      (∀ p ∈ activeMask crash r, ∃ i : Fin len, (as i).1 = p) ∧
      (∀ p ∈ activeMask crash r, ∀ tm,
        some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
        ∃ i : Fin len, as i = (p, some tm.toFlpMsg)) := by
  -- Helper: track the multiset of tagged messages currently in the pool as we step through
  -- processes `l ⊆ activeMask crash r` one by one!
  let allBefore : Multiset (TaggedMsg P M) :=
    (List.range r).foldl (fun acc r' =>
      acc + ((activeMask crash r').val.bind fun s =>
        Multiset.ofList (roundCreated A inp adv r' s))) 0
  have hAllBeforeNodup : (allBefore.map TaggedMsg.id).Nodup := by
    -- Every `(r', s)` with `r' < r` creates messages with unique IDs.
    have hInvR := gossipCompile_global_inv A inp adv r
    have hRange : ∀ k ≤ r,
        (((List.range k).foldl (fun acc r' =>
          acc + ((activeMask crash r').val.bind fun s =>
            Multiset.ofList (roundCreated A inp adv r' s))) 0).map TaggedMsg.id).Nodup := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Multiset.map_add, Multiset.nodup_add]
        refine ⟨ihk (by omega), ?_, ?_⟩
        · -- Within round `k`, distinct senders produce disjoint `id.src`, and each sender's
          -- `roundCreated` is `Nodup` on `id`.
          have hSubNodup : ∀ (s : Finset P),
              ((s.val.bind fun p =>
                Multiset.ofList (roundCreated A inp adv k p)).map TaggedMsg.id).Nodup := by
            intro s
            induction s using Finset.induction with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.map_add,
                Multiset.nodup_add]
              refine ⟨?_, ihs, ?_⟩
              · rw [Multiset.map_coe, Multiset.coe_nodup]
                exact (gossipExec_fold_props A a (inp a) _ _).2.2.1
              · refine Multiset.disjoint_left.mpr fun {id} h1 h2 => ?_
                rw [Multiset.mem_map] at h1 h2
                rcases h1 with ⟨tm1, htm1, rfl⟩
                rcases h2 with ⟨tm2, htm2, hEq⟩
                rw [Multiset.mem_bind] at htm2
                rcases htm2 with ⟨b, hb, htm2⟩
                have hs1 : tm1.id.src = a :=
                  (gossipExec_fold_props A a (inp a) _ _).2.1 tm1 (Multiset.mem_coe.mp htm1) |>.1
                have hs2 : tm2.id.src = b :=
                  (gossipExec_fold_props A b (inp b) _ _).2.1 tm2 (Multiset.mem_coe.mp htm2) |>.1
                have : a = b := by rw [← hs1, ← hs2, congrArg MsgId.src hEq]
                subst this
                exact ha hb
          exact hSubNodup (activeMask crash k)
        · -- Disjoint from rounds `< k` by `ihUniq`!
          refine Multiset.disjoint_left.mpr fun {id} h1 h2 => ?_
          have hMemRange : ∀ m (tm : TaggedMsg P M),
              tm ∈ (List.range m).foldl (fun acc r' =>
                acc + ((activeMask crash r').val.bind fun s =>
                  Multiset.ofList (roundCreated A inp adv r' s))) 0 →
              ∃ r' < m, ∃ s ∈ activeMask crash r', tm ∈ roundCreated A inp adv r' s := by
            intro m
            induction m with
            | zero => intro _ h; simp at h
            | succ m ihm =>
              intro tm htm
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                Multiset.mem_add] at htm
              rcases htm with hPrev | hCur
              · rcases ihm tm hPrev with ⟨r', hr', s, hs, hcr⟩
                exact ⟨r', Nat.lt_succ_of_lt hr', s, hs, hcr⟩
              · rw [Multiset.mem_bind] at hCur
                rcases hCur with ⟨s, hs, hcr⟩
                exact ⟨m, Nat.lt_succ_self m, s, hs, Multiset.mem_coe.mp hcr⟩
          rw [Multiset.mem_map] at h1 h2
          rcases h1 with ⟨tm1, htm1, rfl⟩
          rcases h2 with ⟨tm2, htm2, hEq⟩
          rcases hMemRange k tm1 htm1 with ⟨r₁, hr₁, s₁, _, hc₁⟩
          rw [Multiset.mem_bind] at htm2
          rcases htm2 with ⟨s₂, _, hc₂⟩
          have hc₂' : tm2 ∈ roundCreated A inp adv k s₂ := Multiset.mem_coe.mp hc₂
          have hs1 : tm1.id.src = s₁ := (gossipExec_fold_props A s₁ (inp s₁) _ _).2.1 tm1 hc₁ |>.1
          have hs2 : tm2.id.src = s₂ := (gossipExec_fold_props A s₂ (inp s₂) _ _).2.1 tm2 hc₂' |>.1
          have hsEq : s₁ = s₂ := by rw [← hs1, ← hs2, congrArg MsgId.src hEq]
          subst hsEq
          have hR := (hInvR.2.2.2.1 s₁ r₁ k tm1 tm2 (by omega) (by omega) hc₁ hc₂' hEq.symm).1
          omega
    exact hRange r le_rfl
  -- `gossipActivePool` at `r` equals `(allBefore.filter (tm.id ∉ delivAt tm.dest)).map toFlpMsg`.
  have hPoolFilter : ∀ (delivAt : P → Finset (MsgId P)),
      gossipActivePool A inp adv (activeMask crash) delivAt r =
      (allBefore.filter (fun tm => tm.id ∉ delivAt tm.dest)).map TaggedMsg.toFlpMsg := by
    intro delivAt
    unfold gossipActivePool
    congr 1
    have hEq : ∀ k,
        (List.range k).foldl (fun acc r' =>
          acc + ((activeMask crash r').val.bind fun s =>
            Multiset.ofList ((roundCreated A inp adv r' s).filter
              fun tm => decide (tm.id ∉ delivAt tm.dest)))) 0 =
        ((List.range k).foldl (fun acc r' =>
          acc + ((activeMask crash r').val.bind fun s =>
            Multiset.ofList (roundCreated A inp adv r' s))) 0).filter
          (fun tm => tm.id ∉ delivAt tm.dest) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          Multiset.filter_add, ihk]
        congr 1
        rw [Multiset.filter_bind]
        apply Multiset.bind_congr
        intro s _
        rw [Multiset.filter_coe]
    exact hEq r
  -- For any `p ∈ activeMask crash r`, `activeGossipState ... r p = (c r p).internal` and
  -- `activeGossipState ... (r + 1) p = (c (r + 1) p).internal`!
  have hActState : ∀ p ∈ activeMask crash r,
      activeGossipState A inp adv crash r p =
        ((gossipCompile A).ftrExec inp adv r p).internal ∧
      activeGossipState A inp adv crash (r + 1) p =
        ((gossipCompile A).ftrExec inp adv (r + 1) p).internal := by
    intro p hp
    cases crash with
    | none => exact ⟨rfl, rfl⟩
    | some fc =>
      rcases fc with ⟨f, cR⟩
      by_cases hrc : r < cR
      · simp only [activeGossipState]
        by_cases hpf : p = f
        · subst hpf
          have h1 : min r cR = r := Nat.min_eq_left (Nat.le_of_lt hrc)
          have h2 : min (r + 1) cR = r + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hrc)
          simp [h1, h2]
        · simp [hpf]
      · simp only [activeMask, hrc, ↓reduceIte, Finset.mem_erase] at hp
        simp [activeGossipState, hp.1]
  have hInactState : ∀ p, p ∉ activeMask crash r →
      activeGossipState A inp adv crash (r + 1) p =
        activeGossipState A inp adv crash r p := by
    intro p hp
    cases crash with
    | none => simp [activeMask] at hp
    | some fc =>
      rcases fc with ⟨f, cR⟩
      by_cases hrc : r < cR
      · simp [activeMask, hrc] at hp
      · have hpf : p = f := by
          simp only [activeMask, hrc, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true,
            not_not] at hp
          exact hp
        subst hpf
        have h1 : min r cR = cR := Nat.min_eq_right (Nat.le_of_not_lt hrc)
        have h2 : min (r + 1) cR = cR := Nat.min_eq_right (by omega)
        simp [activeGossipState, h1, h2]
  -- Fold over the nodup list `L := (activeMask crash r).toList` of active processes!
  let L : List P := (activeMask crash r).toList
  have hLNodup : L.Nodup := Finset.nodup_toList _
  have hLSub : ∀ p ∈ L, p ∈ activeMask crash r := fun p hp => Finset.mem_toList.mp hp
  -- State after processing a prefix `done : Finset P` of `activeMask crash r`:
  let cfgAfter (done : Finset P) : FlpConfig P V S M :=
    ⟨fun p =>
        let st := if p ∈ done then activeGossipState A inp adv crash (r + 1) p
                  else activeGossipState A inp adv crash r p
        ⟨inp p, st.sim, st.nativeOut⟩,
      (allBefore.filter (fun tm =>
        tm.id ∉ (if tm.dest ∈ done then activeGossipState A inp adv crash (r + 1) tm.dest
                 else activeGossipState A inp adv crash r tm.dest).delivered) +
       done.val.bind (fun s => Multiset.ofList (roundCreated A inp adv r s))).map
        TaggedMsg.toFlpMsg⟩
  -- Induct over splitting `L` into `pref ++ suff`!
  have hFoldProcs : ∀ (suff : List P) (done : Finset P),
      suff.Nodup → (∀ p ∈ suff, p ∈ activeMask crash r ∧ p ∉ done) →
      ∃ (len : ℕ) (cs : Fin (len + 1) → FlpConfig P V S M) (as : Fin len → FlpAction P M),
        cs 0 = cfgAfter done ∧
        cs (Fin.last len) = cfgAfter (done ∪ suff.toFinset) ∧
        (∀ i : Fin len, A.Step (as i) (cs i.castSucc) (cs i.succ)) ∧
        (∀ i : Fin len, (as i).1 ∈ activeMask crash r) ∧
        (∀ p ∈ suff, ∃ i : Fin len, (as i).1 = p) ∧
        (∀ p ∈ suff, ∀ tm,
          some tm ∈ gossipRoundActions p (roundMergedState A inp adv r p) →
          ∃ i : Fin len, as i = (p, some tm.toFlpMsg)) := by
    intro suff
    induction suff with
    | nil =>
      intro done _ _
      refine ⟨0, fun _ => cfgAfter done, fun i => Fin.elim0 i, rfl, ?_,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ h => (by cases h),
        fun _ h => (by cases h)⟩
      simp
    | cons p tl ih =>
      intro done hNod hMem
      rw [List.nodup_cons] at hNod
      have hpAct : p ∈ activeMask crash r := (hMem p (List.mem_cons_self ..)).1
      have hpNotDone : p ∉ done := (hMem p (List.mem_cons_self ..)).2
      let stM := roundMergedState A inp adv r p
      let actsP := gossipRoundActions p stM
      have hDelivP : (activeGossipState A inp adv crash (r + 1) p).delivered =
          (activeGossipState A inp adv crash r p).delivered ∪
          ((actsP.filterMap id).map TaggedMsg.id).toFinset := by
        have hSt := hActState p hpAct
        rw [hSt.1, hSt.2, gossipCompile_next_internal, gossipExecRound_eq_foldl]
        have hFoldDel : ∀ (l : List (Option (TaggedMsg P M))) (s : GossipState P V S M),
            (l.foldl (gossipExecOne A p (inp p)) s).delivered =
            s.delivered ∪ ((l.filterMap id).map TaggedMsg.id).toFinset := by
          intro l
          induction l with
          | nil => intro s; simp
          | cons a bl ihb =>
            intro s
            simp only [List.foldl_cons]
            rw [ihb]
            cases a with
            | none => simp
            | some tm =>
              ext id
              simp
        exact hFoldDel actsP stM
      -- Show `Multiset.ofList (actsP.filterMap id) ≤ allBefore.filter (tm.id ∉ delivBefore ...)`.
      let delivBefore : P → Finset (MsgId P) := fun q =>
        (if q ∈ done then activeGossipState A inp adv crash (r + 1) q
         else activeGossipState A inp adv crash r q).delivered
      let delivAfter : P → Finset (MsgId P) := fun q =>
        (if q ∈ insert p done then activeGossipState A inp adv crash (r + 1) q
         else activeGossipState A inp adv crash r q).delivered
      have hActsNodup : ((actsP.filterMap id).map TaggedMsg.id).Nodup := by
        rw [show actsP = gossipRoundActions p stM from rfl, gossipRoundActions_filterMap_id]
        exact (roundMergedState_seen_nodup A inp adv r p).sublist
          ((List.filter_sublist).map TaggedMsg.id)
      have hFilterSplit :
          allBefore.filter (fun tm => tm.id ∉ delivBefore tm.dest) =
          allBefore.filter (fun tm => tm.id ∉ delivAfter tm.dest) +
          Multiset.ofList (actsP.filterMap id) := by
        classical
        -- Both sides are `Nodup` (in fact `Nodup` on `.id`!) and have the exact same elements!
        have hLHSNodup : (allBefore.filter (fun tm => tm.id ∉ delivBefore tm.dest)).Nodup :=
          (Multiset.Nodup.of_map TaggedMsg.id hAllBeforeNodup).filter _
        have hActsMem : ∀ tm ∈ actsP.filterMap id,
            tm ∈ allBefore ∧ tm.dest = p ∧ tm.id ∉ delivBefore p := by
          intro tm htm
          have hSome : some tm ∈ actsP := by
            rw [List.mem_filterMap] at htm
            rcases htm with ⟨o, ho, hEq⟩
            cases o with
            | none => cases hEq
            | some x => cases hEq; exact ho
          rcases hNoLeak p hpAct tm hSome with ⟨r', hr', hSrcAct, hCr⟩
          have hInAll : tm ∈ allBefore := by
            have hMemRange : ∀ k, r' < k →
                tm ∈ (List.range k).foldl (fun acc m =>
                  acc + ((activeMask crash m).val.bind fun s =>
                    Multiset.ofList (roundCreated A inp adv m s))) 0 := by
              intro k hk
              induction k with
              | zero => omega
              | succ k ihk =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  Multiset.mem_add]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                · exact Or.inl (ihk hlt)
                · right
                  rw [Multiset.mem_bind]
                  exact ⟨tm.id.src, hSrcAct, Multiset.mem_coe.mpr hCr⟩
            exact hMemRange r hr'
          have hCond := mem_gossipRoundActions_some_iff.mp hSome
          have hDelivEq : delivBefore p = stM.delivered := by
            simp only [delivBefore, hpNotDone, ↓reduceIte, (hActState p hpAct).1, stM,
              roundMergedState_delivered]
          exact ⟨hInAll, hCond.2.1, hDelivEq ▸ hCond.2.2⟩
        have hRHSNodup : (allBefore.filter (fun tm => tm.id ∉ delivAfter tm.dest) +
            Multiset.ofList (actsP.filterMap id)).Nodup := by
          rw [Multiset.nodup_add]
          refine ⟨(Multiset.Nodup.of_map TaggedMsg.id hAllBeforeNodup).filter _,
            Multiset.coe_nodup.mpr (List.Nodup.of_map TaggedMsg.id hActsNodup),
            Multiset.disjoint_left.mpr fun {tm} h1 h2 => ?_⟩
          rw [Multiset.mem_filter] at h1
          have hMem := hActsMem tm (Multiset.mem_coe.mp h2)
          have hInAfter : tm.id ∈ delivAfter tm.dest := by
            rw [hMem.2.1]
            simp only [delivAfter, Finset.mem_insert_self, ↓reduceIte, hDelivP, Finset.mem_union,
              List.mem_toFinset]
            exact Or.inr (List.mem_map_of_mem (Multiset.mem_coe.mp h2))
          exact h1.2 hInAfter
        rw [Multiset.ext]
        intro tm
        rw [Multiset.nodup_iff_count_le_one] at hLHSNodup hRHSNodup
        have hIff : tm ∈ allBefore.filter (fun x => x.id ∉ delivBefore x.dest) ↔
            tm ∈ allBefore.filter (fun x => x.id ∉ delivAfter x.dest) +
              Multiset.ofList (actsP.filterMap id) := by
          rw [Multiset.mem_filter, Multiset.mem_add, Multiset.mem_filter, Multiset.mem_coe]
          constructor
          · rintro ⟨hAll, hNotB⟩
            by_cases hNotA : tm.id ∉ delivAfter tm.dest
            · exact Or.inl ⟨hAll, hNotA⟩
            · right
              push Not at hNotA
              have hDestP : tm.dest = p := by
                by_contra hne
                have hEq : delivAfter tm.dest = delivBefore tm.dest := by
                  simp [delivAfter, delivBefore, hne]
                rw [hEq] at hNotA
                exact hNotB hNotA
              rw [hDestP] at hNotA hNotB
              simp only [delivAfter, Finset.mem_insert_self, ↓reduceIte, hDelivP,
                Finset.mem_union, List.mem_toFinset] at hNotA
              have hDelivEq :
                  delivBefore p = (activeGossipState A inp adv crash r p).delivered := by
                simp [delivBefore, hpNotDone]
              rw [hDelivEq] at hNotB
              rcases hNotA with hOld | hInMap
              · exact absurd hOld hNotB
              · rcases List.mem_map.mp hInMap with ⟨tm', htm', hIdEq⟩
                have hTm'In := (hActsMem tm' htm').1
                -- Both `tm` and `tm'` lie in `allBefore` with the same `id`, so `tm = tm'`!
                have hInj : ∀ x ∈ allBefore, ∀ y ∈ allBefore, x.id = y.id → x = y := by
                  intro x hx y hy hEq
                  have hC := Multiset.nodup_map_iff_inj_on (f := TaggedMsg.id)
                    (Multiset.Nodup.of_map TaggedMsg.id hAllBeforeNodup)
                  exact hC.mp hAllBeforeNodup x hx y hy hEq
                rw [hInj tm hAll tm' hTm'In hIdEq.symm]
                exact htm'
          · rintro (⟨hAll, hNotA⟩ | hInA)
            · refine ⟨hAll, fun hInB => hNotA ?_⟩
              by_cases hdp : tm.dest = p
              · rw [hdp] at hInB ⊢
                simp only [delivAfter, Finset.mem_insert_self, ↓reduceIte, hDelivP,
                  Finset.mem_union]
                simp only [delivBefore, hpNotDone, ↓reduceIte] at hInB
                exact Or.inl hInB
              · simpa [delivAfter, delivBefore, hdp] using hInB
            · have hM := hActsMem tm hInA
              exact ⟨hM.1, by rw [hM.2.1]; exact hM.2.2⟩
        by_cases hm : tm ∈ allBefore.filter (fun x => x.id ∉ delivBefore x.dest)
        · have hm' := hIff.mp hm
          have h1 := Multiset.count_pos.mpr hm
          have h2 := Multiset.count_pos.mpr hm'
          have h3 := hLHSNodup tm
          have h4 := hRHSNodup tm
          omega
        · have hm' : tm ∉ allBefore.filter (fun x => x.id ∉ delivAfter x.dest) +
              Multiset.ofList (actsP.filterMap id) := fun h => hm (hIff.mpr h)
          rw [Multiset.count_eq_zero.mpr hm, Multiset.count_eq_zero.mpr hm']
      -- Execute process `p`'s batch `actsP`!
      let remPool : Multiset (TaggedMsg P M) :=
        allBefore.filter (fun tm => tm.id ∉ delivAfter tm.dest) +
        done.val.bind (fun s => Multiset.ofList (roundCreated A inp adv r s))
      have hProc0 : (cfgAfter done).proc p = ⟨inp p, stM.sim, stM.nativeOut⟩ := by
        simp only [cfgAfter, hpNotDone, ↓reduceIte, (hActState p hpAct).1, stM,
          roundMergedState_sim, roundMergedState_nativeOut]
      have hPool0 : (cfgAfter done).pool =
          (remPool + Multiset.ofList (actsP.filterMap id)).map TaggedMsg.toFlpMsg := by
        simp only [cfgAfter, remPool]
        change (allBefore.filter (fun tm => tm.id ∉ delivBefore tm.dest) + _).map _ = _
        rw [hFilterSplit]
        congr 1
        ac_rfl
      have hDestP : ∀ tm, some tm ∈ actsP → tm.dest = p :=
        fun _ hSome => (mem_gossipRoundActions_some_iff.mp hSome).2.1
      rcases exec_batch_flp A p (inp p) actsP stM (cfgAfter done) remPool hProc0 hPool0 hDestP with
        ⟨csP, asP, hP0, hPSteps, hPActs, hPEndProc, hPEndPool⟩
      have hEndEq : csP (Fin.last actsP.length) = cfgAfter (insert p done) := by
        have hNextSt : actsP.foldl (gossipExecOne A p (inp p)) stM =
            activeGossipState A inp adv crash (r + 1) p := by
          rw [(hActState p hpAct).2, gossipCompile_next_internal, gossipExecRound_eq_foldl]
        refine FlpConfig.ext ?_ ?_
        · funext q
          rw [hPEndProc, hNextSt]
          by_cases hqp : q = p
          · subst hqp; simp [cfgAfter]
          · simp [cfgAfter, hqp]
        · rw [hPEndPool]
          simp only [cfgAfter, remPool, Finset.insert_val_of_notMem hpNotDone, Multiset.cons_bind]
          change (_ + Multiset.ofList (roundCreated A inp adv r p)).map _ = _
          congr 1
          ac_rfl
      -- Recurse on `tl` with `insert p done`!
      rcases ih (insert p done) hNod.2 (fun q hq => by
        refine ⟨(hMem q (List.mem_cons_of_mem _ hq)).1, ?_⟩
        rw [Finset.mem_insert]; push Not
        exact ⟨fun hEq => hNod.1 (hEq ▸ hq), (hMem q (List.mem_cons_of_mem _ hq)).2⟩) with
        ⟨lenT, csT, asT, hT0, hTEnd, hTSteps, hTActors, hTLive, hTDeliv⟩
      rcases concat_flp_segments hPSteps hTSteps (hEndEq.trans hT0.symm) with
        ⟨csAll, asAll, hAll0, hAllEnd, hAllSteps, hAllActs⟩
      have hUnionEq : insert p done ∪ tl.toFinset = done ∪ (p :: tl).toFinset := by
        ext x; simp
      refine ⟨actsP.length + lenT, csAll, asAll, hAll0.trans hP0,
        hAllEnd.trans (hUnionEq ▸ hTEnd), hAllSteps, ?_, ?_, ?_⟩
      · intro i
        rcases (hAllActs (asAll i)).mp ⟨i, rfl⟩ with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
        · rw [← hi₁, (hPActs i₁).1]; exact hpAct
        · rw [← hi₂]; exact hTActors i₂
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqtl
        · have hPos : 0 < actsP.length := Nat.pos_of_ne_zero (gossipRoundActions_nonempty q stM)
          have hAct0 := hPActs ⟨0, hPos⟩
          rcases (hAllActs (asP ⟨0, hPos⟩)).mpr (Or.inl ⟨⟨0, hPos⟩, rfl⟩) with ⟨i, hi⟩
          exact ⟨i, by rw [hi, hAct0.1]⟩
        · rcases hTLive q hqtl with ⟨j, hj⟩
          rcases (hAllActs (asT j)).mpr (Or.inr ⟨j, rfl⟩) with ⟨i, hi⟩
          exact ⟨i, by rw [hi, hj]⟩
      · intro q hq tm htm
        rcases List.mem_cons.mp hq with rfl | hqtl
        · rcases List.getElem_of_mem htm with ⟨idx, hIdxLt, hIdxEq⟩
          have hActI := hPActs ⟨idx, hIdxLt⟩
          have hEqAct : asP ⟨idx, hIdxLt⟩ = (q, some tm.toFlpMsg) :=
            Prod.ext hActI.1 (by rw [hActI.2, hIdxEq]; rfl)
          rcases (hAllActs (q, some tm.toFlpMsg)).mpr (Or.inl ⟨⟨idx, hIdxLt⟩, hEqAct⟩) with ⟨i, hi⟩
          exact ⟨i, hi⟩
        · rcases hTDeliv q hqtl tm htm with ⟨j, hj⟩
          rcases (hAllActs (q, some tm.toFlpMsg)).mpr (Or.inr ⟨j, hj⟩) with ⟨i, hi⟩
          exact ⟨i, hi⟩
  -- Apply `hFoldProcs` to `L = (activeMask crash r).toList` starting from `done = ∅`!
  rcases hFoldProcs L ∅ hLNodup (fun p hp => ⟨hLSub p hp, Finset.notMem_empty p⟩) with
    ⟨len, cs, as, h0, hEnd, hSteps, hActors, hLive, hDeliv⟩
  have hStartEq : cfgAfter ∅ = roundFlpConfig A inp adv crash r := by
    refine FlpConfig.ext ?_ ?_
    · funext q; simp [cfgAfter, roundFlpConfig]
    · simp only [cfgAfter, roundFlpConfig, Finset.notMem_empty, ↓reduceIte, Finset.empty_val,
        Multiset.zero_bind, add_zero]
      exact (hPoolFilter (fun q => (activeGossipState A inp adv crash r q).delivered)).symm
  have hEndEq : cfgAfter (∅ ∪ L.toFinset) = roundFlpConfig A inp adv crash (r + 1) := by
    have hSetEq : (∅ ∪ L.toFinset : Finset P) = activeMask crash r := by
      ext x; simp [L]
    rw [hSetEq]
    refine FlpConfig.ext ?_ ?_
    · funext q
      simp only [cfgAfter, roundFlpConfig]
      by_cases hq : q ∈ activeMask crash r
      · simp [hq]
      · simp [hq, hInactState q hq]
    · simp only [cfgAfter, roundFlpConfig]
      have hDelivEq : ∀ q,
          (if q ∈ activeMask crash r then activeGossipState A inp adv crash (r + 1) q
           else activeGossipState A inp adv crash r q).delivered =
          (activeGossipState A inp adv crash (r + 1) q).delivered := by
        intro q
        by_cases hq : q ∈ activeMask crash r
        · simp [hq]
        · simp [hq, hInactState q hq]
      -- In `roundCreated A inp adv r s`, NO message was already delivered by round `r + 1`,
      -- because `delivered` at round `r + 1` only contains IDs from rounds `< r`!
      have hInvR1 := gossipCompile_global_inv A inp adv (r + 1)
      have hNotDelivR : ∀ s ∈ activeMask crash r, ∀ tm ∈ roundCreated A inp adv r s,
          tm.id ∉ (activeGossipState A inp adv crash (r + 1) tm.dest).delivered := by
        intro s _ tm htm hInD
        have hSubD : (activeGossipState A inp adv crash (r + 1) tm.dest).delivered ⊆
            ((gossipCompile A).ftrExec inp adv (r + 1) tm.dest).internal.delivered := by
          cases crash with
          | none => exact Finset.Subset.rfl
          | some fc =>
            rcases fc with ⟨f, cR⟩
            simp only [activeGossipState]
            by_cases hdf : tm.dest = f
            · subst hdf
              simp only [↓reduceIte]
              have hle : min (r + 1) cR ≤ r + 1 := Nat.min_le_left _ _
              have hDelMono : ∀ a b, a ≤ b →
                  ((gossipCompile A).ftrExec inp adv a tm.dest).internal.delivered ⊆
                  ((gossipCompile A).ftrExec inp adv b tm.dest).internal.delivered := by
                intro a b hab
                induction hab with
                | refl => exact Finset.Subset.rfl
                | @step m _ ih =>
                  exact ih.trans (by
                    rw [gossipCompile_next_internal, gossipExecRound_eq_foldl]
                    exact (gossipExecFold_monotone A tm.dest (inp tm.dest) _
                      (roundMergedState A inp adv m tm.dest)).2.2.1)
              exact hDelMono _ _ hle
            · simp [hdf]
        -- Even stronger: every ID delivered in round `r` came from `merged.seen` (rounds `< r`),
        -- so `delivered` at `r + 1` only holds messages from rounds `< r`!
        have hStrictR :
            ∀ d id, id ∈ ((gossipCompile A).ftrExec inp adv (r + 1) d).internal.delivered →
            ∃ r' < r, ∃ tm' ∈ roundCreated A inp adv r' id.src, tm'.id = id := by
          intro d id hid
          rw [gossipCompile_next_internal, gossipExecRound_eq_foldl] at hid
          have hFoldD : ∀ (l : List (Option (TaggedMsg P M))) (st : GossipState P V S M),
              id ∈ (l.foldl (gossipExecOne A d (inp d)) st).delivered →
              id ∈ st.delivered ∨ ∃ x, some x ∈ l ∧ x.id = id := by
            intro l
            induction l with
            | nil => intro _ h; exact Or.inl h
            | cons a tl ihl =>
              intro st h
              rcases ihl _ h with h1 | ⟨x, hx, hEq⟩
              · cases a with
                | none => exact Or.inl h1
                | some x =>
                  simp only [gossipExecOne_delivered_some, Finset.mem_insert] at h1
                  rcases h1 with rfl | hOld
                  · exact Or.inr ⟨x, List.mem_cons_self .., rfl⟩
                  · exact Or.inl hOld
              · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hEq⟩
          rcases hFoldD _ _ hid with hOld | ⟨x, hxA, rfl⟩
          · rcases (gossipCompile_global_inv A inp adv r).2.2.2.2.2.2.2 d id hOld with
              ⟨r', hr', tm', hcr', hEq, _⟩
            exact ⟨r', hr', tm', hcr', hEq⟩
          · have hyM : x ∈ (roundMergedState A inp adv r d).seen :=
              (mem_gossipRoundActions_some_iff.mp hxA).1
            rcases mem_roundMergedState_seen A inp adv hyM with hOwn | ⟨q, _, _, hMem⟩
            · rcases (gossipCompile_global_inv A inp adv r).2.2.1 d x hOwn with ⟨r', hr', hcr'⟩
              exact ⟨r', hr', x, hcr', rfl⟩
            · rcases (gossipCompile_global_inv A inp adv r).2.2.1 q x hMem with ⟨r', hr', hcr'⟩
              exact ⟨r', hr', x, hcr', rfl⟩
        rcases hStrictR tm.dest tm.id (hSubD hInD) with ⟨r', hr', tm', hcr', hEq⟩
        have hSrc : tm.id.src = s := (gossipExec_fold_props A s (inp s) _ _).2.1 tm htm |>.1
        rw [hSrc] at hcr'
        have hEqR := (hInvR1.2.2.2.1 s r' r tm' tm (by omega) (Nat.lt_succ_self r) hcr' htm hEq).1
        omega
      -- Combine `allBefore` and round-`r` created messages!
      have hStepRange :
          (List.range (r + 1)).foldl (fun acc r' =>
            acc + ((activeMask crash r').val.bind fun s =>
              Multiset.ofList (roundCreated A inp adv r' s))) 0 =
          allBefore + (activeMask crash r).val.bind (fun s =>
            Multiset.ofList (roundCreated A inp adv r s)) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hPoolR1 : gossipActivePool A inp adv (activeMask crash)
          (fun q => (activeGossipState A inp adv crash (r + 1) q).delivered) (r + 1) =
          (((List.range (r + 1)).foldl (fun acc r' =>
            acc + ((activeMask crash r').val.bind fun s =>
              Multiset.ofList (roundCreated A inp adv r' s))) 0).filter
            (fun tm =>
              tm.id ∉ (activeGossipState A inp adv crash (r + 1) tm.dest).delivered)).map
            TaggedMsg.toFlpMsg := by
        unfold gossipActivePool
        congr 1
        have hEq : ∀ k,
            (List.range k).foldl (fun acc r' =>
              acc + ((activeMask crash r').val.bind fun s =>
                Multiset.ofList ((roundCreated A inp adv r' s).filter
                  fun tm => decide (tm.id ∉
                    (activeGossipState A inp adv crash (r + 1) tm.dest).delivered)))) 0 =
            ((List.range k).foldl (fun acc r' =>
              acc + ((activeMask crash r').val.bind fun s =>
                Multiset.ofList (roundCreated A inp adv r' s))) 0).filter
              (fun tm =>
                tm.id ∉ (activeGossipState A inp adv crash (r + 1) tm.dest).delivered) := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil,
              Multiset.filter_add, ihk]
            congr 1
            rw [Multiset.filter_bind]
            apply Multiset.bind_congr
            intro s _; rw [Multiset.filter_coe]
        exact hEq (r + 1)
      rw [hPoolR1, hStepRange, Multiset.filter_add]
      congr 1
      have hFilt1 : allBefore.filter (fun tm =>
          tm.id ∉ (if tm.dest ∈ activeMask crash r then
            activeGossipState A inp adv crash (r + 1) tm.dest
          else activeGossipState A inp adv crash r tm.dest).delivered) =
          allBefore.filter (fun tm =>
            tm.id ∉ (activeGossipState A inp adv crash (r + 1) tm.dest).delivered) := by
        congr 1; funext tm; rw [hDelivEq tm.dest]
      have hFilt2 : ((activeMask crash r).val.bind fun s =>
            Multiset.ofList (roundCreated A inp adv r s)).filter
          (fun tm => tm.id ∉ (activeGossipState A inp adv crash (r + 1) tm.dest).delivered) =
          (activeMask crash r).val.bind fun s => Multiset.ofList (roundCreated A inp adv r s) := by
        rw [Multiset.filter_eq_self]
        intro tm htm
        rw [Multiset.mem_bind] at htm
        rcases htm with ⟨s, hs, hcr⟩
        exact hNotDelivR s hs tm (Multiset.mem_coe.mp hcr)
      rw [hFilt1, hFilt2]
  refine ⟨len, cs, as, h0.trans hStartEq, hEnd.trans hEndEq, hSteps, hActors,
    fun p hp => hLive p (Finset.mem_toList.mpr hp),
    fun p hp tm htm => hDeliv p (Finset.mem_toList.mpr hp) tm htm⟩

/-- Stitch `gossip_round_segment` over rounds `0, 1, ..., T - 1` into a single finite FLP execution
prefix reaching `roundFlpConfig A inp adv none T` (used for 0-fault safety extension). -/
theorem gossip_finite_prefix {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : FlpAlg P V S M) (inp : P → V) (adv : FtrAdv P) (T : ℕ) :
    ∃ (N : ℕ) (cs : Fin (N + 1) → FlpConfig P V S M) (as : Fin N → FlpAction P M),
      cs 0 = A.initConfig inp ∧
      cs (Fin.last N) = roundFlpConfig A inp adv none T ∧
      (∀ i : Fin N, A.Step (as i) (cs i.castSucc) (cs i.succ)) := by
  induction T with
  | zero =>
    refine ⟨0, fun _ => A.initConfig inp, fun i => Fin.elim0 i, rfl, ?_, fun i => Fin.elim0 i⟩
    refine FlpConfig.ext ?_ ?_
    · funext p
      rw [roundFlpConfig_proc, activeGossipState_none, gossipCompile_init_internal]; rfl
    · simp
  | succ T ih =>
    rcases ih with ⟨N, cs₁, as₁, h0, hEnd₁, hSteps₁⟩
    have hNoLeak : ∀ p ∈ activeMask none T, ∀ tm,
        some tm ∈ gossipRoundActions p (roundMergedState A inp adv T p) →
        ∃ r' < T, tm.id.src ∈ activeMask none r' ∧ tm ∈ roundCreated A inp adv r' tm.id.src := by
      intro p _ tm hSome
      have hxM : tm ∈ (roundMergedState A inp adv T p).seen :=
        (mem_gossipRoundActions_some_iff.mp hSome).1
      rcases mem_roundMergedState_seen A inp adv hxM with hOwn | ⟨q, _, _, hMem⟩
      · rcases (gossipCompile_global_inv A inp adv T).2.2.1 p tm hOwn with ⟨r', hr', hcr'⟩
        exact ⟨r', hr', Finset.mem_univ _, hcr'⟩
      · rcases (gossipCompile_global_inv A inp adv T).2.2.1 q tm hMem with ⟨r', hr', hcr'⟩
        exact ⟨r', hr', Finset.mem_univ _, hcr'⟩
    rcases gossip_round_segment A inp adv none T hNoLeak with
      ⟨len, cs₂, as₂, h20, h2End, hSteps₂, _, _, _⟩
    rcases concat_flp_segments hSteps₁ hSteps₂ (hEnd₁.trans h20.symm) with
      ⟨csAll, asAll, hAll0, hAllEnd, hAllSteps, _⟩
    exact ⟨N + len, csAll, asAll, hAll0.trans h0, hAllEnd.trans h2End, hAllSteps⟩


end

end Papers.arxiv_2305_02295
