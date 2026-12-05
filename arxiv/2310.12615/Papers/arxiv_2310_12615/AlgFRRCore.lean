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

public import Papers.arxiv_2310_12615.FiringRebels
import Mathlib.Data.Finset.Max

/-!
# Algorithm 2 Core Definitions, Unforgeability, and Three-Graph Realizations

Core definitions and helper infrastructure for Algorithm 2 (`alg:FRR`, `main.tex:482-555`):
- `AlgFRRState`, `AlgFRRMsg`, `algFRRRecvStart`, `algFRRRecvReady`, `algFRR` (`alg:FRR`).
- Monotonicity of `startChains`, `readyChains`, `wit`, and `ready`.
- `algFRR_unforgeability` (`lem:alg2unforg`, `main.tex:526-532`).
- Causal `START` and `READY` chain propagation along duplicate-free all-correct paths.
- `HasThreeGraphRealization` and its extraction from both `ST · G₁ · G₂ · G₃` communication
  abstractions and shifted dynamic network abstractions `[G₁, G₂, G₃]`.
- `algFRR_startChains_origin_invariant`: soundness invariant tracing Byzantine-free `START` chains
  back to correct processes holding `wit = true`.
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset

universe u

/-! ### Algorithm 2 (`alg:FRR`, `main.tex:482-521`) -/

/-- Local state of Algorithm 2 (`alg:FRR`, `main.tex:484-487`): accumulated `START` chains `H`,
accumulated `READY` chains `V`, witness flag `wit`, and fire/ready flag `ready`. -/
@[ext]
structure AlgFRRState (P : Type u) where
  /-- Accumulated `START` message chains `H`. -/
  startChains : Set (List P)
  /-- Accumulated `READY` message chains `V`. -/
  readyChains : Set (List P)
  /-- Whether the process has adopted `START` (`wit`). -/
  wit : Bool
  /-- Whether the process is ready and has executed `FIRE` (`ready`). -/
  ready : Bool

/-- Message payload type for Algorithm 2: `(START chains, READY chains)`. -/
abbrev AlgFRRMsg (P : Type u) := Set (List P) × Set (List P)

/-- `START` relay chains appended from delivered inbox messages (`alg:FRR`, lines 7–9). -/
def algFRRRecvStart {P : Type u} (p : P) (inbox : Set (P × AlgFRRMsg P)) : Set (List P) :=
  {c' | ∃ (sendid : P) (msg : AlgFRRMsg P) (c : List P),
    (sendid, msg) ∈ inbox ∧ c ∈ msg.1 ∧ p ∉ c ∧ sendid ∉ c ∧ c' = c ++ [sendid]}

theorem mem_algFRRRecvStart_iff {P : Type u} (p : P) (inbox : Set (P × AlgFRRMsg P)) (c' : List P) :
    c' ∈ algFRRRecvStart p inbox ↔
      ∃ (sendid : P) (msg : AlgFRRMsg P) (c : List P),
        (sendid, msg) ∈ inbox ∧ c ∈ msg.1 ∧ p ∉ c ∧ sendid ∉ c ∧ c' = c ++ [sendid] :=
  Iff.rfl

/-- `READY` relay chains appended from delivered inbox messages (`alg:FRR`, lines 10–11). -/
def algFRRRecvReady {P : Type u} (p : P) (inbox : Set (P × AlgFRRMsg P)) : Set (List P) :=
  {c' | ∃ (sendid : P) (msg : AlgFRRMsg P) (c : List P),
    (sendid, msg) ∈ inbox ∧ c ∈ msg.2 ∧ p ∉ c ∧ sendid ∉ c ∧ c' = c ++ [sendid]}

theorem mem_algFRRRecvReady_iff {P : Type u} (p : P) (inbox : Set (P × AlgFRRMsg P)) (c' : List P) :
    c' ∈ algFRRRecvReady p inbox ↔
      ∃ (sendid : P) (msg : AlgFRRMsg P) (c : List P),
        (sendid, msg) ∈ inbox ∧ c ∈ msg.2 ∧ p ∉ c ∧ sendid ∉ c ∧ c' = c ++ [sendid] :=
  Iff.rfl

/-- **Algorithm 2** (`alg:FRR`, `main.tex:482-521`), the two-phase `START`/`READY` relay-chain
protocol for Firing Rebels with Relay with fault threshold `f`. -/
noncomputable def algFRR {P : Type u} (f : ℕ) : AsyncProtocol P (AlgFRRState P) (AlgFRRMsg P) where
  init _ := ⟨∅, ∅, false, false⟩
  step p s startNow inbox :=
    let H' := s.startChains ∪ algFRRRecvStart p inbox
    let V' := s.readyChains ∪ algFRRRecvReady p inbox
    have := Classical.propDecidable (HasDisjointChains (f + 1) H')
    have := Classical.propDecidable (HasDisjointChains (f + 1) V')
    have := Classical.propDecidable (HasDisjointChains (2 * f + 1) H')
    let newReady : Bool :=
      s.ready || decide (HasDisjointChains (f + 1) V') ||
        decide (HasDisjointChains (2 * f + 1) H')
    let newWit : Bool :=
      s.wit || newReady || startNow || decide (HasDisjointChains (f + 1) H')
    ⟨H', V', newWit, newReady⟩
  send _ s _ :=
    some (if s.wit = true then {[]} else s.startChains,
          if s.ready = true then {[]} else s.readyChains)
  hasFired s := s.ready

section AlgFRRCore

variable {P : Type u}

/-- Initial `startChains` of `algFRR` is empty. -/
theorem algFRR_init_startChains (f : ℕ) (p : P) :
    ((algFRR f).init p).startChains = ∅ := by
  rfl

/-- Initial `readyChains` of `algFRR` is empty. -/
theorem algFRR_init_readyChains (f : ℕ) (p : P) :
    ((algFRR f).init p).readyChains = ∅ := by
  rfl

/-- Initial `wit` flag of `algFRR` is `false`. -/
theorem algFRR_init_wit (f : ℕ) (p : P) :
    ((algFRR f).init p).wit = false := by
  rfl

/-- Initial `ready` flag of `algFRR` is `false`. -/
theorem algFRR_init_ready (f : ℕ) (p : P) :
    ((algFRR f).init p).ready = false := by
  rfl

/-- One-step update of `startChains` in `algFRR`. -/
theorem algFRR_step_startChains (f : ℕ) (p : P) (s : AlgFRRState P) (st : Bool)
    (inbox : Set (P × AlgFRRMsg P)) :
    ((algFRR f).step p s st inbox).startChains = s.startChains ∪ algFRRRecvStart p inbox := by
  rfl

/-- One-step update of `readyChains` in `algFRR`. -/
theorem algFRR_step_readyChains (f : ℕ) (p : P) (s : AlgFRRState P) (st : Bool)
    (inbox : Set (P × AlgFRRMsg P)) :
    ((algFRR f).step p s st inbox).readyChains = s.readyChains ∪ algFRRRecvReady p inbox := by
  rfl

/-- One-step update condition for `ready = true` in `algFRR`. -/
theorem algFRR_step_ready_iff (f : ℕ) (p : P) (s : AlgFRRState P) (st : Bool)
    (inbox : Set (P × AlgFRRMsg P)) :
    ((algFRR f).step p s st inbox).ready = true ↔
      s.ready = true ∨
      HasDisjointChains (f + 1) (s.readyChains ∪ algFRRRecvReady p inbox) ∨
      HasDisjointChains (2 * f + 1) (s.startChains ∪ algFRRRecvStart p inbox) := by
  change (s.ready || _ || _) = true ↔ _
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- One-step update condition for `wit = true` in `algFRR`. -/
theorem algFRR_step_wit_iff (f : ℕ) (p : P) (s : AlgFRRState P) (st : Bool)
    (inbox : Set (P × AlgFRRMsg P)) :
    ((algFRR f).step p s st inbox).wit = true ↔
      s.wit = true ∨
      ((algFRR f).step p s st inbox).ready = true ∨
      st = true ∨
      HasDisjointChains (f + 1) (s.startChains ∪ algFRRRecvStart p inbox) := by
  rw [algFRR_step_ready_iff]
  change (s.wit || (s.ready || _ || _) || st || _) = true ↔ _
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- Outgoing message payload of `algFRR`. -/
theorem algFRR_send_eq (f : ℕ) (p : P) (s : AlgFRRState P) (q : P) :
    (algFRR f).send p s q =
      some (if s.wit = true then {[]} else s.startChains,
            if s.ready = true then {[]} else s.readyChains) := by
  rfl

/-- Firing predicate of `algFRR` equals `s.ready`. -/
theorem algFRR_hasFired_eq (f : ℕ) (s : AlgFRRState P) :
    (algFRR f).hasFired s = s.ready := by
  rfl

/-- Monotonicity of `startChains` over time in `algFRR`. -/
theorem algFRR_startChains_mono (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (runState (algFRR f) cfg t₁ p).startChains ⊆ (runState (algFRR f) cfg t₂ p).startChains := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step t _ ih =>
    intro c hc
    have hct := ih hc
    rw [runState_succ]
    split_ifs with hw
    · have hempty : (runState (algFRR f) cfg t p).startChains = ∅ := by
        cases t with
        | zero => rw [runState_zero, algFRR_init_startChains]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFRR_init_startChains]
      rw [hempty] at hct
      exact hct.elim
    · rw [algFRR_step_startChains]
      exact Or.inl hct

/-- Monotonicity of `readyChains` over time in `algFRR`. -/
theorem algFRR_readyChains_mono (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (runState (algFRR f) cfg t₁ p).readyChains ⊆ (runState (algFRR f) cfg t₂ p).readyChains := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step t _ ih =>
    intro c hc
    have hct := ih hc
    rw [runState_succ]
    split_ifs with hw
    · have hempty : (runState (algFRR f) cfg t p).readyChains = ∅ := by
        cases t with
        | zero => rw [runState_zero, algFRR_init_readyChains]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFRR_init_readyChains]
      rw [hempty] at hct
      exact hct.elim
    · rw [algFRR_step_readyChains]
      exact Or.inl hct

/-- Monotonicity of `wit = true` over time in `algFRR`. -/
theorem algFRR_wit_mono (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hw : (runState (algFRR f) cfg t₁ p).wit = true) :
    (runState (algFRR f) cfg t₂ p).wit = true := by
  induction hle with
  | refl => exact hw
  | @step t _ ih =>
    rw [runState_succ]
    split_ifs with hlt
    · have hfalse : (runState (algFRR f) cfg t p).wit = false := by
        cases t with
        | zero => rw [runState_zero, algFRR_init_wit]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFRR_init_wit]
      rw [hfalse] at ih
      cases ih
    · exact (algFRR_step_wit_iff f p _ _ _).mpr (Or.inl ih)

/-- Monotonicity of `ready = true` over time in `algFRR`. -/
theorem algFRR_ready_mono (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hr : (runState (algFRR f) cfg t₁ p).ready = true) :
    (runState (algFRR f) cfg t₂ p).ready = true := by
  induction hle with
  | refl => exact hr
  | @step t _ ih =>
    rw [runState_succ]
    split_ifs with hlt
    · have hfalse : (runState (algFRR f) cfg t p).ready = false := by
        cases t with
        | zero => rw [runState_zero, algFRR_init_ready]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFRR_init_ready]
      rw [hfalse] at ih
      cases ih
    · exact (algFRR_step_ready_iff f p _ _ _).mpr (Or.inl ih)

/-- **Lemma `lem:alg2unforg` (`main.tex:526-532`)**:
Algorithm 2 (`algFRR`) satisfies Unforgeability for every run with at most `f` Byzantine
processes. -/
theorem algFRR_unforgeability (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) (hbyz : #cfg.byz ≤ f) :
    SatisfiesUnforgeability (algFRR f) cfg := by
  rw [satisfiesUnforgeability_iff]
  rintro ⟨p, hpB, hp_fired⟩
  obtain ⟨t, hfired⟩ := (fired_iff _ _ _).mp hp_fired
  by_contra hnoStart
  push Not at hnoStart
  have hinv : ∀ k : ℕ, ∀ q, q ∉ cfg.byz →
      (runState (algFRR f) cfg k q).wit = false ∧
      (runState (algFRR f) cfg k q).ready = false ∧
      (∀ c ∈ (runState (algFRR f) cfg k q).startChains, ∃ b ∈ cfg.byz, b ∈ c) ∧
      (∀ c ∈ (runState (algFRR f) cfg k q).readyChains, ∃ b ∈ cfg.byz, b ∈ c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hqB
      cases k with
      | zero =>
        rw [runState_zero, algFRR_init_wit, algFRR_init_ready,
          algFRR_init_startChains, algFRR_init_readyChains]
        exact ⟨rfl, rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
      | succ k =>
        rw [runState_succ]
        split_ifs with hw
        · rw [algFRR_init_wit, algFRR_init_ready,
            algFRR_init_startChains, algFRR_init_readyChains]
          exact ⟨rfl, rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
        · obtain ⟨hprev_w, hprev_r, hprev_H, hprev_V⟩ := ih k (Nat.lt_succ_self k) q hqB
          have hH'_hits : ∀ c' ∈ (runState (algFRR f) cfg k q).startChains ∪
              algFRRRecvStart q (deliveredAt (algFRR f) cfg k q), ∃ b ∈ cfg.byz, b ∈ c' := by
            intro c' hc'
            rcases hc' with hc' | ⟨sendid, msg, c, hdel, hcmsg, -, -, rfl⟩
            · exact hprev_H c' hc'
            · by_cases hsB : sendid ∈ cfg.byz
              · exact ⟨sendid, hsB, by simp⟩
              · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
                obtain ⟨hs_w, -, hs_H, -⟩ := ih t_s (by omega) sendid hsB
                by_cases hsw : t_s < cfg.env.wakeTime sendid
                · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
                · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFRR_send_eq] at hsent
                  have hmsg := Option.some.inj hsent
                  rw [← hmsg] at hcmsg
                  simp only [hs_w, Bool.false_eq_true, ↓reduceIte] at hcmsg
                  obtain ⟨b, hbB, hbc⟩ := hs_H c hcmsg
                  exact ⟨b, hbB, List.mem_append_left _ hbc⟩
          have hV'_hits : ∀ c' ∈ (runState (algFRR f) cfg k q).readyChains ∪
              algFRRRecvReady q (deliveredAt (algFRR f) cfg k q), ∃ b ∈ cfg.byz, b ∈ c' := by
            intro c' hc'
            rcases hc' with hc' | ⟨sendid, msg, c, hdel, hcmsg, -, -, rfl⟩
            · exact hprev_V c' hc'
            · by_cases hsB : sendid ∈ cfg.byz
              · exact ⟨sendid, hsB, by simp⟩
              · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
                obtain ⟨-, hs_r, -, hs_V⟩ := ih t_s (by omega) sendid hsB
                by_cases hsw : t_s < cfg.env.wakeTime sendid
                · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
                · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFRR_send_eq] at hsent
                  have hmsg := Option.some.inj hsent
                  rw [← hmsg] at hcmsg
                  simp only [hs_r, Bool.false_eq_true, ↓reduceIte] at hcmsg
                  obtain ⟨b, hbB, hbc⟩ := hs_V c hcmsg
                  exact ⟨b, hbB, List.mem_append_left _ hbc⟩
          have hnoH1 : ¬ HasDisjointChains (f + 1) ((runState (algFRR f) cfg k q).startChains ∪
              algFRRRecvStart q (deliveredAt (algFRR f) cfg k q)) :=
            not_hasDisjointChains_of_forall_hits (by omega) hH'_hits
          have hnoH2 : ¬ HasDisjointChains (2 * f + 1) ((runState (algFRR f) cfg k q).startChains ∪
              algFRRRecvStart q (deliveredAt (algFRR f) cfg k q)) :=
            not_hasDisjointChains_of_forall_hits (by omega) hH'_hits
          have hnoV1 : ¬ HasDisjointChains (f + 1) ((runState (algFRR f) cfg k q).readyChains ∪
              algFRRRecvReady q (deliveredAt (algFRR f) cfg k q)) :=
            not_hasDisjointChains_of_forall_hits (by omega) hV'_hits
          have hnoWit : cfg.env.witnessStartAt k q ≠ true := by
            intro hwit
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp hwit
            exact hnoStart q hqB ((EventSchedule.mem_participating_iff _ _).mpr ⟨t₁, k, htim⟩)
          have hnotR : ((algFRR f).step q (runState (algFRR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (algFRR f) cfg k q)).ready ≠ true := by
            intro hr
            rcases (algFRR_step_ready_iff f q _ _ _).mp hr with h1 | h2 | h3
            · rw [hprev_r] at h1; cases h1
            · exact hnoV1 h2
            · exact hnoH2 h3
          have hnotW : ((algFRR f).step q (runState (algFRR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (algFRR f) cfg k q)).wit ≠ true := by
            intro hwit
            rcases (algFRR_step_wit_iff f q _ _ _).mp hwit with h1 | h2 | h3 | h4
            · rw [hprev_w] at h1; cases h1
            · exact hnotR h2
            · exact hnoWit h3
            · exact hnoH1 h4
          refine ⟨Bool.eq_false_iff.mpr hnotW, Bool.eq_false_iff.mpr hnotR, ?_, ?_⟩
          · rw [algFRR_step_startChains]; exact hH'_hits
          · rw [algFRR_step_readyChains]; exact hV'_hits
  have hfalse := (hinv t p hpB).2.1
  rw [firedAt_iff, algFRR_hasFired_eq, hfalse] at hfired
  cases hfired

/-! ### Causal `START` and `READY` path propagation for Algorithm 2 -/

/-- Along any duplicate-free all-correct path `p` (`2 ≤ p.length`) whose origin `p[0]` already
has `wit = true` at tick `t₀ ≤ ts 0`, by tick `d_last + 1` right after delivery of the final hop,
`p[last]` either has `wit = true` or holds a nonempty `START` chain inside `p \ {p[last]}`. -/
theorem algFRR_start_chain_of_causal_path (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P))
    (hawake : cfg.env.IsAwakeBeforeComm) {p : List P} (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hcorr : ∀ x ∈ p, x ∉ cfg.byz)
    {t₀ : ℕ} (hwit0 : (runState (algFRR f) cfg t₀ (p[0]'(by omega))).wit = true)
    {ts : Fin (p.length - 1) → ℕ} (hts0 : t₀ ≤ ts ⟨0, by omega⟩)
    (hmem : ∀ i : Fin (p.length - 1),
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ cfg.env.messages.domain)
    (hstep : ∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ))
    {d_last : ℕ}
    (hlast_del : cfg.env.messages.schedule.deliver (p[p.length - 2]'(by omega))
      (p[p.length - 1]'(by omega)) (ts ⟨p.length - 2, by omega⟩) = (d_last : WithTop ℕ)) :
    (runState (algFRR f) cfg (d_last + 1) (p[p.length - 1]'(by omega))).wit = true ∨
      ∃ c ∈ (runState (algFRR f) cfg (d_last + 1) (p[p.length - 1]'(by omega))).startChains,
        c ≠ [] ∧ ∀ x ∈ c, x ∈ p ∧ x ≠ p[p.length - 1]'(by omega) := by
  have hdeliv_ex : ∀ i : Fin (p.length - 1), ∃ d : ℕ,
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) =
        (d : WithTop ℕ) := by
    intro i
    by_cases hi : i.1 + 1 < p.length - 1
    · have hlt := hstep i hi
      cases hd : cfg.env.messages.schedule.deliver (p[i.1]'(by omega))
          (p[i.1 + 1]'(by omega)) (ts i) with
      | top => rw [hd] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d => exact ⟨d, rfl⟩
    · have hieq : i.1 = p.length - 2 := by omega
      have hidx : i = ⟨p.length - 2, by omega⟩ := Fin.ext hieq
      refine ⟨d_last, ?_⟩
      have h1 : p[i.1]'(by omega) = p[p.length - 2]'(by omega) := by congr 1
      have h2 : p[i.1 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      have hts : ts i = ts ⟨p.length - 2, by omega⟩ := congrArg ts hidx
      rw [h1, h2, hts]
      exact hlast_del
  choose deliv hdeliv using hdeliv_ex
  have hind : ∀ (k : ℕ) (hk : k < p.length - 1),
      (runState (algFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).wit = true ∨
      ∃ c ∈ (runState (algFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).startChains,
        c ≠ [] ∧ ∀ x ∈ c, ∃ (j : ℕ) (_ : j ≤ k), x = p[j]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_wit : (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).wit = true :=
        algFRR_wit_mono f cfg _ hts0 hwit0
      have h0_corr : p[0]'(by omega) ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have h0_wake : cfg.env.wakeTime (p[0]'(by omega)) ≤ ts ⟨0, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨0, hk⟩) |>.1
      have hsent0 : sentAt (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega)) (p[1]'(by omega)) =
          some ({[]},
            if (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).ready = true then {[]}
            else (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).readyChains) := by
        rw [sentAt_of_not_mem_byz_of_le _ _ h0_corr h0_wake, algFRR_send_eq, h0_wit]
        rfl
      have hdel0 := mem_deliveredAt_of_sentAt (hmem ⟨0, hk⟩) (hdeliv ⟨0, hk⟩) hsent0
      have h1_wake : ¬ (deliv ⟨0, hk⟩ < cfg.env.wakeTime (p[1]'(by omega))) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨0, hk⟩) |>.2 _ (hdeliv ⟨0, hk⟩))
      refine Or.inr ⟨[p[0]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
      · rw [runState_succ]
        simp only [h1_wake, ↓reduceIte, algFRR_step_startChains]
        exact Or.inr ⟨p[0]'(by omega), _, [], hdel0, Set.mem_singleton [],
          List.not_mem_nil, List.not_mem_nil, rfl⟩
      · simp only [List.mem_singleton] at hx
        exact ⟨0, le_refl 0, hx⟩
    | succ k ih =>
      intro hk
      have hk' : k < p.length - 1 := by omega
      have hprev := ih hk'
      have hlt_ts : deliv ⟨k, hk'⟩ < ts ⟨k + 1, hk⟩ := by
        have h1 := hstep ⟨k, hk'⟩ hk
        rw [hdeliv ⟨k, hk'⟩] at h1
        exact WithTop.coe_lt_coe.mp h1
      have hle_ts : deliv ⟨k, hk'⟩ + 1 ≤ ts ⟨k + 1, hk⟩ := by omega
      have hk_corr : p[k + 1]'(by omega) ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have hk_wake : cfg.env.wakeTime (p[k + 1]'(by omega)) ≤ ts ⟨k + 1, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨k + 1, hk⟩) |>.1
      have hnext_wake : ¬ (deliv ⟨k + 1, hk⟩ < cfg.env.wakeTime (p[k + 2]'(by omega))) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨k + 1, hk⟩) |>.2 _ (hdeliv ⟨k + 1, hk⟩))
      by_cases hkw : (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).wit = true
      · have hsent : sentAt (algFRR f) cfg (ts ⟨k + 1, hk⟩)
            (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) =
            some ({[]}, if (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩)
              (p[k + 1]'(by omega))).ready = true then {[]}
              else (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩)
                (p[k + 1]'(by omega))).readyChains) := by
          rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFRR_send_eq, hkw]
          rfl
        have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
        refine Or.inr ⟨[p[k + 1]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
        · rw [runState_succ]
          simp only [hnext_wake, ↓reduceIte, algFRR_step_startChains]
          exact Or.inr ⟨p[k + 1]'(by omega), _, [], hdel, Set.mem_singleton [],
            List.not_mem_nil, List.not_mem_nil, rfl⟩
        · simp only [List.mem_singleton] at hx
          exact ⟨k + 1, le_refl _, hx⟩
      · have hnotw_prev : (runState (algFRR f) cfg (deliv ⟨k, hk'⟩ + 1)
            (p[k + 1]'(by omega))).wit ≠ true := fun hw0 ↦
          hkw (algFRR_wit_mono f cfg _ hle_ts hw0)
        rcases hprev with hw0 | ⟨c, hc_mem, -, hc_sub⟩
        · exact absurd hw0 hnotw_prev
        · have hc_at_ts := algFRR_startChains_mono f cfg _ hle_ts hc_mem
          have hsent : sentAt (algFRR f) cfg (ts ⟨k + 1, hk⟩)
              (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) =
              some ((runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).startChains,
                if (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).ready = true
                then {[]}
                else (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩)
                  (p[k + 1]'(by omega))).readyChains) := by
            rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFRR_send_eq,
              Bool.eq_false_iff.mpr hkw]
            rfl
          have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
          have hnot_k1 : p[k + 1]'(by omega) ∉ c := by
            intro hmem_c
            obtain ⟨j, hjle, hjeq⟩ := hc_sub _ hmem_c
            have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
            omega
          have hnot_k2 : p[k + 2]'(by omega) ∉ c := by
            intro hmem_c
            obtain ⟨j, hjle, hjeq⟩ := hc_sub _ hmem_c
            have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
            omega
          refine Or.inr ⟨c ++ [p[k + 1]'(by omega)], ?_, List.append_ne_nil_of_right_ne_nil _
            (List.cons_ne_nil _ _), fun x hx ↦ ?_⟩
          · rw [runState_succ]
            simp only [hnext_wake, ↓reduceIte, algFRR_step_startChains]
            exact Or.inr ⟨p[k + 1]'(by omega), _, c, hdel, hc_at_ts, hnot_k2, hnot_k1, rfl⟩
          · rcases List.mem_append.mp hx with hxc | hxs
            · obtain ⟨j, hjle, hjeq⟩ := hc_sub x hxc
              exact ⟨j, by omega, hjeq⟩
            · simp only [List.mem_singleton] at hxs
              exact ⟨k + 1, le_refl _, hxs⟩
  have hlast := hind (p.length - 2) (by omega)
  have hpeq : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
  have hdeq : deliv ⟨p.length - 2, by omega⟩ = d_last := by
    have h1 := hdeliv ⟨p.length - 2, by omega⟩
    rw [hpeq, hlast_del] at h1
    exact WithTop.coe_eq_coe.mp h1.symm
  rw [hpeq, hdeq] at hlast
  rcases hlast with hw | ⟨c, hc_mem, hc_ne, hc_sub⟩
  · exact Or.inl hw
  · refine Or.inr ⟨c, hc_mem, hc_ne, fun x hx ↦ ?_⟩
    obtain ⟨j, hjle, rfl⟩ := hc_sub x hx
    refine ⟨List.getElem_mem _, fun heq ↦ ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega

/-- Along any duplicate-free all-correct path `p` (`2 ≤ p.length`) whose origin `p[0]` already
has `ready = true` at tick `t₀ ≤ ts 0`, by tick `d_last + 1`, `p[last]` either has `ready = true`
or holds a nonempty `READY` chain inside `p \ {p[last]}`. -/
theorem algFRR_ready_chain_of_causal_path (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P))
    (hawake : cfg.env.IsAwakeBeforeComm) {p : List P} (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hcorr : ∀ x ∈ p, x ∉ cfg.byz)
    {t₀ : ℕ} (hready0 : (runState (algFRR f) cfg t₀ (p[0]'(by omega))).ready = true)
    {ts : Fin (p.length - 1) → ℕ} (hts0 : t₀ ≤ ts ⟨0, by omega⟩)
    (hmem : ∀ i : Fin (p.length - 1),
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ cfg.env.messages.domain)
    (hstep : ∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ))
    {d_last : ℕ}
    (hlast_del : cfg.env.messages.schedule.deliver (p[p.length - 2]'(by omega))
      (p[p.length - 1]'(by omega)) (ts ⟨p.length - 2, by omega⟩) = (d_last : WithTop ℕ)) :
    (runState (algFRR f) cfg (d_last + 1) (p[p.length - 1]'(by omega))).ready = true ∨
      ∃ c ∈ (runState (algFRR f) cfg (d_last + 1) (p[p.length - 1]'(by omega))).readyChains,
        c ≠ [] ∧ ∀ x ∈ c, x ∈ p ∧ x ≠ p[p.length - 1]'(by omega) := by
  have hdeliv_ex : ∀ i : Fin (p.length - 1), ∃ d : ℕ,
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) =
        (d : WithTop ℕ) := by
    intro i
    by_cases hi : i.1 + 1 < p.length - 1
    · have hlt := hstep i hi
      cases hd : cfg.env.messages.schedule.deliver (p[i.1]'(by omega))
          (p[i.1 + 1]'(by omega)) (ts i) with
      | top => rw [hd] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d => exact ⟨d, rfl⟩
    · have hieq : i.1 = p.length - 2 := by omega
      have hidx : i = ⟨p.length - 2, by omega⟩ := Fin.ext hieq
      refine ⟨d_last, ?_⟩
      have h1 : p[i.1]'(by omega) = p[p.length - 2]'(by omega) := by congr 1
      have h2 : p[i.1 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      have hts : ts i = ts ⟨p.length - 2, by omega⟩ := congrArg ts hidx
      rw [h1, h2, hts]
      exact hlast_del
  choose deliv hdeliv using hdeliv_ex
  have hind : ∀ (k : ℕ) (hk : k < p.length - 1),
      (runState (algFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).ready = true ∨
      ∃ c ∈ (runState (algFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).readyChains,
        c ≠ [] ∧ ∀ x ∈ c, ∃ (j : ℕ) (_ : j ≤ k), x = p[j]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_r : (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).ready = true :=
        algFRR_ready_mono f cfg _ hts0 hready0
      have h0_corr : p[0]'(by omega) ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have h0_wake : cfg.env.wakeTime (p[0]'(by omega)) ≤ ts ⟨0, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨0, hk⟩) |>.1
      have hsent0 : sentAt (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega)) (p[1]'(by omega)) =
          some (if (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).wit = true
            then {[]} else (runState (algFRR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).startChains,
            {[]}) := by
        rw [sentAt_of_not_mem_byz_of_le _ _ h0_corr h0_wake, algFRR_send_eq, h0_r]
        rfl
      have hdel0 := mem_deliveredAt_of_sentAt (hmem ⟨0, hk⟩) (hdeliv ⟨0, hk⟩) hsent0
      have h1_wake : ¬ (deliv ⟨0, hk⟩ < cfg.env.wakeTime (p[1]'(by omega))) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨0, hk⟩) |>.2 _ (hdeliv ⟨0, hk⟩))
      refine Or.inr ⟨[p[0]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
      · rw [runState_succ]
        simp only [h1_wake, ↓reduceIte, algFRR_step_readyChains]
        exact Or.inr ⟨p[0]'(by omega), _, [], hdel0, Set.mem_singleton [],
          List.not_mem_nil, List.not_mem_nil, rfl⟩
      · simp only [List.mem_singleton] at hx
        exact ⟨0, le_refl 0, hx⟩
    | succ k ih =>
      intro hk
      have hk' : k < p.length - 1 := by omega
      have hprev := ih hk'
      have hlt_ts : deliv ⟨k, hk'⟩ < ts ⟨k + 1, hk⟩ := by
        have h1 := hstep ⟨k, hk'⟩ hk
        rw [hdeliv ⟨k, hk'⟩] at h1
        exact WithTop.coe_lt_coe.mp h1
      have hle_ts : deliv ⟨k, hk'⟩ + 1 ≤ ts ⟨k + 1, hk⟩ := by omega
      have hk_corr : p[k + 1]'(by omega) ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have hk_wake : cfg.env.wakeTime (p[k + 1]'(by omega)) ≤ ts ⟨k + 1, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨k + 1, hk⟩) |>.1
      have hnext_wake : ¬ (deliv ⟨k + 1, hk⟩ < cfg.env.wakeTime (p[k + 2]'(by omega))) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨k + 1, hk⟩) |>.2 _ (hdeliv ⟨k + 1, hk⟩))
      by_cases hkr : (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).ready = true
      · have hsent : sentAt (algFRR f) cfg (ts ⟨k + 1, hk⟩)
            (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) =
            some (if (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).wit = true
              then {[]}
              else (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).startChains,
              {[]}) := by
          rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFRR_send_eq, hkr]
          rfl
        have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
        refine Or.inr ⟨[p[k + 1]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
        · rw [runState_succ]
          simp only [hnext_wake, ↓reduceIte, algFRR_step_readyChains]
          exact Or.inr ⟨p[k + 1]'(by omega), _, [], hdel, Set.mem_singleton [],
            List.not_mem_nil, List.not_mem_nil, rfl⟩
        · simp only [List.mem_singleton] at hx
          exact ⟨k + 1, le_refl _, hx⟩
      · have hnotr_prev : (runState (algFRR f) cfg (deliv ⟨k, hk'⟩ + 1)
            (p[k + 1]'(by omega))).ready ≠ true := fun hr0 ↦
          hkr (algFRR_ready_mono f cfg _ hle_ts hr0)
        rcases hprev with hr0 | ⟨c, hc_mem, -, hc_sub⟩
        · exact absurd hr0 hnotr_prev
        · have hc_at_ts := algFRR_readyChains_mono f cfg _ hle_ts hc_mem
          have hsent : sentAt (algFRR f) cfg (ts ⟨k + 1, hk⟩)
              (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) =
              some (if (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).wit = true
                then {[]}
                else (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).startChains,
                (runState (algFRR f) cfg (ts ⟨k + 1, hk⟩)
                  (p[k + 1]'(by omega))).readyChains) := by
            rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFRR_send_eq,
              Bool.eq_false_iff.mpr hkr]
            rfl
          have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
          have hnot_k1 : p[k + 1]'(by omega) ∉ c := by
            intro hmem_c
            obtain ⟨j, hjle, hjeq⟩ := hc_sub _ hmem_c
            have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
            omega
          have hnot_k2 : p[k + 2]'(by omega) ∉ c := by
            intro hmem_c
            obtain ⟨j, hjle, hjeq⟩ := hc_sub _ hmem_c
            have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
            omega
          refine Or.inr ⟨c ++ [p[k + 1]'(by omega)], ?_, List.append_ne_nil_of_right_ne_nil _
            (List.cons_ne_nil _ _), fun x hx ↦ ?_⟩
          · rw [runState_succ]
            simp only [hnext_wake, ↓reduceIte, algFRR_step_readyChains]
            exact Or.inr ⟨p[k + 1]'(by omega), _, c, hdel, hc_at_ts, hnot_k2, hnot_k1, rfl⟩
          · rcases List.mem_append.mp hx with hxc | hxs
            · obtain ⟨j, hjle, hjeq⟩ := hc_sub x hxc
              exact ⟨j, by omega, hjeq⟩
            · simp only [List.mem_singleton] at hxs
              exact ⟨k + 1, le_refl _, hxs⟩
  have hlast := hind (p.length - 2) (by omega)
  have hpeq : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
  have hdeq : deliv ⟨p.length - 2, by omega⟩ = d_last := by
    have h1 := hdeliv ⟨p.length - 2, by omega⟩
    rw [hpeq, hlast_del] at h1
    exact WithTop.coe_eq_coe.mp h1.symm
  rw [hpeq, hdeq] at hlast
  rcases hlast with hr | ⟨c, hc_mem, hc_ne, hc_sub⟩
  · exact Or.inl hr
  · refine Or.inr ⟨c, hc_mem, hc_ne, fun x hx ↦ ?_⟩
    obtain ⟨j, hjle, rfl⟩ := hc_sub x hx
    refine ⟨List.getElem_mem _, fun heq ↦ ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega

/-! ### Three-graph causal realization helpers -/

/-- Causal timestamps realizing `p₁` (in `G₁`), followed by edge `(w, q)` (in `G₂`), followed by
`p₃` (in `G₃`), starting at or after `t_base`. -/
def HasThreeGraphRealization (F : DiscreteFragment P ℕ) (t_base : ℕ)
    (p₁ : List P) (w q : P) (p₃ : List P) : Prop :=
  ∃ (ts₁ : Fin (p₁.length - 1) → ℕ) (t_mid : ℕ) (ts₃ : Fin (p₃.length - 1) → ℕ),
    (∀ i : Fin (p₁.length - 1), t_base ≤ ts₁ i) ∧
    (∀ i : Fin (p₁.length - 1),
      (p₁[i.1]'(by omega), p₁[i.1 + 1]'(by omega), ts₁ i) ∈ F.domain) ∧
    (∀ (i : Fin (p₁.length - 1)) (hi : i.1 + 1 < p₁.length - 1),
      F.schedule.deliver (p₁[i.1]'(by omega)) (p₁[i.1 + 1]'(by omega)) (ts₁ i) <
        (ts₁ ⟨i.1 + 1, hi⟩ : WithTop ℕ)) ∧
    (∀ (h₁ : 0 < p₁.length - 1),
      F.schedule.deliver (p₁[p₁.length - 2]'(by omega)) (p₁[p₁.length - 1]'(by omega))
        (ts₁ ⟨p₁.length - 2, by omega⟩) < (t_mid : WithTop ℕ)) ∧
    t_base ≤ t_mid ∧
    (w, q, t_mid) ∈ F.domain ∧
    F.schedule.deliver w q t_mid < ⊤ ∧
    (∀ (h₃ : 0 < p₃.length - 1),
      F.schedule.deliver w q t_mid < (ts₃ ⟨0, h₃⟩ : WithTop ℕ)) ∧
    (∀ j : Fin (p₃.length - 1),
      (p₃[j.1]'(by omega), p₃[j.1 + 1]'(by omega), ts₃ j) ∈ F.domain) ∧
    (∀ (j : Fin (p₃.length - 1)) (hj : j.1 + 1 < p₃.length - 1),
      F.schedule.deliver (p₃[j.1]'(by omega)) (p₃[j.1 + 1]'(by omega)) (ts₃ j) <
        (ts₃ ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
    (∀ (h₃ : 0 < p₃.length - 1),
      F.schedule.deliver (p₃[p₃.length - 2]'(by omega)) (p₃[p₃.length - 1]'(by omega))
        (ts₃ ⟨p₃.length - 2, by omega⟩) < ⊤)

/-- Characterization lemma for `HasThreeGraphRealization`. -/
theorem hasThreeGraphRealization_iff (F : DiscreteFragment P ℕ) (t_base : ℕ)
    (p₁ : List P) (w q : P) (p₃ : List P) :
    HasThreeGraphRealization F t_base p₁ w q p₃ ↔
      ∃ (ts₁ : Fin (p₁.length - 1) → ℕ) (t_mid : ℕ) (ts₃ : Fin (p₃.length - 1) → ℕ),
        (∀ i : Fin (p₁.length - 1), t_base ≤ ts₁ i) ∧
        (∀ i : Fin (p₁.length - 1),
          (p₁[i.1]'(by omega), p₁[i.1 + 1]'(by omega), ts₁ i) ∈ F.domain) ∧
        (∀ (i : Fin (p₁.length - 1)) (hi : i.1 + 1 < p₁.length - 1),
          F.schedule.deliver (p₁[i.1]'(by omega)) (p₁[i.1 + 1]'(by omega)) (ts₁ i) <
            (ts₁ ⟨i.1 + 1, hi⟩ : WithTop ℕ)) ∧
        (∀ (h₁ : 0 < p₁.length - 1),
          F.schedule.deliver (p₁[p₁.length - 2]'(by omega)) (p₁[p₁.length - 1]'(by omega))
            (ts₁ ⟨p₁.length - 2, by omega⟩) < (t_mid : WithTop ℕ)) ∧
        t_base ≤ t_mid ∧
        (w, q, t_mid) ∈ F.domain ∧
        F.schedule.deliver w q t_mid < ⊤ ∧
        (∀ (h₃ : 0 < p₃.length - 1),
          F.schedule.deliver w q t_mid < (ts₃ ⟨0, h₃⟩ : WithTop ℕ)) ∧
        (∀ j : Fin (p₃.length - 1),
          (p₃[j.1]'(by omega), p₃[j.1 + 1]'(by omega), ts₃ j) ∈ F.domain) ∧
        (∀ (j : Fin (p₃.length - 1)) (hj : j.1 + 1 < p₃.length - 1),
          F.schedule.deliver (p₃[j.1]'(by omega)) (p₃[j.1 + 1]'(by omega)) (ts₃ j) <
            (ts₃ ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
        (∀ (h₃ : 0 < p₃.length - 1),
          F.schedule.deliver (p₃[p₃.length - 2]'(by omega)) (p₃[p₃.length - 1]'(by omega))
            (ts₃ ⟨p₃.length - 2, by omega⟩) < ⊤) :=
  Iff.rfl

/-- Extract `HasThreeGraphRealization` from a finite communication abstraction
`ST · G₁ · G₂ · G₃`. -/
theorem hasThreeGraphRealization_of_commAbs {env : CommEnv P} {G₁ G₂ G₃ : Digraph P}
    (habs : IsFiniteCommAbstraction env.toRunFragment
      [.event .start, .network G₁, .network G₂, .network G₃])
    {s w q v : P} {t_i t_f : ℕ} (htim : env.startSched.timing s = some (t_i, t_f))
    {p₁ p₃ : List P} (hp₁ : G₁.IsDipath s w p₁) (hwq : w ≠ q) (hadj : G₂.Adj w q)
    (hp₃ : G₃.IsDipath q v p₃) :
    HasThreeGraphRealization env.messages (t_f + 1) p₁ w q p₃ := by
  have hs_part : s ∈ (env.toRunFragment.events SystemEvent.start).participating := by
    rw [CommEnv.toRunFragment_events]
    exact (EventSchedule.mem_participating_iff _ _).mpr ⟨t_i, t_f, htim⟩
  have hdip2 : G₂.IsDipath w q [w, q] :=
    ⟨by simp [hwq], rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton q⟩⟩
  have hwalk0 : IsCommWalk env.toRunFragment
      [.event .start, .network G₁, .network G₂, .network G₃] s v
      (.evt .start s ::
        (dipathToMsgSteps p₁ ++ (dipathToMsgSteps [w, q] ++ (dipathToMsgSteps p₃ ++ [])))) :=
    IsCommWalk.eventLoop hs_part
      (IsCommWalk.network hp₁
        (IsCommWalk.network hdip2
          (IsCommWalk.network hp₃ (IsCommWalk.nil v))))
  have hws_eq :
      (CommWalkStep.evt SystemEvent.start s ::
        (dipathToMsgSteps p₁ ++ (dipathToMsgSteps [w, q] ++ (dipathToMsgSteps p₃ ++ [])))) =
      (CommWalkStep.evt SystemEvent.start s ::
        (dipathToMsgSteps p₁ ++ (CommWalkStep.msg w q :: dipathToMsgSteps p₃))) := by
    simp only [dipathToMsgSteps_cons_cons, dipathToMsgSteps_singleton, List.append_nil,
      List.singleton_append]
  rw [hws_eq] at hwalk0
  let tail_ws : List (CommWalkStep P SystemEvent) :=
    dipathToMsgSteps p₁ ++ (CommWalkStep.msg w q :: dipathToMsgSteps p₃)
  let ws : List (CommWalkStep P SystemEvent) := CommWalkStep.evt SystemEvent.start s :: tail_ws
  obtain ⟨t, ht⟩ := (hasCommRealization_iff _ ws).mp
    (((isFiniteCommAbstraction_iff _ _).mp habs).2 s v ws hwalk0)
  set n₁ := p₁.length - 1
  set n₃ := p₃.length - 1
  have hlen_d1 : (dipathToMsgSteps (E := SystemEvent) p₁).length = n₁ :=
    length_dipathToMsgSteps p₁
  have hlen_d3 : (dipathToMsgSteps (E := SystemEvent) p₃).length = n₃ :=
    length_dipathToMsgSteps p₃
  have hlen_tail : tail_ws.length = n₁ + 1 + n₃ := by
    simp only [tail_ws, List.length_append, List.length_cons, hlen_d1, hlen_d3]
    omega
  have hlen_ws : ws.length = n₁ + n₃ + 2 := by
    simp only [ws, List.length_cons, hlen_tail]
    omega
  have hws_get_d1 : ∀ (i : ℕ) (hi : i < n₁),
      ws[i + 1]'(by omega) = CommWalkStep.msg (p₁[i]'(by omega)) (p₁[i + 1]'(by omega)) := by
    intro i hi
    change tail_ws[i]'(by omega) = _
    simp only [tail_ws]
    rw [List.getElem_append_left (by omega)]
    exact getElem_dipathToMsgSteps p₁ i (by omega)
  have hws_get_mid : ws[n₁ + 1]'(by omega) = CommWalkStep.msg w q := by
    change tail_ws[n₁]'(by omega) = _
    simp only [tail_ws]
    rw [List.getElem_append_right (by omega)]
    simp [hlen_d1]
  have hws_get_d3 : ∀ (j : ℕ) (hj : j < n₃),
      ws[n₁ + 2 + j]'(by omega) = CommWalkStep.msg (p₃[j]'(by omega)) (p₃[j + 1]'(by omega)) := by
    intro j hj
    have hidx : n₁ + 2 + j = (n₁ + 1 + j) + 1 := by omega
    have h1 : ws[n₁ + 2 + j]'(by omega) = tail_ws[n₁ + 1 + j]'(by omega) := by
      have : ws[n₁ + 2 + j]'(by omega) = ws[(n₁ + 1 + j) + 1]'(by omega) := by congr 1
      rw [this]
      rfl
    rw [h1]
    simp only [tail_ws]
    rw [List.getElem_append_right (by omega)]
    have hsub : n₁ + 1 + j - (dipathToMsgSteps (E := SystemEvent) p₁).length = j + 1 := by
      rw [hlen_d1]; omega
    simp only [hsub, List.getElem_cons_succ]
    exact getElem_dipathToMsgSteps p₃ j (by omega)
  have h0 := ht ⟨0, by omega⟩
  simp only [ws, List.getElem_cons_zero, CommEnv.toRunFragment_events] at h0
  obtain ⟨t_f', htim', hgt0⟩ := h0
  have htf_eq : t_f' = t_f := (Prod.mk.inj (Option.some.inj (htim'.symm.trans htim))).2
  rw [htf_eq] at hgt0
  have ht_gt_tf : ∀ (k : ℕ) (hk : 1 ≤ k) (hkl : k < ws.length), t_f < t ⟨k, hkl⟩ := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkl
      cases k with
      | zero => exact hgt0 hkl
      | succ k' =>
        have hprev := ih (by omega) (by omega)
        have hstepk := ht ⟨k' + 1, by omega⟩
        have hmsg_lt : t ⟨k' + 1, by omega⟩ < t ⟨k' + 2, hkl⟩ := by
          cases hwk : ws[k' + 1]'(by omega) with
          | evt e p =>
            exfalso
            by_cases hc1 : k' < n₁
            · have := hws_get_d1 k' hc1; rw [this] at hwk; cases hwk
            · by_cases hc2 : k' = n₁
              · have := hws_get_mid
                have hcongr : ws[k' + 1]'(by omega) = ws[n₁ + 1]'(by omega) := by congr 1; omega
                rw [hcongr, this] at hwk; cases hwk
              · have := hws_get_d3 (k' - n₁ - 1) (by omega)
                have hcongr : ws[k' + 1]'(by omega) = ws[n₁ + 2 + (k' - n₁ - 1)]'(by omega) := by
                  congr 1; omega
                rw [hcongr, this] at hwk; cases hwk
          | msg u x =>
            rw [hwk] at hstepk
            simp only [CommEnv.toRunFragment_messages] at hstepk
            have hlt1 := env.messages.schedule.lt_deliver u x (t ⟨k' + 1, by omega⟩)
            have hlt2 := hstepk.2.1 hkl
            exact WithTop.coe_lt_coe.mp (hlt1.trans hlt2)
        exact hprev.trans hmsg_lt
  let ts₁ : Fin n₁ → ℕ := fun i ↦ t ⟨i.1 + 1, by omega⟩
  let t_mid : ℕ := t ⟨n₁ + 1, by omega⟩
  let ts₃ : Fin n₃ → ℕ := fun j ↦ t ⟨n₁ + 2 + j.1, by omega⟩
  refine ⟨ts₁, t_mid, ts₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := ht_gt_tf (i.1 + 1) (by omega) (by omega)
    dsimp only [ts₁]
    omega
  · intro i
    have hi := ht ⟨i.1 + 1, by omega⟩
    dsimp only at hi
    rw [hws_get_d1 i.1 i.2] at hi
    simpa [ts₁, CommEnv.toRunFragment_messages] using hi.1
  · intro i hi
    have hti := ht ⟨i.1 + 1, by omega⟩
    dsimp only at hti
    rw [hws_get_d1 i.1 i.2] at hti
    have hlt := hti.2.1 (by omega)
    simpa [ts₁, CommEnv.toRunFragment_messages] using hlt
  · intro h₁
    have hti := ht ⟨(n₁ - 1) + 1, by omega⟩
    dsimp only at hti
    rw [hws_get_d1 (n₁ - 1) (by omega)] at hti
    have hlt := hti.2.1 (by omega)
    have hidx : (⟨(n₁ - 1) + 1 + 1, by omega⟩ : Fin ws.length) = ⟨n₁ + 1, by omega⟩ :=
      Fin.ext (show (n₁ - 1) + 1 + 1 = n₁ + 1 by omega)
    have hp1 : p₁[n₁ - 1]'(by omega) = p₁[p₁.length - 2]'(by omega) := by congr 1
    have hp2 : p₁[n₁ - 1 + 1]'(by omega) = p₁[p₁.length - 1]'(by omega) := by congr 1; omega
    have hts_eq : t ⟨(n₁ - 1) + 1, by omega⟩ = ts₁ ⟨p₁.length - 2, by omega⟩ := by
      simp only [ts₁]; congr 1
    rw [hidx, hp1, hp2, hts_eq] at hlt
    simpa [t_mid, CommEnv.toRunFragment_messages] using hlt
  · have := ht_gt_tf (n₁ + 1) (by omega) (by omega)
    dsimp only [t_mid]
    omega
  · have hm := ht ⟨n₁ + 1, by omega⟩
    dsimp only at hm
    rw [hws_get_mid] at hm
    simpa [t_mid, CommEnv.toRunFragment_messages] using hm.1
  · have hm := ht ⟨n₁ + 1, by omega⟩
    dsimp only at hm
    rw [hws_get_mid] at hm
    by_cases h3 : n₃ = 0
    · simpa [t_mid, CommEnv.toRunFragment_messages] using hm.2.2 (by omega)
    · have hlt := hm.2.1 (by omega)
      exact lt_of_lt_of_le (by simpa [t_mid, CommEnv.toRunFragment_messages] using hlt) le_top
  · intro h₃
    have hm := ht ⟨n₁ + 1, by omega⟩
    dsimp only at hm
    rw [hws_get_mid] at hm
    have hlt := hm.2.1 (by omega)
    have hidx : (⟨n₁ + 1 + 1, by omega⟩ : Fin ws.length) = ⟨n₁ + 2 + 0, by omega⟩ :=
      Fin.ext (show n₁ + 1 + 1 = n₁ + 2 + 0 by omega)
    rw [hidx] at hlt
    simpa [t_mid, ts₃, CommEnv.toRunFragment_messages] using hlt
  · intro j
    have hj := ht ⟨n₁ + 2 + j.1, by omega⟩
    dsimp only at hj
    rw [hws_get_d3 j.1 j.2] at hj
    simpa [ts₃, CommEnv.toRunFragment_messages] using hj.1
  · intro j hj
    have htj := ht ⟨n₁ + 2 + j.1, by omega⟩
    dsimp only at htj
    rw [hws_get_d3 j.1 j.2] at htj
    have hlt := htj.2.1 (by omega)
    have hidx : (⟨n₁ + 2 + j.1 + 1, by omega⟩ : Fin ws.length) =
        ⟨n₁ + 2 + (j.1 + 1), by omega⟩ :=
      Fin.ext (show n₁ + 2 + j.1 + 1 = n₁ + 2 + (j.1 + 1) by omega)
    rw [hidx] at hlt
    simpa [ts₃, CommEnv.toRunFragment_messages] using hlt
  · intro h₃
    have htj := ht ⟨n₁ + 2 + (n₃ - 1), by omega⟩
    dsimp only at htj
    rw [hws_get_d3 (n₃ - 1) (by omega)] at htj
    have hfin := htj.2.2 (by omega)
    have hp1 : p₃[n₃ - 1]'(by omega) = p₃[p₃.length - 2]'(by omega) := by congr 1
    have hp2 : p₃[n₃ - 1 + 1]'(by omega) = p₃[p₃.length - 1]'(by omega) := by congr 1; omega
    have hts_eq : t ⟨n₁ + 2 + (n₃ - 1), by omega⟩ = ts₃ ⟨p₃.length - 2, by omega⟩ := by
      simp only [ts₃]; congr 1
    rw [hp1, hp2, hts_eq] at hfin
    simpa [CommEnv.toRunFragment_messages] using hfin

/-- Extract `HasThreeGraphRealization` from a finite network abstraction `[G₁, G₂, G₃]` on
`F.after t₀`. -/
theorem hasThreeGraphRealization_of_netAbs_after {F : DiscreteFragment P ℕ} {t₀ : ℕ}
    {G₁ G₂ G₃ : Digraph P}
    (habs : IsFiniteNetworkAbstraction (F.after t₀) [G₁, G₂, G₃])
    {s w q v : P} {p₁ p₃ : List P} (hp₁ : G₁.IsDipath s w p₁) (hwq : w ≠ q) (hadj : G₂.Adj w q)
    (hp₃ : G₃.IsDipath q v p₃) :
    HasThreeGraphRealization F (t₀ + 1) p₁ w q p₃ := by
  have hp₁_ne : p₁ ≠ [] := by intro h; rw [h] at hp₁; cases hp₁.2.1
  have hp₃_ne : p₃ ≠ [] := by intro h; rw [h] at hp₃; cases hp₃.2.1
  have hp₁_pos : 1 ≤ p₁.length := List.length_pos_of_ne_nil hp₁_ne
  have hp₃_pos : 1 ≤ p₃.length := List.length_pos_of_ne_nil hp₃_ne
  have hp₁_last : p₁[p₁.length - 1]'(by omega) = w := by
    have h1 := List.getLast?_eq_some_getLast hp₁_ne
    rw [hp₁.2.2.1] at h1
    rw [← List.getLast_eq_getElem hp₁_ne]
    exact (Option.some.inj h1).symm
  obtain ⟨tl₃, htl₃⟩ := List.head?_eq_some_iff.mp hp₃.2.1
  have hp₃_head : p₃[0]'(by omega) = q := by simp [htl₃]
  have hdip2 : G₂.IsDipath w q [w, q] :=
    ⟨by simp [hwq], rfl, rfl, List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton q⟩⟩
  have hwalk3 : IsPiecewiseSimpleWalk [G₃] p₃ := by
    simpa using IsPiecewiseSimpleWalk.cons hp₃ (IsPiecewiseSimpleWalk.nil v) rfl
  have hwalk23 : IsPiecewiseSimpleWalk [G₂, G₃] (w :: p₃) := by
    have h := IsPiecewiseSimpleWalk.cons hdip2 hwalk3 hp₃.2.1
    simpa [htl₃] using h
  have hwalk123 : IsPiecewiseSimpleWalk [G₁, G₂, G₃] (p₁ ++ p₃) := by
    have h := IsPiecewiseSimpleWalk.cons hp₁ hwalk23 rfl
    simpa using h
  obtain ⟨t, hmem, hlt, hfin⟩ := (hasCausalChain_iff _ _).mp
    (((isFiniteNetworkAbstraction_iff _ _).mp habs).2 _ hwalk123)
  simp only [DiscreteFragment.after_schedule] at hlt hfin
  set n₁ := p₁.length - 1
  set n₃ := p₃.length - 1
  have hlen : (p₁ ++ p₃).length = n₁ + 1 + n₃ + 1 := by
    simp only [List.length_append]
    omega
  have hlen_sub : (p₁ ++ p₃).length - 1 = n₁ + n₃ + 1 := by omega
  have hget1 : ∀ (i : ℕ) (hi : i < p₁.length), (p₁ ++ p₃)[i]'(by omega) = p₁[i]'hi := fun i hi ↦
    List.getElem_append_left hi
  have hget3 : ∀ (j : ℕ) (hj : j < p₃.length),
      (p₁ ++ p₃)[n₁ + 1 + j]'(by omega) = p₃[j]'hj := by
    intro j hj
    have hge : p₁.length ≤ n₁ + 1 + j := by omega
    rw [List.getElem_append_right hge]
    congr 1
    omega
  let ts₁ : Fin n₁ → ℕ := fun i ↦ t ⟨i.1, by omega⟩
  let t_mid : ℕ := t ⟨n₁, by omega⟩
  let ts₃ : Fin n₃ → ℕ := fun j ↦ t ⟨n₁ + 1 + j.1, by omega⟩
  refine ⟨ts₁, t_mid, ts₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := ((DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hmem ⟨i.1, by omega⟩)).2
    dsimp only [ts₁] at hi ⊢
    omega
  · intro i
    have hi := ((DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hmem ⟨i.1, by omega⟩)).1
    dsimp only at hi
    rw [hget1 i.1 (by omega), hget1 (i.1 + 1) (by omega)] at hi
    exact hi
  · intro i hi
    have hti := hlt ⟨i.1, by omega⟩ (show i.1 + 1 < (p₁ ++ p₃).length - 1 by omega)
    dsimp only at hti
    rw [hget1 i.1 (by omega), hget1 (i.1 + 1) (by omega)] at hti
    exact hti
  · intro h₁
    have hti := hlt ⟨n₁ - 1, by omega⟩ (show (n₁ - 1) + 1 < (p₁ ++ p₃).length - 1 by omega)
    dsimp only at hti
    rw [hget1 (n₁ - 1) (by omega), hget1 (n₁ - 1 + 1) (by omega)] at hti
    have hp1 : p₁[n₁ - 1]'(by omega) = p₁[p₁.length - 2]'(by omega) := by congr 1
    have hp2 : p₁[n₁ - 1 + 1]'(by omega) = p₁[p₁.length - 1]'(by omega) := by congr 1; omega
    have hidx : (⟨n₁ - 1 + 1, by omega⟩ : Fin ((p₁ ++ p₃).length - 1)) = ⟨n₁, by omega⟩ :=
      Fin.ext (show n₁ - 1 + 1 = n₁ by omega)
    have hts_eq : t ⟨n₁ - 1, by omega⟩ = ts₁ ⟨p₁.length - 2, by omega⟩ := by
      simp only [ts₁]; congr 1
    rw [hp1, hp2, hidx, hts_eq] at hti
    exact hti
  · have hm := ((DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hmem ⟨n₁, by omega⟩)).2
    dsimp only [t_mid] at hm ⊢
    omega
  · have hm := ((DiscreteFragment.mem_after_domain_iff F t₀ _).mp (hmem ⟨n₁, by omega⟩)).1
    dsimp only at hm
    rw [hget1 n₁ (by omega), hget3 0 (by omega), hp₁_last, hp₃_head] at hm
    exact hm
  · by_cases h3 : n₃ = 0
    · have hf := hfin (by omega)
      have h1 : (p₁ ++ p₃)[(p₁ ++ p₃).length - 2]'(by omega) = w := by
        have hcongr : (p₁ ++ p₃)[(p₁ ++ p₃).length - 2]'(by omega) =
            (p₁ ++ p₃)[n₁]'(by omega) := by congr 1; omega
        rw [hcongr, hget1 n₁ (by omega), hp₁_last]
      have h2 : (p₁ ++ p₃)[(p₁ ++ p₃).length - 1]'(by omega) = q := by
        have hcongr : (p₁ ++ p₃)[(p₁ ++ p₃).length - 1]'(by omega) =
            (p₁ ++ p₃)[n₁ + 1 + 0]'(by omega) := by congr 1; omega
        rw [hcongr, hget3 0 (by omega), hp₃_head]
      have hidx : (⟨(p₁ ++ p₃).length - 2, by omega⟩ : Fin ((p₁ ++ p₃).length - 1)) =
          ⟨n₁, by omega⟩ := Fin.ext (show (p₁ ++ p₃).length - 2 = n₁ by omega)
      rw [h1, h2, hidx] at hf
      exact hf
    · have hti := hlt ⟨n₁, by omega⟩ (show n₁ + 1 < (p₁ ++ p₃).length - 1 by omega)
      dsimp only at hti
      rw [hget1 n₁ (by omega), hget3 0 (by omega), hp₁_last, hp₃_head] at hti
      exact lt_of_lt_of_le hti le_top
  · intro h₃
    have hti := hlt ⟨n₁, by omega⟩ (show n₁ + 1 < (p₁ ++ p₃).length - 1 by omega)
    dsimp only at hti
    rw [hget1 n₁ (by omega), hget3 0 (by omega), hp₁_last, hp₃_head] at hti
    have hidx : (⟨n₁ + 1, by omega⟩ : Fin ((p₁ ++ p₃).length - 1)) = ⟨n₁ + 1 + 0, by omega⟩ :=
      Fin.ext (show n₁ + 1 = n₁ + 1 + 0 by omega)
    rw [hidx] at hti
    exact hti
  · intro j
    have hj := ((DiscreteFragment.mem_after_domain_iff F t₀ _).mp
      (hmem ⟨n₁ + 1 + j.1, by omega⟩)).1
    dsimp only at hj
    have h1 := hget3 j.1 (by omega)
    have h2 : (p₁ ++ p₃)[n₁ + 1 + j.1 + 1]'(by omega) = p₃[j.1 + 1]'(by omega) := by
      have hcongr : (p₁ ++ p₃)[n₁ + 1 + j.1 + 1]'(by omega) =
          (p₁ ++ p₃)[n₁ + 1 + (j.1 + 1)]'(by omega) := by congr 1
      exact hcongr.trans (hget3 (j.1 + 1) (by omega))
    rw [h1, h2] at hj
    exact hj
  · intro j hj
    have htj := hlt ⟨n₁ + 1 + j.1, by omega⟩
      (show n₁ + 1 + j.1 + 1 < (p₁ ++ p₃).length - 1 by omega)
    dsimp only at htj
    have h1 := hget3 j.1 (by omega)
    have h2 : (p₁ ++ p₃)[n₁ + 1 + j.1 + 1]'(by omega) = p₃[j.1 + 1]'(by omega) := by
      have hcongr : (p₁ ++ p₃)[n₁ + 1 + j.1 + 1]'(by omega) =
          (p₁ ++ p₃)[n₁ + 1 + (j.1 + 1)]'(by omega) := by congr 1
      exact hcongr.trans (hget3 (j.1 + 1) (by omega))
    have hidx : (⟨n₁ + 1 + j.1 + 1, by omega⟩ : Fin ((p₁ ++ p₃).length - 1)) =
        ⟨n₁ + 1 + (j.1 + 1), by omega⟩ :=
      Fin.ext (show n₁ + 1 + j.1 + 1 = n₁ + 1 + (j.1 + 1) by omega)
    rw [h1, h2, hidx] at htj
    exact htj
  · intro h₃
    have hf := hfin (by omega)
    have h1 : (p₁ ++ p₃)[(p₁ ++ p₃).length - 2]'(by omega) = p₃[p₃.length - 2]'(by omega) := by
      have hcongr : (p₁ ++ p₃)[(p₁ ++ p₃).length - 2]'(by omega) =
          (p₁ ++ p₃)[n₁ + 1 + (n₃ - 1)]'(by omega) := by congr 1; omega
      have h3' := hget3 (n₃ - 1) (by omega)
      have hp' : p₃[n₃ - 1]'(by omega) = p₃[p₃.length - 2]'(by omega) := by congr 1
      exact hcongr.trans (h3'.trans hp')
    have h2 : (p₁ ++ p₃)[(p₁ ++ p₃).length - 1]'(by omega) = p₃[p₃.length - 1]'(by omega) := by
      have hcongr : (p₁ ++ p₃)[(p₁ ++ p₃).length - 1]'(by omega) =
          (p₁ ++ p₃)[n₁ + 1 + n₃]'(by omega) := by congr 1; omega
      have h3' := hget3 n₃ (by omega)
      have hp' : p₃[n₃]'(by omega) = p₃[p₃.length - 1]'(by omega) := by congr 1
      exact hcongr.trans (h3'.trans hp')
    have hidx : (⟨(p₁ ++ p₃).length - 2, by omega⟩ : Fin ((p₁ ++ p₃).length - 1)) =
        ⟨n₁ + 1 + (p₃.length - 2), by omega⟩ :=
      Fin.ext (show (p₁ ++ p₃).length - 2 = n₁ + 1 + (p₃.length - 2) by omega)
    rw [h1, h2, hidx] at hf
    exact hf

/-- Extracting `f + 1` Byzantine-free paths out of `2f + 1` paths pairwise disjoint except at
their common target `v ∉ byz`. -/
theorem exists_good_paths_of_strongRoot {f : ℕ} {byz : Finset P} (hbyz : #byz ≤ f)
    {G : Digraph P} {S : Finset P} (hroot : IsStrongRoot G (2 * f + 1) S)
    {v : P} (hvB : v ∉ byz) (hvS : v ∉ S) :
    ∃ (R : Fin (f + 1) → List P),
      (∀ i, ∃ s ∈ S, s ∉ byz ∧ G.IsDipath s v (R i) ∧ ∀ x ∈ R i, x ∉ byz) ∧
      Pairwise (fun i j ↦ ∀ x ∈ R i, x ∈ R j → x = v) := by
  classical
  obtain ⟨Q, hQ, hQdisj⟩ := (isStrongRoot_iff _ _ _).mp hroot v hvS
  let bad : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∃ x ∈ Q i, x ∈ byz
  let good : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∀ x ∈ Q i, x ∉ byz
  have hbad_le : #bad ≤ #byz := by
    have hex : ∀ i ∈ bad, ∃ b ∈ byz, b ∈ Q i := by
      intro i hi
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨x, hxQ, hxB⟩ := hi
      exact ⟨x, hxB, hxQ⟩
    let pick : Fin (2 * f + 1) → P := fun i ↦ if hi : i ∈ bad then (hex i hi).choose else v
    have hmaps : ∀ i ∈ bad, pick i ∈ byz := fun i hi ↦ by
      simp only [pick, hi, ↓reduceDIte]
      exact (hex i hi).choose_spec.1
    have hinj : Set.InjOn pick ↑bad := by
      intro i hi j hj heq
      by_contra hne
      have hi' : i ∈ bad := hi
      have hj' : j ∈ bad := hj
      have h1 : pick i ∈ Q i := by
        simp only [pick, hi', ↓reduceDIte]; exact (hex i hi').choose_spec.2
      have h2 : pick j ∈ Q j := by
        simp only [pick, hj', ↓reduceDIte]; exact (hex j hj').choose_spec.2
      exact hvB (hQdisj hne (pick i) h1 (heq ▸ h2) ▸ hmaps i hi')
    exact Finset.card_le_card_of_injOn pick hmaps hinj
  have hpart : #bad + #good = 2 * f + 1 := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * f + 1)))) (p := fun i ↦ ∃ x ∈ Q i, x ∈ byz)
    have hgood_eq : good = Finset.univ.filter fun i ↦ ¬ ∃ x ∈ Q i, x ∈ byz := by
      ext i; simp [good]
    rw [← hgood_eq] at h1
    simpa [bad] using h1
  have hgood_ge : f + 1 ≤ #good := by omega
  obtain ⟨Gset, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_ge
  let e : Fin (f + 1) ≃ Gset := (Fintype.equivOfCardEq (by simp [hGcard])).symm
  refine ⟨fun i ↦ Q (e i).1, fun i ↦ ?_, fun i j hij x hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨s, hsS, hdip⟩ := hQ (e i).1
    have hcorr : ∀ x ∈ Q (e i).1, x ∉ byz := by
      have hg := hGsub (e i).2
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact hg
    exact ⟨s, hsS, hcorr s (List.mem_of_head? hdip.2.1), hdip, hcorr⟩
  · have hene : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    exact hQdisj hene x hx₁ hx₂

/-- Soundness invariant for `algFRR`: every chain in `startChains` at tick `k` either contains a
Byzantine process or contains a correct process that already has `wit = true` at tick `k`. -/
theorem algFRR_startChains_origin_invariant (f : ℕ) (cfg : RunConfig P (AlgFRRMsg P)) :
    ∀ k : ℕ, ∀ q, q ∉ cfg.byz → ∀ c ∈ (runState (algFRR f) cfg k q).startChains,
      (∃ b ∈ cfg.byz, b ∈ c) ∨
      (∃ w ∈ c, w ∉ cfg.byz ∧ (runState (algFRR f) cfg k w).wit = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro q hqB c hc
    cases k with
    | zero =>
      rw [runState_zero, algFRR_init_startChains] at hc
      exact hc.elim
    | succ k =>
      rw [runState_succ] at hc
      split_ifs at hc with hw
      · rw [algFRR_init_startChains] at hc
        exact hc.elim
      · rw [algFRR_step_startChains] at hc
        rcases hc with hc | ⟨sendid, msg, c₀, hdel, hc₀, -, -, rfl⟩
        · rcases ih k (Nat.lt_succ_self k) q hqB c hc with hB | ⟨w, hwc, hwB, hww⟩
          · exact Or.inl hB
          · exact Or.inr ⟨w, hwc, hwB, algFRR_wit_mono f cfg w (Nat.le_succ k) hww⟩
        · by_cases hsB : sendid ∈ cfg.byz
          · exact Or.inl ⟨sendid, hsB, by simp⟩
          · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
            by_cases hsw : t_s < cfg.env.wakeTime sendid
            · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
            · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFRR_send_eq] at hsent
              have hmsg := Option.some.inj hsent
              rw [← hmsg] at hc₀
              by_cases hswit : (runState (algFRR f) cfg t_s sendid).wit = true
              · exact Or.inr ⟨sendid, by simp, hsB,
                  algFRR_wit_mono f cfg sendid (by omega) hswit⟩
              · simp only [Bool.eq_false_iff.mpr hswit, Bool.false_eq_true, ↓reduceIte] at hc₀
                rcases ih t_s (by omega) sendid hsB c₀ hc₀ with ⟨b, hbB, hbc⟩ | ⟨w, hwc, hwB, hww⟩
                · exact Or.inl ⟨b, hbB, List.mem_append_left _ hbc⟩
                · exact Or.inr ⟨w, List.mem_append_left _ hwc, hwB,
                    algFRR_wit_mono f cfg w (by omega) hww⟩

end AlgFRRCore

end Papers.arxiv_2310_12615

end
