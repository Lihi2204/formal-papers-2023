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

public import Papers.arxiv_2310_12615.Connectivity
public import Papers.arxiv_2310_12615.SystemModel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Firing Rebels Without Relay: Algorithm 1 and Case-2 Refutation of Necessity

Formalization of Section 3 (`sec:results`, `main.tex:389-465`) of `arXiv:2310.12615`:
- `algFR`: Algorithm 1 (`alg:FR`, `main.tex:389-416`), the relay-chain flooding protocol for
  Firing Rebels without Relay.
- `algFR_unforgeability` (`lem:alg1unfor`, `main.tex:438-443`): Algorithm 1 satisfies
  Unforgeability for every run with at most `f` Byzantine processes.
- `algFR_correctness` (`lem:alg1corr`, `main.tex:426-436`): Algorithm 1 satisfies Correctness
  whenever `ST · G` is a finite communication abstraction and the `START` participating set `S`
  is a `(2f + 1)`-strong root of `G`.
- `algFR_solvesFiringRebels_of_strongRoot`: sufficiency direction of `thm:firingrebels`.
- **Case-2 refutations (`lem:frimp`, `main.tex:446-448`, and `thm:firingrebels`,
  `main.tex:458-460`)**: `not_firingRebels_impossibility` and `not_firingRebels_solvability_iff`
  exhibit an explicit 5-process, `f = 1` uniform Byzantine system (`counterexampleSystem5`,
  satisfying `n = 5 ≥ 2f + 1`, `f ≥ 1`, Zeno-freedom, and full closure under arbitrary `START`
  witness subsets and Byzantine faults) on which **Algorithm 1 itself** solves Firing Rebels,
  yet the run with `S = {0, 1, 2}` admits **no** digraph `G` such that `S` is a `3`-strong root
  of `G` and `ST · G` is a finite communication abstraction (refuting the union-of-chains step on
  `main.tex:451`).
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset

universe u

/-! ### Shared awake-before-abstraction predicate (`main.tex:310`) and disjoint chain check -/

/-- A communication environment satisfies `IsAwakeBeforeComm` (`main.tex:310`) when every process
wakes before processing `START` and before sending or receiving any delivered message in `ℳ`. -/
def CommEnv.IsAwakeBeforeComm {P : Type u} (env : CommEnv P) : Prop :=
  (∀ p t₁ t₂, env.startSched.timing p = some (t₁, t₂) → env.wakeTime p ≤ t₂) ∧
  (∀ p q t, (p, q, t) ∈ env.messages.domain →
    env.wakeTime p ≤ t ∧
    ∀ d : ℕ, env.messages.schedule.deliver p q t = (d : WithTop ℕ) → env.wakeTime q ≤ d)

theorem CommEnv.isAwakeBeforeComm_iff {P : Type u} (env : CommEnv P) :
    env.IsAwakeBeforeComm ↔
      (∀ p t₁ t₂, env.startSched.timing p = some (t₁, t₂) → env.wakeTime p ≤ t₂) ∧
      (∀ p q t, (p, q, t) ∈ env.messages.domain →
        env.wakeTime p ≤ t ∧
        ∀ d : ℕ, env.messages.schedule.deliver p q t = (d : WithTop ℕ) → env.wakeTime q ≤ d) :=
  Iff.rfl

/-- `HasDisjointChains k H` holds iff `H` contains `k` nonempty pairwise vertex-disjoint
relay chains (`disjoint` / `disjoint1` / `disjoint2` in `alg:FR` and `alg:FRR`). -/
def HasDisjointChains {P : Type u} (k : ℕ) (H : Set (List P)) : Prop :=
  ∃ c : Fin k → List P,
    (∀ i, c i ∈ H ∧ c i ≠ []) ∧
    Pairwise (fun i j ↦ (c i).Disjoint (c j))

theorem hasDisjointChains_iff {P : Type u} (k : ℕ) (H : Set (List P)) :
    HasDisjointChains k H ↔
      ∃ c : Fin k → List P,
        (∀ i, c i ∈ H ∧ c i ≠ []) ∧
        Pairwise (fun i j ↦ (c i).Disjoint (c j)) :=
  Iff.rfl

/-- Monotonicity of `HasDisjointChains` under enlarging the chain set `H`. -/
theorem HasDisjointChains.mono {P : Type u} {k : ℕ} {H₁ H₂ : Set (List P)}
    (hsub : H₁ ⊆ H₂) (h : HasDisjointChains k H₁) : HasDisjointChains k H₂ := by
  obtain ⟨c, hc, hdisj⟩ := h
  exact ⟨c, fun i ↦ ⟨hsub (hc i).1, (hc i).2⟩, hdisj⟩

/-- Pigeonhole bound: if every chain in `H` intersects a finite set `B`, then `H` cannot contain
`#B + 1` (or more) pairwise disjoint nonempty chains. -/
theorem not_hasDisjointChains_of_forall_hits {P : Type u} {k : ℕ} {H : Set (List P)}
    {B : Finset P} (hk : #B < k) (hhit : ∀ c ∈ H, ∃ b ∈ B, b ∈ c) :
    ¬ HasDisjointChains k H := by
  classical
  rintro ⟨c, hc, hdisj⟩
  have hex : ∀ i : Fin k, ∃ b ∈ B, b ∈ c i := fun i ↦ hhit (c i) (hc i).1
  choose b hbB hbc using hex
  have hbinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact hdisj hne (hbc i) (hij ▸ hbc j)
  have hle : k ≤ #B := by
    calc k = #(Finset.univ : Finset (Fin k)) := by simp
      _ = #(Finset.univ.image b) := (Finset.card_image_of_injective _ hbinj).symm
      _ ≤ #B := Finset.card_le_card fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact hbB i
  omega

/-! ### Algorithm 1 (`alg:FR`, `main.tex:389-416`) -/

/-- Local state of a process executing Algorithm 1 (`alg:FR`, `main.tex:389-416`): stored START
relay chains `chains` (`H`) and firing flag `fired`. -/
@[ext]
structure AlgFRState (P : Type u) where
  /-- Set `H` of received START message relay chains. -/
  chains : Set (List P)
  /-- Whether the process has executed `FIRE`. -/
  fired : Bool

/-- Chains extracted by process `p` from an incoming `inbox` of chain-set broadcasts (`alg:FR`,
lines 8–10). -/
def algFRRecv {P : Type u} (p : P) (inbox : Set (P × Set (List P))) : Set (List P) :=
  {c' | ∃ (sendid : P) (msg : Set (List P)) (c : List P),
    (sendid, msg) ∈ inbox ∧ c ∈ msg ∧ p ∉ c ∧ sendid ∉ c ∧ c' = c ++ [sendid]}

/-- **Algorithm 1 (`alg:FR`, `main.tex:389-416`)**: protocol for Firing Rebels without Relay.
A process collects simple relay chains `c ++ [sendid]` (filtering out chains already containing
`pid` or `sendid`), fires upon witnessing `START` or collecting `f + 1` pairwise disjoint
nonempty chains, and broadcasts `{[]}` (`{START}`) once fired or `H` before firing. -/
noncomputable def algFR {P : Type u} (f : ℕ) : AsyncProtocol P (AlgFRState P) (Set (List P)) where
  init := fun _ ↦ ⟨∅, false⟩
  step := fun p s startNow inbox ↦
    let H' : Set (List P) := s.chains ∪ algFRRecv p inbox
    have := Classical.propDecidable (HasDisjointChains (f + 1) H')
    if s.fired = true ∨ startNow = true ∨ HasDisjointChains (f + 1) H' then
      ⟨H', true⟩
    else
      ⟨H', false⟩
  send := fun _ s _ ↦
    if s.fired = true then some {[]} else some s.chains
  hasFired := fun s ↦ s.fired

section AlgFRProofs

variable {P : Type u}

private theorem algFR_init_chains (f : ℕ) (p : P) : ((algFR f).init p).chains = ∅ := rfl

private theorem algFR_init_fired (f : ℕ) (p : P) : ((algFR f).init p).fired = false := rfl

private theorem algFR_step_chains (f : ℕ) (p : P) (s : AlgFRState P) (st : Bool)
    (inbox : Set (P × Set (List P))) :
    ((algFR f).step p s st inbox).chains = s.chains ∪ algFRRecv p inbox := by
  unfold algFR
  dsimp only
  split_ifs <;> rfl

private theorem algFR_step_fired_iff (f : ℕ) (p : P) (s : AlgFRState P) (st : Bool)
    (inbox : Set (P × Set (List P))) :
    ((algFR f).step p s st inbox).fired = true ↔
      s.fired = true ∨ st = true ∨ HasDisjointChains (f + 1) (s.chains ∪ algFRRecv p inbox) := by
  unfold algFR
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem algFR_send_eq (f : ℕ) (p : P) (s : AlgFRState P) (q : P) :
    (algFR f).send p s q = if s.fired = true then some {[]} else some s.chains := rfl

private theorem algFR_hasFired_eq (f : ℕ) (s : AlgFRState P) :
    (algFR f).hasFired s = s.fired := rfl

/-- Helper: `chains` only grows over time in Algorithm 1. -/
private theorem algFR_chains_mono (f : ℕ) (cfg : RunConfig P (Set (List P))) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (runState (algFR f) cfg t₁ p).chains ⊆ (runState (algFR f) cfg t₂ p).chains := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step t _ ih =>
    intro c hc
    have hct : c ∈ (runState (algFR f) cfg t p).chains := ih hc
    rw [runState_succ]
    split_ifs with hw
    · have hempty : (runState (algFR f) cfg t p).chains = ∅ := by
        cases t with
        | zero => rw [runState_zero, algFR_init_chains]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFR_init_chains]
      rw [hempty] at hct
      exact hct.elim
    · rw [algFR_step_chains]
      exact Or.inl hct

/-- Helper: once `fired = true` in Algorithm 1, it remains `true` at all later ticks. -/
private theorem algFR_fired_mono (f : ℕ) (cfg : RunConfig P (Set (List P))) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hf : (runState (algFR f) cfg t₁ p).fired = true) :
    (runState (algFR f) cfg t₂ p).fired = true := by
  induction hle with
  | refl => exact hf
  | @step t _ ih =>
    have hft : (runState (algFR f) cfg t p).fired = true := ih
    rw [runState_succ]
    split_ifs with hw
    · have hfalse : (runState (algFR f) cfg t p).fired = false := by
        cases t with
        | zero => rw [runState_zero, algFR_init_fired]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, algFR_init_fired]
      rw [hfalse] at hft
      cases hft
    · exact (algFR_step_fired_iff f p _ _ _).mpr (Or.inl hft)

/-- **Lemma `lem:alg1unfor` (`main.tex:438-443`)**:
Algorithm 1 (`algFR`) satisfies Unforgeability for every run with at most `f` Byzantine
processes. -/
theorem algFR_unforgeability (f : ℕ) (cfg : RunConfig P (Set (List P))) (hbyz : #cfg.byz ≤ f) :
    SatisfiesUnforgeability (algFR f) cfg := by
  rw [satisfiesUnforgeability_iff]
  rintro ⟨p, hpB, hp_fired⟩
  obtain ⟨t, hfired⟩ := (fired_iff _ _ _).mp hp_fired
  by_contra hnoStart
  push Not at hnoStart
  have hinv : ∀ k : ℕ, ∀ q, q ∉ cfg.byz →
      (runState (algFR f) cfg k q).fired = false ∧
      ∀ c ∈ (runState (algFR f) cfg k q).chains, ∃ b ∈ cfg.byz, b ∈ c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hqB
      cases k with
      | zero =>
        rw [runState_zero, algFR_init_fired, algFR_init_chains]
        exact ⟨rfl, fun _ h ↦ h.elim⟩
      | succ k =>
        rw [runState_succ]
        split_ifs with hw
        · rw [algFR_init_fired, algFR_init_chains]
          exact ⟨rfl, fun _ h ↦ h.elim⟩
        · obtain ⟨hprev_f, hprev_c⟩ := ih k (Nat.lt_succ_self k) q hqB
          have hH'_hits : ∀ c' ∈ (runState (algFR f) cfg k q).chains ∪
              algFRRecv q (deliveredAt (algFR f) cfg k q), ∃ b ∈ cfg.byz, b ∈ c' := by
            intro c' hc'
            rcases hc' with hc' | ⟨sendid, msg, c, hdel, hcmsg, -, -, rfl⟩
            · exact hprev_c c' hc'
            · by_cases hsB : sendid ∈ cfg.byz
              · exact ⟨sendid, hsB, by simp⟩
              · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
                obtain ⟨hs_f, hs_c⟩ := ih t_s (by omega) sendid hsB
                by_cases hsw : t_s < cfg.env.wakeTime sendid
                · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent
                  cases hsent
                · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), algFR_send_eq,
                    hs_f] at hsent
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsent
                  subst hsent
                  obtain ⟨b, hbB, hbc⟩ := hs_c c hcmsg
                  exact ⟨b, hbB, List.mem_append_left _ hbc⟩
          have hnoDisj : ¬ HasDisjointChains (f + 1) ((runState (algFR f) cfg k q).chains ∪
              algFRRecv q (deliveredAt (algFR f) cfg k q)) :=
            not_hasDisjointChains_of_forall_hits (by omega) hH'_hits
          have hnoWit : cfg.env.witnessStartAt k q ≠ true := by
            intro hwit
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp hwit
            exact hnoStart q hqB ((EventSchedule.mem_participating_iff _ _).mpr ⟨t₁, k, htim⟩)
          have hnotFired : ((algFR f).step q (runState (algFR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (algFR f) cfg k q)).fired ≠ true := by
            intro hf
            rcases (algFR_step_fired_iff f q _ _ _).mp hf with h1 | h2 | h3
            · rw [hprev_f] at h1; cases h1
            · exact hnoWit h2
            · exact hnoDisj h3
          refine ⟨Bool.eq_false_iff.mpr hnotFired, ?_⟩
          rw [algFR_step_chains]
          exact hH'_hits
  have hfalse := (hinv t p hpB).1
  rw [firedAt_iff, algFR_hasFired_eq, hfalse] at hfired
  cases hfired

/-- **Causal chain propagation for Algorithm 1**: along any duplicate-free all-correct path
`p = [x₀, …, x_{m-1}]` (`m ≥ 2`) whose starting node `x₀` witnesses `START` at `(t_i, t_f)`
and whose edges occur causally after `t_f` (with all processes awake), the target `x_{m-1}`
eventually either fires or holds a nonempty chain `c ∈ chains` consisting exclusively of vertices
from `p` other than `x_{m-1}`. -/
theorem algFR_chain_of_causal_path (f : ℕ) (cfg : RunConfig P (Set (List P)))
    (hawake : cfg.env.IsAwakeBeforeComm) {p : List P} (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hcorr : ∀ x ∈ p, x ∉ cfg.byz)
    {t_i t_f : ℕ} (hstart : cfg.env.startSched.timing (p[0]'(by omega)) = some (t_i, t_f))
    {ts : Fin (p.length - 1) → ℕ}
    (hgt : ∀ i : Fin (p.length - 1), t_f < ts i)
    (hmem : ∀ i : Fin (p.length - 1),
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ cfg.env.messages.domain)
    (hstep : ∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ))
    (hfin : cfg.env.messages.schedule.deliver (p[p.length - 2]'(by omega))
      (p[p.length - 1]'(by omega)) (ts ⟨p.length - 2, by omega⟩) < ⊤) :
    ∃ T : ℕ, (runState (algFR f) cfg T (p[p.length - 1]'(by omega))).fired = true ∨
      ∃ c ∈ (runState (algFR f) cfg T (p[p.length - 1]'(by omega))).chains,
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
      have hfin' : cfg.env.messages.schedule.deliver (p[i.1]'(by omega))
          (p[i.1 + 1]'(by omega)) (ts i) < ⊤ := by
        have h1 : p[i.1]'(by omega) = p[p.length - 2]'(by omega) := by congr 1
        have h2 : p[i.1 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
        have hts : ts i = ts ⟨p.length - 2, by omega⟩ := congrArg ts hidx
        rw [h1, h2, hts]
        exact hfin
      cases hd : cfg.env.messages.schedule.deliver (p[i.1]'(by omega))
          (p[i.1 + 1]'(by omega)) (ts i) with
      | top => rw [hd] at hfin'; exact absurd hfin' (lt_irrefl _)
      | coe d => exact ⟨d, rfl⟩
  choose deliv hdeliv using hdeliv_ex
  have hind : ∀ (k : ℕ) (hk : k < p.length - 1),
      (runState (algFR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).fired = true ∨
      ∃ c ∈ (runState (algFR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).chains,
        c ≠ [] ∧ ∀ x ∈ c, ∃ (j : ℕ) (_ : j ≤ k), x = p[j]'(by omega) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_fired_tf : (runState (algFR f) cfg (t_f + 1) (p[0]'(by omega))).fired = true := by
        rw [runState_succ]
        have hw0 : ¬ (t_f < cfg.env.wakeTime (p[0]'(by omega))) :=
          not_lt.mpr (hawake.1 _ _ _ hstart)
        simp only [hw0, ↓reduceIte]
        have hwit : cfg.env.witnessStartAt t_f (p[0]'(by omega)) = true :=
          (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨t_i, hstart⟩
        exact (algFR_step_fired_iff f _ _ _ _).mpr (Or.inr (Or.inl hwit))
      have h0_fired : (runState (algFR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega))).fired = true :=
        algFR_fired_mono f cfg _ (by have := hgt ⟨0, hk⟩; omega) h0_fired_tf
      have h0_corr : p[0]'(by omega) ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have h0_wake : cfg.env.wakeTime (p[0]'(by omega)) ≤ ts ⟨0, hk⟩ :=
        (hawake.2 _ _ _ (hmem ⟨0, hk⟩)).1
      have hsent0 : sentAt (algFR f) cfg (ts ⟨0, hk⟩) (p[0]'(by omega)) (p[1]'(by omega)) =
          some {[]} := by
        rw [sentAt_of_not_mem_byz_of_le _ _ h0_corr h0_wake, algFR_send_eq, h0_fired]
        rfl
      have hdel0 : (p[0]'(by omega), ({[]} : Set (List P))) ∈
          deliveredAt (algFR f) cfg (deliv ⟨0, hk⟩) (p[1]'(by omega)) :=
        mem_deliveredAt_of_sentAt (hmem ⟨0, hk⟩) (hdeliv ⟨0, hk⟩) hsent0
      have h1_wake : ¬ (deliv ⟨0, hk⟩ < cfg.env.wakeTime (p[1]'(by omega))) :=
        not_lt.mpr ((hawake.2 _ _ _ (hmem ⟨0, hk⟩)).2 _ (hdeliv ⟨0, hk⟩))
      refine Or.inr ⟨[p[0]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
      · rw [runState_succ]
        simp only [h1_wake, ↓reduceIte, algFR_step_chains]
        exact Or.inr ⟨p[0]'(by omega), {[]}, [], hdel0, Set.mem_singleton [],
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
        (hawake.2 _ _ _ (hmem ⟨k + 1, hk⟩)).1
      have hnext_wake : ¬ (deliv ⟨k + 1, hk⟩ < cfg.env.wakeTime (p[k + 2]'(by omega))) :=
        not_lt.mpr ((hawake.2 _ _ _ (hmem ⟨k + 1, hk⟩)).2 _ (hdeliv ⟨k + 1, hk⟩))
      by_cases hkf : (runState (algFR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).fired = true
      · have hsent : sentAt (algFR f) cfg (ts ⟨k + 1, hk⟩)
            (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) = some {[]} := by
          rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFR_send_eq, hkf]
          rfl
        have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
        refine Or.inr ⟨[p[k + 1]'(by omega)], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
        · rw [runState_succ]
          simp only [hnext_wake, ↓reduceIte, algFR_step_chains]
          exact Or.inr ⟨p[k + 1]'(by omega), {[]}, [], hdel, Set.mem_singleton [],
            List.not_mem_nil, List.not_mem_nil, rfl⟩
        · simp only [List.mem_singleton] at hx
          exact ⟨k + 1, le_refl _, hx⟩
      · have hnotf_prev : (runState (algFR f) cfg (deliv ⟨k, hk'⟩ + 1)
            (p[k + 1]'(by omega))).fired ≠ true := fun hf0 ↦
          hkf (algFR_fired_mono f cfg _ hle_ts hf0)
        rcases hprev with hf0 | ⟨c, hc_mem, -, hc_sub⟩
        · exact absurd hf0 hnotf_prev
        · have hc_at_ts : c ∈ (runState (algFR f) cfg (ts ⟨k + 1, hk⟩)
              (p[k + 1]'(by omega))).chains := algFR_chains_mono f cfg _ hle_ts hc_mem
          have hsent : sentAt (algFR f) cfg (ts ⟨k + 1, hk⟩)
              (p[k + 1]'(by omega)) (p[k + 2]'(by omega)) =
              some (runState (algFR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).chains := by
            rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, algFR_send_eq,
              Bool.eq_false_iff.mpr hkf]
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
            simp only [hnext_wake, ↓reduceIte, algFR_step_chains]
            exact Or.inr ⟨p[k + 1]'(by omega),
              (runState (algFR f) cfg (ts ⟨k + 1, hk⟩) (p[k + 1]'(by omega))).chains, c,
              hdel, hc_at_ts, hnot_k2, hnot_k1, rfl⟩
          · rcases List.mem_append.mp hx with hxc | hxs
            · obtain ⟨j, hjle, hjeq⟩ := hc_sub x hxc
              exact ⟨j, by omega, hjeq⟩
            · simp only [List.mem_singleton] at hxs
              exact ⟨k + 1, le_refl _, hxs⟩
  have hlast := hind (p.length - 2) (by omega)
  have hpeq : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
  rw [hpeq] at hlast
  refine ⟨deliv ⟨p.length - 2, by omega⟩ + 1, ?_⟩
  rcases hlast with hf | ⟨c, hc_mem, hc_ne, hc_sub⟩
  · exact Or.inl hf
  · refine Or.inr ⟨c, hc_mem, hc_ne, fun x hx ↦ ?_⟩
    obtain ⟨j, hjle, rfl⟩ := hc_sub x hx
    refine ⟨List.getElem_mem _, fun heq ↦ ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega

/-- Helper: if a process `v` eventually accumulates `f + 1` pairwise disjoint nonempty chains
in Algorithm 1 (or already fires) after waking, then `v` eventually executes `FIRE`. -/
theorem algFR_fired_of_disjoint_chains (f : ℕ) (cfg : RunConfig P (Set (List P))) {v : P}
    (ht_ex : ∃ T₀ : ℕ, cfg.env.wakeTime v ≤ T₀ ∧
      ((runState (algFR f) cfg T₀ v).fired = true ∨
        HasDisjointChains (f + 1) (runState (algFR f) cfg T₀ v).chains)) :
    fired (algFR f) cfg v := by
  rw [fired_iff]
  obtain ⟨T₀, hT₀w, hstate⟩ := ht_ex
  rcases hstate with hf | hdisj
  · exact ⟨T₀, (firedAt_iff _ _ _ _).mpr hf⟩
  · refine ⟨T₀ + 1, ?_⟩
    rw [firedAt_iff, algFR_hasFired_eq, runState_succ]
    have hnw : ¬ (T₀ < cfg.env.wakeTime v) := not_lt.mpr hT₀w
    simp only [hnw, ↓reduceIte]
    exact (algFR_step_fired_iff f v _ _ _).mpr
      (Or.inr (Or.inr (hdisj.mono Set.subset_union_left)))

/-- Core correctness criterion for Algorithm 1: if `v` is correct, wakes before communication,
and either witnesses `START` or receives `2f + 1` pairwise disjoint (except at `v`) causal
`START` paths from `S`, then `v` eventually fires under Algorithm 1. -/
theorem algFR_fired_of_causal_paths (f : ℕ) (cfg : RunConfig P (Set (List P)))
    (hawake : cfg.env.IsAwakeBeforeComm) (hbyz : #cfg.byz ≤ f) {v : P} (hvB : v ∉ cfg.byz)
    (hpaths : v ∈ cfg.env.startSched.participating ∨
      ∃ (Q : Fin (2 * f + 1) → List P),
        (∀ i, (Q i).Nodup ∧ ∃ (hlen : 2 ≤ (Q i).length),
          (Q i)[(Q i).length - 1]'(by omega) = v ∧
          ∃ (t_i t_f : ℕ) (ts : Fin ((Q i).length - 1) → ℕ),
            cfg.env.startSched.timing ((Q i)[0]'(by omega)) = some (t_i, t_f) ∧
            (∀ j : Fin ((Q i).length - 1), t_f < ts j) ∧
            (∀ j : Fin ((Q i).length - 1),
              ((Q i)[j.1]'(by omega), (Q i)[j.1 + 1]'(by omega), ts j) ∈
                cfg.env.messages.domain) ∧
            (∀ (j : Fin ((Q i).length - 1)) (hj : j.1 + 1 < (Q i).length - 1),
              cfg.env.messages.schedule.deliver ((Q i)[j.1]'(by omega))
                ((Q i)[j.1 + 1]'(by omega)) (ts j) < (ts ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
            cfg.env.messages.schedule.deliver ((Q i)[(Q i).length - 2]'(by omega))
              ((Q i)[(Q i).length - 1]'(by omega)) (ts ⟨(Q i).length - 2, by omega⟩) < ⊤) ∧
        Pairwise (fun i j ↦ ∀ x ∈ Q i, x ∈ Q j → x = v)) :
    fired (algFR f) cfg v := by
  classical
  rcases hpaths with hvS | ⟨Q, hQ, hQdisj⟩
  · rw [fired_iff]
    obtain ⟨t_i, t_f, htim⟩ := (EventSchedule.mem_participating_iff _ _).mp hvS
    refine ⟨t_f + 1, ?_⟩
    rw [firedAt_iff, algFR_hasFired_eq, runState_succ]
    have hnw : ¬ (t_f < cfg.env.wakeTime v) := not_lt.mpr (hawake.1 v t_i t_f htim)
    simp only [hnw, ↓reduceIte]
    have hwit : cfg.env.witnessStartAt t_f v = true :=
      (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨t_i, htim⟩
    exact (algFR_step_fired_iff f v _ _ _).mpr (Or.inr (Or.inl hwit))
  · let bad : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∃ x ∈ Q i, x ∈ cfg.byz
    let good : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∀ x ∈ Q i, x ∉ cfg.byz
    have hbad_le : #bad ≤ #cfg.byz := by
      have hex : ∀ i ∈ bad, ∃ b ∈ cfg.byz, b ∈ Q i := by
        intro i hi
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨x, hxQ, hxB⟩ := hi
        exact ⟨x, hxB, hxQ⟩
      let pick : Fin (2 * f + 1) → P := fun i ↦ if hi : i ∈ bad then (hex i hi).choose else v
      have hmaps : ∀ i ∈ bad, pick i ∈ cfg.byz := fun i hi ↦ by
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
        have hbv : pick i = v := hQdisj hne (pick i) h1 (heq ▸ h2)
        exact hvB (hbv ▸ hmaps i hi')
      exact Finset.card_le_card_of_injOn pick hmaps hinj
    have hpart : #bad + #good = 2 * f + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * f + 1)))) (p := fun i ↦ ∃ x ∈ Q i, x ∈ cfg.byz)
      have hgood_eq : good = Finset.univ.filter fun i ↦ ¬ ∃ x ∈ Q i, x ∈ cfg.byz := by
        ext i
        simp [good]
      rw [← hgood_eq] at h1
      simpa [bad] using h1
    have hgood_ge : f + 1 ≤ #good := by omega
    obtain ⟨Gset, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_ge
    let e : Fin (f + 1) ≃ Gset := (Fintype.equivOfCardEq (by simp [hGcard])).symm
    have hchain_ex : ∀ j : Fin (f + 1),
        ∃ T : ℕ, (runState (algFR f) cfg T v).fired = true ∨
          ∃ c ∈ (runState (algFR f) cfg T v).chains,
            c ≠ [] ∧ ∀ x ∈ c, x ∈ Q (e j).1 ∧ x ≠ v := by
      intro j
      obtain ⟨hnd, hlen, hlast, t_i, t_f, ts, hstart, hgt, hmem, hstep, hfin⟩ := hQ (e j).1
      have hcorr : ∀ x ∈ Q (e j).1, x ∉ cfg.byz := by
        have hg := hGsub (e j).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact hg
      have hres := algFR_chain_of_causal_path f cfg hawake hnd hlen hcorr hstart hgt hmem hstep hfin
      simpa [hlast] using hres
    choose T hT using hchain_ex
    let Tmax : ℕ := max (cfg.env.wakeTime v) (Finset.univ.sup T)
    refine algFR_fired_of_disjoint_chains f cfg ⟨Tmax, le_max_left _ _, ?_⟩
    by_cases hf : (runState (algFR f) cfg Tmax v).fired = true
    · exact Or.inl hf
    · refine Or.inr ?_
      have heach : ∀ j : Fin (f + 1),
          ∃ c ∈ (runState (algFR f) cfg Tmax v).chains,
            c ≠ [] ∧ ∀ x ∈ c, x ∈ Q (e j).1 ∧ x ≠ v := by
        intro j
        have hle : T j ≤ Tmax := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
        rcases hT j with hfj | ⟨c, hc_mem, hc_ne, hc_sub⟩
        · exact absurd (algFR_fired_mono f cfg v hle hfj) hf
        · exact ⟨c, algFR_chains_mono f cfg v hle hc_mem, hc_ne, hc_sub⟩
      choose c hc_mem hc_ne hc_sub using heach
      refine ⟨c, fun j ↦ ⟨hc_mem j, hc_ne j⟩, fun j₁ j₂ hjne x hx₁ hx₂ ↦ ?_⟩
      have h1 := hc_sub j₁ x hx₁
      have h2 := hc_sub j₂ x hx₂
      have hene : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hjne (e.injective (Subtype.ext h))
      exact h1.2 (hQdisj hene x h1.1 h2.1)

/-- **Lemma `lem:alg1corr` (`main.tex:426-436`)**:
Algorithm 1 (`algFR`) satisfies Correctness for any run `cfg` (with `#cfg.byz ≤ f` and
processes awake before communication) whose run fragment admits the finite communication
abstraction `ST · G` where the `START` participating set `S` is a `(2f + 1)`-strong root of `G`. -/
theorem algFR_correctness (f : ℕ) (cfg : RunConfig P (Set (List P)))
    (hawake : cfg.env.IsAwakeBeforeComm) (hbyz : #cfg.byz ≤ f)
    {G : Digraph P} {S : Finset P}
    (hS : (S : Set P) = cfg.env.startSched.participating)
    (habs : IsFiniteCommAbstraction cfg.env.toRunFragment [.event .start, .network G])
    (hroot : IsStrongRoot G (2 * f + 1) S) :
    SatisfiesCorrectness (algFR f) cfg f := by
  rw [satisfiesCorrectness_iff]
  intro _ v hvB
  by_cases hvS : v ∈ S
  · exact algFR_fired_of_causal_paths f cfg hawake hbyz hvB (Or.inl (hS ▸ hvS))
  · obtain ⟨Q, hQ, hQdisj⟩ := (isStrongRoot_iff _ _ _).mp hroot v hvS
    refine algFR_fired_of_causal_paths f cfg hawake hbyz hvB (Or.inr ⟨Q, fun i ↦ ?_, hQdisj⟩)
    obtain ⟨s, hsS, hdip⟩ := hQ i
    have hsv : s ≠ v := fun h ↦ hvS (h ▸ hsS)
    have hlen : 2 ≤ (Q i).length := by
      rcases hQi : Q i with _ | ⟨a, rest⟩
      · have hh := hdip.2.1; rw [hQi] at hh; cases hh
      rcases rest with _ | ⟨b, bs⟩
      · have h1 : a = s := Option.some.inj (by simpa [hQi] using hdip.2.1)
        have h2 : a = v := Option.some.inj (by simpa [hQi] using hdip.2.2.1)
        exact absurd (h1.symm.trans h2) hsv
      · simp
    have hqne : Q i ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfirst : (Q i)[0]'(by omega) = s := by
      have h1 := List.head?_eq_some_head hqne
      rw [hdip.2.1] at h1
      have h2 := Option.some.inj h1
      rw [← List.head_eq_getElem_zero hqne]
      exact h2.symm
    have hlast : (Q i)[(Q i).length - 1]'(by omega) = v := by
      have h1 := List.getLast?_eq_some_getLast hqne
      rw [hdip.2.2.1] at h1
      have h2 := Option.some.inj h1
      rw [← List.getLast_eq_getElem hqne]
      exact h2.symm
    obtain ⟨t_i, t_f, ts, htim, hgt, hmem, hstep, hfin⟩ :=
      habs.exists_causal_after_event (e := SystemEvent.start)
        (by rw [CommEnv.toRunFragment_events, ← hS]; exact hsS) hdip
    simp only [CommEnv.toRunFragment_events, CommEnv.toRunFragment_messages] at htim hmem hstep hfin
    refine ⟨hdip.1, hlen, hlast, t_i, t_f, ts, hfirst.symm ▸ htim, hgt, hmem, hstep,
      hfin (by omega)⟩

/-- Sufficiency half of `thm:firingrebels` (`main.tex:458-460`): if every admissible environment
with at least `2f + 1` `START` witnesses admits `ST · G` with `S` a `(2f + 1)`-strong root of
`G` (and processes wake before communication), then Algorithm 1 solves Firing Rebels in `sys`. -/
theorem algFR_solvesFiringRebels_of_strongRoot (sys : UniformByzantineSystem P)
    (hawake : ∀ env ∈ sys.envs, env.IsAwakeBeforeComm)
    (hstrong : ∀ env ∈ sys.envs, 2 * sys.f + 1 ≤ env.startSched.participating.ncard →
      ∃ (G : Digraph P) (S : Finset P),
        (S : Set P) = env.startSched.participating ∧
        IsFiniteCommAbstraction env.toRunFragment [.event .start, .network G] ∧
        IsStrongRoot G (2 * sys.f + 1) S) :
    SolvesFiringRebels sys (algFR sys.f) := by
  rw [solvesFiringRebels_iff]
  intro cfg hcfg hbyz
  refine ⟨(satisfiesCorrectness_iff _ _ _).mpr fun hcard ↦ ?_,
    algFR_unforgeability sys.f cfg hbyz⟩
  obtain ⟨G, S, hS, habs, hroot⟩ := hstrong cfg.env hcfg hcard
  exact (satisfiesCorrectness_iff _ _ _).mp
    (algFR_correctness sys.f cfg (hawake cfg.env hcfg) hbyz hS habs hroot) hcard

end AlgFRProofs

/-! ### Case-2 Refutation of `lem:frimp` and `thm:firingrebels` (`main.tex:446-460`) -/

section Counterexample5

/-- Explicit message send-time table for the 5-process (`n = 5`, `f = 1`) counterexample to
`lem:frimp` and `thm:firingrebels`:
- `0, 1, 2` correspond to `s₁, s₂, s₃`; `3` is `v`; `4` is `w`.
- `(i, j)` among `{0, 1, 2}` (`i ≠ j`): sent at tick `5`, delivered at `10` (Wait: `5 + 5 = 10`
  is not `< 10`, so use delay `+2`!).
Let delivery delay be `+2`:
- `(i, j)` among `{0, 1, 2}` (`i ≠ j`): sent at tick `5`, delivered at `7 < 10`.
- `(0, 3)`, `(1, 3)`, `(2, 4)`: sent at tick `10`, delivered at `12 < 20`.
- `(3, 4)`: sent at tick `20`, delivered at `22`.
- `(4, 3)`: sent at tick `40`, delivered at `42`.
- `(0, 4)`: sent at tick `50`, delivered at `52 > 40`.
- `{3, 4} → {0, 1, 2}`: sent at tick `100`, delivered at `102`. -/
def ce5SendTime (u v : Fin 5) : Option ℕ :=
  if u = v then none
  else if u.1 < 3 ∧ v.1 < 3 then some 5
  else if (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) then some 10
  else if u = 3 ∧ v = 4 then some 20
  else if u = 4 ∧ v = 3 then some 40
  else if u = 0 ∧ v = 4 then some 50
  else if 3 ≤ u.1 ∧ v.1 < 3 then some 100
  else none

/-- Delivery delay (`+2` for every scheduled edge, `⊤` otherwise) for `counterexampleFrag5`. -/
def ce5Deliver (u v : Fin 5) (t : ℕ) : WithTop ℕ :=
  if ce5SendTime u v = some t then ((t + 2 : ℕ) : WithTop ℕ) else ⊤

/-- The 5-process discrete message fragment refuting `lem:frimp` and `thm:firingrebels`. -/
def counterexampleFrag5 : DiscreteFragment (Fin 5) ℕ where
  schedule :=
    { deliver := ce5Deliver
      lt_deliver := fun u v t ↦ by
        unfold ce5Deliver
        split_ifs
        · exact WithTop.coe_lt_coe.mpr (show t < t + 2 by omega)
        · exact WithTop.coe_lt_top t }
  domain := {e | ce5SendTime e.1 e.2.1 = some e.2.2}
  countable := Set.to_countable _

/-- Environment on `Fin 5` with message fragment `counterexampleFrag5`, synchronous `START` at
tick `0` on `S`, and all processes awake at tick `0`. -/
def counterexampleEnv5 (S : Finset (Fin 5)) : CommEnv (Fin 5) where
  messages := counterexampleFrag5
  startSched := EventSchedule.constAt S 0
  wakeTime := fun _ ↦ 0

/-- The 5-process, `f = 1` uniform Byzantine system containing `counterexampleEnv5 S` for **every**
`START` subset `S ⊆ Fin 5` (including `S = ∅`). -/
def counterexampleSystem5 : UniformByzantineSystem (Fin 5) where
  f := 1
  envs := {e | ∃ S : Finset (Fin 5), e = counterexampleEnv5 S}

private theorem isAwake_counterexampleEnv5 (S : Finset (Fin 5)) :
    (counterexampleEnv5 S).IsAwakeBeforeComm :=
  ⟨fun _ _ _ _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ ⟨Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩⟩

private def tripleFn {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem tripleFn_pairwise {u : Fin 5} {a b c : List (Fin 5)}
    (h : ∀ i j : Fin 3, i ≠ j → ∀ x : Fin 5,
      x ∈ tripleFn a b c i → x ∈ tripleFn a b c j → x = u) :
    Pairwise (fun i j ↦ ∀ x ∈ tripleFn a b c i, x ∈ tripleFn a b c j → x = u) :=
  fun i j hij x hx₁ hx₂ ↦ h i j hij x hx₁ hx₂

/-- Helper verifying a 1-edge causal chain `[a, b]` in `counterexampleEnv5 S`. -/
private theorem ce5_edge1 {S : Finset (Fin 5)} {a b : Fin 5} (ha : a ∈ S) (hab : a ≠ b)
    {t : ℕ} (hs : ce5SendTime a b = some t) (ht0 : 0 < t) :
    ([a, b]).Nodup ∧ ∃ (hlen : 2 ≤ ([a, b]).length), ([a, b])[([a, b]).length - 1]'(by omega) = b ∧
    ∃ (t_i t_f : ℕ) (ts : Fin (([a, b]).length - 1) → ℕ),
      (counterexampleEnv5 S).startSched.timing (([a, b])[0]'(by omega)) = some (t_i, t_f) ∧
      (∀ j : Fin (([a, b]).length - 1), t_f < ts j) ∧
      (∀ j : Fin (([a, b]).length - 1),
        (([a, b])[j.1]'(by omega), ([a, b])[j.1 + 1]'(by omega), ts j) ∈
          (counterexampleEnv5 S).messages.domain) ∧
      (∀ (j : Fin (([a, b]).length - 1)) (hj : j.1 + 1 < ([a, b]).length - 1),
        (counterexampleEnv5 S).messages.schedule.deliver (([a, b])[j.1]'(by omega))
          (([a, b])[j.1 + 1]'(by omega)) (ts j) < (ts ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
      (counterexampleEnv5 S).messages.schedule.deliver (([a, b])[([a, b]).length - 2]'(by omega))
        (([a, b])[([a, b]).length - 1]'(by omega)) (ts ⟨([a, b]).length - 2, by omega⟩) < ⊤ := by
  refine ⟨by simp [hab], by simp, rfl, 0, 0, fun _ ↦ t, by simp [counterexampleEnv5, ha],
    fun _ ↦ ht0, fun j ↦ ?_, fun j hj ↦ absurd hj (by simp), ?_⟩
  · fin_cases j
    exact hs
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
      List.getElem_cons_zero, List.getElem_cons_succ, counterexampleEnv5,
      counterexampleFrag5, ce5Deliver, hs, ↓reduceIte]
    exact WithTop.coe_lt_top _

/-- Helper verifying a 2-edge causal chain `[a, b, c]` in `counterexampleEnv5 S`. -/
private theorem ce5_edge2 {S : Finset (Fin 5)} {a b c : Fin 5} (ha : a ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {t₁ t₂ : ℕ} (hs₁ : ce5SendTime a b = some t₁) (hs₂ : ce5SendTime b c = some t₂)
    (ht₁ : 0 < t₁) (hlt : t₁ + 2 < t₂) :
    ([a, b, c]).Nodup ∧ ∃ (hlen : 2 ≤ ([a, b, c]).length),
      ([a, b, c])[([a, b, c]).length - 1]'(by omega) = c ∧
    ∃ (t_i t_f : ℕ) (ts : Fin (([a, b, c]).length - 1) → ℕ),
      (counterexampleEnv5 S).startSched.timing (([a, b, c])[0]'(by omega)) = some (t_i, t_f) ∧
      (∀ j : Fin (([a, b, c]).length - 1), t_f < ts j) ∧
      (∀ j : Fin (([a, b, c]).length - 1),
        (([a, b, c])[j.1]'(by omega), ([a, b, c])[j.1 + 1]'(by omega), ts j) ∈
          (counterexampleEnv5 S).messages.domain) ∧
      (∀ (j : Fin (([a, b, c]).length - 1)) (hj : j.1 + 1 < ([a, b, c]).length - 1),
        (counterexampleEnv5 S).messages.schedule.deliver (([a, b, c])[j.1]'(by omega))
          (([a, b, c])[j.1 + 1]'(by omega)) (ts j) < (ts ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
      (counterexampleEnv5 S).messages.schedule.deliver
        (([a, b, c])[([a, b, c]).length - 2]'(by omega))
        (([a, b, c])[([a, b, c]).length - 1]'(by omega))
        (ts ⟨([a, b, c]).length - 2, by omega⟩) < ⊤ := by
  let ts : Fin 2 → ℕ := fun j ↦ if j.1 = 0 then t₁ else t₂
  refine ⟨by simp [hab, hac, hbc], by simp, rfl, 0, 0, ts, by simp [counterexampleEnv5, ha],
    fun j ↦ by
      fin_cases j
      · simpa [ts] using ht₁
      · simpa [ts] using (show 0 < t₂ by omega),
    fun j ↦ by
      fin_cases j
      · simpa [ts, counterexampleEnv5, counterexampleFrag5] using hs₁
      · simpa [ts, counterexampleEnv5, counterexampleFrag5] using hs₂,
    fun j hj ↦ by
      fin_cases j
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, counterexampleEnv5,
          counterexampleFrag5, ce5Deliver, ts, hs₁, ↓reduceIte]
        exact WithTop.coe_lt_coe.mpr hlt
      · exact absurd hj (by simp),
    ?_⟩
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.getElem_cons_zero, List.getElem_cons_succ, counterexampleEnv5,
    counterexampleFrag5, ce5Deliver, ts, one_ne_zero, ↓reduceIte, hs₂]
  exact WithTop.coe_lt_top _

/-- Every subset `S ⊆ Fin 5` of size `≥ 3` and every `u ∉ S` enjoys 3 pairwise disjoint (except
at `u`) causal `START` chains in `counterexampleEnv5 S`. -/
private theorem ce5_three_disjoint_causal_chains {S : Finset (Fin 5)} (hS : 3 ≤ #S)
    {u : Fin 5} (hu : u ∉ S) :
    ∃ (Q : Fin 3 → List (Fin 5)),
      (∀ i, (Q i).Nodup ∧ ∃ (hlen : 2 ≤ (Q i).length),
        (Q i)[(Q i).length - 1]'(by omega) = u ∧
        ∃ (t_i t_f : ℕ) (ts : Fin ((Q i).length - 1) → ℕ),
          (counterexampleEnv5 S).startSched.timing ((Q i)[0]'(by omega)) = some (t_i, t_f) ∧
          (∀ j : Fin ((Q i).length - 1), t_f < ts j) ∧
          (∀ j : Fin ((Q i).length - 1),
            ((Q i)[j.1]'(by omega), (Q i)[j.1 + 1]'(by omega), ts j) ∈
              (counterexampleEnv5 S).messages.domain) ∧
          (∀ (j : Fin ((Q i).length - 1)) (hj : j.1 + 1 < (Q i).length - 1),
            (counterexampleEnv5 S).messages.schedule.deliver ((Q i)[j.1]'(by omega))
              ((Q i)[j.1 + 1]'(by omega)) (ts j) < (ts ⟨j.1 + 1, hj⟩ : WithTop ℕ)) ∧
          (counterexampleEnv5 S).messages.schedule.deliver ((Q i)[(Q i).length - 2]'(by omega))
            ((Q i)[(Q i).length - 1]'(by omega)) (ts ⟨(Q i).length - 2, by omega⟩) < ⊤) ∧
      Pairwise (fun i j ↦ ∀ x ∈ Q i, x ∈ Q j → x = u) := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS
  have huT : u ∉ T := fun h ↦ hu (hTsub h)
  by_cases hu3 : u.1 < 3
  · let e : Fin 3 ≃ T := (Fintype.equivOfCardEq (by simp [hTcard])).symm
    refine ⟨fun i ↦ [(e i).1, u], fun i ↦ ?_, fun i j hij x hx₁ hx₂ ↦ ?_⟩
    · have hne : (e i).1 ≠ u := fun h ↦ huT (h ▸ (e i).2)
      have hex_t : ∃ t : ℕ, 0 < t ∧ ce5SendTime (e i).1 u = some t := by
        by_cases ha3 : (e i).1.1 < 3
        · exact ⟨5, by omega, by simp [ce5SendTime, hne, ha3, hu3]⟩
        · have ha3' : 3 ≤ (e i).1.1 := by omega
          have hnot1 : ¬ (((e i).1 = 0 ∧ u = 3) ∨ ((e i).1 = 1 ∧ u = 3) ∨
              ((e i).1 = 2 ∧ u = 4)) := by omega
          have hnot2 : ¬ ((e i).1 = 3 ∧ u = 4) := by omega
          have hnot3 : ¬ ((e i).1 = 4 ∧ u = 3) := by omega
          have hnot4 : ¬ ((e i).1 = 0 ∧ u = 4) := by omega
          exact ⟨100, by omega, by
            simp [ce5SendTime, hne, ha3, hu3, ha3', hnot1, hnot2, hnot3, hnot4]⟩
      obtain ⟨t, ht0, hst⟩ := hex_t
      exact ce5_edge1 (hTsub (e i).2) hne hst ht0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq2
      · exact absurd (e.injective (Subtype.ext heq)) hij
      · exact heq2
      · rfl
      · rfl
  have hT_sub_erase : T ⊆ Finset.univ.erase u := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ huT (h ▸ hx), Finset.mem_univ x⟩
  have hcomp_card : #((Finset.univ.erase u) \ T) = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub_erase
    have h4 : #(Finset.univ.erase u) = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hT_eq : T = (Finset.univ.erase u).erase m := by
    ext x
    have hm_in : m ∈ (Finset.univ.erase u) \ T := hm_eq ▸ Finset.mem_singleton_self m
    rw [Finset.mem_erase]
    constructor
    · intro hx
      refine ⟨fun h ↦ ?_, hT_sub_erase hx⟩
      subst h
      exact (Finset.mem_sdiff.mp hm_in).2 hx
    · rintro ⟨hxm, hxu⟩
      by_contra hxT
      have : x ∈ (Finset.univ.erase u) \ T := Finset.mem_sdiff.mpr ⟨hxu, hxT⟩
      rw [hm_eq, Finset.mem_singleton] at this
      exact hxm this
  have hmemS : ∀ x : Fin 5, x ≠ u → x ≠ m → x ∈ S := fun x hxu hxm ↦
    hTsub (hT_eq ▸ Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩)
  have hu34 : u = 3 ∨ u = 4 := by
    fin_cases u
    · exact absurd (by decide) hu3
    · exact absurd (by decide) hu3
    · exact absurd (by decide) hu3
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hu34 with rfl | rfl
  · have hmu : m ≠ 3 := by
      have hm_in : m ∈ (Finset.univ.erase (3 : Fin 5)) \ T := hm_eq ▸ Finset.mem_singleton_self m
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm_in).1).1
    fin_cases m
    · refine ⟨tripleFn [1, 3] [4, 3] [2, 0, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 1 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 4 (by decide) (by decide)) (by decide) (t := 40)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 2 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 5) (t₂ := 10) (by decide) (by decide) (by omega) (by omega)
      · exact tripleFn_pairwise (by decide)
    · refine ⟨tripleFn [0, 3] [4, 3] [2, 1, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 4 (by decide) (by decide)) (by decide) (t := 40)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 2 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 5) (t₂ := 10) (by decide) (by decide) (by omega) (by omega)
      · exact tripleFn_pairwise (by decide)
    · refine ⟨tripleFn [0, 3] [1, 3] [4, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 1 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 4 (by decide) (by decide)) (by decide) (t := 40)
            (by decide) (by omega)
      · exact tripleFn_pairwise (by decide)
    · exact absurd rfl hmu
    · refine ⟨tripleFn [0, 3] [1, 3] [2, 4, 3], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 1 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 2 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 10) (t₂ := 40) (by decide) (by decide) (by omega) (by omega)
      · exact tripleFn_pairwise (by decide)
  · have hmu : m ≠ 4 := by
      have hm_in : m ∈ (Finset.univ.erase (4 : Fin 5)) \ T := hm_eq ▸ Finset.mem_singleton_self m
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm_in).1).1
    fin_cases m
    · refine ⟨tripleFn [2, 4] [3, 4] [1, 0, 4], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 2 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 3 (by decide) (by decide)) (by decide) (t := 20)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 1 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 5) (t₂ := 50) (by decide) (by decide) (by omega) (by omega)
      · exact tripleFn_pairwise (by decide)
    · refine ⟨tripleFn [0, 4] [2, 4] [3, 4], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 50)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 2 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 3 (by decide) (by decide)) (by decide) (t := 20)
            (by decide) (by omega)
      · exact tripleFn_pairwise (by decide)
    · refine ⟨tripleFn [0, 4] [3, 4] [1, 2, 4], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 50)
            (by decide) (by omega)
        · exact ce5_edge1 (hmemS 3 (by decide) (by decide)) (by decide) (t := 20)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 1 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 5) (t₂ := 10) (by decide) (by decide) (by omega) (by omega)
      · exact tripleFn_pairwise (by decide)
    · refine ⟨tripleFn [2, 4] [1, 3, 4] [0, 4], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact ce5_edge1 (hmemS 2 (by decide) (by decide)) (by decide) (t := 10)
            (by decide) (by omega)
        · exact ce5_edge2 (hmemS 1 (by decide) (by decide)) (by decide) (by decide) (by decide)
            (t₁ := 10) (t₂ := 20) (by decide) (by decide) (by omega) (by omega)
        · exact ce5_edge1 (hmemS 0 (by decide) (by decide)) (by decide) (t := 50)
            (by decide) (by omega)
      · exact tripleFn_pairwise (by decide)
    · exact absurd rfl hmu

/-- **Algorithm 1 solves Firing Rebels on `counterexampleSystem5`.** -/
theorem algFR_solvesFiringRebels_counterexampleSystem5 :
    SolvesFiringRebels counterexampleSystem5 (algFR 1) := by
  rw [solvesFiringRebels_iff]
  intro cfg hcfg hbyz
  refine ⟨(satisfiesCorrectness_iff _ _ _).mpr fun hcard v hvB ↦ ?_,
    algFR_unforgeability 1 cfg hbyz⟩
  obtain ⟨S, hSe⟩ := hcfg
  have hScard : 3 ≤ #S := by
    have hpart : cfg.env.startSched.participating = (S : Set (Fin 5)) := by
      rw [hSe]
      exact EventSchedule.participating_constAt S 0
    rw [hpart, Set.ncard_coe_finset] at hcard
    exact hcard
  have hawake : cfg.env.IsAwakeBeforeComm := hSe ▸ isAwake_counterexampleEnv5 S
  by_cases hvS : v ∈ S
  · have hvpart : v ∈ cfg.env.startSched.participating := by
      rw [hSe]
      exact (EventSchedule.participating_constAt S 0).symm ▸ hvS
    exact algFR_fired_of_causal_paths 1 cfg hawake hbyz hvB (Or.inl hvpart)
  · obtain ⟨Q, hQ, hQdisj⟩ := ce5_three_disjoint_causal_chains hScard hvS
    exact algFR_fired_of_causal_paths 1 cfg hawake hbyz hvB
      (Or.inr ⟨Q, hSe ▸ hQ, hQdisj⟩)

/-- **No digraph `G` has `{0, 1, 2}` as a `3`-strong root while making `ST · G` a finite
communication abstraction of `counterexampleEnv5 {0, 1, 2}`.** -/
theorem not_exists_strongRoot_commAbs_counterexampleEnv5 :
    ¬ ∃ G : Digraph (Fin 5),
      IsStrongRoot G 3 ({0, 1, 2} : Finset (Fin 5)) ∧
      IsFiniteCommAbstraction (counterexampleEnv5 {0, 1, 2}).toRunFragment
        [.event .start, .network G] := by
  rintro ⟨G, hroot, habs⟩
  have hstatic : IsStaticNetworkAbstraction counterexampleFrag5 G := by
    simpa [CommEnv.toRunFragment_messages, counterexampleEnv5] using
      habs.isStaticNetworkAbstraction_of_mem (G := G) (by simp)
  have hedge : ∀ u v : Fin 5, u ≠ v → G.Adj u v → (ce5SendTime u v).isSome := by
    intro u v huv hadj
    obtain ⟨t, hmem, -⟩ := hstatic.exists_delivered_of_adj huv hadj
    exact Option.isSome_iff_exists.mpr ⟨t, hmem⟩
  have h3_nbrs : ∀ u : Fin 5, u ≠ 3 → G.Adj u 3 → u ∈ ({0, 1, 4} : Finset (Fin 5)) := by
    intro u hu hadj
    have h := hedge u 3 hu hadj
    fin_cases u <;> first | decide | (exfalso; simp [ce5SendTime] at h)
  have h4_nbrs : ∀ u : Fin 5, u ≠ 4 → G.Adj u 4 → u ∈ ({0, 2, 3} : Finset (Fin 5)) := by
    intro u hu hadj
    have h := hedge u 4 hu hadj
    fin_cases u <;> first | decide | (exfalso; simp [ce5SendTime] at h)
  classical
  have h3_in_card : 3 ≤ #(Finset.univ.filter fun u : Fin 5 ↦ u ≠ 3 ∧ G.Adj u 3) := by
    have hco : IsCoRoot G 3 ∅ {3} := by
      rw [isCoRoot_iff]
      refine ⟨Finset.disjoint_empty_right _, fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      obtain ⟨P, hP, hdisj⟩ := (isStrongRoot_iff _ _ _).mp hroot 3 (by decide)
      exact ⟨{0, 1, 2}, by decide, P, hP, fun _ _ _ ↦ Finset.notMem_empty _, hdisj⟩
    have hdeg := ((isCoRoot_iff_inDegree G 3 ∅ {3}).mp hco).2 3 (Finset.mem_singleton_self 3)
    simpa using hdeg
  have h4_in_card : 3 ≤ #(Finset.univ.filter fun u : Fin 5 ↦ u ≠ 4 ∧ G.Adj u 4) := by
    have hco : IsCoRoot G 3 ∅ {4} := by
      rw [isCoRoot_iff]
      refine ⟨Finset.disjoint_empty_right _, fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      obtain ⟨P, hP, hdisj⟩ := (isStrongRoot_iff _ _ _).mp hroot 4 (by decide)
      exact ⟨{0, 1, 2}, by decide, P, hP, fun _ _ _ ↦ Finset.notMem_empty _, hdisj⟩
    have hdeg := ((isCoRoot_iff_inDegree G 3 ∅ {4}).mp hco).2 4 (Finset.mem_singleton_self 4)
    simpa using hdeg
  have h3_eq : (Finset.univ.filter fun u : Fin 5 ↦ u ≠ 3 ∧ G.Adj u 3) = {0, 1, 4} := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact h3_nbrs u hu.1 hu.2
    · have h3c : #({0, 1, 4} : Finset (Fin 5)) = 3 := by decide
      omega
  have h4_eq : (Finset.univ.filter fun u : Fin 5 ↦ u ≠ 4 ∧ G.Adj u 4) = {0, 2, 3} := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact h4_nbrs u hu.1 hu.2
    · have h4c : #({0, 2, 3} : Finset (Fin 5)) = 3 := by decide
      omega
  have hadj_43 : G.Adj 4 3 := by
    have hmem : (4 : Fin 5) ∈ Finset.univ.filter fun u : Fin 5 ↦ u ≠ 3 ∧ G.Adj u 3 := by
      rw [h3_eq]; decide
    exact (Finset.mem_filter.mp hmem).2.2
  have hadj_04 : G.Adj 0 4 := by
    have hmem : (0 : Fin 5) ∈ Finset.univ.filter fun u : Fin 5 ↦ u ≠ 4 ∧ G.Adj u 4 := by
      rw [h4_eq]; decide
    exact (Finset.mem_filter.mp hmem).2.2
  have hdip043 : G.IsDipath 0 3 [0, 4, 3] :=
    ⟨by decide, rfl, rfl, List.isChain_cons_cons.mpr
      ⟨hadj_04, List.isChain_cons_cons.mpr ⟨hadj_43, List.isChain_singleton 3⟩⟩⟩
  obtain ⟨_, _, ts, -, -, hmem, hstep, -⟩ :=
    habs.exists_causal_after_event (e := SystemEvent.start) (by simp [counterexampleEnv5]) hdip043
  simp only [CommEnv.toRunFragment_messages] at hmem hstep
  have hm0 : ce5SendTime 0 4 = some (ts ⟨0, by simp⟩) := hmem ⟨0, by simp⟩
  have hm1 : ce5SendTime 4 3 = some (ts ⟨1, by simp⟩) := hmem ⟨1, by simp⟩
  have ht0 : ts ⟨0, by simp⟩ = 50 := Option.some.inj (by simpa [ce5SendTime] using hm0.symm)
  have ht1 : ts ⟨1, by simp⟩ = 40 := Option.some.inj (by simpa [ce5SendTime] using hm1.symm)
  have hlt := hstep ⟨0, by simp⟩ (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, counterexampleEnv5,
    counterexampleFrag5, ht0, ht1] at hlt
  have h52eq : ce5Deliver 0 4 50 = ((52 : ℕ) : WithTop ℕ) := by decide
  rw [h52eq] at hlt
  have hbad : 52 < 40 := WithTop.coe_lt_coe.mp hlt
  omega

/-- **Case-2 Refutation of Lemma `lem:frimp` (`main.tex:446-448`, `arXiv:2310.12615`)**:
There exists a uniform asynchronous fully-Byzantine `f`-resilient system on `Fin 5` (`f = 1 ≥ 1`,
`n = 5 ≥ 2f + 1`), a protocol `P` (namely Algorithm 1, `algFR 1`), and an admissible run `r` with
`2f + 1 = 3` `START` witnesses `S = {0, 1, 2}` such that **no** digraph `G` makes `S` a
`3`-strong root with `ST · G` a finite communication abstraction of `F_r`, yet `P` **solves
Firing Rebels** in the system. -/
theorem not_firingRebels_impossibility :
    ∃ (sys : UniformByzantineSystem (Fin 5)) (env : CommEnv (Fin 5)) (S : Finset (Fin 5)),
      sys.f = 1 ∧ 2 * sys.f + 1 ≤ Fintype.card (Fin 5) ∧
      env ∈ sys.envs ∧ env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm ∧
      (S : Set (Fin 5)) = env.startSched.participating ∧ #S = 2 * sys.f + 1 ∧
      (¬ ∃ G : Digraph (Fin 5), IsStrongRoot G (2 * sys.f + 1) S ∧
        IsFiniteCommAbstraction env.toRunFragment [.event .start, .network G]) ∧
      SolvesFiringRebels sys (algFR sys.f) :=
  ⟨counterexampleSystem5, counterexampleEnv5 {0, 1, 2}, {0, 1, 2},
    rfl, by decide, ⟨{0, 1, 2}, rfl⟩, counterexampleFrag5.isZenoFree_nat,
    isAwake_counterexampleEnv5 {0, 1, 2},
    (EventSchedule.participating_constAt {0, 1, 2} 0).symm, by decide,
    not_exists_strongRoot_commAbs_counterexampleEnv5,
    algFR_solvesFiringRebels_counterexampleSystem5⟩

/-- **Case-2 Refutation of Theorem `thm:firingrebels` (`main.tex:458-460`, `arXiv:2310.12615`)**:
The biconditional characterization of Firing Rebels solvability in terms of a single static
communication abstraction `ST · G` per run is false: `counterexampleSystem5` (`n = 5`, `f = 1`)
makes Firing Rebels solvable while violating the right-hand side at `S = {0, 1, 2}`. -/
theorem not_firingRebels_solvability_iff :
    ¬ (∀ sys : UniformByzantineSystem (Fin 5),
        sys.f = 1 →
        (∀ env ∈ sys.envs, env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm) →
        (IsFiringRebelsSolvable sys ↔
          ∀ env ∈ sys.envs, ∀ S : Finset (Fin 5),
            (S : Set (Fin 5)) = env.startSched.participating →
            2 * sys.f + 1 ≤ #S →
            ∃ G : Digraph (Fin 5), IsStrongRoot G (2 * sys.f + 1) S ∧
              IsFiniteCommAbstraction env.toRunFragment [.event .start, .network G])) := by
  intro hall
  have hiff := hall counterexampleSystem5 rfl fun env ⟨S, hS⟩ ↦
    ⟨hS ▸ counterexampleFrag5.isZenoFree_nat, hS ▸ isAwake_counterexampleEnv5 S⟩
  have hsolv : IsFiringRebelsSolvable counterexampleSystem5 :=
    (isFiringRebelsSolvable_iff _).mpr
      ⟨AlgFRState (Fin 5), Set (List (Fin 5)), algFR 1,
        algFR_solvesFiringRebels_counterexampleSystem5⟩
  have hrhs := hiff.mp hsolv (counterexampleEnv5 {0, 1, 2}) ⟨{0, 1, 2}, rfl⟩ {0, 1, 2}
    (EventSchedule.participating_constAt {0, 1, 2} 0).symm (by decide)
  exact not_exists_strongRoot_commAbs_counterexampleEnv5 hrhs

/-- Standing-hypothesis non-vacuity witness for `counterexampleSystem5`: confirms `f = 1 ≥ 1`,
`n = 5 ≥ 2f + 1`, Zeno-freedom, awake-before-communication, and both `S = ∅` and `S = {0, 1, 2}`
admissible environments. -/
theorem counterexampleSystem5_nonvacuous :
    1 ≤ counterexampleSystem5.f ∧
    2 * counterexampleSystem5.f + 1 ≤ Fintype.card (Fin 5) ∧
    counterexampleEnv5 ∅ ∈ counterexampleSystem5.envs ∧
    counterexampleEnv5 {0, 1, 2} ∈ counterexampleSystem5.envs ∧
    counterexampleFrag5.IsZenoFree :=
  ⟨le_refl 1, by decide, ⟨∅, rfl⟩, ⟨{0, 1, 2}, rfl⟩, counterexampleFrag5.isZenoFree_nat⟩

end Counterexample5

end Papers.arxiv_2310_12615
