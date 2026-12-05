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
# Menger-Routed Firing Rebels with Relay Protocol (`mengerFRR`)

Constructive protocol `mengerFRR` solving Firing Rebels with Relay on **any** asynchronous uniform
Byzantine system with `3f + 1 ≤ n` in which every admissible Zeno-free message fragment admits
`G^ω` for a `(2f + 1)`-strongly vertex-connected digraph `G` — **without** requiring `(2f + 1)`-
co-roots!

## Main definitions
- `MengerFRRState`: local state storing per-origin echo relay chains `echoChains : P → Set (List P)`
  and boolean flags `echoed`, `fired`.
- `IsVerifiedOrigin`: per-origin verification (`o = p`, direct receipt `[] ∈ C`, or `f + 1`
  pairwise vertex-disjoint nonempty relay chains in `C`).
- `mengerFRR`: two-threshold echo-amplification protocol (`echoed` on `START` or `f + 1` verified
  origins; `fired` on `2f + 1` verified origins).

## Main results
- `mengerFRR_unforgeability`: Unforgeability for all runs with `#cfg.byz ≤ f`.
- `mengerFRR_correctness` & `mengerFRR_relay`: Correctness and Relay whenever `3f + 1 ≤ n` and
  `cfg.env.messages` admits `G^ω` for a `(2f + 1)`-strongly vertex-connected `G`.
- `mengerFRR_solvesFiringRebelsWithRelay`: complete sufficiency theorem matching the true sharp
  necessary condition (`3f + 1 ≤ n` and `(2f + 1)`-strong connectivity of `G_∞`).
- `counterexampleSystem8`, `not_coroot_impossibility`, `not_firingRebelsWithRelay_solvability_iff`,
  `counterexampleSystem8_nonvacuous`: Case-2 refutations of Lemma `lem:coroot` (`main.tex:593-595`)
  and Theorem `thm:firingrebelsrelay` (`main.tex:605-607`) on `Fin 8` with `f = 2`.
-/

public section

namespace Papers.arxiv_2310_12615

open Digraph Finset

universe u

/-! ### Menger-routed echo-amplification protocol (`mengerFRR`) -/

/-- Local state of `mengerFRR`: per-origin relay chains `echoChains`, adoption flag `echoed`,
and firing flag `fired`. -/
@[ext]
structure MengerFRRState (P : Type u) where
  /-- Relay chains received for each claimed origin `o : P`. -/
  echoChains : P → Set (List P)
  /-- Whether this process has echoed `START` (either directly or via `f + 1` verified origins). -/
  echoed : Bool
  /-- Whether this process has executed `FIRE` (via `2f + 1` verified origins). -/
  fired : Bool

/-- Message payload of `mengerFRR`: per-origin set of relay chains. -/
abbrev MengerFRRMsg (P : Type u) := P → Set (List P)

/-- Relay chains appended at process `p` for origin `o` from delivered inbox messages.
Direct authenticated messages from `o` record `[]`; relayed messages from `sendid ≠ o` append
`sendid` when neither `p`, `sendid`, nor `o` already appears in `c`. -/
def mengerRecv {P : Type u} (p : P) (inbox : Set (P × MengerFRRMsg P)) (o : P) : Set (List P) :=
  {c' | ∃ (sendid : P) (msg : MengerFRRMsg P) (c : List P),
    (sendid, msg) ∈ inbox ∧ c ∈ msg o ∧ p ∉ c ∧ sendid ∉ c ∧ o ∉ c ∧
    ((sendid = o ∧ c = [] ∧ c' = []) ∨ (sendid ≠ o ∧ c' = c ++ [sendid]))}

/-- Process `p` has verified origin `o`'s echo claim under threshold `f` iff either `o = p` (with
`echoed = true`), `[] ∈ C` (direct authenticated receipt from `o`), or `C` contains `f + 1`
pairwise vertex-disjoint nonempty relay chains. -/
def IsVerifiedOrigin {P : Type u} (f : ℕ) (p : P) (selfEchoed : Bool) (o : P)
    (C : Set (List P)) : Prop :=
  (o = p ∧ selfEchoed = true) ∨ [] ∈ C ∨ HasDisjointChains (f + 1) C

/-- At least `k` distinct origins `o : P` are verified at `p`. -/
def HasVerifiedOrigins {P : Type u} (f k : ℕ) (p : P) (selfEchoed : Bool)
    (chains : P → Set (List P)) : Prop :=
  ∃ orig : Fin k → P, Function.Injective orig ∧
    ∀ i, IsVerifiedOrigin f p selfEchoed (orig i) (chains (orig i))

/-- Menger-routed Firing Rebels with Relay protocol `mengerFRR` with fault threshold `f`. -/
noncomputable def mengerFRR {P : Type u} (f : ℕ) :
    AsyncProtocol P (MengerFRRState P) (MengerFRRMsg P) where
  init _ := ⟨fun _ ↦ ∅, false, false⟩
  step p s startNow inbox :=
    let C' : P → Set (List P) := fun o ↦ s.echoChains o ∪ mengerRecv p inbox o
    have := Classical.propDecidable (HasVerifiedOrigins f (f + 1) p s.echoed C')
    let newEcho : Bool :=
      s.echoed || startNow || decide (HasVerifiedOrigins f (f + 1) p s.echoed C')
    have := Classical.propDecidable (HasVerifiedOrigins f (2 * f + 1) p newEcho C')
    let newFire : Bool :=
      s.fired || decide (HasVerifiedOrigins f (2 * f + 1) p newEcho C')
    ⟨C', newEcho, newFire⟩
  send p s _ :=
    some (fun o ↦
      have := Classical.propDecidable (o = p)
      if o = p then (if s.echoed = true then {[]} else ∅) else s.echoChains o)
  hasFired s := s.fired

section MengerFRRProofs

variable {P : Type u}

private theorem mengerFRR_init_chains (f : ℕ) (p o : P) :
    ((mengerFRR f).init p).echoChains o = ∅ := rfl

private theorem mengerFRR_init_echoed (f : ℕ) (p : P) :
    ((mengerFRR f).init p).echoed = false := rfl

private theorem mengerFRR_init_fired (f : ℕ) (p : P) :
    ((mengerFRR f).init p).fired = false := rfl

private theorem mengerFRR_step_chains (f : ℕ) (p : P) (s : MengerFRRState P) (st : Bool)
    (inbox : Set (P × MengerFRRMsg P)) (o : P) :
    ((mengerFRR f).step p s st inbox).echoChains o = s.echoChains o ∪ mengerRecv p inbox o := rfl

private theorem mengerFRR_step_echoed_iff (f : ℕ) (p : P) (s : MengerFRRState P) (st : Bool)
    (inbox : Set (P × MengerFRRMsg P)) :
    ((mengerFRR f).step p s st inbox).echoed = true ↔
      s.echoed = true ∨ st = true ∨
        HasVerifiedOrigins f (f + 1) p s.echoed
          (fun o ↦ s.echoChains o ∪ mengerRecv p inbox o) := by
  change (s.echoed || st || _) = true ↔ _
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem mengerFRR_step_fired_iff (f : ℕ) (p : P) (s : MengerFRRState P) (st : Bool)
    (inbox : Set (P × MengerFRRMsg P)) :
    ((mengerFRR f).step p s st inbox).fired = true ↔
      s.fired = true ∨
        HasVerifiedOrigins f (2 * f + 1) p ((mengerFRR f).step p s st inbox).echoed
          (fun o ↦ s.echoChains o ∪ mengerRecv p inbox o) := by
  change (s.fired || _) = true ↔ _
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rfl

private theorem mengerFRR_send_eq (f : ℕ) (p : P) (s : MengerFRRState P) (q : P) :
    (mengerFRR f).send p s q =
      some (fun o ↦
        have := Classical.propDecidable (o = p)
        if o = p then (if s.echoed = true then {[]} else ∅) else s.echoChains o) := rfl

private theorem mengerFRR_hasFired_eq (f : ℕ) (s : MengerFRRState P) :
    (mengerFRR f).hasFired s = s.fired := rfl

private theorem IsVerifiedOrigin.mono {f : ℕ} {p o : P} {b₁ b₂ : Bool} {C₁ C₂ : Set (List P)}
    (hb : b₁ = true → b₂ = true) (hC : C₁ ⊆ C₂)
    (h : IsVerifiedOrigin f p b₁ o C₁) : IsVerifiedOrigin f p b₂ o C₂ := by
  rcases h with ⟨rfl, h1⟩ | hnil | hdisj
  · exact Or.inl ⟨rfl, hb h1⟩
  · exact Or.inr (Or.inl (hC hnil))
  · exact Or.inr (Or.inr (hdisj.mono hC))

private theorem HasVerifiedOrigins.mono {f k : ℕ} {p : P} {b₁ b₂ : Bool}
    {C₁ C₂ : P → Set (List P)} (hb : b₁ = true → b₂ = true) (hC : ∀ o, C₁ o ⊆ C₂ o)
    (h : HasVerifiedOrigins f k p b₁ C₁) : HasVerifiedOrigins f k p b₂ C₂ := by
  obtain ⟨orig, hinj, hver⟩ := h
  exact ⟨orig, hinj, fun i ↦ (hver i).mono hb (hC (orig i))⟩

private theorem mengerFRR_chains_mono (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P)) (p o : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (runState (mengerFRR f) cfg t₁ p).echoChains o ⊆
      (runState (mengerFRR f) cfg t₂ p).echoChains o := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step t _ ih =>
    intro c hc
    have hct := ih hc
    rw [runState_succ]
    split_ifs with hw
    · have hempty : (runState (mengerFRR f) cfg t p).echoChains o = ∅ := by
        cases t with
        | zero => rw [runState_zero, mengerFRR_init_chains]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, mengerFRR_init_chains]
      rw [hempty] at hct
      exact hct.elim
    · rw [mengerFRR_step_chains]
      exact Or.inl hct

private theorem mengerFRR_echoed_mono (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (he : (runState (mengerFRR f) cfg t₁ p).echoed = true) :
    (runState (mengerFRR f) cfg t₂ p).echoed = true := by
  induction hle with
  | refl => exact he
  | @step t _ ih =>
    rw [runState_succ]
    split_ifs with hlt
    · have hfalse : (runState (mengerFRR f) cfg t p).echoed = false := by
        cases t with
        | zero => rw [runState_zero, mengerFRR_init_echoed]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, mengerFRR_init_echoed]
      rw [hfalse] at ih
      cases ih
    · exact (mengerFRR_step_echoed_iff f p _ _ _).mpr (Or.inl ih)

private theorem mengerFRR_fired_mono (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P)) (p : P)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hf : (runState (mengerFRR f) cfg t₁ p).fired = true) :
    (runState (mengerFRR f) cfg t₂ p).fired = true := by
  induction hle with
  | refl => exact hf
  | @step t _ ih =>
    rw [runState_succ]
    split_ifs with hlt
    · have hfalse : (runState (mengerFRR f) cfg t p).fired = false := by
        cases t with
        | zero => rw [runState_zero, mengerFRR_init_fired]
        | succ t' =>
          rw [runState_succ]
          have hlt' : t' < cfg.env.wakeTime p := by omega
          simp only [hlt', ↓reduceIte, mengerFRR_init_fired]
      rw [hfalse] at ih
      cases ih
    · exact (mengerFRR_step_fired_iff f p _ _ _).mpr (Or.inl ih)

/-- **Per-origin authenticity invariant**: if a correct origin `o ∉ cfg.byz` has `echoed = false`
at all ticks `s < k`, then at every tick `s ≤ k` and every correct process `q ∉ cfg.byz`, every
chain `c ∈ (runState (mengerFRR f) cfg s q).echoChains o` is nonempty and contains a Byzantine
process. -/
private theorem mengerFRR_origin_authentic (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    {o : P} (hoB : o ∉ cfg.byz) {T : ℕ}
    (hnoEcho : ∀ s < T, (runState (mengerFRR f) cfg s o).echoed = false) :
    ∀ s ≤ T, ∀ q, q ∉ cfg.byz → ∀ c ∈ (runState (mengerFRR f) cfg s q).echoChains o,
      c ≠ [] ∧ ∃ b ∈ cfg.byz, b ∈ c := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsT q hqB c hc
    cases s with
    | zero =>
      rw [runState_zero, mengerFRR_init_chains] at hc
      exact hc.elim
    | succ s =>
      rw [runState_succ] at hc
      split_ifs at hc with hw
      · rw [mengerFRR_init_chains] at hc; exact hc.elim
      · rw [mengerFRR_step_chains] at hc
        rcases hc with hc | ⟨sendid, msg, c₀, hdel, hc₀, -, -, -, hcase⟩
        · exact ih s (Nat.lt_succ_self s) (by omega) q hqB c hc
        · obtain ⟨t_s, hts, -, -, hsent⟩ := (mem_deliveredAt_iff _ _ _ _ _ _).mp hdel
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hne, rfl⟩
          · -- Direct receipt from `o ∉ cfg.byz` fails since `o` had `echoed = false` at `t_s`.
            by_cases hsw : t_s < cfg.env.wakeTime sendid
            · rw [sentAt_of_not_mem_byz_of_lt _ _ hoB hsw] at hsent; cases hsent
            · rw [sentAt_of_not_mem_byz_of_le _ _ hoB (not_lt.mp hsw), mengerFRR_send_eq] at hsent
              have hmsg := Option.some.inj hsent
              rw [← hmsg] at hc₀
              have hof := hnoEcho t_s (by omega)
              simp only [↓reduceIte, hof, Bool.false_eq_true] at hc₀
              exact hc₀.elim
          · -- Relayed receipt from `sendid ≠ o`: `c₀ ++ [sendid]` is nonempty and hits `cfg.byz`.
            refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
            by_cases hsB : sendid ∈ cfg.byz
            · exact ⟨sendid, hsB, by simp⟩
            · by_cases hsw : t_s < cfg.env.wakeTime sendid
              · rw [sentAt_of_not_mem_byz_of_lt _ _ hsB hsw] at hsent; cases hsent
              · rw [sentAt_of_not_mem_byz_of_le _ _ hsB (not_lt.mp hsw), mengerFRR_send_eq] at hsent
                have hmsg := Option.some.inj hsent
                rw [← hmsg] at hc₀
                have hne' : o ≠ sendid := hne.symm
                simp only [hne', ↓reduceIte] at hc₀
                obtain ⟨-, b, hbB, hbc⟩ := ih t_s (by omega) (by omega) sendid hsB c₀ hc₀
                exact ⟨b, hbB, List.mem_append_left _ hbc⟩

/-- Corollary of authenticity: if a correct `q ∉ cfg.byz` verifies a correct origin `o ∉ cfg.byz`
at tick `k` (with `#cfg.byz ≤ f`), then `o` already has `echoed = true` at tick `k`. -/
private theorem mengerFRR_echoed_of_verified (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    (hbyz : #cfg.byz ≤ f) {k : ℕ} {q o : P} (hqB : q ∉ cfg.byz) (hoB : o ∉ cfg.byz)
    (hver : IsVerifiedOrigin f q (runState (mengerFRR f) cfg k q).echoed o
      ((runState (mengerFRR f) cfg k q).echoChains o)) :
    (runState (mengerFRR f) cfg k o).echoed = true := by
  by_contra hnot
  have hnoEcho : ∀ s ≤ k, (runState (mengerFRR f) cfg s o).echoed = false := by
    intro s hs
    exact Bool.eq_false_iff.mpr fun h ↦ hnot (mengerFRR_echoed_mono f cfg o hs h)
  have hauth := mengerFRR_origin_authentic f cfg hoB (T := k + 1)
    (fun s hs ↦ hnoEcho s (by omega)) k (Nat.le_succ k) q hqB
  rcases hver with ⟨rfl, hqe⟩ | hnil | hdisj
  · exact hnot hqe
  · exact (hauth [] hnil).1 rfl
  · exact not_hasDisjointChains_of_forall_hits (by omega)
      (fun c hc ↦ (hauth c hc).2) hdisj

/-- **Unforgeability for `mengerFRR`**: holds unconditionally for every run with `#cfg.byz ≤ f`. -/
theorem mengerFRR_unforgeability (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    (hbyz : #cfg.byz ≤ f) :
    SatisfiesUnforgeability (mengerFRR f) cfg := by
  rw [satisfiesUnforgeability_iff]
  rintro ⟨p, hpB, hp_fired⟩
  obtain ⟨t, hfired⟩ := (fired_iff _ _ _).mp hp_fired
  by_contra hnoStart
  push Not at hnoStart
  -- By strong induction on `k`, NO correct process ever sets `echoed = true` or `fired = true`.
  have hinv : ∀ k : ℕ, ∀ q, q ∉ cfg.byz →
      (runState (mengerFRR f) cfg k q).echoed = false ∧
      (runState (mengerFRR f) cfg k q).fired = false := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hqB
      cases k with
      | zero =>
        rw [runState_zero, mengerFRR_init_echoed, mengerFRR_init_fired]
        exact ⟨rfl, rfl⟩
      | succ k =>
        rw [runState_succ]
        split_ifs with hw
        · rw [mengerFRR_init_echoed, mengerFRR_init_fired]
          exact ⟨rfl, rfl⟩
        · have hprev_e : (runState (mengerFRR f) cfg k q).echoed = false :=
            (ih k (Nat.lt_succ_self k) q hqB).1
          have hprev_f : (runState (mengerFRR f) cfg k q).fired = false :=
            (ih k (Nat.lt_succ_self k) q hqB).2
          -- Any origin `o` verified at `q` in `C' = echoChains k ∪ recv k` MUST lie in `cfg.byz`!
          have hstep_only_byz : ∀ o,
              IsVerifiedOrigin f q false o
                ((runState (mengerFRR f) cfg k q).echoChains o ∪
                  mengerRecv q (deliveredAt (mengerFRR f) cfg k q) o) →
              o ∈ cfg.byz := by
            intro o hver
            by_contra hoB
            have hauth : ∀ c ∈ (runState (mengerFRR f) cfg (k + 1) q).echoChains o,
                c ≠ [] ∧ ∃ b ∈ cfg.byz, b ∈ c :=
              mengerFRR_origin_authentic f cfg hoB (T := k + 1)
                (fun s hs ↦ (ih s hs o hoB).1) (k + 1) (le_refl _) q hqB
            have hCeq : (runState (mengerFRR f) cfg (k + 1) q).echoChains o =
                (runState (mengerFRR f) cfg k q).echoChains o ∪
                  mengerRecv q (deliveredAt (mengerFRR f) cfg k q) o := by
              rw [runState_succ]; simp only [hw, ↓reduceIte, mengerFRR_step_chains]
            rw [← hCeq] at hver
            rcases hver with ⟨_, hbad⟩ | hnil | hdisj
            · cases hbad
            · exact (hauth [] hnil).1 rfl
            · exact not_hasDisjointChains_of_forall_hits (by omega)
                (fun c hc ↦ (hauth c hc).2) hdisj
          have hnoVer : ∀ m, f < m →
              ¬ HasVerifiedOrigins f m q false
                (fun o ↦ (runState (mengerFRR f) cfg k q).echoChains o ∪
                  mengerRecv q (deliveredAt (mengerFRR f) cfg k q) o) := by
            classical
            rintro m hm ⟨orig, hinj, hver⟩
            have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin m)), orig i ∈ cfg.byz := fun i _ ↦
              hstep_only_byz (orig i) (hver i)
            have hle := Finset.card_le_card_of_injOn orig hmaps (fun a _ b _ h ↦ hinj h)
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            omega
          have hnoWit : cfg.env.witnessStartAt k q ≠ true := by
            intro hwit
            obtain ⟨t₁, htim⟩ := (CommEnv.witnessStartAt_eq_true_iff _ _ _).mp hwit
            exact hnoStart q hqB ((EventSchedule.mem_participating_iff _ _).mpr ⟨t₁, k, htim⟩)
          have hnotE : ((mengerFRR f).step q (runState (mengerFRR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (mengerFRR f) cfg k q)).echoed ≠ true := by
            intro he
            rcases (mengerFRR_step_echoed_iff f q _ _ _).mp he with h1 | h2 | h3
            · rw [hprev_e] at h1; cases h1
            · exact hnoWit h2
            · rw [hprev_e] at h3; exact hnoVer (f + 1) (by omega) h3
          have hEfalse : ((mengerFRR f).step q (runState (mengerFRR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (mengerFRR f) cfg k q)).echoed = false :=
            Bool.eq_false_iff.mpr hnotE
          have hnotF : ((mengerFRR f).step q (runState (mengerFRR f) cfg k q)
              (cfg.env.witnessStartAt k q) (deliveredAt (mengerFRR f) cfg k q)).fired ≠ true := by
            intro hf
            rcases (mengerFRR_step_fired_iff f q _ _ _).mp hf with h1 | h2
            · rw [hprev_f] at h1; cases h1
            · rw [hEfalse] at h2; exact hnoVer (2 * f + 1) (by omega) h2
          exact ⟨hEfalse, Bool.eq_false_iff.mpr hnotF⟩
  have hfalse := (hinv t p hpB).2
  rw [firedAt_iff, mengerFRR_hasFired_eq, hfalse] at hfired
  cases hfired

/-! ### Menger-routed per-origin liveness over `G^ω` -/

/-- Along any duplicate-free all-correct path `p = [o, x₁, …, x_m, v]` (`2 ≤ p.length`) whose
origin `o = p[0]` already has `echoed = true` at tick `t₀ ≤ ts 0`:
- if `p.length = 2` (direct edge `[o, v]`), then `[] ∈ echoChains o` at `v` after delivery;
- if `p.length ≥ 3`, then a nonempty chain `c ∈ echoChains o` consisting solely of internal
  vertices `p[1..p.length-2]` arrives at `v` after delivery. -/
private theorem mengerFRR_chain_of_causal_path (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    (hawake : cfg.env.IsAwakeBeforeComm) {p : List P} (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hcorr : ∀ x ∈ p, x ∉ cfg.byz)
    {t₀ : ℕ} (hecho0 : (runState (mengerFRR f) cfg t₀ (p[0]'(by omega))).echoed = true)
    {ts : Fin (p.length - 1) → ℕ} (hts0 : t₀ ≤ ts ⟨0, by omega⟩)
    (hmem : ∀ i : Fin (p.length - 1),
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega), ts i) ∈ cfg.env.messages.domain)
    (hstep : ∀ (i : Fin (p.length - 1)) (hi : i.1 + 1 < p.length - 1),
      cfg.env.messages.schedule.deliver (p[i.1]'(by omega)) (p[i.1 + 1]'(by omega)) (ts i) <
        (ts ⟨i.1 + 1, hi⟩ : WithTop ℕ))
    (hfin : cfg.env.messages.schedule.deliver (p[p.length - 2]'(by omega))
      (p[p.length - 1]'(by omega)) (ts ⟨p.length - 2, by omega⟩) < ⊤) :
    ∃ T : ℕ,
      (p.length = 2 ∧
        [] ∈ (runState (mengerFRR f) cfg T (p[p.length - 1]'(by omega))).echoChains
          (p[0]'(by omega))) ∨
      (∃ c ∈ (runState (mengerFRR f) cfg T (p[p.length - 1]'(by omega))).echoChains
          (p[0]'(by omega)),
        c ≠ [] ∧ ∀ x ∈ c, x ∈ p ∧ x ≠ p[0]'(by omega) ∧ x ≠ p[p.length - 1]'(by omega)) := by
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
  set o : P := p[0]'(by omega)
  have hind : ∀ (k : ℕ) (hk : k < p.length - 1),
      (k = 0 ∧
        [] ∈ (runState (mengerFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).echoChains o) ∨
      (∃ c ∈ (runState (mengerFRR f) cfg (deliv ⟨k, hk⟩ + 1) (p[k + 1]'(by omega))).echoChains o,
        c ≠ [] ∧ ∀ x ∈ c, ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ k), x = p[j]'(by omega)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_e : (runState (mengerFRR f) cfg (ts ⟨0, hk⟩) o).echoed = true :=
        mengerFRR_echoed_mono f cfg o hts0 hecho0
      have h0_corr : o ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have h0_wake : cfg.env.wakeTime o ≤ ts ⟨0, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨0, hk⟩) |>.1
      have hsent0 : sentAt (mengerFRR f) cfg (ts ⟨0, hk⟩) o (p[1]'(by omega)) =
          some (fun o' ↦
            have := Classical.propDecidable (o' = o)
            if o' = o then
              (if (runState (mengerFRR f) cfg (ts ⟨0, hk⟩) o).echoed = true then {[]} else ∅)
            else (runState (mengerFRR f) cfg (ts ⟨0, hk⟩) o).echoChains o') := by
        rw [sentAt_of_not_mem_byz_of_le _ _ h0_corr h0_wake, mengerFRR_send_eq]
      have hdel0 := mem_deliveredAt_of_sentAt (hmem ⟨0, hk⟩) (hdeliv ⟨0, hk⟩) hsent0
      have h1_wake : ¬ (deliv ⟨0, hk⟩ < cfg.env.wakeTime (p[1]'(by omega))) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨0, hk⟩) |>.2 _ (hdeliv ⟨0, hk⟩))
      refine Or.inl ⟨rfl, ?_⟩
      rw [runState_succ]
      simp only [h1_wake, ↓reduceIte, mengerFRR_step_chains]
      refine Or.inr ⟨o, _, [], hdel0, ?_, List.not_mem_nil, List.not_mem_nil, List.not_mem_nil,
        Or.inl ⟨rfl, rfl, rfl⟩⟩
      simp only [↓reduceIte, h0_e, Set.mem_singleton_iff]
    | succ k ih =>
      intro hk
      have hk' : k < p.length - 1 := by omega
      have hprev := ih hk'
      have hlt_ts : deliv ⟨k, hk'⟩ < ts ⟨k + 1, hk⟩ := by
        have h1 := hstep ⟨k, hk'⟩ hk
        rw [hdeliv ⟨k, hk'⟩] at h1
        exact WithTop.coe_lt_coe.mp h1
      have hle_ts : deliv ⟨k, hk'⟩ + 1 ≤ ts ⟨k + 1, hk⟩ := by omega
      set pk1 : P := p[k + 1]'(by omega)
      set pk2 : P := p[k + 2]'(by omega)
      have hk_corr : pk1 ∉ cfg.byz := hcorr _ (List.getElem_mem _)
      have hk_wake : cfg.env.wakeTime pk1 ≤ ts ⟨k + 1, hk⟩ :=
        ((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _ (hmem ⟨k + 1, hk⟩) |>.1
      have hnext_wake : ¬ (deliv ⟨k + 1, hk⟩ < cfg.env.wakeTime pk2) :=
        not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).2 _ _ _
          (hmem ⟨k + 1, hk⟩) |>.2 _ (hdeliv ⟨k + 1, hk⟩))
      have hk1_ne_o : pk1 ≠ o := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      have hsent : sentAt (mengerFRR f) cfg (ts ⟨k + 1, hk⟩) pk1 pk2 =
          some (fun o' ↦
            have := Classical.propDecidable (o' = pk1)
            if o' = pk1 then
              (if (runState (mengerFRR f) cfg (ts ⟨k + 1, hk⟩) pk1).echoed = true
                then {[]} else ∅)
            else (runState (mengerFRR f) cfg (ts ⟨k + 1, hk⟩) pk1).echoChains o') := by
        rw [sentAt_of_not_mem_byz_of_le _ _ hk_corr hk_wake, mengerFRR_send_eq]
      have hdel := mem_deliveredAt_of_sentAt (hmem ⟨k + 1, hk⟩) (hdeliv ⟨k + 1, hk⟩) hsent
      rcases hprev with ⟨hk0, hnil⟩ | ⟨c, hc_mem, _hcne, hc_sub⟩
      · have hnil_ts := mengerFRR_chains_mono f cfg pk1 o hle_ts hnil
        refine Or.inr ⟨[pk1], ?_, List.cons_ne_nil _ _, fun x hx ↦ ?_⟩
        · rw [runState_succ]
          simp only [hnext_wake, ↓reduceIte, mengerFRR_step_chains]
          refine Or.inr ⟨pk1, _, [], hdel, ?_, List.not_mem_nil, List.not_mem_nil,
            List.not_mem_nil, Or.inr ⟨hk1_ne_o, rfl⟩⟩
          have hne' : o ≠ pk1 := hk1_ne_o.symm
          simp only [hne', ↓reduceIte]
          exact hnil_ts
        · simp only [List.mem_singleton] at hx
          exact ⟨k + 1, by omega, le_refl _, hx⟩
      · have hc_ts := mengerFRR_chains_mono f cfg pk1 o hle_ts hc_mem
        have hnot_k1 : pk1 ∉ c := by
          intro hmc
          obtain ⟨j, _hj1, hjle, hjeq⟩ := hc_sub _ hmc
          have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
        have hnot_k2 : pk2 ∉ c := by
          intro hmc
          obtain ⟨j, _hj1, hjle, hjeq⟩ := hc_sub _ hmc
          have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
        have hnot_o : o ∉ c := by
          intro hmc
          obtain ⟨j, hj1, _hjle, hjeq⟩ := hc_sub _ hmc
          have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
        refine Or.inr ⟨c ++ [pk1], ?_,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), fun x hx ↦ ?_⟩
        · rw [runState_succ]
          simp only [hnext_wake, ↓reduceIte, mengerFRR_step_chains]
          refine Or.inr ⟨pk1, _, c, hdel, ?_, hnot_k2, hnot_k1, hnot_o,
            Or.inr ⟨hk1_ne_o, rfl⟩⟩
          have hne' : o ≠ pk1 := hk1_ne_o.symm
          simp only [hne', ↓reduceIte]
          exact hc_ts
        · rcases List.mem_append.mp hx with hxc | hxs
          · obtain ⟨j, hj1, hjle, hjeq⟩ := hc_sub x hxc
            exact ⟨j, hj1, by omega, hjeq⟩
          · simp only [List.mem_singleton] at hxs
            exact ⟨k + 1, by omega, le_refl _, hxs⟩
  have hlast := hind (p.length - 2) (by omega)
  have hpeq : p[p.length - 2 + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
  rw [hpeq] at hlast
  refine ⟨deliv ⟨p.length - 2, by omega⟩ + 1, ?_⟩
  rcases hlast with ⟨h0, hnil⟩ | ⟨c, hc_mem, hc_ne, hc_sub⟩
  · exact Or.inl ⟨by omega, hnil⟩
  · refine Or.inr ⟨c, hc_mem, hc_ne, fun x hx ↦ ?_⟩
    obtain ⟨j, hj1, hjle, rfl⟩ := hc_sub x hx
    refine ⟨List.getElem_mem _, fun heq0 ↦ ?_, fun heql ↦ ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp heq0; omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp heql; omega

/-- **Menger-routed point-to-point echo verification**: if `G` is `(2f + 1)`-strongly
vertex-connected, `cfg.env.messages` is Zeno-free and admits `G^ω`, processes wake before
communication, `#cfg.byz ≤ f`, and correct `o ∉ cfg.byz` has `echoed = true` at tick `t₀`,
then every correct `v ∉ cfg.byz` eventually verifies origin `o`! -/
private theorem mengerFRR_eventually_verifies [Finite P] {f : ℕ}
    {cfg : RunConfig P (MengerFRRMsg P)}
    (hawake : cfg.env.IsAwakeBeforeComm)
    (hbyz : #cfg.byz ≤ f) {G : Digraph P}
    (hconn : IsStronglyVertexConnected G (2 * f + 1))
    (hdyn : IsDynamicNetworkAbstraction cfg.env.messages (fun _ ↦ G))
    {o v : P} (hoB : o ∉ cfg.byz) (hvB : v ∉ cfg.byz)
    {t₀ : ℕ} (hecho : (runState (mengerFRR f) cfg t₀ o).echoed = true) :
    ∃ T : ℕ, IsVerifiedOrigin f v (runState (mengerFRR f) cfg T v).echoed o
      ((runState (mengerFRR f) cfg T v).echoChains o) := by
  classical
  have := Fintype.ofFinite P
  by_cases hov : o = v
  · subst hov
    exact ⟨t₀, Or.inl ⟨rfl, hecho⟩⟩
  · have hnt : Nontrivial P := ⟨⟨o, v, hov⟩⟩
    obtain ⟨Q, -, hQdip, hQdisj⟩ :=
      (isStronglyVertexConnected_iff_forall_exists_internallyDisjoint G (2 * f + 1)).mp hconn hov
    -- Filter to `f + 1` Byzantine-free paths among the `2f + 1` internally disjoint paths `o → v`.
    let bad : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∃ x ∈ Q i, x ∈ cfg.byz
    let good : Finset (Fin (2 * f + 1)) := Finset.univ.filter fun i ↦ ∀ x ∈ Q i, x ∉ cfg.byz
    have hbad_le : #bad ≤ #cfg.byz := by
      have hex : ∀ i ∈ bad, ∃ b ∈ cfg.byz, b ∈ Q i := fun i hi ↦ by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨x, hxQ, hxB⟩ := hi; exact ⟨x, hxB, hxQ⟩
      let pick : Fin (2 * f + 1) → P := fun i ↦ if hi : i ∈ bad then (hex i hi).choose else v
      have hmaps : ∀ i ∈ bad, pick i ∈ cfg.byz := fun i hi ↦ by
        simp only [pick, hi, ↓reduceDIte]; exact (hex i hi).choose_spec.1
      have hinj : Set.InjOn pick ↑bad := by
        intro i hi j hj heq
        by_contra hne
        have hi' : i ∈ bad := hi
        have hj' : j ∈ bad := hj
        have h1 : pick i ∈ Q i := by
          simp only [pick, hi', ↓reduceDIte]; exact (hex i hi').choose_spec.2
        have h2 : pick i ∈ Q j := heq ▸ by
          simp only [pick, hj', ↓reduceDIte]; exact (hex j hj').choose_spec.2
        rcases hQdisj hne (pick i) h1 h2 with hpo | hpv
        · exact hoB (hpo ▸ hmaps i hi')
        · exact hvB (hpv ▸ hmaps i hi')
      exact Finset.card_le_card_of_injOn pick hmaps hinj
    have hpart : #bad + #good = 2 * f + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * f + 1)))) (p := fun i ↦ ∃ x ∈ Q i, x ∈ cfg.byz)
      have hgeq : good = Finset.univ.filter fun i ↦ ¬ ∃ x ∈ Q i, x ∈ cfg.byz := by
        ext i; simp [good]
      rw [← hgeq] at h1
      simpa [bad] using h1
    have hgood_ge : f + 1 ≤ #good := by omega
    obtain ⟨Gset, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hgood_ge
    let e : Fin (f + 1) ≃ Gset := (Fintype.equivOfCardEq (by simp [hGcard])).symm
    -- Shift `G^ω` strictly past `t₀`: `G` is a static network abstraction of `messages.after t₀`!
    have hshift : IsDynamicNetworkAbstraction (cfg.env.messages.after t₀) (fun _ ↦ G) :=
      isDynamicNetworkAbstraction_shift_after hdyn
        (fun _ u ↦ hconn.exists_inNeighbor (by omega) u) t₀
    have hG_after : IsStaticNetworkAbstraction (cfg.env.messages.after t₀) G :=
      hshift.isStaticNetworkAbstraction 0
    -- For each `j : Fin (f + 1)`, realize `Q (e j)` after `t₀` and propagate along it!
    have hpath_res : ∀ j : Fin (f + 1),
        ∃ T : ℕ,
          [] ∈ (runState (mengerFRR f) cfg T v).echoChains o ∨
          (∃ c ∈ (runState (mengerFRR f) cfg T v).echoChains o,
            c ≠ [] ∧ ∀ x ∈ c, x ∈ Q (e j).1 ∧ x ≠ o ∧ x ≠ v) := by
      intro j
      have hdip := hQdip (e j).1
      have hcorr : ∀ x ∈ Q (e j).1, x ∉ cfg.byz := by
        have hg := hGsub (e j).2
        simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact hg
      have hlen : 2 ≤ (Q (e j).1).length := by
        rcases hQj : Q (e j).1 with _ | ⟨a, rest⟩
        · have hh := hdip.2.1; rw [hQj] at hh; cases hh
        rcases rest with _ | ⟨b, bs⟩
        · have h1 : a = o := Option.some.inj (by simpa [hQj] using hdip.2.1)
          have h2 : a = v := Option.some.inj (by simpa [hQj] using hdip.2.2.1)
          exact absurd (h1.symm.trans h2) hov
        · simp
      have hqne : Q (e j).1 ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hfirst : (Q (e j).1)[0]'(by omega) = o := by
        have h1 := List.head?_eq_some_head hqne
        rw [hdip.2.1] at h1; rw [← List.head_eq_getElem_zero hqne]
        exact (Option.some.inj h1).symm
      have hlast : (Q (e j).1)[(Q (e j).1).length - 1]'(by omega) = v := by
        have h1 := List.getLast?_eq_some_getLast hqne
        rw [hdip.2.2.1] at h1; rw [← List.getLast_eq_getElem hqne]
        exact (Option.some.inj h1).symm
      obtain ⟨ts, hmem', hstep', hfin'⟩ := (hasCausalChain_iff _ _).mp
        (((isStaticNetworkAbstraction_iff _ _).mp hG_after) o v (Q (e j).1) hdip)
      simp only [DiscreteFragment.after_schedule] at hstep' hfin'
      have hts0 : t₀ ≤ ts ⟨0, by omega⟩ := by
        have h0 := ((DiscreteFragment.mem_after_domain_iff _ _ _).mp (hmem' ⟨0, by omega⟩)).2
        dsimp only at h0; omega
      have hmem : ∀ i : Fin ((Q (e j).1).length - 1),
          ((Q (e j).1)[i.1]'(by omega), (Q (e j).1)[i.1 + 1]'(by omega), ts i) ∈
            cfg.env.messages.domain := fun i ↦
        ((DiscreteFragment.mem_after_domain_iff _ _ _).mp (hmem' i)).1
      obtain ⟨T, hres⟩ := mengerFRR_chain_of_causal_path f cfg hawake hdip.1 hlen hcorr
        (hfirst.symm ▸ hecho) hts0 hmem hstep' (hfin' (by omega))
      rw [hfirst, hlast] at hres
      refine ⟨T, ?_⟩
      rcases hres with ⟨-, hnil⟩ | hchain
      · exact Or.inl hnil
      · exact Or.inr hchain
    choose Tj hTj using hpath_res
    set Tmax : ℕ := Finset.univ.sup Tj
    refine ⟨Tmax, ?_⟩
    by_cases hnil : ∃ j, [] ∈ (runState (mengerFRR f) cfg (Tj j) v).echoChains o
    · obtain ⟨j, hnj⟩ := hnil
      exact Or.inr (Or.inl (mengerFRR_chains_mono f cfg v o
        (Finset.le_sup (Finset.mem_univ j)) hnj))
    · push Not at hnil
      have hc_ex : ∀ j, ∃ c ∈ (runState (mengerFRR f) cfg Tmax v).echoChains o,
          c ≠ [] ∧ ∀ x ∈ c, x ∈ Q (e j).1 ∧ x ≠ o ∧ x ≠ v := by
        intro j
        obtain ⟨c, hc_mem, hc_ne, hc_sub⟩ := (hTj j).resolve_left (hnil j)
        exact ⟨c, mengerFRR_chains_mono f cfg v o (Finset.le_sup (Finset.mem_univ j)) hc_mem,
          hc_ne, hc_sub⟩
      choose c hc_mem hc_ne hc_sub using hc_ex
      refine Or.inr (Or.inr ?_)
      rw [hasDisjointChains_iff]
      refine ⟨c, fun j ↦ ⟨hc_mem j, hc_ne j⟩, fun j₁ j₂ hjne x hx₁ hx₂ ↦ ?_⟩
      have h1 := hc_sub j₁ x hx₁
      have h2 := hc_sub j₂ x hx₂
      have hene : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hjne (e.injective (Subtype.ext h))
      rcases hQdisj hene x h1.1 h2.1 with rfl | rfl
      · exact h1.2.1 rfl
      · exact h1.2.2 rfl

/-- **Echo amplification to full firing**: once at least `f + 1` distinct correct processes have
`echoed = true`, if `3f + 1 ≤ n` and `cfg.env.messages` admits `G^ω` for a `(2f + 1)`-strongly
vertex-connected `G`, then every correct process eventually executes `FIRE` under `mengerFRR`. -/
private theorem mengerFRR_all_fire_of_echoed [Fintype P] {f : ℕ}
    {cfg : RunConfig P (MengerFRRMsg P)}
    (hcardP : 3 * f + 1 ≤ Fintype.card P)
    (hawake : cfg.env.IsAwakeBeforeComm)
    (hbyz : #cfg.byz ≤ f) {G : Digraph P}
    (hconn : IsStronglyVertexConnected G (2 * f + 1))
    (hdyn : IsDynamicNetworkAbstraction cfg.env.messages (fun _ ↦ G))
    {E₀ : Finset P} (hE₀_card : f + 1 ≤ #E₀) (hE₀_corr : ∀ o ∈ E₀, o ∉ cfg.byz)
    (hE₀_echo : ∀ o ∈ E₀, ∃ t : ℕ, (runState (mengerFRR f) cfg t o).echoed = true) :
    ∀ v, v ∉ cfg.byz → fired (mengerFRR f) cfg v := by
  classical
  -- Stage 1: Every correct process `u ∉ cfg.byz` eventually sets `echoed = true`!
  have hall_echo : ∀ u, u ∉ cfg.byz → ∃ T : ℕ, (runState (mengerFRR f) cfg T u).echoed = true := by
    intro u huB
    obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hE₀_card
    let e : Fin (f + 1) ≃ E₁ := (Fintype.equivOfCardEq (by simp [hE₁card])).symm
    have hver_ex : ∀ i : Fin (f + 1),
        ∃ T : ℕ, IsVerifiedOrigin f u (runState (mengerFRR f) cfg T u).echoed (e i).1
          ((runState (mengerFRR f) cfg T u).echoChains (e i).1) := by
      intro i
      obtain ⟨t₀, ht₀⟩ := hE₀_echo (e i).1 (hE₁sub (e i).2)
      exact mengerFRR_eventually_verifies hawake hbyz hconn hdyn
        (hE₀_corr (e i).1 (hE₁sub (e i).2)) huB ht₀
    choose Ti hTi using hver_ex
    set Tmax : ℕ := max (cfg.env.wakeTime u) (Finset.univ.sup Ti)
    refine ⟨Tmax + 1, ?_⟩
    rw [runState_succ]
    have hnw : ¬ (Tmax < cfg.env.wakeTime u) := not_lt.mpr (le_max_left _ _)
    simp only [hnw, ↓reduceIte]
    refine (mengerFRR_step_echoed_iff f u _ _ _).mpr (Or.inr (Or.inr ?_))
    refine ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h), fun i ↦ ?_⟩
    have hle : Ti i ≤ Tmax := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
    exact (hTi i).mono (mengerFRR_echoed_mono f cfg u hle)
      ((mengerFRR_chains_mono f cfg u (e i).1 hle).trans Set.subset_union_left)
  -- Stage 2: All `n - #cfg.byz ≥ 2f + 1` correct processes have echoed, so every correct `v` fires!
  have hcorr_card : 2 * f + 1 ≤ #(Finset.univ \ cfg.byz) := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cfg.byz)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcorr_card
  let ec : Fin (2 * f + 1) ≃ C := (Fintype.equivOfCardEq (by simp [hCcard])).symm
  intro v hvB
  have hver_ex : ∀ i : Fin (2 * f + 1),
      ∃ T : ℕ, IsVerifiedOrigin f v (runState (mengerFRR f) cfg T v).echoed (ec i).1
        ((runState (mengerFRR f) cfg T v).echoChains (ec i).1) := by
    intro i
    have hciB : (ec i).1 ∉ cfg.byz := (Finset.mem_sdiff.mp (hCsub (ec i).2)).2
    obtain ⟨t₀, ht₀⟩ := hall_echo (ec i).1 hciB
    exact mengerFRR_eventually_verifies hawake hbyz hconn hdyn hciB hvB ht₀
  choose Ti hTi using hver_ex
  set Tmax : ℕ := max (cfg.env.wakeTime v) (Finset.univ.sup Ti)
  refine (fired_iff _ _ _).mpr ⟨Tmax + 1, (firedAt_iff _ _ _ _).mpr ?_⟩
  rw [mengerFRR_hasFired_eq, runState_succ]
  have hnw : ¬ (Tmax < cfg.env.wakeTime v) := not_lt.mpr (le_max_left _ _)
  simp only [hnw, ↓reduceIte]
  refine (mengerFRR_step_fired_iff f v _ _ _).mpr (Or.inr ?_)
  refine ⟨fun i ↦ (ec i).1, fun i j h ↦ ec.injective (Subtype.ext h), fun i ↦ ?_⟩
  have hle : Ti i ≤ Tmax := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hstep_echo : (runState (mengerFRR f) cfg Tmax v).echoed = true →
      ((mengerFRR f).step v (runState (mengerFRR f) cfg Tmax v)
        (cfg.env.witnessStartAt Tmax v) (deliveredAt (mengerFRR f) cfg Tmax v)).echoed = true :=
    fun h ↦ (mengerFRR_step_echoed_iff f v _ _ _).mpr (Or.inl h)
  exact (hTi i).mono (fun h ↦ hstep_echo (mengerFRR_echoed_mono f cfg v hle h))
    ((mengerFRR_chains_mono f cfg v (ec i).1 hle).trans Set.subset_union_left)

/-- **Correctness for `mengerFRR`**: holds whenever `3f + 1 ≤ n` and `cfg.env.messages` admits
`G^ω` for a `(2f + 1)`-strongly vertex-connected digraph `G`. -/
theorem mengerFRR_correctness [Fintype P] (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    (hcardP : 3 * f + 1 ≤ Fintype.card P)
    (hawake : cfg.env.IsAwakeBeforeComm)
    (hbyz : #cfg.byz ≤ f) {G : Digraph P}
    (hconn : IsStronglyVertexConnected G (2 * f + 1))
    (hdyn : IsDynamicNetworkAbstraction cfg.env.messages (fun _ ↦ G)) :
    SatisfiesCorrectness (mengerFRR f) cfg f := by
  classical
  rw [satisfiesCorrectness_iff]
  intro hcard
  let S : Finset P := Finset.univ.filter fun p ↦ p ∈ cfg.env.startSched.participating
  have hS : (S : Set P) = cfg.env.startSched.participating := by ext p; simp [S]
  have hScard : 2 * f + 1 ≤ #S := by rw [← hS, Set.ncard_coe_finset] at hcard; exact hcard
  let E₀ : Finset P := S \ cfg.byz
  have hE₀_card : f + 1 ≤ #E₀ := by
    have h1 := Finset.card_sdiff_add_card_inter S cfg.byz
    have h2 : #(S ∩ cfg.byz) ≤ #cfg.byz := Finset.card_le_card Finset.inter_subset_right
    dsimp only [E₀]
    omega
  have hE₀_echo : ∀ o ∈ E₀, ∃ t : ℕ, (runState (mengerFRR f) cfg t o).echoed = true := by
    intro o ho
    have hoS : o ∈ cfg.env.startSched.participating := hS ▸ (Finset.mem_sdiff.mp ho).1
    obtain ⟨t_i, t_f, htim⟩ := (EventSchedule.mem_participating_iff _ _).mp hoS
    refine ⟨t_f + 1, ?_⟩
    rw [runState_succ]
    have hnw : ¬ (t_f < cfg.env.wakeTime o) :=
      not_lt.mpr (((CommEnv.isAwakeBeforeComm_iff _).mp hawake).1 o t_i t_f htim)
    simp only [hnw, ↓reduceIte]
    have hwit : cfg.env.witnessStartAt t_f o = true :=
      (CommEnv.witnessStartAt_eq_true_iff _ _ _).mpr ⟨t_i, htim⟩
    exact (mengerFRR_step_echoed_iff f o _ _ _).mpr (Or.inr (Or.inl hwit))
  exact mengerFRR_all_fire_of_echoed hcardP hawake hbyz hconn hdyn hE₀_card
    (fun o ho ↦ (Finset.mem_sdiff.mp ho).2) hE₀_echo

/-- **Relay for `mengerFRR`**: holds whenever `3f + 1 ≤ n` and `cfg.env.messages` admits
`G^ω` for a `(2f + 1)`-strongly vertex-connected digraph `G`. -/
theorem mengerFRR_relay [Fintype P] (f : ℕ) (cfg : RunConfig P (MengerFRRMsg P))
    (hcardP : 3 * f + 1 ≤ Fintype.card P)
    (hawake : cfg.env.IsAwakeBeforeComm)
    (hbyz : #cfg.byz ≤ f) {G : Digraph P}
    (hconn : IsStronglyVertexConnected G (2 * f + 1))
    (hdyn : IsDynamicNetworkAbstraction cfg.env.messages (fun _ ↦ G)) :
    SatisfiesRelay (mengerFRR f) cfg := by
  classical
  rw [satisfiesRelay_iff]
  rintro ⟨p_init, hpB, hp_fired⟩
  obtain ⟨t_init, ht_init⟩ := (fired_iff _ _ _).mp hp_fired
  -- Take the minimum tick `t₀` at which `p_init` has `fired = true` (cannot be 0).
  have hex : ∃ t : ℕ, (runState (mengerFRR f) cfg t p_init).fired = true :=
    ⟨t_init, (firedAt_iff _ _ _ _).mp ht_init⟩
  set t₀ : ℕ := Nat.find hex
  have ht₀_f : (runState (mengerFRR f) cfg t₀ p_init).fired = true := Nat.find_spec hex
  cases ht₀_eq : t₀ with
  | zero =>
    rw [ht₀_eq, runState_zero, mengerFRR_init_fired] at ht₀_f
    cases ht₀_f
  | succ t' =>
    have hprev_nf : (runState (mengerFRR f) cfg t' p_init).fired ≠ true := fun h ↦
      Nat.find_min hex (by omega) h
    rw [ht₀_eq, runState_succ] at ht₀_f
    have hnw : ¬ (t' < cfg.env.wakeTime p_init) := by
      intro hlt; simp only [hlt, ↓reduceIte, mengerFRR_init_fired] at ht₀_f; cases ht₀_f
    simp only [hnw, ↓reduceIte] at ht₀_f
    have hstep_ver := ((mengerFRR_step_fired_iff f p_init _ _ _).mp ht₀_f).resolve_left hprev_nf
    obtain ⟨orig, hinj, hver⟩ := hstep_ver
    -- Re-express `step` echo/chains as `runState (t' + 1)`.
    have hver' : ∀ i, IsVerifiedOrigin f p_init
        (runState (mengerFRR f) cfg (t' + 1) p_init).echoed (orig i)
        ((runState (mengerFRR f) cfg (t' + 1) p_init).echoChains (orig i)) := by
      intro i
      have h1 : (runState (mengerFRR f) cfg (t' + 1) p_init).echoed =
          ((mengerFRR f).step p_init (runState (mengerFRR f) cfg t' p_init)
            (cfg.env.witnessStartAt t' p_init)
            (deliveredAt (mengerFRR f) cfg t' p_init)).echoed := by
        rw [runState_succ]; simp only [hnw, ↓reduceIte]
      have h2 : (runState (mengerFRR f) cfg (t' + 1) p_init).echoChains (orig i) =
          (runState (mengerFRR f) cfg t' p_init).echoChains (orig i) ∪
            mengerRecv p_init (deliveredAt (mengerFRR f) cfg t' p_init) (orig i) := by
        rw [runState_succ]; simp only [hnw, ↓reduceIte, mengerFRR_step_chains]
      rw [h1, h2]
      exact hver i
    let Eall : Finset P := Finset.univ.image orig
    have hEall_card : #Eall = 2 * f + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let E₀ : Finset P := Eall \ cfg.byz
    have hE₀_card : f + 1 ≤ #E₀ := by
      have h1 := Finset.card_sdiff_add_card_inter Eall cfg.byz
      have h2 : #(Eall ∩ cfg.byz) ≤ #cfg.byz := Finset.card_le_card Finset.inter_subset_right
      dsimp only [E₀]
      omega
    have hE₀_echo : ∀ o ∈ E₀, ∃ t : ℕ, (runState (mengerFRR f) cfg t o).echoed = true := by
      intro o ho
      obtain ⟨hoE, hoB⟩ := Finset.mem_sdiff.mp ho
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hoE
      exact ⟨t' + 1, mengerFRR_echoed_of_verified f cfg hbyz hpB hoB (hver' i)⟩
    exact mengerFRR_all_fire_of_echoed hcardP hawake hbyz hconn hdyn hE₀_card
      (fun o ho ↦ (Finset.mem_sdiff.mp ho).2) hE₀_echo

/-- **Full sufficiency theorem for `mengerFRR`**:
On any uniform Byzantine system with `3f + 1 ≤ n` whose admissible environments are awake before
communication and each admit `G^ω` for some `(2f + 1)`-strongly vertex-connected digraph `G`,
`mengerFRR sys.f` solves Firing Rebels with Relay (without needing any co-roots!). -/
theorem mengerFRR_solvesFiringRebelsWithRelay [Fintype P] (sys : UniformByzantineSystem P)
    (hcardP : 3 * sys.f + 1 ≤ Fintype.card P)
    (hawake : ∀ env ∈ sys.envs, env.IsAwakeBeforeComm)
    (hconn : ∀ env ∈ sys.envs,
      ∃ G : Digraph P,
        IsStronglyVertexConnected G (2 * sys.f + 1) ∧
        IsDynamicNetworkAbstraction env.messages (fun _ ↦ G)) :
    SolvesFiringRebelsWithRelay sys (mengerFRR sys.f) := by
  rw [solvesFiringRebelsWithRelay_iff]
  intro cfg hcfg hbyz
  obtain ⟨G, hGc, hGd⟩ := hconn cfg.env hcfg
  exact ⟨mengerFRR_correctness sys.f cfg hcardP (hawake cfg.env hcfg) hbyz hGc hGd,
    mengerFRR_unforgeability sys.f cfg hbyz,
    mengerFRR_relay sys.f cfg hcardP (hawake cfg.env hcfg) hbyz hGc hGd⟩

end MengerFRRProofs

/-! ### Case-2 Refutation of `lem:coroot` and `thm:firingrebelsrelay` (`main.tex:593-607`) -/

section Counterexample8

/-- The 8-process, `f = 2` (`n = 8 = 3f + 2 ≥ 3f + 1`) uniform Byzantine system with periodic
message fragment `periodicFragment counterexampleDigraph8`, **all** possible `START` event
schedules, and `wakeTime = 0`. -/
noncomputable def counterexampleSystem8 : UniformByzantineSystem (Fin 8) where
  f := 2
  envs := {e | e.messages = periodicFragment counterexampleDigraph8 ∧ e.wakeTime = fun _ ↦ 0}

/-- Every environment in `counterexampleSystem8` is awake before communication and Zeno-free. -/
theorem counterexampleSystem8_wf (env : CommEnv (Fin 8)) (henv : env ∈ counterexampleSystem8.envs) :
    env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm := by
  refine ⟨env.messages.isZenoFree_nat, ?_⟩
  rw [CommEnv.isAwakeBeforeComm_iff]
  rcases henv with ⟨-, hw⟩
  simp [hw]

/-- **`mengerFRR 2` solves Firing Rebels with Relay on `counterexampleSystem8`.** -/
theorem mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8 :
    SolvesFiringRebelsWithRelay counterexampleSystem8 (mengerFRR 2) := by
  refine mengerFRR_solvesFiringRebelsWithRelay counterexampleSystem8 (by decide)
    (fun env h ↦ (counterexampleSystem8_wf env h).2)
    (fun env ⟨hm, _⟩ ↦ ⟨counterexampleDigraph8, isStronglyVertexConnected_counterexampleDigraph8,
      hm ▸ isDynamicNetworkAbstraction_periodicFragment counterexampleDigraph8⟩)

/-- **No dynamic network abstraction of `periodicFragment counterexampleDigraph8` contains any
graph having a nonempty `5`-co-root (strict or closed) with respect to `{0, 1}`.** -/
theorem not_exists_coroot_dynAbs_counterexampleDigraph8 :
    ¬ ∃ (Gseq : ℕ → Digraph (Fin 8)),
      IsDynamicNetworkAbstraction (periodicFragment counterexampleDigraph8) Gseq ∧
      (∀ i, ∃ C : Finset (Fin 8), C.Nonempty ∧
        (IsCoRoot (Gseq i) 5 ({0, 1} : Finset (Fin 8)) C ∨
          IsClosedCoRoot (Gseq i) 5 ({0, 1} : Finset (Fin 8)) C)) := by
  rintro ⟨Gseq, hdyn, hco⟩
  have hstatic : IsStaticNetworkAbstraction (periodicFragment counterexampleDigraph8) (Gseq 0) :=
    hdyn.isStaticNetworkAbstraction 0
  have hsub : ∀ u v : Fin 8, u ≠ v → (Gseq 0).Adj u v → counterexampleDigraph8.Adj u v :=
    fun u v huv hadj ↦ adj_of_isStaticNetworkAbstraction_periodicFragment hstatic huv hadj
  obtain ⟨C, hCne, hC⟩ := hco 0
  have ⟨h1, h2⟩ := not_exists_nonempty_coRoot_counterexampleDigraph8 hsub C hCne
  exact hC.elim h1 h2

/-- **Case-2 Refutation of Lemma `lem:coroot` (`main.tex:593-595`, `arXiv:2310.12615`)**:
On `Fin 8` with `f = 2` (`n = 8 ≥ 3f + 1`), there is a uniform Byzantine system
(`counterexampleSystem8`, closed under arbitrary `START` schedules and Byzantine behaviors) and
an admissible run with `2f + 1 = 5` `START` witnesses whose message fragment admits **no** dynamic
network abstraction whose graphs have a `5`-co-root of size `3` (or indeed ANY nonempty strict
or closed `5`-co-root) with respect to `B = {0, 1}` (`#B = 2 = f`), yet `mengerFRR 2` **solves
Firing Rebels with Relay** in `counterexampleSystem8`. -/
theorem not_coroot_impossibility :
    ∃ (sys : UniformByzantineSystem (Fin 8)) (env : CommEnv (Fin 8)) (B : Finset (Fin 8)),
      sys.f = 2 ∧ 2 * sys.f + 1 ≤ Fintype.card (Fin 8) ∧
      env ∈ sys.envs ∧ env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm ∧
      env.startSched.participating.ncard = 2 * sys.f + 1 ∧
      #B = sys.f ∧
      (¬ ∃ Gseq : ℕ → Digraph (Fin 8),
        IsDynamicNetworkAbstraction env.messages Gseq ∧
        ∀ i, IsStronglyVertexConnected (Gseq i) (2 * sys.f + 1) ∧
          ∃ C : Finset (Fin 8), #C = sys.f + 1 ∧
            (IsCoRoot (Gseq i) (2 * sys.f + 1) B C ∨
              IsClosedCoRoot (Gseq i) (2 * sys.f + 1) B C)) ∧
      SolvesFiringRebelsWithRelay sys (mengerFRR sys.f) := by
  let env₀ : CommEnv (Fin 8) :=
    ⟨periodicFragment counterexampleDigraph8,
      EventSchedule.constAt ({0, 1, 2, 3, 4} : Finset (Fin 8)) 0,
      fun _ ↦ 0⟩
  refine ⟨counterexampleSystem8, env₀, {0, 1}, rfl, by decide, ⟨rfl, rfl⟩,
    env₀.messages.isZenoFree_nat, (counterexampleSystem8_wf env₀ ⟨rfl, rfl⟩).2, ?_,
    by decide, ?_, mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8⟩
  · change (EventSchedule.constAt ({0, 1, 2, 3, 4} : Finset (Fin 8)) 0).participating.ncard = 5
    rw [EventSchedule.participating_constAt, Set.ncard_coe_finset]
    decide
  · rintro ⟨Gseq, hdyn, hprops⟩
    exact not_exists_coroot_dynAbs_counterexampleDigraph8 ⟨Gseq, hdyn, fun i ↦ by
      obtain ⟨-, C, hCcard, hC⟩ := hprops i
      exact ⟨C, Finset.card_pos.mp (by omega), hC⟩⟩

/-- **Case-2 Refutation of Theorem `thm:firingrebelsrelay` (`main.tex:605-607`)**:
The biconditional characterization of Firing Rebels with Relay solvability requiring `G` to have a
`(2f + 1)`-co-root of size `f + 1` w.r.t. every size-`f` set `B` is false: `counterexampleSystem8`
(`n = 8`, `f = 2`) makes Firing Rebels with Relay solvable while admitting no such `G`. -/
theorem not_firingRebelsWithRelay_solvability_iff :
    ¬ (∀ sys : UniformByzantineSystem (Fin 8),
        sys.f = 2 →
        (∀ env ∈ sys.envs, env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm) →
        (IsFiringRebelsWithRelaySolvable sys ↔
          ∀ env ∈ sys.envs, ∃ G : Digraph (Fin 8),
            IsStronglyVertexConnected G (2 * sys.f + 1) ∧
            (∀ B : Finset (Fin 8), #B = sys.f →
              ∃ C : Finset (Fin 8), #C = sys.f + 1 ∧
                (IsCoRoot G (2 * sys.f + 1) B C ∨ IsClosedCoRoot G (2 * sys.f + 1) B C)) ∧
            IsDynamicNetworkAbstraction env.messages (fun _ ↦ G))) := by
  intro hall
  have hiff := hall counterexampleSystem8 rfl counterexampleSystem8_wf
  have hsolv : IsFiringRebelsWithRelaySolvable counterexampleSystem8 :=
    (isFiringRebelsWithRelaySolvable_iff _).mpr
      ⟨MengerFRRState (Fin 8), MengerFRRMsg (Fin 8), mengerFRR 2,
        mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8⟩
  let env₀ : CommEnv (Fin 8) :=
    ⟨periodicFragment counterexampleDigraph8, EventSchedule.empty, fun _ ↦ 0⟩
  obtain ⟨G, -, hco, hdyn⟩ := hiff.mp hsolv env₀ ⟨rfl, rfl⟩
  obtain ⟨C, hCcard, hC⟩ := hco {0, 1} (by decide)
  exact not_exists_coroot_dynAbs_counterexampleDigraph8
    ⟨fun _ ↦ G, hdyn, fun _ ↦ ⟨C, Finset.card_pos.mp (by omega), hC⟩⟩

/-- Standing-hypothesis non-vacuity witness for `counterexampleSystem8`: confirms `f = 2 ≥ 1`,
`n = 8 ≥ 3f + 1 ≥ 2f + 1`, `5`-strong connectivity of `counterexampleDigraph8`, Zeno-freedom,
awake-before-communication, and both `S = ∅` and `S = {0, 1, 2, 3, 4}` admissible environments. -/
theorem counterexampleSystem8_nonvacuous :
    1 ≤ counterexampleSystem8.f ∧
    3 * counterexampleSystem8.f + 1 ≤ Fintype.card (Fin 8) ∧
    IsStronglyVertexConnected counterexampleDigraph8 (2 * counterexampleSystem8.f + 1) ∧
    (∀ env ∈ counterexampleSystem8.envs, env.messages.IsZenoFree ∧ env.IsAwakeBeforeComm) ∧
    (⟨periodicFragment counterexampleDigraph8, EventSchedule.empty, fun _ ↦ 0⟩ : CommEnv (Fin 8)) ∈
      counterexampleSystem8.envs ∧
    (⟨periodicFragment counterexampleDigraph8,
        EventSchedule.constAt ({0, 1, 2, 3, 4} : Finset (Fin 8)) 0, fun _ ↦ 0⟩ : CommEnv (Fin 8)) ∈
      counterexampleSystem8.envs :=
  ⟨by decide, by decide, isStronglyVertexConnected_counterexampleDigraph8,
    counterexampleSystem8_wf, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Counterexample8

end Papers.arxiv_2310_12615

end
