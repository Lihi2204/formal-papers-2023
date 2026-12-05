module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Julian Gutierrez, Michael
   Wooldridge, "Incentive Engineering for Concurrent Games", arXiv:2307.05076,
   https://arxiv.org/abs/2307.05076, DOI: https://doi.org/10.4204/EPTCS.379.28. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05076.HardnessTrace
import Mathlib.Tactic.Ring

/-!
# Post-Mortem Audit Spoiler Family and Block-Structure Infrastructure

Defines Environment's finite-state spoiler family `envStrategy addrStar` indexed by audit target
address `addrStar : Fin (2 ^ m)` and proves the core structural lemmas used in the backward
direction of `AEXPSPACE → TwoPlayerSynth`:

* `envMemRun_tracks_state`: Environment's memory tracks the exact arena state `(c, ipos, bitIdx)`.
* `env_sync`: any two spoiler runs `ρ(a₁)`, `ρ(a₂)` against the same System strategy `σ₀` agree
  identically at every step prior to entering `.audit _`.
* `exists_first_audit`: any run reaching `.accepted` must first enter `(.audit false, _, 0)`
  without ever visiting `.reject`, `.accepted`, or `.audit _` strictly earlier.
* `backward_block_structure`: any configuration block starting at `(.chooseHeads q out isInit,
  ipos, 0)` prior to `τ_audit` on a run satisfying `ltlIncCounter m` streams all `2^m` cells in
  exact order `0, 1, …, 2^m - 1`, respects `okInit` and `okHeads`, and steps `(fc, rem)` once at
  `chooseMove`.

## Main definitions

* `Papers.arxiv_2307_05076.EnvMem`, `envInitMem`, `envAct`, `envNext`, `envMemRun`,
  `envStrategy`: Environment's post-mortem audit spoiler family.

## Main results

* `Papers.arxiv_2307_05076.env_sync`: Phase-1 synchronization across audit addresses.
* `Papers.arxiv_2307_05076.exists_first_audit`: audit gateway before `.accepted`.
* `Papers.arxiv_2307_05076.backward_block_structure`: full `2^m`-cell sweep structure.
-/

namespace Papers.arxiv_2307_05076

open Turing

public section

variable {k : ℕ} {Q : Type}

/-- Environment's spoiler move selector at universal configurations: chooses `false` whenever
`atm.next false fc.toCfg` fails to accept within `rem`, otherwise `true`. -/
noncomputable def pickSpoilerMove (atm : MultiTapeATM k Bool Q) (w : List Bool) {m : ℕ}
    (rem : ℕ) (fc : FinCfg k Q w.length m) : Bool :=
  let _ := Classical.propDecidable
  if ¬ atm.AcceptsWithin rem (atm.next false fc.toCfg) then false else true

theorem not_acceptsWithin_next_pickSpoilerMove (atm : MultiTapeATM k Bool Q) (w : List Bool)
    {m : ℕ} (rem : ℕ) (fc : FinCfg k Q w.length m)
    (h : ¬ ∀ b : Bool, atm.AcceptsWithin rem (atm.next b fc.toCfg)) :
    ¬ atm.AcceptsWithin rem (atm.next (pickSpoilerMove atm w rem fc) fc.toCfg) := by
  unfold pickSpoilerMove
  by_cases hf : atm.AcceptsWithin rem (atm.next false fc.toCfg)
  · simp only [hf, not_true_eq_false, ↓reduceIte]
    intro ht
    apply h
    intro b
    cases b
    · exact hf
    · exact ht
  · simp only [hf, not_false_eq_true, ↓reduceIte]

/-- Finite memory of Environment's post-mortem audit spoiler strategy (independent of `addr*`). -/
abbrev EnvMem (k : ℕ) (Q : Type) (n m T : ℕ) : Type :=
  CoreState k Q × Fin (n + 2) × Fin (m + 2) × FinCfg k Q n m × Fin (T + 1)

/-- Initial memory state for Environment's spoiler family (independent of `addr*`). -/
@[expose] def envInitMem (atm : MultiTapeATM k Bool Q) (deg c₁ c₂ T : ℕ) (w : List Bool) :
    EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T :=
  let m := atmAddrBits deg c₁ c₂ w.length
  (.chooseHeads atm.toPTM.toNTM.q₀ .empty true, ⟨1, by omega⟩, ⟨0, by omega⟩,
    FinCfg.init atm.toPTM.toNTM.q₀ w.length m (atmAddrBits_ge_four deg c₁ c₂ w.length),
    ⟨T, Nat.lt_succ_self T⟩)

/-- Action played by Environment's spoiler strategy for audit address `addrStar`. Depends on
`addrStar` ONLY in `.audit _` states. -/
noncomputable def envAct (atm : MultiTapeATM k Bool Q) (w : List Bool) {m T : ℕ}
    (addrStar : Fin (2 ^ m)) (st : EnvMem k Q w.length m T) : Bool :=
  let c := st.1
  let bitIdx := st.2.2.1
  let fc := st.2.2.2.1
  let rem := st.2.2.2.2
  match c with
  | .chooseMove q _ _ _ =>
    if atm.universal q then pickSpoilerMove atm w (rem.val - 1) fc else false
  | .audit _ => addrStar.val.testBit bitIdx.val
  | _ => false

theorem envAct_chooseMove (atm : MultiTapeATM k Bool Q) (w : List Bool) {m T : ℕ}
    (addrStar : Fin (2 ^ m)) (q : Q) (out : OutTrack) (isInit : Bool) (hs : Fin k → Option Bool)
    (ipos : Fin (w.length + 2)) (bitIdx : Fin (m + 2)) (fc : FinCfg k Q w.length m)
    (rem : Fin (T + 1)) :
    envAct atm w addrStar (.chooseMove q out isInit hs, ipos, bitIdx, fc, rem) =
      if atm.universal q then pickSpoilerMove atm w (rem.val - 1) fc else false := by
  unfold envAct; rfl

theorem envAct_audit (atm : MultiTapeATM k Bool Q) (w : List Bool) {m T : ℕ}
    (addrStar : Fin (2 ^ m)) (lb : Bool)
    (ipos : Fin (w.length + 2)) (bitIdx : Fin (m + 2)) (fc : FinCfg k Q w.length m)
    (rem : Fin (T + 1)) :
    envAct atm w addrStar (.audit lb, ipos, bitIdx, fc, rem) =
      addrStar.val.testBit bitIdx.val := by
  unfold envAct; rfl

variable [Fintype Q]

/-- Deterministic memory transition of Environment's spoiler family (independent of `addr*`). -/
@[expose] def envNext (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ : ℕ) (w : List Bool) (T : ℕ)
    (st : EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T)
    (α : (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure.ActionProfile) :
    EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T :=
  let m := atmAddrBits deg c₁ c₂ w.length
  let c := st.1
  let ipos := st.2.1
  let bitIdx := st.2.2.1
  let fc := st.2.2.2.1
  let rem := st.2.2.2.2
  let a0 := decodeSysAct atm eCore eAct1 deg c₁ c₂ w α
  let a1 := decodeEnvAct atm eCore eAct1 deg c₁ c₂ w α
  let inSym : Option Bool :=
    if ipos.val = 0 then none
    else if ipos.val = w.length + 1 then none
    else some (w.getD (ipos.val - 1) false)
  let res := coreStep atm c a0 a1 inSym (bitIdx.val == m - 1) (bitIdx.val == m)
  let nextIpos : Fin (w.length + 2) :=
    if res.2.1 == 0 then
      ⟨if ipos.val == 0 then 0 else ipos.val - 1, by split_ifs <;> have := ipos.isLt <;> omega⟩
    else if res.2.1 == 2 then
      ⟨if ipos.val == w.length + 1 then w.length + 1 else ipos.val + 1, by
        split_ifs with h <;> have := ipos.isLt <;> simp only [beq_iff_eq] at h <;> omega⟩
    else ipos
  let nextBit : Fin (m + 2) :=
    if res.2.2 == 0 then ⟨0, by omega⟩
    else ⟨if bitIdx.val + 1 < m + 2 then bitIdx.val + 1 else m + 1, by split_ifs <;> omega⟩
  match c with
  | .chooseMove q _ _ _ =>
    let b := if atm.universal q then a1 else a0.1
    let nextRem : Fin (T + 1) := ⟨rem.val - 1, by have := rem.isLt; omega⟩
    (res.1, nextIpos, nextBit, fc.step atm w b, nextRem)
  | _ => (res.1, nextIpos, nextBit, fc, rem)

/-- Environment's spoiler memory trace along any run `ρ`. -/
@[expose] def envMemRun (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) :
    ℕ → EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T
  | 0 => envInitMem atm deg c₁ c₂ T w
  | t + 1 => envNext atm eCore eAct1 deg c₁ c₂ w T
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t) (ρ.actions t)

theorem envMemRun_succ (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) (t : ℕ) :
    envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ (t + 1) =
      envNext atm eCore eAct1 deg c₁ c₂ w T
        (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t) (ρ.actions t) := rfl

theorem envMemRun_eq_natRec (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) (t : ℕ) :
    envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t =
      Nat.rec (motive := fun _ => EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T)
        (envInitMem atm deg c₁ c₂ T w)
        (fun u st => envNext atm eCore eAct1 deg c₁ c₂ w T st (ρ.actions u)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [envMemRun, ih]

/-- Environment's finite-state spoiler strategy for audit address `addrStar`. -/
noncomputable def envStrategy (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (addrStar : Fin (2 ^ atmAddrBits deg c₁ c₂ w.length)) :
    Strategy (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure 1 :=
  Strategy.ofFintype (i := (1 : Fin 2))
    (envNext atm eCore eAct1 deg c₁ c₂ w T)
    (fun st => encodeEnvAct atm eCore eAct1 deg c₁ c₂ w (envAct atm w addrStar st))
    (envInitMem atm deg c₁ c₂ T w)

theorem envStrategy_decodeEnvAct (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (σ₀ : Strategy (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure 0)
    (a : Fin (2 ^ atmAddrBits deg c₁ c₂ w.length)) (u : ℕ) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let ρ := runOf G.toArenaStructure
      (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))
    decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions u) =
      envAct atm w a (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u) := by
  intro G ρ
  apply decodeEnvAct_encodeEnvAct
  have hacts : ρ.actions =
      profileAction (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a)) :=
    funext fun v => runOf_actions _ _ v
  rw [envMemRun_eq_natRec, runOf_actions, profileAction_eq_runStateAt, hacts]
  have hmk : G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a) 1 =
      envStrategy atm eCore eAct1 deg c₁ c₂ T w a := G.mkProfile_one _ _
  rw [hmk]
  unfold envStrategy
  exact Strategy.ofFintype_act_runStateAt
    (Q := EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T) _ _ _ _ u

/-- `envMemRun` tracks the exact arena state `(c, ipos, bitIdx)` along every run. -/
theorem envMemRun_tracks_state
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure) (t : ℕ) :
    ρ.states t = atmStateOf atm eCore eAct1 deg c₁ c₂ w
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t).1
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t).2.1
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t).2.2.1 := by
  induction t with
  | zero =>
    rw [ρ.state_zero]
    exact atmStateOf_s0 atm eCore eAct1 deg c₁ c₂ w
  | succ t ih =>
    rw [ρ.state_succ, ih, atmArena_trans_eq, envMemRun_succ]
    unfold envNext
    cases (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t).1 <;> rfl

/-- `.reject` is an absorbing trap for `envMemRun`. -/
theorem envMemRun_reject_forever
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {t : ℕ}
    (hrej : (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ t).1 = .reject)
    (d : ℕ) :
    (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ (t + d)).1 = .reject := by
  induction d with
  | zero => exact hrej
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, envMemRun_succ]
    unfold envNext
    rw [ih]
    rfl

/-- Phase-1 synchronization: any two spoiler runs `ρ(a₁)` and `ρ(a₂)` against the same System
strategy `σ₀` agree identically on states, actions, and memories at every step up to the first
`.audit _` state. -/
theorem env_sync
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (σ₀ : Strategy (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure 0)
    (a₁ a₂ : Fin (2 ^ atmAddrBits deg c₁ c₂ w.length))
    (t : ℕ) :
    let G := atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w
    let ρ₁ := runOf G.toArenaStructure
      (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a₁))
    let ρ₂ := runOf G.toArenaStructure
      (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a₂))
    (∀ u < t, ∀ lb, (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ₁ u).1 ≠ .audit lb) →
    (∀ u ≤ t, ρ₁.states u = ρ₂.states u ∧
      envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ₁ u =
        envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ₂ u ∧
      σ₀.runStateAt ρ₁.actions u = σ₀.runStateAt ρ₂.actions u) ∧
    (∀ u < t, ρ₁.actions u = ρ₂.actions u) := by
  intro G ρ₁ ρ₂ hnoAud
  have hact1 : ∀ (a : Fin (2 ^ atmAddrBits deg c₁ c₂ w.length)) (u : ℕ),
      let ρ := runOf G.toArenaStructure
        (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))
      ρ.actions u 1 = encodeEnvAct atm eCore eAct1 deg c₁ c₂ w
        (envAct atm w a (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u)) := by
    intro a u
    dsimp only
    have hacts : (runOf G.toArenaStructure
          (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))).actions =
        profileAction (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a)) :=
      funext fun v => runOf_actions _ _ v
    rw [envMemRun_eq_natRec, runOf_actions, profileAction_eq_runStateAt, hacts]
    have hmk : G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a) 1 =
        envStrategy atm eCore eAct1 deg c₁ c₂ T w a := G.mkProfile_one _ _
    rw [hmk]
    unfold envStrategy
    exact Strategy.ofFintype_act_runStateAt
      (Q := EnvMem k Q w.length (atmAddrBits deg c₁ c₂ w.length) T) _ _ _ _ u
  have hact0 : ∀ (a : Fin (2 ^ atmAddrBits deg c₁ c₂ w.length)) (u : ℕ),
      let ρ := runOf G.toArenaStructure
        (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))
      ρ.actions u 0 = σ₀.act (σ₀.runStateAt ρ.actions u) := by
    intro a u
    dsimp only
    have hacts : (runOf G.toArenaStructure
          (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a))).actions =
        profileAction (G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a)) :=
      funext fun v => runOf_actions _ _ v
    rw [runOf_actions, profileAction_eq_runStateAt, hacts]
    have hmk : G.mkProfile σ₀ (envStrategy atm eCore eAct1 deg c₁ c₂ T w a) 0 = σ₀ :=
      G.mkProfile_zero _ _
    rw [hmk]
  induction t with
  | zero =>
    refine ⟨fun u hu => ?_, fun u hu => by omega⟩
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨by rw [ρ₁.state_zero, ρ₂.state_zero], rfl,
      by rw [Strategy.runStateAt_zero, Strategy.runStateAt_zero]⟩
  | succ t ih =>
    obtain ⟨hst, hact⟩ := ih (fun u hu => hnoAud u (by omega))
    obtain ⟨hsT, hemT, hq0T⟩ := hst t le_rfl
    have haT : ρ₁.actions t = ρ₂.actions t := by
      funext i
      rcases i with ⟨_ | _ | _, hi⟩
      · change ρ₁.actions t 0 = ρ₂.actions t 0
        rw [hact0 a₁ t, hact0 a₂ t, hq0T]
      · change ρ₁.actions t 1 = ρ₂.actions t 1
        rw [hact1 a₁ t, hact1 a₂ t, ← hemT]
        congr 1
        unfold envAct
        cases hc : (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ₁ t).1 with
        | audit lb => exact absurd hc (hnoAud t (by omega) lb)
        | _ => rfl
      · omega
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · exact hst u (by omega)
      · refine ⟨by rw [ρ₁.state_succ, ρ₂.state_succ, hsT, haT], ?_, ?_⟩
        · simp only [envMemRun, hemT, haT]
        · rw [Strategy.runStateAt_succ, Strategy.runStateAt_succ, hq0T, haT]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hact u hlt
      · exact haT

/-- Any run reaching `.accepted` must first enter `(.audit false, _, 0)` without ever visiting
`.reject`, `.accepted`, or `.audit _` strictly earlier. -/
theorem exists_first_audit
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    (hacc : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) 0
      (LTL.eventually (.var propAccepted))) :
    ∃ τ_audit : ℕ,
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ τ_audit).1 = .audit false ∧
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ τ_audit).2.2.1.val = 0 ∧
      (∀ u < τ_audit,
        (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .reject ∧
        (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .accepted ∧
        ∀ lb, (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .audit lb) := by
  classical
  let em := envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ
  rw [LTL.sat_eventually_iff] at hacc
  obtain ⟨tAcc, -, htAcc⟩ := hacc
  have htrAcc := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ tAcc
  rw [atmTrace_sat_accepted_iff atm eCore eAct1 deg c₁ c₂ w ρ htrAcc] at htAcc
  let P : ℕ → Prop := fun u => (em u).1 = .accepted ∨ ∃ lb, (em u).1 = .audit lb
  have hex : ∃ u, P u := ⟨tAcc, Or.inl htAcc⟩
  set τ_audit := Nat.find hex
  have hP : P τ_audit := Nat.find_spec hex
  have hmin : ∀ u < τ_audit, ¬ P u := fun u hu => Nat.find_min hex hu
  have hpos : 0 < τ_audit := by
    by_contra h0
    have hEq0 : τ_audit = 0 := by omega
    rw [hEq0] at hP
    rcases hP with h | ⟨lb, h⟩ <;> exact absurd h (fun h' => by cases h')
  have hprevNotP : ¬ P (τ_audit - 1) := hmin (τ_audit - 1) (by omega)
  have hnotP : ∀ c' : CoreState k Q, (em τ_audit).1 = c' →
      c' ≠ .accepted → (∀ lb, c' ≠ .audit lb) → False := by
    intro c' heq hna hnaud
    rcases hP with h | ⟨lb, h⟩
    · exact hna (heq.symm.trans h)
    · exact hnaud lb (heq.symm.trans h)
  have hstep : em τ_audit = envNext atm eCore eAct1 deg c₁ c₂ w T (em (τ_audit - 1))
      (ρ.actions (τ_audit - 1)) := by
    conv_lhs => rw [show τ_audit = (τ_audit - 1) + 1 by omega]
    rfl
  have hstep1 : (em τ_audit).1 =
      (coreStep atm (em (τ_audit - 1)).1
        (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit - 1)))
        (decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit - 1)))
        (if (em (τ_audit - 1)).2.1.val = 0 then none
         else if (em (τ_audit - 1)).2.1.val = w.length + 1 then none
         else some (w.getD ((em (τ_audit - 1)).2.1.val - 1) false))
        ((em (τ_audit - 1)).2.2.1.val == atmAddrBits deg c₁ c₂ w.length - 1)
        ((em (τ_audit - 1)).2.2.1.val == atmAddrBits deg c₁ c₂ w.length)).1 ∧
      (em τ_audit).2.2.1 =
        (let res := coreStep atm (em (τ_audit - 1)).1
          (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit - 1)))
          (decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ_audit - 1)))
          (if (em (τ_audit - 1)).2.1.val = 0 then none
           else if (em (τ_audit - 1)).2.1.val = w.length + 1 then none
           else some (w.getD ((em (τ_audit - 1)).2.1.val - 1) false))
          ((em (τ_audit - 1)).2.2.1.val == atmAddrBits deg c₁ c₂ w.length - 1)
          ((em (τ_audit - 1)).2.2.1.val == atmAddrBits deg c₁ c₂ w.length)
         if res.2.2 == 0 then ⟨0, by omega⟩
         else ⟨if (em (τ_audit - 1)).2.2.1.val + 1 < atmAddrBits deg c₁ c₂ w.length + 2
               then (em (τ_audit - 1)).2.2.1.val + 1
               else atmAddrBits deg c₁ c₂ w.length + 1, by split_ifs <;> omega⟩) := by
    rw [hstep]; unfold envNext; cases (em (τ_audit - 1)).1 <;> exact ⟨rfl, rfl⟩
  have haud0 : (em τ_audit).1 = .audit false ∧ (em τ_audit).2.2.1.val = 0 := by
    rcases hstep1 with ⟨hs1, hs2⟩
    cases hc : (em (τ_audit - 1)).1 with
    | reject =>
      rw [hc] at hs1; simp only [coreStep_reject] at hs1
      exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
    | accepted => exact absurd (Or.inl hc) hprevNotP
    | audit lb => exact absurd (Or.inr ⟨lb, hc⟩) hprevNotP
    | chooseHeads q out isInit =>
      rw [hc] at hs1; rw [coreStep_chooseHeads] at hs1; dsimp only at hs1
      split_ifs at hs1
      · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
      · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
    | chooseMove q out isInit hs =>
      rw [hc] at hs1; simp only [coreStep_chooseMove] at hs1
      exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
    | cellBit _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [hc] at hs1; rw [coreStep_cellBit] at hs1; dsimp only at hs1
      split_ifs at hs1
      · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
      · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
      · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
    | cellEmit q' out' isInit hs wAct seenHead' curHead sym expSym expHeadLocal isLast =>
      rw [hc] at hs1 hs2
      cases q' with
      | some qn =>
        simp only [coreStep_cellEmit] at hs1
        split_ifs at hs1 <;>
          exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
      | none =>
        simp only [coreStep_cellEmit] at hs1
        split_ifs at hs1 with h1 h2 h3
        · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
        · simp only [coreStep_cellEmit, h1, h2, h3, ↓reduceIte] at hs2
          exact ⟨hs1, by simp [hs2]⟩
        · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
        · exact (hnotP _ hs1 (fun h => by cases h) (fun _ h => by cases h)).elim
  refine ⟨τ_audit, haud0.1, haud0.2, fun u hu => ?_⟩
  have hnotP' := hmin u hu
  refine ⟨?_, fun h => hnotP' (Or.inl h), fun lb h => hnotP' (Or.inr ⟨lb, h⟩)⟩
  intro hrej
  have hrejAud := envMemRun_reject_forever atm eCore eAct1 deg c₁ c₂ T w ρ hrej (τ_audit - u)
  rw [show u + (τ_audit - u) = τ_audit by omega] at hrejAud
  change (em τ_audit).1 = .reject at hrejAud
  rw [haud0.1] at hrejAud
  exact absurd hrejAud (fun h => by cases h)

/-- **Block-Structure Lemma**: starting from `(.chooseHeads q out isInit, ipos, 0)` at time
`τ < τ_audit` on a run satisfying `ltlIncCounter m` and avoiding `.reject`/`.accepted`/`.audit _`
before `τ_audit`, the next `atmBlockLen m = 2 + 2^m * (m + 2)` transitions stream all `2^m` cells
in exact order `0, 1, …, 2^m - 1`, preserving `okInit`/`okHeads` and stepping `(fc, rem)` once at
`chooseMove`. -/
theorem backward_block_structure
    (atm : MultiTapeATM k Bool Q)
    (eCore : CoreState k Q ≃ Fin (Fintype.card (CoreState k Q)))
    (eAct1 : SysAct k ≃ Fin (Fintype.card (SysAct k)))
    (deg c₁ c₂ T : ℕ) (w : List Bool)
    (ρ : Run (atmToTwoPlayerGame atm eCore eAct1 deg c₁ c₂ w).toArenaStructure)
    {τ_audit τ : ℕ} {q : Q} {out : OutTrack} {isInit : Bool}
    {ipos : Fin (w.length + 2)}
    {fc : FinCfg k Q w.length (atmAddrBits deg c₁ c₂ w.length)}
    {rem : Fin (T + 1)}
    (haud0 : (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ τ_audit).1 = .audit false)
    (hbefore : ∀ u < τ_audit,
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .reject ∧
      (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .accepted ∧
      ∀ lb, (envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ u).1 ≠ .audit lb)
    (hinc : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) 0
      (ltlIncCounter (atmAddrBits deg c₁ c₂ w.length)))
    (hτlt : τ < τ_audit)
    (hstart : envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ τ =
      (.chooseHeads q out isInit, ipos, ⟨0, by omega⟩, fc, rem)) :
    let m := atmAddrBits deg c₁ c₂ w.length
    let em := envMemRun atm eCore eAct1 deg c₁ c₂ T w ρ
    let hs : Fin k → Option Bool := fun r =>
      ((decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions τ)).2 r).1
    let inSym : Option Bool :=
      if ipos.val = 0 then none
      else if ipos.val = w.length + 1 then none
      else some (w.getD (ipos.val - 1) false)
    let b : Bool :=
      if atm.universal q then decodeEnvAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 1))
      else (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 1))).1
    let act := atm.action q inSym hs b
    let nextIpos := moveInputPos ipos act.inputTape
    let nextRem : Fin (T + 1) := ⟨rem.val - 1, by have := rem.isLt; omega⟩
    (τ + 1 < τ_audit ∧ em (τ + 1) = (.chooseMove q out isInit hs, ipos, ⟨0, by omega⟩, fc, rem)) ∧
    (∃ (symA : Fin (2 ^ m) → Fin k → Option Bool) (headA : Fin (2 ^ m) → Fin k → Bool)
       (seenA : Fin (2 ^ m) → Fin k → Bool),
      (∀ a (ha : a < 2 ^ m),
        let τa := τ + 2 + a * (m + 2)
        let aFin : Fin (2 ^ m) := ⟨a, ha⟩
        τa + m + 1 < τ_audit ∧
        (∀ j (hj : j ≤ m),
          ∃ seenP prevP,
            em (τa + j) =
              (.cellBit act.state (out.push act.output) isInit hs act.workTapes
                seenP prevP (decide (a = 0))
                (carryAt a.testBit j) (allZeroAt a.testBit j)
                (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
                (if j = 0 then false else a.testBit (j - 1))
                (if j = 0 then false else expBitAt a.testBit (j - 1)),
               nextIpos, ⟨j, by omega⟩, fc.step atm w b, nextRem)) ∧
        em (τa + m + 1) =
          (.cellEmit act.state (out.push act.output) isInit hs act.workTapes
            (seenA aFin) (headA aFin) (symA aFin)
            (fun r => if headA aFin r then (act.workTapes r).1.getD (symA aFin r) else symA aFin r)
            (fun r => match (act.workTapes r).2 with
              | .pos => if h0 : 0 < a then headA ⟨a - 1, by omega⟩ r else false
              | .zero => headA aFin r
              | .neg => false)
            (decide (a = 2 ^ m - 1)),
           nextIpos, ⟨m + 1, by omega⟩, fc.step atm w b, nextRem) ∧
        (isInit = true → ∀ r, symA aFin r = none ∧ headA aFin r = decide (a = 2 ^ (m - 1))) ∧
        (∀ r, headA aFin r = true → symA aFin r = hs r))) ∧
    (match act.state with
     | some qnext =>
       τ + atmBlockLen m < τ_audit ∧
       em (τ + atmBlockLen m) =
         (.chooseHeads qnext (out.push act.output) false, nextIpos, ⟨0, by omega⟩,
          fc.step atm w b, nextRem)
     | none => out.push act.output = .oneTrue) := by
  intro m em hs inSym b act nextIpos nextRem
  have hmEq : atmAddrBits deg c₁ c₂ w.length = m := rfl
  have hm4 : 4 ≤ m := atmAddrBits_ge_four deg c₁ c₂ w.length
  have h1m : 1 ≤ m := by dsimp only [m]; have := atmAddrBits_ge_four deg c₁ c₂ w.length; omega
  have hemSucc : ∀ u, em (u + 1) =
      envNext atm eCore eAct1 deg c₁ c₂ w T (em u) (ρ.actions u) := fun _ => rfl
  have hnotRej : ∀ u ≤ τ_audit, (em u).1 ≠ .reject := by
    intro u hu
    rcases Nat.lt_or_eq_of_le hu with hlt | rfl
    · exact (hbefore u hlt).1
    · rw [haud0]; exact fun h => by cases h
  -- Step 0: `chooseHeads` at `τ` → `chooseMove` at `τ + 1`.
  have hstart' : em τ = (.chooseHeads q out isInit, ipos, ⟨0, by omega⟩, fc, rem) := hstart
  have hst1 : em (τ + 1) = (.chooseMove q out isInit hs, ipos, ⟨0, by omega⟩, fc, rem) := by
    have hnr := hnotRej (τ + 1) (by omega)
    rw [hemSucc, hstart'] at hnr ⊢
    unfold envNext at hnr ⊢
    simp only [coreStep_chooseHeads] at hnr ⊢
    split_ifs at hnr with hcond
    · exact absurd rfl hnr
    · simp only [hcond, beq_iff_eq]
      rfl
  have hτ1lt : τ + 1 < τ_audit := by
    by_contra hge
    have heq : τ + 1 = τ_audit := by omega
    rw [heq] at hst1
    have h1 := congrArg Prod.fst hst1
    rw [haud0] at h1
    exact absurd h1 (fun h => by cases h)
  -- Step 1: `chooseMove` at `τ + 1` → `cellBit` at `τ + 2`.
  have hst2 : em (τ + 2) =
      (.cellBit act.state (out.push act.output) isInit hs act.workTapes
        (fun _ => false) (fun _ => false) true true true true true false false,
       nextIpos, ⟨0, by omega⟩, fc.step atm w b, nextRem) := by
    rw [show τ + 2 = (τ + 1) + 1 by omega, hemSucc, hst1]
    unfold envNext
    simp only [coreStep_chooseMove, beq_self_eq_true, ↓reduceIte]
    rw [← moveInputPos_eq_code ipos]
  -- Helper: given a `.cellBit` start at `τa` with address `a`, stream `m` bits and emit.
  have hrunCell : ∀ (a : ℕ) (ha : a < 2 ^ m) (seenP prevP : Fin k → Bool),
      let τa := τ + 2 + a * (m + 2)
      τa < τ_audit →
      em τa = (.cellBit act.state (out.push act.output) isInit hs act.workTapes
        seenP prevP (decide (a = 0)) true true true true false false,
        nextIpos, ⟨0, by omega⟩, fc.step atm w b, nextRem) →
      (∀ j < m, (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τa + j))).1 = a.testBit j) →
      ∃ (seenN curH : Fin k → Bool) (symN : Fin k → Option Bool),
        τa + m + 1 < τ_audit ∧
        (∀ j (hj : j ≤ m),
          em (τa + j) =
            (.cellBit act.state (out.push act.output) isInit hs act.workTapes
              seenP prevP (decide (a = 0))
              (carryAt a.testBit j) (allZeroAt a.testBit j)
              (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
              (if j = 0 then false else a.testBit (j - 1))
              (if j = 0 then false else expBitAt a.testBit (j - 1)),
             nextIpos, ⟨j, by omega⟩, fc.step atm w b, nextRem)) ∧
        em (τa + m + 1) =
          (.cellEmit act.state (out.push act.output) isInit hs act.workTapes
            seenN curH symN
            (fun r => if curH r then (act.workTapes r).1.getD (symN r) else symN r)
            (fun r => match (act.workTapes r).2 with
              | .pos => prevP r
              | .zero => curH r
              | .neg => false)
            (decide (a = 2 ^ m - 1)),
           nextIpos, ⟨m + 1, by omega⟩, fc.step atm w b, nextRem) ∧
        (isInit = true → ∀ r, symN r = none ∧ curH r = decide (a = 2 ^ (m - 1))) ∧
        (∀ r, curH r = true → symN r = hs r) := by
    intro a ha seenP prevP τa hlt0 hst0 hbitsEq
    have hsteps : ∀ j (hj : j ≤ m),
        τa + j < τ_audit ∧
        em (τa + j) =
          (.cellBit act.state (out.push act.output) isInit hs act.workTapes
            seenP prevP (decide (a = 0))
            (carryAt a.testBit j) (allZeroAt a.testBit j)
            (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
            (if j = 0 then false else a.testBit (j - 1))
            (if j = 0 then false else expBitAt a.testBit (j - 1)),
           nextIpos, ⟨j, by omega⟩, fc.step atm w b, nextRem) := by
      intro j hj
      induction j with
      | zero => exact ⟨hlt0, hst0⟩
      | succ j ih =>
        obtain ⟨hltJ, hstJ⟩ := ih (by omega)
        have hneM : (j == m) = false := beq_false_of_ne (by omega)
        have hstepJ : em (τa + (j + 1)) =
            (.cellBit act.state (out.push act.output) isInit hs act.workTapes
              seenP prevP (decide (a = 0))
              (carryAt a.testBit (j + 1)) (allZeroAt a.testBit (j + 1))
              (allOnesAt a.testBit (j + 1)) (isCenterAt m a.testBit (j + 1))
              (if j + 1 = 0 then false else a.testBit (j + 1 - 1))
              (if j + 1 = 0 then false else expBitAt a.testBit (j + 1 - 1)),
             nextIpos, ⟨j + 1, by omega⟩, fc.step atm w b, nextRem) := by
          rw [show τa + (j + 1) = (τa + j) + 1 by omega, hemSucc, hstJ]
          unfold envNext
          simp only [coreStep_cellBit, hmEq, hneM, Bool.not_false, ↓reduceIte, beq_iff_eq,
            show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
            show j + 1 < m + 2 by omega, hbitsEq j (by omega)]
          rfl
        have hltJ1 : τa + (j + 1) < τ_audit := by
          by_contra hge
          have heq : τa + (j + 1) = τ_audit := by omega
          rw [heq] at hstepJ
          have h1 := congrArg Prod.fst hstepJ
          rw [haud0] at h1
          exact absurd h1 (fun h => by cases h)
        exact ⟨hltJ1, hstepJ⟩
    obtain ⟨hltM, hstM⟩ := hsteps m le_rfl
    have hones : allOnesAt a.testBit m = decide (a = 2 ^ m - 1) := by
      cases ho : allOnesAt a.testBit m
      · symm; rw [decide_eq_false_iff_not]
        intro h1
        have := (bitsToNat_eq_allOnes_iff a.testBit m).mp
          (by rw [bitsToNat_testBit_of_lt ha, h1])
        rw [this] at ho; exact Bool.noConfusion ho
      · symm; rw [decide_eq_true_eq]
        rw [← bitsToNat_testBit_of_lt ha]
        exact (bitsToNat_eq_allOnes_iff a.testBit m).mpr ho
    have hcenter : isCenterAt m a.testBit m = decide (a = 2 ^ (m - 1)) := by
      cases hc : isCenterAt m a.testBit m
      · symm; rw [decide_eq_false_iff_not]
        intro h1
        have := (bitsToNat_eq_half_iff h1m a.testBit).mp
          (by rw [bitsToNat_testBit_of_lt ha, h1])
        rw [this] at hc; exact Bool.noConfusion hc
      · symm; rw [decide_eq_true_eq]
        rw [← bitsToNat_testBit_of_lt ha]
        exact (bitsToNat_eq_half_iff h1m a.testBit).mpr hc
    set a0m := decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τa + m))
    set symN : Fin k → Option Bool := fun r => (a0m.2 r).1
    set curH : Fin k → Bool := fun r => (a0m.2 r).2
    set seenN : Fin k → Bool := fun r => seenP r || curH r
    have hnr := hnotRej (τa + m + 1) (by omega)
    have hstepEmit : em (τa + m + 1) =
        envNext atm eCore eAct1 deg c₁ c₂ w T (em (τa + m)) (ρ.actions (τa + m)) := rfl
    rw [hstepEmit, hstM] at hnr
    unfold envNext at hnr
    simp only [coreStep_cellBit, hmEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hnr
    split_ifs at hnr with hguard
    · have hemE : em (τa + m + 1) =
          (.cellEmit act.state (out.push act.output) isInit hs act.workTapes
            seenN curH symN
            (fun r => if curH r then (act.workTapes r).1.getD (symN r) else symN r)
            (fun r => match (act.workTapes r).2 with
              | .pos => prevP r
              | .zero => curH r
              | .neg => false)
            (decide (a = 2 ^ m - 1)),
           nextIpos, ⟨m + 1, by omega⟩, fc.step atm w b, nextRem) := by
        rw [hstepEmit, hstM]
        unfold envNext
        simp only [coreStep_cellBit, hmEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hguard]
        simp only [beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
          show ¬ ((1 : ℕ) = 2) by omega, show m + 1 < m + 2 by omega, ↓reduceIte, hones]
        rfl
      have hltEmit : τa + m + 1 < τ_audit := by
        by_contra hge
        have heq : τa + m + 1 = τ_audit := by omega
        rw [heq] at hemE
        have h1 := congrArg Prod.fst hemE
        rw [haud0] at h1
        exact absurd h1 (fun h => by cases h)
      simp only [Bool.and_eq_true] at hguard
      refine ⟨seenN, curH, symN, hltEmit, fun j hj => (hsteps j hj).2, hemE, ?_, ?_⟩
      · intro hi r
        have h2 := hguard.1.2
        simp only [hi, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
        rw [← hcenter]; exact h2 r
      · intro r hcr
        have h3 := hguard.2
        rw [decide_eq_true_eq] at h3
        exact (h3 r hcr).2.2
    · exact absurd rfl hnr
  -- Sweep all `2^m` cells by induction on `a`.
  have hcell : ∀ a (ha : a < 2 ^ m),
      let τa := τ + 2 + a * (m + 2)
      ∃ (seenP prevP seenN curH : Fin k → Bool) (symN : Fin k → Option Bool),
        τa + m + 1 < τ_audit ∧
        (a = 0 → seenP = (fun _ => false) ∧ prevP = (fun _ => false)) ∧
        (∀ j (hj : j ≤ m),
          em (τa + j) =
            (.cellBit act.state (out.push act.output) isInit hs act.workTapes
              seenP prevP (decide (a = 0))
              (carryAt a.testBit j) (allZeroAt a.testBit j)
              (allOnesAt a.testBit j) (isCenterAt m a.testBit j)
              (if j = 0 then false else a.testBit (j - 1))
              (if j = 0 then false else expBitAt a.testBit (j - 1)),
             nextIpos, ⟨j, by omega⟩, fc.step atm w b, nextRem)) ∧
        em (τa + m + 1) =
          (.cellEmit act.state (out.push act.output) isInit hs act.workTapes
            seenN curH symN
            (fun r => if curH r then (act.workTapes r).1.getD (symN r) else symN r)
            (fun r => match (act.workTapes r).2 with
              | .pos => prevP r
              | .zero => curH r
              | .neg => false)
            (decide (a = 2 ^ m - 1)),
           nextIpos, ⟨m + 1, by omega⟩, fc.step atm w b, nextRem) ∧
        (isInit = true → ∀ r, symN r = none ∧ curH r = decide (a = 2 ^ (m - 1))) ∧
        (∀ r, curH r = true → symN r = hs r) := by
    intro a
    induction a with
    | zero =>
      intro ha
      have hτ2lt : τ + 2 < τ_audit := by
        by_contra hge
        have heq : τ + 2 = τ_audit := by omega
        rw [heq] at hst2
        have h1 := congrArg Prod.fst hst2
        rw [haud0] at h1
        exact absurd h1 (fun h => by cases h)
      set bits0 : ℕ → Bool := fun j =>
        (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 2 + j))).1
      have hstream0 := atmRun_cell_bits atm eCore eAct1 deg c₁ c₂ w ρ (τ + 2)
        act.state (out.push act.output) isInit hs act.workTapes
        (fun _ => false) (fun _ => false) true nextIpos (by
          rw [envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ (τ + 2)]
          change atmStateOf atm eCore eAct1 deg c₁ c₂ w
            (em (τ + 2)).1 (em (τ + 2)).2.1 (em (τ + 2)).2.2.1 = _
          rw [hst2])
      have hbits0_false : ∀ j < m, bits0 j = false := by
        have hltM0 : τ + 2 + m < τ_audit := by
          by_contra hge
          have hle : τ_audit - (τ + 2) ≤ m := by omega
          have hstA := hstream0 (τ_audit - (τ + 2)) hle
          rw [show τ + 2 + (τ_audit - (τ + 2)) = τ_audit by omega,
            envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ τ_audit] at hstA
          have hcEq := (atmStateOf_injective atm eCore eAct1 deg c₁ c₂ w hstA).1
          rw [haud0] at hcEq
          exact absurd hcEq (fun h => by cases h)
        have htr := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ (τ + 2 + m)
        have hsm := hstream0 m le_rfl
        rw [htr] at hsm
        obtain ⟨hc, hi, hb⟩ := atmStateOf_injective atm eCore eAct1 deg c₁ c₂ w hsm
        have hstM0 : em (τ + 2 + m) =
            (.cellBit act.state (out.push act.output) isInit hs act.workTapes
              (fun _ => false) (fun _ => false) true
              (carryAt bits0 m) (allZeroAt bits0 m) (allOnesAt bits0 m) (isCenterAt m bits0 m)
              (if m = 0 then false else bits0 (m - 1))
              (if m = 0 then false else expBitAt bits0 (m - 1)),
             nextIpos, ⟨m, by omega⟩, (em (τ + 2 + m)).2.2.2.1, (em (τ + 2 + m)).2.2.2.2) := by
          have hpair : em (τ + 2 + m) =
              ((em (τ + 2 + m)).1, (em (τ + 2 + m)).2.1, (em (τ + 2 + m)).2.2.1,
               (em (τ + 2 + m)).2.2.2.1, (em (τ + 2 + m)).2.2.2.2) := rfl
          conv_lhs => rw [hpair]
          rw [hc, hi, hb]
        have hnr0 := hnotRej (τ + 2 + m + 1) (by omega)
        have hstep0 : em (τ + 2 + m + 1) =
            envNext atm eCore eAct1 deg c₁ c₂ w T (em (τ + 2 + m)) (ρ.actions (τ + 2 + m)) := rfl
        rw [hstep0, hstM0] at hnr0
        unfold envNext at hnr0
        simp only [coreStep_cellBit, hmEq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.false_or] at hnr0
        have hallZ : allZeroAt bits0 m = true := by
          cases hz : allZeroAt bits0 m
          · simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnr0
            exact absurd rfl hnr0
          · rfl
        exact (allZeroAt_eq_true_iff bits0 m).mp hallZ
      have hbits0_eq : ∀ j < m,
          (decodeSysAct atm eCore eAct1 deg c₁ c₂ w (ρ.actions (τ + 2 + 0 * (m + 2) + j))).1 =
            Nat.testBit 0 j := by
        intro j hj
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_testBit]
        exact hbits0_false j hj
      obtain ⟨seenN, curH, symN, hltE, hbj, hemE, hokI, hokH⟩ :=
        hrunCell 0 ha (fun _ => false) (fun _ => false) (by omega)
          (by simpa using hst2) hbits0_eq
      exact ⟨fun _ => false, fun _ => false, seenN, curH, symN, hltE, fun _ => ⟨rfl, rfl⟩,
        hbj, hemE, hokI, hokH⟩
    | succ a ih =>
      intro ha
      obtain ⟨seenP, prevP, seenN, curH, symN, hltE, -, hbj, hemE, -, -⟩ := ih (by omega)
      have hneLast : decide (a = 2 ^ m - 1) = false := decide_eq_false (by omega)
      have htauNext : τ + 2 + (a + 1) * (m + 2) = (τ + 2 + a * (m + 2) + m + 1) + 1 := by ring
      have hstNext : em (τ + 2 + (a + 1) * (m + 2)) =
          (.cellBit act.state (out.push act.output) isInit hs act.workTapes
            seenN curH (decide (a + 1 = 0)) true true true true false false,
           nextIpos, ⟨0, by omega⟩, fc.step atm w b, nextRem) := by
        rw [htauNext, hemSucc, hemE]
        unfold envNext
        simp only [coreStep_cellEmit, hneLast, Bool.not_false, ↓reduceIte, beq_iff_eq,
          show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega,
          show decide (a + 1 = 0) = false by simp]
      have hltNext : τ + 2 + (a + 1) * (m + 2) < τ_audit := by
        by_contra hge
        have heq : τ + 2 + (a + 1) * (m + 2) = τ_audit := by omega
        rw [heq] at hstNext
        have h1 := congrArg Prod.fst hstNext
        rw [haud0] at h1
        exact absurd h1 (fun h => by cases h)
      set bitsN : ℕ → Bool := fun j =>
        (decodeSysAct atm eCore eAct1 deg c₁ c₂ w
          (ρ.actions (τ + 2 + (a + 1) * (m + 2) + j))).1
      have hstreamN := atmRun_cell_bits atm eCore eAct1 deg c₁ c₂ w ρ (τ + 2 + (a + 1) * (m + 2))
        act.state (out.push act.output) isInit hs act.workTapes seenN curH false nextIpos (by
          rw [envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ _]
          change atmStateOf atm eCore eAct1 deg c₁ c₂ w (em _).1 (em _).2.1 (em _).2.2.1 = _
          rw [hstNext]; simp)
      have hincAt := hinc
      rw [ltlIncCounter_eq] at hincAt
      rw [LTL.sat_always_iff] at hincAt
      have hincA := hincAt (τ + 2 + a * (m + 2)) (Nat.zero_le _)
      rw [LTL.sat_imp, LTL.sat_and, LTL.sat_neg, LTL.sat_nextPow_iff] at hincA
      have hcsA : LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ) (τ + 2 + a * (m + 2))
          (.var propCellStart) := by
        have htr0 := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ (τ + 2 + a * (m + 2))
        have h0 := hbj 0 (Nat.zero_le m)
        have h0' : em (τ + 2 + a * (m + 2)) = _ := h0
        change ρ.states (τ + 2 + a * (m + 2)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (em _).1 (em _).2.1 (em _).2.2.1 at htr0
        rw [h0'] at htr0
        rw [atmTrace_sat_cellStart_iff atm eCore eAct1 deg c₁ c₂ w ρ htr0]
        exact ⟨trivial, rfl⟩
      have hallOnesFalse : allOnesAt a.testBit m = false := by
        cases ho : allOnesAt a.testBit m
        · rfl
        · have heq := (bitsToNat_eq_allOnes_iff a.testBit m).mpr ho
          rw [bitsToNat_testBit_of_lt (by omega)] at heq
          omega
      have hnotLastA : ¬ LTL.Sat (atmTrace atm eCore eAct1 deg c₁ c₂ w ρ)
          (τ + 2 + a * (m + 2) + m) (.var propIsLastCell) := by
        have htrM := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ
          (τ + 2 + a * (m + 2) + m)
        change ρ.states (τ + 2 + a * (m + 2) + m) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (em _).1 (em _).2.1 (em _).2.2.1 at htrM
        rw [hbj m le_rfl] at htrM
        rw [atmTrace_sat_isLastCell_cellBit atm eCore eAct1 deg c₁ c₂ w ρ htrM rfl, hallOnesFalse]
        exact Bool.false_ne_true
      have hbitsMatch := hincA ⟨hcsA, hnotLastA⟩
      rw [LTL.sat_bigAnd_iff] at hbitsMatch
      have hbitsN_eq : ∀ j < m, bitsN j = (a + 1).testBit j := by
        intro j hj
        have hφ := hbitsMatch _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        rw [LTL.sat_iff, LTL.sat_nextPow_iff, LTL.sat_nextPow_iff] at hφ
        have hstep1 : τ + 2 + a * (m + 2) + (m + 3 + j) =
            τ + 2 + (a + 1) * (m + 2) + (j + 1) := by ring
        rw [hstep1] at hφ
        have htrCur := envMemRun_tracks_state atm eCore eAct1 deg c₁ c₂ T w ρ
          (τ + 2 + a * (m + 2) + (j + 1))
        change ρ.states (τ + 2 + a * (m + 2) + (j + 1)) = atmStateOf atm eCore eAct1 deg c₁ c₂ w
          (em _).1 (em _).2.1 (em _).2.2.1 at htrCur
        rw [hbj (j + 1) (by omega)] at htrCur
        rw [atmTrace_sat_addrBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ
            (hstreamN (j + 1) (by omega)) (Nat.succ_pos j) (Nat.succ_le_of_lt hj),
          atmTrace_sat_expNextBit_cellBit atm eCore eAct1 deg c₁ c₂ w ρ
            htrCur (Nat.succ_pos j) (Nat.succ_le_of_lt hj)] at hφ
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hφ
        have hexp := expBitAt_eq_succ_testBit hallOnesFalse hj
        rw [bitsToNat_testBit_of_lt (by omega)] at hexp
        rw [hexp] at hφ
        change bitsN j = true ↔ (a + 1).testBit j = true at hφ
        cases h1 : bitsN j <;> cases h2 : (a + 1).testBit j <;> simp [h1, h2] at hφ ⊢
      obtain ⟨seenN', curH', symN', hltE', hbj', hemE', hokI', hokH'⟩ :=
        hrunCell (a + 1) ha seenN curH hltNext hstNext hbitsN_eq
      exact ⟨seenN, curH, seenN', curH', symN', hltE', fun h => absurd h (by omega),
        hbj', hemE', hokI', hokH'⟩
  -- Extract canonical `symA, headA, seenA` functions from `hcell`.
  classical
  let symA : Fin (2 ^ m) → Fin k → Option Bool := fun a =>
    (hcell a.val a.isLt).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let headA : Fin (2 ^ m) → Fin k → Bool := fun a =>
    (hcell a.val a.isLt).choose_spec.choose_spec.choose_spec.choose
  let seenA : Fin (2 ^ m) → Fin k → Bool := fun a =>
    (hcell a.val a.isLt).choose_spec.choose_spec.choose
  have hcellSpec : ∀ a : Fin (2 ^ m),
      let τa := τ + 2 + a.val * (m + 2)
      let seenP := (hcell a.val a.isLt).choose
      let prevP := (hcell a.val a.isLt).choose_spec.choose
      τa + m + 1 < τ_audit ∧
      (a.val = 0 → seenP = (fun _ => false) ∧ prevP = (fun _ => false)) ∧
      (∀ j (hj : j ≤ m),
        em (τa + j) =
          (.cellBit act.state (out.push act.output) isInit hs act.workTapes
            seenP prevP (decide (a.val = 0))
            (carryAt a.val.testBit j) (allZeroAt a.val.testBit j)
            (allOnesAt a.val.testBit j) (isCenterAt m a.val.testBit j)
            (if j = 0 then false else a.val.testBit (j - 1))
            (if j = 0 then false else expBitAt a.val.testBit (j - 1)),
           nextIpos, ⟨j, by omega⟩, fc.step atm w b, nextRem)) ∧
      em (τa + m + 1) =
        (.cellEmit act.state (out.push act.output) isInit hs act.workTapes
          (seenA a) (headA a) (symA a)
          (fun r => if headA a r then (act.workTapes r).1.getD (symA a r) else symA a r)
          (fun r => match (act.workTapes r).2 with
            | .pos => prevP r
            | .zero => headA a r
            | .neg => false)
          (decide (a.val = 2 ^ m - 1)),
         nextIpos, ⟨m + 1, by omega⟩, fc.step atm w b, nextRem) ∧
      (isInit = true → ∀ r, symA a r = none ∧ headA a r = decide (a.val = 2 ^ (m - 1))) ∧
      (∀ r, headA a r = true → symA a r = hs r) :=
    fun a => (hcell a.val a.isLt).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  -- Show `prevP a` equals `if 0 < a then headA (a - 1) else false`.
  have hprevEq : ∀ (a : Fin (2 ^ m)) (r : Fin k),
      (hcell a.val a.isLt).choose_spec.choose r =
        if h0 : 0 < a.val then headA ⟨a.val - 1, by omega⟩ r else false := by
    intro a r
    by_cases h0 : 0 < a.val
    · simp only [h0, ↓reduceDIte]
      have ha1 : a.val = (a.val - 1) + 1 := by omega
      have hspecPrev := hcellSpec ⟨a.val - 1, by omega⟩
      have hspecCur := hcellSpec a
      dsimp only at hspecPrev hspecCur
      have htauEq : τ + 2 + a.val * (m + 2) =
          (τ + 2 + (a.val - 1) * (m + 2) + m + 1) + 1 := by
        calc τ + 2 + a.val * (m + 2) = τ + 2 + ((a.val - 1) + 1) * (m + 2) := by rw [← ha1]
          _ = (τ + 2 + (a.val - 1) * (m + 2) + m + 1) + 1 := by ring
      have hneLast : decide (a.val - 1 = 2 ^ m - 1) = false :=
        decide_eq_false (by have := a.isLt; omega)
      have hfromPrev : em (τ + 2 + a.val * (m + 2)) =
          (.cellBit act.state (out.push act.output) isInit hs act.workTapes
            (seenA ⟨a.val - 1, by omega⟩) (headA ⟨a.val - 1, by omega⟩)
            false true true true true false false,
           nextIpos, ⟨0, by omega⟩, fc.step atm w b, nextRem) := by
        rw [htauEq, hemSucc, hspecPrev.2.2.2.1]
        unfold envNext
        simp only [coreStep_cellEmit, hneLast, Bool.not_false, ↓reduceIte, beq_iff_eq,
          show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = 2) by omega]
      have hcur0 := hspecCur.2.2.1 0 (Nat.zero_le m)
      have hcur0' : em (τ + 2 + a.val * (m + 2)) = _ := hcur0
      have h1 := congrArg Prod.fst (hcur0'.symm.trans hfromPrev)
      injection h1 with _ _ _ _ _ _ hp
      exact congrFun hp r
    · have ha0 : a.val = 0 := by omega
      simp only [h0, ↓reduceDIte]
      rw [((hcellSpec a).2.1 ha0).2]
  -- Finish after cell `2^m - 1`.
  have hlastLt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  have hspecLast := hcellSpec ⟨2 ^ m - 1, hlastLt⟩
  dsimp only at hspecLast
  have htauEnd : τ + atmBlockLen m = (τ + 2 + (2 ^ m - 1) * (m + 2) + m + 1) + 1 := by
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [atmBlockLen_eq]
    calc τ + (2 + 2 ^ m * (m + 2)) = τ + 2 + ((2 ^ m - 1) + 1) * (m + 2) := by
          rw [Nat.sub_add_cancel hpow]; omega
      _ = (τ + 2 + (2 ^ m - 1) * (m + 2) + m + 1) + 1 := by ring
  have hstepEnd : em (τ + atmBlockLen m) =
      envNext atm eCore eAct1 deg c₁ c₂ w T
        (em (τ + 2 + (2 ^ m - 1) * (m + 2) + m + 1))
        (ρ.actions (τ + 2 + (2 ^ m - 1) * (m + 2) + m + 1)) := by
    rw [htauEnd]; rfl
  have hleAudEnd : τ + atmBlockLen m ≤ τ_audit := by
    have h1 := hspecLast.1; rw [htauEnd]; omega
  have hnrEnd := hnotRej (τ + atmBlockLen m) hleAudEnd
  rw [hstepEnd, hspecLast.2.2.2.1] at hnrEnd
  unfold envNext at hnrEnd
  simp only [coreStep_cellEmit, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hnrEnd
  have hseenAll : decide (∀ r : Fin k, seenA ⟨2 ^ m - 1, hlastLt⟩ r = true) = true := by
    cases hsA : decide (∀ r : Fin k, seenA ⟨2 ^ m - 1, hlastLt⟩ r = true)
    · simp only [hsA, Bool.false_eq_true, ↓reduceIte] at hnrEnd
      exact absurd rfl hnrEnd
    · rfl
  refine ⟨⟨hτ1lt, hst1⟩, ⟨symA, headA, seenA, fun a ha => ?_⟩, ?_⟩
  · have hsp := hcellSpec ⟨a, ha⟩
    refine ⟨hsp.1, fun j hj => ⟨_, _, hsp.2.2.1 j hj⟩, ?_, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    have hfn : (fun r => match (act.workTapes r).2 with
          | .pos => (hcell a ha).choose_spec.choose r
          | .zero => headA ⟨a, ha⟩ r
          | .neg => false) =
        (fun r => match (act.workTapes r).2 with
          | .pos => if h0 : 0 < a then headA ⟨a - 1, by omega⟩ r else false
          | .zero => headA ⟨a, ha⟩ r
          | .neg => false) := by
      funext r
      cases (act.workTapes r).2 <;> simp [hprevEq ⟨a, ha⟩ r]
    simpa only [hfn] using hsp.2.2.2.1
  · rcases hq' : act.state with _ | qnext
    · rw [hq'] at hnrEnd
      by_cases ho : out.push act.output = .oneTrue
      · exact ho
      · simp only [hseenAll, ↓reduceIte, ho] at hnrEnd
        exact absurd rfl hnrEnd
    · have hstEnd : em (τ + atmBlockLen m) =
          (.chooseHeads qnext (out.push act.output) false, nextIpos, ⟨0, by omega⟩,
           fc.step atm w b, nextRem) := by
        rw [hstepEnd, hspecLast.2.2.2.1]
        unfold envNext
        simp only [coreStep_cellEmit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hseenAll, hq', beq_self_eq_true, beq_iff_eq, show ¬ ((1 : ℕ) = 0) by omega,
          show ¬ ((1 : ℕ) = 2) by omega]
      have hltEnd : τ + atmBlockLen m < τ_audit := by
        by_contra hge
        have heq : τ + atmBlockLen m = τ_audit := by omega
        rw [heq] at hstEnd
        have h1 := congrArg Prod.fst hstEnd
        rw [haud0] at h1
        exact absurd h1 (fun h => by cases h)
      exact ⟨hltEnd, hstEnd⟩

end

end Papers.arxiv_2307_05076
