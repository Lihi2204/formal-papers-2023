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

public import Papers.arxiv_2305_02295.Models
public import Papers.arxiv_2305_02295.Impossibility

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Solvable Eventual Pseudo-Consensus Witness (Phase-King Protocol)

Formalizes a 3-round-per-epoch Phase-King protocol (`main.tex:388`, citing Berman–Garay–Perry)
for Eli Gafni and Giuliano Losa, *"Time is not a Healer, but it Sure Makes Hindsight 20:20"*
(`arXiv:2305.02295`), witnessing that eventual pseudo-consensus IS solvable in the 1-resilient
fail-to-send model for `3 ≤ Fintype.card P` and establishing intended-domain non-vacuity of
Section 4's lemmas and main theorem.

## Main definitions

- `PhaseKingState`, `PhaseKingMsg`, `phaseKingAlg`: 3-round-per-epoch Phase-King algorithm.

## Main results

- `phaseKing_isEventualPseudoConsensus` (`main.tex:388`): for `3 ≤ Fintype.card P`, `phaseKingAlg`
  satisfies `IsEventualPseudoConsensus`.
- `fin3_phaseKing_witness`: concrete `Fin 3` witness of `IsEventualPseudoConsensus` and Section 4's
  non-deciding execution theorem.
-/

namespace Papers.arxiv_2305_02295

public section

universe u

/-- Local state of the 3-round-per-epoch Phase-King eventual pseudo-consensus algorithm. -/
@[ext] structure PhaseKingState where
  /-- Current synchronous round counter. -/
  round : ℕ
  /-- Current binary estimate. -/
  est : Bool
  /-- Grade-1 majority value computed in phase 0 of the current epoch (`round % 3 = 0`). -/
  major : Option Bool
  /-- Whether the process locked its estimate in phase 1 (`round % 3 = 1`). -/
  locked : Bool

/-- Message broadcast by `phaseKingAlg` in each round: `(est, major)`. -/
abbrev PhaseKingMsg : Type := Bool × Option Bool

/-- Count how many processes (including `q` itself) advertise estimate `b` in phase 0. -/
private def countEst {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (selfEst : Bool) (recv : P → Option PhaseKingMsg) (b : Bool) : ℕ :=
  (Finset.univ.filter fun s =>
    (if s = q then some selfEst else (recv s).map Prod.fst) = some b).card

/-- Count how many processes (including `q` itself) advertise grade-1 value `some b` in phase 1. -/
private def countMaj {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (selfMaj : Option Bool) (recv : P → Option PhaseKingMsg) (b : Bool) : ℕ :=
  (Finset.univ.filter fun s =>
    (if s = q then selfMaj else (recv s).bind Prod.snd) = some b).card

/-- Rotating phase-king schedule for epoch `k` given an enumeration `e : P ≃ Fin n`. -/
private def epochKing {P : Type u} [Fintype P] (hPos : 0 < Fintype.card P)
    (e : P ≃ Fin (Fintype.card P)) (k : ℕ) : P :=
  e.symm ⟨k % Fintype.card P, Nat.mod_lt k hPos⟩

/-- Phase-0 (`round % 3 = 0`) state update of `phaseKingAlg`. -/
private def pkPhase0 {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (st : PhaseKingState) (recv : P → Option PhaseKingMsg) : PhaseKingState :=
  let n := Fintype.card P
  let maj : Option Bool :=
    if n - 1 ≤ countEst q st.est recv true then some true
    else if n - 1 ≤ countEst q st.est recv false then some false
    else none
  ⟨st.round + 1, st.est, maj, false⟩

/-- Phase-1 (`round % 3 = 1`) state update of `phaseKingAlg`. -/
private def pkPhase1 {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (st : PhaseKingState) (recv : P → Option PhaseKingMsg) : PhaseKingState :=
  if 1 ≤ countMaj q st.major recv true then ⟨st.round + 1, true, none, true⟩
  else if 1 ≤ countMaj q st.major recv false then ⟨st.round + 1, false, none, true⟩
  else ⟨st.round + 1, st.est, none, false⟩

/-- Phase-2 (`round % 3 = 2`) state update of `phaseKingAlg`. -/
private noncomputable def pkPhase2 {P : Type u} [Fintype P] [DecidableEq P]
    (hPos : 0 < Fintype.card P) (q : P) (st : PhaseKingState)
    (recv : P → Option PhaseKingMsg) : PhaseKingState :=
  let king := epochKing hPos (Fintype.equivFin P) (st.round / 3)
  let newEst :=
    if st.locked then st.est
    else if q = king then st.est
    else match recv king with
      | some msg => msg.1
      | none => st.est
  ⟨st.round + 1, newEst, none, false⟩

/-- Phase-1 (`round % 3 = 1`) output rule of `phaseKingAlg`. -/
private def pkOutput {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (st : PhaseKingState) (recv : P → Option PhaseKingMsg) : Option Bool :=
  let n := Fintype.card P
  if st.round % 3 = 1 then
    if n - 1 ≤ countMaj q st.major recv true then some true
    else if n - 1 ≤ countMaj q st.major recv false then some false
    else none
  else none

/-- **Phase-King Eventual Pseudo-Consensus (`main.tex:388`)** for `3 ≤ Fintype.card P`:
- Phase 0 (`round % 3 = 0`): broadcast `est`; set `major := some b` if `countEst b ≥ n - 1`.
- Phase 1 (`round % 3 = 1`): broadcast `major`; lock `est := b` if `countMaj b ≥ 1`, and output
  `some b` if `countMaj b ≥ n - 1`.
- Phase 2 (`round % 3 = 2`): unlocked processes adopt `epochKing (round / 3)`'s `est`. -/
noncomputable def phaseKingAlg {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : SyncAlg P Bool PhaseKingState PhaseKingMsg where
  init _ v := ⟨0, v, none, false⟩
  send _ _ st := (st.est, st.major)
  update q _ st recv :=
    if st.round % 3 = 0 then pkPhase0 q st recv
    else if st.round % 3 = 1 then pkPhase1 q st recv
    else pkPhase2 (by omega) q st recv
  output q _ st recv := pkOutput q st recv

private theorem pk_round_eq {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) :
    ((phaseKingAlg hcard).ftsExec inp adv r q).internal.round = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let st := ((phaseKingAlg hcard).ftsExec inp adv r q).internal
    let recv := (phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2
      ((phaseKingAlg hcard).ftsExec inp adv r) q
    change (if st.round % 3 = 0 then pkPhase0 q st recv
      else if st.round % 3 = 1 then pkPhase1 q st recv
      else pkPhase2 (by omega) q st recv).round = r + 1
    split_ifs
    · exact congrArg (· + 1) ih
    · unfold pkPhase1; split_ifs <;> exact congrArg (· + 1) ih
    · exact congrArg (· + 1) ih

private theorem pk_step_phase0 {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (k : ℕ) (q : P) :
    ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q).internal =
      pkPhase0 q ((phaseKingAlg hcard).ftsExec inp adv (3 * k) q).internal
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k)).1 (adv (3 * k)).2
          ((phaseKingAlg hcard).ftsExec inp adv (3 * k)) q) := by
  let st := ((phaseKingAlg hcard).ftsExec inp adv (3 * k) q).internal
  let recv := (phaseKingAlg hcard).ftsRecv (adv (3 * k)).1 (adv (3 * k)).2
    ((phaseKingAlg hcard).ftsExec inp adv (3 * k)) q
  change (if st.round % 3 = 0 then pkPhase0 q st recv
    else if st.round % 3 = 1 then pkPhase1 q st recv
    else pkPhase2 (by omega) q st recv) = pkPhase0 q st recv
  have hMod : st.round % 3 = 0 := by rw [pk_round_eq]; omega
  rw [ite_eq_left hMod]

private theorem pk_step_phase1 {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (k : ℕ) (q : P) :
    ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) q).internal =
      pkPhase1 q ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q).internal
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k + 1)).1 (adv (3 * k + 1)).2
          ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1)) q) := by
  let st := ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q).internal
  let recv := (phaseKingAlg hcard).ftsRecv (adv (3 * k + 1)).1 (adv (3 * k + 1)).2
    ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1)) q
  change (if st.round % 3 = 0 then pkPhase0 q st recv
    else if st.round % 3 = 1 then pkPhase1 q st recv
    else pkPhase2 (by omega) q st recv) = pkPhase1 q st recv
  have hR : st.round = 3 * k + 1 := pk_round_eq hcard inp adv (3 * k + 1) q
  have h0 : ¬ (st.round % 3 = 0) := by omega
  have h1 : st.round % 3 = 1 := by omega
  rw [ite_eq_right h0, ite_eq_left h1]

private theorem pk_step_phase2 {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (k : ℕ) (q : P) :
    ((phaseKingAlg hcard).ftsExec inp adv (3 * (k + 1)) q).internal =
      pkPhase2 (by omega) q ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) q).internal
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k + 2)).1 (adv (3 * k + 2)).2
          ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2)) q) := by
  have hEq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
  rw [hEq]
  let st := ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) q).internal
  let recv := (phaseKingAlg hcard).ftsRecv (adv (3 * k + 2)).1 (adv (3 * k + 2)).2
    ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2)) q
  change (if st.round % 3 = 0 then pkPhase0 q st recv
    else if st.round % 3 = 1 then pkPhase1 q st recv
    else pkPhase2 (by omega) q st recv) = pkPhase2 (by omega) q st recv
  have hR : st.round = 3 * k + 2 := pk_round_eq hcard inp adv (3 * k + 2) q
  have h0 : ¬ (st.round % 3 = 0) := by omega
  have h1 : ¬ (st.round % 3 = 1) := by omega
  rw [ite_eq_right h0, ite_eq_right h1]

private theorem pk_countEst_le {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (c : Config P Bool PhaseKingState) (a : P) (drop : Finset P)
    (q : P) (b : Bool) :
    countEst q (c q).internal.est ((phaseKingAlg hcard).ftsRecv a drop c q) b ≤
      (Finset.univ.filter fun s => (c s).internal.est = b).card := by
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  by_cases hsq : s = q
  · subst hsq; simpa using hs
  · rw [ite_eq_right hsq] at hs
    cases hRec : (phaseKingAlg hcard).ftsRecv a drop c q s with
    | none => rw [hRec] at hs; simp at hs
    | some msg =>
      rw [hRec, Option.map_some, Option.some.injEq] at hs
      have hSend := ((phaseKingAlg hcard).ftsRecv_eq_some_iff a drop c q s msg).mp hRec
      rw [← hs, ← hSend.2.2]; rfl

private theorem pk_countMaj_le {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (c : Config P Bool PhaseKingState) (a : P) (drop : Finset P)
    (q : P) (b : Bool) :
    countMaj q (c q).internal.major ((phaseKingAlg hcard).ftsRecv a drop c q) b ≤
      (Finset.univ.filter fun s => (c s).internal.major = some b).card := by
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  by_cases hsq : s = q
  · subst hsq; simpa using hs
  · rw [ite_eq_right hsq] at hs
    cases hRec : (phaseKingAlg hcard).ftsRecv a drop c q s with
    | none => rw [hRec] at hs; simp at hs
    | some msg =>
      rw [hRec, Option.bind_some] at hs
      have hSend := ((phaseKingAlg hcard).ftsRecv_eq_some_iff a drop c q s msg).mp hRec
      rw [← hs, ← hSend.2.2]; rfl

private theorem pk_countEst_ge_of_subset {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (c : Config P Bool PhaseKingState) (a : P) (drop : Finset P)
    (q : P) (b : Bool) (S : Finset P) (hS : ∀ s ∈ S, (c s).internal.est = b) :
    (S.erase a).card ≤
      countEst q (c q).internal.est ((phaseKingAlg hcard).ftsRecv a drop c q) b := by
  apply Finset.card_le_card
  intro s hs
  rcases Finset.mem_erase.mp hs with ⟨hsa, hsS⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hsq : s = q
  · subst hsq; simp [hS s hsS]
  · rw [ite_eq_right hsq,
        (phaseKingAlg hcard).ftsRecv_of_ne_of_not_drop c hsq (fun h => hsa h.1)]
    exact congrArg some (hS s hsS)

private theorem pk_countMaj_ge_of_subset {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (c : Config P Bool PhaseKingState) (a : P) (drop : Finset P)
    (q : P) (b : Bool) (S : Finset P) (hS : ∀ s ∈ S, (c s).internal.major = some b) :
    (S.erase a).card ≤
      countMaj q (c q).internal.major ((phaseKingAlg hcard).ftsRecv a drop c q) b := by
  apply Finset.card_le_card
  intro s hs
  rcases Finset.mem_erase.mp hs with ⟨hsa, hsS⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hsq : s = q
  · subst hsq; simp [hS s hsS]
  · rw [ite_eq_right hsq,
        (phaseKingAlg hcard).ftsRecv_of_ne_of_not_drop c hsq (fun h => hsa h.1)]
    exact hS s hsS

private theorem pk_major_unique {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (k : ℕ)
    {q₁ q₂ : P} {b₁ b₂ : Bool}
    (h₁ : ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q₁).internal.major = some b₁)
    (h₂ : ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q₂).internal.major = some b₂) :
    b₁ = b₂ := by
  set c := (phaseKingAlg hcard).ftsExec inp adv (3 * k)
  have hCount : ∀ q b,
      ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q).internal.major = some b →
      Fintype.card P - 1 ≤ (Finset.univ.filter fun s => (c s).internal.est = b).card := by
    intro q b hq
    rw [pk_step_phase0] at hq
    unfold pkPhase0 at hq
    dsimp only at hq
    split_ifs at hq with ht hf
    · cases hq; exact ht.trans (pk_countEst_le hcard c _ _ q true)
    · cases hq; exact hf.trans (pk_countEst_le hcard c _ _ q false)
  have hc1 := hCount q₁ b₁ h₁
  have hc2 := hCount q₂ b₂ h₂
  by_contra hne
  have hDisj : Disjoint (Finset.univ.filter fun s => (c s).internal.est = b₁)
      (Finset.univ.filter fun s => (c s).internal.est = b₂) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    exact hne (hs1.symm.trans hs2)
  have hSum : (Finset.univ.filter fun s => (c s).internal.est = b₁).card +
      (Finset.univ.filter fun s => (c s).internal.est = b₂).card ≤ Fintype.card P := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact Finset.card_le_univ _
  omega

private theorem pk_unanimous_epoch {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (k : ℕ) (b : Bool)
    (hUnan : ∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * k) q).internal.est = b) :
    (∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) q).internal.major = some b) ∧
    (∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) q).internal.est = b ∧
      ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) q).internal.locked = true) ∧
    (∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * (k + 1)) q).internal.est = b) := by
  set c0 := (phaseKingAlg hcard).ftsExec inp adv (3 * k)
  set c1 := (phaseKingAlg hcard).ftsExec inp adv (3 * k + 1)
  set c2 := (phaseKingAlg hcard).ftsExec inp adv (3 * k + 2)
  have hMaj : ∀ q, (c1 q).internal.major = some b := by
    intro q
    rw [show c1 = (phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) from rfl, pk_step_phase0]
    unfold pkPhase0
    dsimp only
    have hGe : Fintype.card P - 1 ≤ countEst q (c0 q).internal.est
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k)).1 (adv (3 * k)).2 c0 q) b := by
      have hSub := pk_countEst_ge_of_subset hcard c0 (adv (3 * k)).1 (adv (3 * k)).2 q b
        Finset.univ (fun s _ => hUnan s)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hSub
      exact hSub
    have hZero : countEst q (c0 q).internal.est
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k)).1 (adv (3 * k)).2 c0 q) (!b) = 0 := by
      have hLe := pk_countEst_le hcard c0 (adv (3 * k)).1 (adv (3 * k)).2 q (!b)
      have hEmp : (Finset.univ.filter fun s => (c0 s).internal.est = !b) = ∅ := by
        ext s; simp [c0, hUnan s]
      rw [hEmp, Finset.card_empty] at hLe
      omega
    cases b with
    | true => rw [ite_eq_left hGe]
    | false =>
      simp only [Bool.not_false] at hZero
      have hNotT : ¬ (Fintype.card P - 1 ≤ countEst q (c0 q).internal.est
          ((phaseKingAlg hcard).ftsRecv (adv (3 * k)).1 (adv (3 * k)).2 c0 q) true) := by omega
      rw [ite_eq_right hNotT, ite_eq_left hGe]
  have hLock : ∀ q, (c2 q).internal.est = b ∧ (c2 q).internal.locked = true := by
    intro q
    rw [show c2 = (phaseKingAlg hcard).ftsExec inp adv (3 * k + 2) from rfl, pk_step_phase1]
    unfold pkPhase1
    have hGe : 1 ≤ countMaj q (c1 q).internal.major
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k + 1)).1 (adv (3 * k + 1)).2 c1 q) b := by
      have hSub := pk_countMaj_ge_of_subset hcard c1 (adv (3 * k + 1)).1 (adv (3 * k + 1)).2
        q b Finset.univ (fun s _ => hMaj s)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hSub
      omega
    have hZero : countMaj q (c1 q).internal.major
        ((phaseKingAlg hcard).ftsRecv (adv (3 * k + 1)).1 (adv (3 * k + 1)).2 c1 q) (!b) = 0 := by
      have hLe := pk_countMaj_le hcard c1 (adv (3 * k + 1)).1 (adv (3 * k + 1)).2 q (!b)
      have hEmp : (Finset.univ.filter fun s => (c1 s).internal.major = some (!b)) = ∅ := by
        ext s; simp [hMaj s]
      rw [hEmp, Finset.card_empty] at hLe
      omega
    cases b with
    | true => rw [ite_eq_left hGe]; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.not_false] at hZero
      have hNotT : ¬ (1 ≤ countMaj q (c1 q).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv (3 * k + 1)).1 (adv (3 * k + 1)).2 c1 q) true) := by
        omega
      rw [ite_eq_right hNotT, ite_eq_left hGe]; exact ⟨rfl, rfl⟩
  have hNext : ∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * (k + 1)) q).internal.est = b := by
    intro q
    rw [pk_step_phase2]
    unfold pkPhase2
    change (if (c2 q).internal.locked = true then (c2 q).internal.est else _) = b
    rw [ite_eq_left (hLock q).2, (hLock q).1]
  exact ⟨hMaj, hLock, hNext⟩

private theorem pk_unanimous_ge {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (b : Bool)
    (hUnan : ∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * k₁) q).internal.est = b) :
    ∀ q, ((phaseKingAlg hcard).ftsExec inp adv (3 * k₂) q).internal.est = b := by
  induction hk with
  | refl => exact hUnan
  | @step k _ ih => exact (pk_unanimous_epoch hcard inp adv k b ih).2.2

private theorem pk_validity_inv {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) :
    (∃ s, inp s = ((phaseKingAlg hcard).ftsExec inp adv r q).internal.est) ∧
    (∀ b, ((phaseKingAlg hcard).ftsExec inp adv r q).internal.major = some b → ∃ s, inp s = b) ∧
    (∀ b, ((phaseKingAlg hcard).ftsExec inp adv r q).out = some b → ∃ s, inp s = b) := by
  induction r generalizing q with
  | zero =>
    exact ⟨⟨q, rfl⟩, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | succ r ih =>
    set c := (phaseKingAlg hcard).ftsExec inp adv r
    have hRnd := pk_round_eq hcard inp adv r q
    have hNextInt : ((phaseKingAlg hcard).ftsExec inp adv (r + 1) q).internal =
        if (c q).internal.round % 3 = 0 then
          pkPhase0 q (c q).internal ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q)
        else if (c q).internal.round % 3 = 1 then
          pkPhase1 q (c q).internal ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q)
        else
          pkPhase2 (by omega) q (c q).internal
            ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hNextInt]
      by_cases h0 : (c q).internal.round % 3 = 0
      · rw [ite_eq_left h0]; exact (ih q).1
      · rw [ite_eq_right h0]
        by_cases h1 : (c q).internal.round % 3 = 1
        · rw [ite_eq_left h1]; unfold pkPhase1
          by_cases ht : 1 ≤ countMaj q (c q).internal.major
              ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q) true
          · rw [ite_eq_left ht]
            have hLe := ht.trans (pk_countMaj_le hcard c _ _ q true)
            rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hLe) with ⟨s, hs⟩
            exact (ih s).2.1 true (Finset.mem_filter.mp hs).2
          · rw [ite_eq_right ht]
            by_cases hf : 1 ≤ countMaj q (c q).internal.major
                ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q) false
            · rw [ite_eq_left hf]
              have hLe := hf.trans (pk_countMaj_le hcard c _ _ q false)
              rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hLe) with ⟨s, hs⟩
              exact (ih s).2.1 false (Finset.mem_filter.mp hs).2
            · rw [ite_eq_right hf]; exact (ih q).1
        · rw [ite_eq_right h1]; unfold pkPhase2
          dsimp only
          by_cases hlk : (c q).internal.locked = true
          · rw [ite_eq_left hlk]; exact (ih q).1
          · rw [ite_eq_right hlk]
            set kg := epochKing (by omega) (Fintype.equivFin P) ((c q).internal.round / 3)
            by_cases hqk : q = kg
            · rw [ite_eq_left hqk]; exact (ih q).1
            · rw [ite_eq_right hqk]
              cases hRec : (phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q kg with
              | none => exact (ih q).1
              | some msg =>
                have hSend := ((phaseKingAlg hcard).ftsRecv_eq_some_iff _ _ c q kg msg).mp hRec
                have hm1 : msg.1 = (c kg).internal.est :=
                  congrArg Prod.fst hSend.2.2.symm
                dsimp only; rw [hm1]; exact (ih kg).1
    · intro b hb
      rw [hNextInt] at hb
      by_cases h0 : (c q).internal.round % 3 = 0
      · rw [ite_eq_left h0] at hb; unfold pkPhase0 at hb; dsimp only at hb
        split_ifs at hb with ht hf
        · cases hb
          have hLe := ht.trans (pk_countEst_le hcard c _ _ q true)
          rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨s, hs⟩
          rw [← (Finset.mem_filter.mp hs).2]; exact (ih s).1
        · cases hb
          have hLe := hf.trans (pk_countEst_le hcard c _ _ q false)
          rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨s, hs⟩
          rw [← (Finset.mem_filter.mp hs).2]; exact (ih s).1
      · rw [ite_eq_right h0] at hb
        by_cases h1 : (c q).internal.round % 3 = 1
        · rw [ite_eq_left h1] at hb; unfold pkPhase1 at hb
          split_ifs at hb
        · rw [ite_eq_right h1] at hb; unfold pkPhase2 at hb; cases hb
    · intro b hb
      change writeOnce (c q).out (pkOutput q (c q).internal
        ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c q)) = some b at hb
      cases hOld : (c q).out with
      | some u =>
        rw [hOld, writeOnce_some, Option.some.injEq] at hb
        exact hb ▸ (ih q).2.2 u hOld
      | none =>
        rw [hOld, writeOnce_none] at hb
        unfold pkOutput at hb
        dsimp only at hb
        split_ifs at hb with h1 ht hf
        · cases hb
          have hLe := ht.trans (pk_countMaj_le hcard c _ _ q true)
          rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨s, hs⟩
          exact (ih s).2.1 true (Finset.mem_filter.mp hs).2
        · cases hb
          have hLe := hf.trans (pk_countMaj_le hcard c _ _ q false)
          rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨s, hs⟩
          exact (ih s).2.1 false (Finset.mem_filter.mp hs).2

private theorem pk_out_forces_unanimity {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) (b : Bool)
    (hOut : pkOutput q ((phaseKingAlg hcard).ftsExec inp adv r q).internal
      ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2
        ((phaseKingAlg hcard).ftsExec inp adv r) q) = some b) :
    ∃ k, r = 3 * k + 1 ∧
      (∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * k + 1) s).internal.major = some (!b) →
        False) ∧
      (∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * (k + 1)) s).internal.est = b) := by
  set c := (phaseKingAlg hcard).ftsExec inp adv r
  have hRnd := pk_round_eq hcard inp adv r q
  unfold pkOutput at hOut
  dsimp only at hOut
  split_ifs at hOut with hMod ht hf
  · cases hOut
    have hrEq : 3 * (r / 3) + 1 = r := by rw [hRnd] at hMod; omega
    have hLe := ht.trans (pk_countMaj_le hcard c _ _ q true)
    have hNoF : ∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major =
        some false → False := by
      rw [hrEq]; intro s hs
      rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨u, hu⟩
      have hEq := pk_major_unique hcard inp adv (r / 3)
        (by rw [hrEq]; exact (Finset.mem_filter.mp hu).2) (by rw [hrEq]; exact hs)
      cases hEq
    refine ⟨r / 3, hrEq.symm, hNoF, fun s => ?_⟩
    set S := Finset.univ.filter fun u => (c u).internal.major = some true
    have hLock : ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 2) s).internal.est = true ∧
        ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 2) s).internal.locked = true := by
      rw [pk_step_phase1]; unfold pkPhase1
      have hSub := pk_countMaj_ge_of_subset hcard c (adv r).1 (adv r).2 s true S
        (fun u hu => (Finset.mem_filter.mp hu).2)
      have hSCard : Fintype.card P - 1 ≤ S.card := hLe
      have hCardSub : Fintype.card P - 2 ≤ (S.erase (adv r).1).card := by
        by_cases hm : (adv r).1 ∈ S
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have hGe1 : 1 ≤ countMaj s
          ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv (3 * (r / 3) + 1)).1 (adv (3 * (r / 3) + 1)).2
            ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1)) s) true := by
        rw [hrEq]; change 1 ≤ countMaj s (c s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c s) true; omega
      rw [ite_eq_left hGe1]; exact ⟨rfl, rfl⟩
    rw [pk_step_phase2]; unfold pkPhase2
    simp only [hLock.2, hLock.1, ↓reduceIte]
  · cases hOut
    have hrEq : 3 * (r / 3) + 1 = r := by rw [hRnd] at hMod; omega
    have hLe := hf.trans (pk_countMaj_le hcard c _ _ q false)
    have hNoT : ∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major =
        some true → False := by
      rw [hrEq]; intro s hs
      rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨u, hu⟩
      have hEq := pk_major_unique hcard inp adv (r / 3)
        (by rw [hrEq]; exact (Finset.mem_filter.mp hu).2) (by rw [hrEq]; exact hs)
      cases hEq
    refine ⟨r / 3, hrEq.symm, hNoT, fun s => ?_⟩
    set S := Finset.univ.filter fun u => (c u).internal.major = some false
    have hLock : ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 2) s).internal.est = false ∧
        ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 2) s).internal.locked = true := by
      rw [pk_step_phase1]; unfold pkPhase1
      have hSub := pk_countMaj_ge_of_subset hcard c (adv r).1 (adv r).2 s false S
        (fun u hu => (Finset.mem_filter.mp hu).2)
      have hSCard : Fintype.card P - 1 ≤ S.card := hLe
      have hCardSub : Fintype.card P - 2 ≤ (S.erase (adv r).1).card := by
        by_cases hm : (adv r).1 ∈ S
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have hGe1 : 1 ≤ countMaj s
          ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv (3 * (r / 3) + 1)).1 (adv (3 * (r / 3) + 1)).2
            ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1)) s) false := by
        rw [hrEq]; change 1 ≤ countMaj s (c s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv r).1 (adv r).2 c s) false; omega
      have hZeroT : countMaj s
          ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv (3 * (r / 3) + 1)).1 (adv (3 * (r / 3) + 1)).2
            ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1)) s) true = 0 := by
        have hLt := pk_countMaj_le hcard ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1))
          (adv (3 * (r / 3) + 1)).1 (adv (3 * (r / 3) + 1)).2 s true
        have hEmp : (Finset.univ.filter fun u =>
            ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) u).internal.major =
              some true) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; exact hNoT u
        rw [hEmp, Finset.card_empty] at hLt; omega
      have hNotT : ¬ (1 ≤ countMaj s
          ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1) s).internal.major
          ((phaseKingAlg hcard).ftsRecv (adv (3 * (r / 3) + 1)).1 (adv (3 * (r / 3) + 1)).2
            ((phaseKingAlg hcard).ftsExec inp adv (3 * (r / 3) + 1)) s) true) := by omega
      rw [ite_eq_right hNotT, ite_eq_left hGe1]; exact ⟨rfl, rfl⟩
    rw [pk_step_phase2]; unfold pkPhase2
    simp only [hLock.2, hLock.1, ↓reduceIte]

/-- **Theorem (`main.tex:388`)**: For `3 ≤ Fintype.card P`, `phaseKingAlg hcard` solves eventual
pseudo-consensus in the 1-resilient fail-to-send model. -/
theorem phaseKing_isEventualPseudoConsensus {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) :
    IsEventualPseudoConsensus (phaseKingAlg hcard) := by
  have hPos : 0 < Fintype.card P := by omega
  have : Nonempty P := Fintype.card_pos_iff.mp hPos
  have hFirstOut : ∀ (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) (b : Bool),
      ((phaseKingAlg hcard).ftsExec inp adv r q).out = some b →
      ∃ r' < r, pkOutput q ((phaseKingAlg hcard).ftsExec inp adv r' q).internal
        ((phaseKingAlg hcard).ftsRecv (adv r').1 (adv r').2
          ((phaseKingAlg hcard).ftsExec inp adv r') q) = some b := by
    intro inp adv r
    induction r with
    | zero => intro _ _ h; cases h
    | succ r ih =>
      intro q b hb
      change writeOnce (((phaseKingAlg hcard).ftsExec inp adv r q).out) _ = some b at hb
      cases hOld : ((phaseKingAlg hcard).ftsExec inp adv r q).out with
      | some u =>
        rw [hOld, writeOnce_some, Option.some.injEq] at hb
        rcases ih q u hOld with ⟨r', hr', hOut⟩
        exact ⟨r', Nat.lt_succ_of_lt hr', hb ▸ hOut⟩
      | none =>
        rw [hOld, writeOnce_none] at hb
        exact ⟨r, Nat.lt_succ_self r, hb⟩
  have hAgree : ∀ (inp : P → Bool) (adv : FtsAdv P) (r₁ r₂ : ℕ) (p q : P) (v₁ v₂ : Bool),
      ((phaseKingAlg hcard).ftsExec inp adv r₁ p).out = some v₁ →
      ((phaseKingAlg hcard).ftsExec inp adv r₂ q).out = some v₂ → v₁ = v₂ := by
    intro inp adv r₁ r₂ p q v₁ v₂ h₁ h₂
    rcases hFirstOut inp adv r₁ p v₁ h₁ with ⟨t₁, _, ho₁⟩
    rcases hFirstOut inp adv r₂ q v₂ h₂ with ⟨t₂, _, ho₂⟩
    rcases pk_out_forces_unanimity hcard inp adv t₁ p v₁ ho₁ with ⟨k₁, ht₁, hNo₁, hUnan₁⟩
    rcases pk_out_forces_unanimity hcard inp adv t₂ q v₂ ho₂ with ⟨k₂, ht₂, hNo₂, hUnan₂⟩
    have hHelper : ∀ {k₁ k₂ : ℕ} {q : P} {v₁ v₂ : Bool}, k₁ ≤ k₂ →
        pkOutput q ((phaseKingAlg hcard).ftsExec inp adv (3 * k₂ + 1) q).internal
          ((phaseKingAlg hcard).ftsRecv (adv (3 * k₂ + 1)).1 (adv (3 * k₂ + 1)).2
            ((phaseKingAlg hcard).ftsExec inp adv (3 * k₂ + 1)) q) = some v₂ →
        (∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * k₁ + 1) s).internal.major = some (!v₁) →
          False) →
        (∀ s, ((phaseKingAlg hcard).ftsExec inp adv (3 * (k₁ + 1)) s).internal.est = v₁) →
        v₁ = v₂ := by
      intro k₁ k₂ q v₁ v₂ hle ho₂' hNo₁' hUnan₁'
      set c := (phaseKingAlg hcard).ftsExec inp adv (3 * k₂ + 1)
      have hMod : (c q).internal.round % 3 = 1 := by rw [pk_round_eq]; omega
      unfold pkOutput at ho₂'; dsimp only at ho₂'
      rw [ite_eq_left hMod] at ho₂'
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · by_contra hne
        have hv2 : v₂ = !v₁ := by cases v₁ <;> cases v₂ <;> simp_all
        subst hv2
        split_ifs at ho₂' with ht hf
        · cases v₁
          · have hLe := ht.trans (pk_countMaj_le hcard c _ _ q true)
            rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨u, hu⟩
            exact hNo₁' u (by simpa [c] using (Finset.mem_filter.mp hu).2)
          · cases ho₂'
        · cases v₁
          · cases ho₂'
          · have hLe := hf.trans (pk_countMaj_le hcard c _ _ q false)
            rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) hLe) with ⟨u, hu⟩
            exact hNo₁' u (by simpa [c] using (Finset.mem_filter.mp hu).2)
      · have hU := pk_unanimous_ge hcard inp adv (Nat.succ_le_of_lt hlt) v₁ hUnan₁'
        have hMaj := (pk_unanimous_epoch hcard inp adv k₂ v₁ hU).1
        have hZero : countMaj q (c q).internal.major
            ((phaseKingAlg hcard).ftsRecv (adv (3 * k₂ + 1)).1 (adv (3 * k₂ + 1)).2 c q) (!v₁) =
            0 := by
          have hLe := pk_countMaj_le hcard c
            (adv (3 * k₂ + 1)).1 (adv (3 * k₂ + 1)).2 q (!v₁)
          have hEmp : (Finset.univ.filter fun u => (c u).internal.major = some (!v₁)) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            dsimp only [c]; rw [hMaj u]; simp
          rw [hEmp, Finset.card_empty] at hLe; omega
        split_ifs at ho₂' with ht hf
        · cases ho₂'
          cases v₁ with
          | true => rfl
          | false => simp only [Bool.not_false] at hZero; omega
        · cases ho₂'
          cases v₁ with
          | true => simp only [Bool.not_true] at hZero; omega
          | false => rfl
    rcases le_total k₁ k₂ with hle | hle
    · exact hHelper hle (ht₂ ▸ ho₂) hNo₁ hUnan₁
    · exact (hHelper hle (ht₁ ▸ ho₁) hNo₂ hUnan₂).symm
  -- Unified Termination proof for BOTH failure-free and `p`-silent continuations!
  have hTermUnified : ∀ (c : Config P Bool PhaseKingState), FtsReachable (phaseKingAlg hcard) c →
      ∀ (p : P) (adv₁ : FtsAdv P), (∀ r, adv₁ r = (p, Finset.univ) ∨ (adv₁ r).2 = ∅) →
      ∀ q : P, ∃ r v, ((phaseKingAlg hcard).ftsExecFrom c adv₁ r q).out = some v := by
    intro c hc p adv₁ hAdv₁ q
    rcases hc with ⟨inp, adv₀, r₀, hr₀⟩
    let advAll : FtsAdv P := fun r => if r < r₀ then adv₀ r else adv₁ (r - r₀)
    have hPref : ∀ k ≤ r₀, (phaseKingAlg hcard).ftsExec inp advAll k =
        (phaseKingAlg hcard).ftsExec inp adv₀ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hlt : k < r₀ := by omega
        change (phaseKingAlg hcard).ftsStep (advAll k).1 (advAll k).2
          ((phaseKingAlg hcard).ftsExec inp advAll k) =
          (phaseKingAlg hcard).ftsStep (adv₀ k).1 (adv₀ k).2
            ((phaseKingAlg hcard).ftsExec inp adv₀ k)
        rw [ih (Nat.le_of_lt hlt)]
        simp [advAll, hlt]
    have hSuff : ∀ t, (phaseKingAlg hcard).ftsExec inp advAll (r₀ + t) =
        (phaseKingAlg hcard).ftsExecFrom c adv₁ t := by
      intro t
      rw [SyncAlg.ftsExec_add, hPref r₀ le_rfl, hr₀]
      have hShift : (fun i => advAll (r₀ + i)) = adv₁ := by
        funext i
        have hNot : ¬ (r₀ + i < r₀) := by omega
        dsimp only [advAll]
        rw [ite_eq_right hNot, Nat.add_sub_cancel_left]
      rw [hShift]
    let e := Fintype.equivFin P
    let k0 := r₀ / 3 + 1
    let k := if epochKing hPos e k0 ≠ p then k0 else k0 + 1
    have hkGe : r₀ ≤ 3 * k := by dsimp only [k, k0]; split_ifs <;> omega
    have hKingNe : epochKing hPos e k ≠ p := by
      dsimp only [k]
      split_ifs with hne
      · exact hne
      · push Not at hne
        intro hEq
        have hFin := e.symm.injective (hEq.trans hne.symm)
        have hMod : (k0 + 1) % Fintype.card P = k0 % Fintype.card P := congrArg Fin.val hFin
        have hMod1 : (k0 + 1) % Fintype.card P = (k0 % Fintype.card P + 1) % Fintype.card P := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card P)]
        have hLt := Nat.mod_lt k0 hPos
        by_cases hWrap : k0 % Fintype.card P + 1 < Fintype.card P
        · rw [hMod1, Nat.mod_eq_of_lt hWrap] at hMod; omega
        · have hEqCard : k0 % Fintype.card P + 1 = Fintype.card P := by omega
          rw [hMod1, hEqCard, Nat.mod_self] at hMod; omega
    have hAdvSpec : ∀ t ≥ r₀, advAll t = (p, Finset.univ) ∨ (advAll t).2 = ∅ := by
      intro t ht
      have hNot : ¬ (t < r₀) := by omega
      dsimp only [advAll]
      rw [ite_eq_right hNot]
      exact hAdv₁ (t - r₀)
    have hRecvNonP : ∀ t ≥ r₀, ∀ (r s : P), s ≠ r → s ≠ p →
        (phaseKingAlg hcard).ftsRecv (advAll t).1 (advAll t).2
          ((phaseKingAlg hcard).ftsExec inp advAll t) r s =
        some (((phaseKingAlg hcard).ftsExec inp advAll t s).internal.est,
          ((phaseKingAlg hcard).ftsExec inp advAll t s).internal.major) := by
      intro t ht r s hsr hsp
      rcases hAdvSpec t ht with hSil | hFF
      · rw [hSil]
        exact (phaseKingAlg hcard).ftsRecv_of_ne_of_not_drop _ hsr (fun h => hsp h.1)
      · rw [hFF]
        exact (phaseKingAlg hcard).ftsRecv_empty_drop _ _ hsr
    have hSameNonP : ∃ v : Bool, ∀ s ≠ p,
        ((phaseKingAlg hcard).ftsExec inp advAll (3 * (k + 1)) s).internal.est = v := by
      set c1 := (phaseKingAlg hcard).ftsExec inp advAll (3 * k + 1)
      set c2 := (phaseKingAlg hcard).ftsExec inp advAll (3 * k + 2)
      have hCountEq : ∀ r₁ r₂, r₁ ≠ p → r₂ ≠ p → ∀ b : Bool,
          countMaj r₁ (c1 r₁).internal.major
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 r₁) b =
          countMaj r₂ (c1 r₂).internal.major
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 r₂)
            b := by
        intro r₁ r₂ hr₁ hr₂ b
        unfold countMaj; congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hAdvSpec (3 * k + 1) (by omega) with hSil | hFF
        · by_cases hsp : s = p
          · subst hsp
            rw [hSil, ite_eq_right (Ne.symm hr₁), ite_eq_right (Ne.symm hr₂),
              (phaseKingAlg hcard).ftsRecv_univ_drop, (phaseKingAlg hcard).ftsRecv_univ_drop]
          · have hv1 : (if s = r₁ then (c1 r₁).internal.major
                else ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2
                  c1 r₁ s).bind Prod.snd) = (c1 s).internal.major := by
              by_cases h1 : s = r₁
              · subst h1; simp
              · rw [ite_eq_right h1]
                dsimp only [c1]
                rw [hRecvNonP (3 * k + 1) (by omega) r₁ s h1 hsp]; rfl
            have hv2 : (if s = r₂ then (c1 r₂).internal.major
                else ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2
                  c1 r₂ s).bind Prod.snd) = (c1 s).internal.major := by
              by_cases h2 : s = r₂
              · subst h2; simp
              · rw [ite_eq_right h2]
                dsimp only [c1]
                rw [hRecvNonP (3 * k + 1) (by omega) r₂ s h2 hsp]; rfl
            rw [hv1, hv2]
        · have hv1 : (if s = r₁ then (c1 r₁).internal.major
              else ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2
                c1 r₁ s).bind Prod.snd) = (c1 s).internal.major := by
            by_cases h1 : s = r₁
            · subst h1; simp
            · rw [ite_eq_right h1, hFF, (phaseKingAlg hcard).ftsRecv_empty_drop _ _ h1]; rfl
          have hv2 : (if s = r₂ then (c1 r₂).internal.major
              else ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2
                c1 r₂ s).bind Prod.snd) = (c1 s).internal.major := by
            by_cases h2 : s = r₂
            · subst h2; simp
            · rw [ite_eq_right h2, hFF, (phaseKingAlg hcard).ftsRecv_empty_drop _ _ h2]; rfl
          rw [hv1, hv2]
      let kg := epochKing hPos e k
      by_cases hT : 1 ≤ countMaj kg (c1 kg).internal.major
          ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 kg) true
      · refine ⟨true, fun s hsp => ?_⟩
        have hTs : 1 ≤ countMaj s (c1 s).internal.major
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 s)
            true := (hCountEq s kg hsp hKingNe true).symm ▸ hT
        have hC2 : (c2 s).internal.est = true ∧ (c2 s).internal.locked = true := by
          rw [show c2 = (phaseKingAlg hcard).ftsExec inp advAll (3 * k + 2) from rfl,
            pk_step_phase1]
          unfold pkPhase1; rw [ite_eq_left hTs]; exact ⟨rfl, rfl⟩
        rw [pk_step_phase2]; unfold pkPhase2
        change (if (c2 s).internal.locked = true then (c2 s).internal.est else _) = true
        rw [ite_eq_left hC2.2, hC2.1]
      · by_cases hF : 1 ≤ countMaj kg (c1 kg).internal.major
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 kg)
            false
        · refine ⟨false, fun s hsp => ?_⟩
          have hNotTs : ¬ (1 ≤ countMaj s (c1 s).internal.major
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 s)
              true) := fun h => hT ((hCountEq s kg hsp hKingNe true) ▸ h)
          have hFs : 1 ≤ countMaj s (c1 s).internal.major
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 s)
              false := (hCountEq s kg hsp hKingNe false).symm ▸ hF
          have hC2 : (c2 s).internal.est = false ∧ (c2 s).internal.locked = true := by
            rw [show c2 = (phaseKingAlg hcard).ftsExec inp advAll (3 * k + 2) from rfl,
              pk_step_phase1]
            unfold pkPhase1; rw [ite_eq_right hNotTs, ite_eq_left hFs]; exact ⟨rfl, rfl⟩
          rw [pk_step_phase2]; unfold pkPhase2
          change (if (c2 s).internal.locked = true then (c2 s).internal.est else _) = false
          rw [ite_eq_left hC2.2, hC2.1]
        · refine ⟨(c2 kg).internal.est, fun s hsp => ?_⟩
          have hNotTs : ¬ (1 ≤ countMaj s (c1 s).internal.major
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 s)
              true) := fun h => hT ((hCountEq s kg hsp hKingNe true) ▸ h)
          have hNotFs : ¬ (1 ≤ countMaj s (c1 s).internal.major
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k + 1)).1 (advAll (3 * k + 1)).2 c1 s)
              false) := fun h => hF ((hCountEq s kg hsp hKingNe false) ▸ h)
          have hUnl : (c2 s).internal.locked = false := by
            rw [show c2 = (phaseKingAlg hcard).ftsExec inp advAll (3 * k + 2) from rfl,
              pk_step_phase1]
            unfold pkPhase1; rw [ite_eq_right hNotTs, ite_eq_right hNotFs]
          rw [pk_step_phase2]; unfold pkPhase2; dsimp only
          have hDiv : ((phaseKingAlg hcard).ftsExec inp advAll (3 * k + 2) s).internal.round / 3 =
              k := by rw [pk_round_eq]; omega
          dsimp only [c2] at hUnl
          simp only [hUnl, Bool.false_eq_true, ↓reduceIte, hDiv]
          by_cases hsk : s = kg
          · subst hsk
            change (if kg = kg then (c2 kg).internal.est else _) = (c2 kg).internal.est
            rw [ite_eq_left rfl]
          · simp only [show s ≠ epochKing hPos (Fintype.equivFin P) k from hsk, ↓reduceIte]
            rw [hRecvNonP (3 * k + 2) (by omega) s kg (Ne.symm hsk) hKingNe]
    rcases hSameNonP with ⟨v, hv⟩
    let k' := k + 1
    set d0 := (phaseKingAlg hcard).ftsExec inp advAll (3 * k')
    set d1 := (phaseKingAlg hcard).ftsExec inp advAll (3 * k' + 1)
    have hAllMaj : ∀ r : P, (d1 r).internal.major = some v := by
      intro r
      rw [show d1 = (phaseKingAlg hcard).ftsExec inp advAll (3 * k' + 1) from rfl, pk_step_phase0]
      unfold pkPhase0; dsimp only
      have hCountGe : Fintype.card P - 1 ≤ countEst r (d0 r).internal.est
          ((phaseKingAlg hcard).ftsRecv (advAll (3 * k')).1 (advAll (3 * k')).2 d0 r) v := by
        have hSub : (Finset.univ.erase p : Finset P) ⊆ Finset.univ.filter fun s =>
            (if s = r then some (d0 r).internal.est else
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k')).1 (advAll (3 * k')).2 d0 r s).map
                Prod.fst) = some v := by
          intro s hs
          have hsp : s ≠ p := (Finset.mem_erase.mp hs).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hsr : s = r
          · subst hsr; simp [d0, hv s hsp]
          · simp [hsr, hRecvNonP (3 * k') (by omega) r s hsr hsp, d0, hv s hsp]
        have hCard := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hCard
        exact hCard
      have hCountOpp : countEst r (d0 r).internal.est
          ((phaseKingAlg hcard).ftsRecv (advAll (3 * k')).1 (advAll (3 * k')).2 d0 r) (!v) ≤ 1 := by
        have hLe := pk_countEst_le hcard d0 (advAll (3 * k')).1 (advAll (3 * k')).2 r (!v)
        have hSub : (Finset.univ.filter fun s => (d0 s).internal.est = !v) ⊆ {p} := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hs ⊢
          by_contra hsp
          have hEq := (hv s hsp).symm.trans hs
          cases v <;> cases hEq
        exact hLe.trans ((Finset.card_le_card hSub).trans (by simp))
      cases v with
      | true => rw [ite_eq_left hCountGe]
      | false =>
        simp only [Bool.not_false] at hCountOpp
        have hNotT : ¬ (Fintype.card P - 1 ≤ countEst r (d0 r).internal.est
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k')).1 (advAll (3 * k')).2 d0 r) true) := by
          omega
        rw [ite_eq_right hNotT, ite_eq_left hCountGe]
    have hOutQ : pkOutput q (d1 q).internal
        ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 d1 q) =
        some v := by
      unfold pkOutput; dsimp only
      have hM1 : (d1 q).internal.round % 3 = 1 := by rw [pk_round_eq]; omega
      rw [ite_eq_left hM1]
      have hGe : Fintype.card P - 1 ≤ countMaj q (d1 q).internal.major
          ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 d1 q)
          v := by
        have hSub : (Finset.univ.erase p : Finset P) ⊆ Finset.univ.filter fun s =>
            (if s = q then (d1 q).internal.major else
              ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 d1 q
                s).bind Prod.snd) = some v := by
          intro s hs
          have hsp : s ≠ p := (Finset.mem_erase.mp hs).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hsq : s = q
          · subst hsq; simp [hAllMaj s]
          · rw [ite_eq_right hsq]; dsimp only [d1]
            rw [hRecvNonP (3 * k' + 1) (by omega) q s hsq hsp]
            exact hAllMaj s
        have hCard := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hCard
        exact hCard
      have hZeroOpp : countMaj q (d1 q).internal.major
          ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 d1 q)
          (!v) = 0 := by
        have hLe := pk_countMaj_le hcard d1
          (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 q (!v)
        have hEmp : (Finset.univ.filter fun s => (d1 s).internal.major = some (!v)) = ∅ := by
          ext s; simp [hAllMaj s]
        rw [hEmp, Finset.card_empty] at hLe; omega
      cases v with
      | true => rw [ite_eq_left hGe]
      | false =>
        simp only [Bool.not_false] at hZeroOpp
        have hNotT : ¬ (Fintype.card P - 1 ≤ countMaj q (d1 q).internal.major
            ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1 (advAll (3 * k' + 1)).2 d1 q)
            true) := by omega
        rw [ite_eq_right hNotT, ite_eq_left hGe]
    have hAtTarget :
        (((phaseKingAlg hcard).ftsExec inp advAll (3 * k' + 2) q).out).isSome = true := by
      change (writeOnce (d1 q).out (pkOutput q (d1 q).internal
        ((phaseKingAlg hcard).ftsRecv (advAll (3 * k' + 1)).1
          (advAll (3 * k' + 1)).2 d1 q))).isSome = true
      rw [hOutQ]
      cases (d1 q).out <;> rfl
    rcases Option.isSome_iff_exists.mp hAtTarget with ⟨w, hw⟩
    have hEqR : 3 * k' + 2 = r₀ + (3 * k' + 2 - r₀) := by omega
    rw [hEqR, hSuff] at hw
    exact ⟨3 * k' + 2 - r₀, w, hw⟩
  refine ⟨hAgree, fun inp adv r p v hv => (pk_validity_inv hcard inp adv r p).2.2 v hv, ?_, ?_⟩
  · intro c hc adv₁ hff q
    exact hTermUnified c hc (Classical.arbitrary P) adv₁ (fun r => Or.inr (hff r)) q
  · intro c hc adv₁ h1s q
    rcases h1s with ⟨p, hp⟩
    rw [eq_pSilentAdv_of_isPSilent hp]
    exact hTermUnified c hc p (pSilentAdv p) (fun _ => Or.inl rfl) q

/-- Concrete intended-domain non-vacuity witness on `Fin 3`: `phaseKingAlg` satisfies
`IsEventualPseudoConsensus`, and by Section 4's Main Theorem has an infinite non-deciding
execution. -/
theorem fin3_phaseKing_witness :
    let h3 : 3 ≤ Fintype.card (Fin 3) := by simp
    IsEventualPseudoConsensus (phaseKingAlg h3) ∧
      ∃ (inp : Fin 3 → Bool) (adv : FtsAdv (Fin 3)),
        ∀ (r : ℕ) (q : Fin 3), ((phaseKingAlg h3).ftsExec inp adv r q).out = none := by
  have h3 : 3 ≤ Fintype.card (Fin 3) := by simp
  have hPC := phaseKing_isEventualPseudoConsensus h3
  exact ⟨hPC, exists_nonDeciding_exec_of_eventualPseudoConsensus (by omega) hPC⟩

end

end Papers.arxiv_2305_02295
