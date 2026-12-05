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
# Case-1 Counterexample, Sharpness, and Model Non-Vacuity Witnesses

Provides formal Case-1 counterexamples and sharpness/non-vacuity witnesses for Eli Gafni and
Giuliano Losa, *"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`):

## Main definitions

- `TwoRoundState`, `TwoRoundMsg`, `twoRoundLiteralAlg`: a 2-round fail-to-send protocol for
  `2 ≤ Fintype.card P` refuting the literal global-from-`c₁` reading of `main.tex:370-384, 438-475`.
- `anyInputTask`: trivial downward-closed colorless task (`O.Nonempty ∧ O ⊆ I`).

## Main results

- `twoRoundLiteral_isLiteralPseudoConsensus`, `twoRoundLiteral_every_exec_decides`,
  `twoRoundLiteral_l3_false`: formal Case-1 refutation showing that literal global-from-`c₁`
  pseudo-consensus admits a 2-round protocol that decides in every execution and falsifies
  Lemma `l3` (`main.tex:438-442`) and the literal Main Theorem (`main.tex:370, 473-475`).
- `fin1_solvesConsensus_fts`: sharpness witness showing `2 ≤ Fintype.card P` is tight for
  `not_solvesConsensus_fts`.
- `anyInputTask_solved_all_models`: non-vacuity witness showing all four models solve nontrivial
  colorless tasks.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Part 1: Case-1 Counterexample to Literal Global-from-`c₁` Pseudo-Consensus -/

/-- Local state of the 2-round literal pseudo-consensus counterexample
(`main.tex:370-384, 438-475`). -/
@[ext] structure TwoRoundState (P : Type u) where
  /-- Current synchronous round number (`0`, `1`, `2`, ...). -/
  round : ℕ
  /-- The unique other process missed in round `0` (`none` if none was missed). -/
  missed1 : Option P
  /-- Learned input value of `p₀` (exact whenever `missed1 ≠ some p₀`). -/
  val0 : Bool
  /-- Learned input value of `p₁` (exact whenever `missed1 = none ∨ missed1 = some p₀`). -/
  val1 : Bool

/-- Message broadcast by `twoRoundLiteralAlg`: `(ownInput, missed1)`. -/
abbrev TwoRoundMsg (P : Type u) : Type u := Bool × Option P

/-- Deterministic helper picking the unique process missed in round `0`, if any. -/
private noncomputable def findMissed {P : Type u} [Fintype P] [DecidableEq P]
    (q : P) (recv : P → Option (TwoRoundMsg P)) : Option P :=
  (Finset.univ.toList.filter fun s => decide (s ≠ q ∧ (recv s).isNone)).head?

private theorem findMissed_eq_some_iff {P : Type u} [Fintype P] [DecidableEq P]
    {a q : P} {drop : Finset P} {c : Config P Bool (TwoRoundState P)}
    (A : SyncAlg P Bool (TwoRoundState P) (TwoRoundMsg P)) :
    findMissed q (A.ftsRecv a drop c q) = if a ≠ q ∧ q ∈ drop then some a else none := by
  unfold findMissed
  by_cases h : a ≠ q ∧ q ∈ drop
  · rw [ite_eq_left h]
    have hOnly : ∀ s, (decide (s ≠ q ∧ (A.ftsRecv a drop c q s).isNone) = true) ↔ s = a := by
      intro s
      by_cases hsq : s = q
      · simp [hsq, h.1.symm]
      · by_cases hsa : s = a
        · subst hsa; rw [A.ftsRecv_of_drop c h.2]; simp [hsq]
        · rw [A.ftsRecv_of_ne_of_not_drop c hsq (fun hd => hsa hd.1)]; simp [hsq, hsa]
    have hMem : a ∈ Finset.univ.toList.filter
        (fun s => decide (s ≠ q ∧ (A.ftsRecv a drop c q s).isNone)) :=
      List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ a), (hOnly a).mpr rfl⟩
    cases hL : Finset.univ.toList.filter
        (fun s => decide (s ≠ q ∧ (A.ftsRecv a drop c q s).isNone)) with
    | nil => rw [hL] at hMem; cases hMem
    | cons hd tl =>
      have hhd : hd ∈ Finset.univ.toList.filter
          (fun s => decide (s ≠ q ∧ (A.ftsRecv a drop c q s).isNone)) := by
        rw [hL]; exact List.mem_cons_self ..
      have hEq := (hOnly hd).mp (List.mem_filter.mp hhd).2
      rw [hEq]; rfl
  · rw [ite_eq_right h]
    have hNil : Finset.univ.toList.filter
        (fun s => decide (s ≠ q ∧ (A.ftsRecv a drop c q s).isNone)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro s hs
      have hT := (List.mem_filter.mp hs).2
      rw [decide_eq_true_eq] at hT
      rcases hT with ⟨hsq, hNone⟩
      have hNot : ¬ (s = a ∧ q ∈ drop) := by
        rintro ⟨rfl, hqd⟩; exact h ⟨hsq, hqd⟩
      rw [A.ftsRecv_of_ne_of_not_drop c hsq hNot] at hNone
      simp at hNone
    rw [hNil]; rfl

/-- Update rule of `twoRoundLiteralAlg`. -/
private noncomputable def trUpdate {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ p₁ q : P) (v : Bool) (st : TwoRoundState P)
    (recv : P → Option (TwoRoundMsg P)) : TwoRoundState P :=
  if st.round = 0 then
    let m := findMissed q recv
    let v0 := if q = p₀ then v else match recv p₀ with | some msg => msg.1 | none => v
    let v1 := if q = p₁ then v else match recv p₁ with | some msg => msg.1 | none => v
    ⟨1, m, v0, v1⟩
  else
    ⟨st.round + 1, st.missed1, st.val0, st.val1⟩

/-- Output rule of `twoRoundLiteralAlg` (only fires at `round = 1`). -/
private def trOutput {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ q : P) (st : TwoRoundState P)
    (recv : P → Option (TwoRoundMsg P)) : Option Bool :=
  if st.round = 1 then
    match st.missed1 with
    | none =>
      if q = p₀ ∧ ∀ j : P, j ≠ p₀ → (recv j).bind Prod.snd = some p₀ then
        some st.val1
      else
        some st.val0
    | some s =>
      if (recv s).isNone ∧ ∀ j : P, j ≠ q → j ≠ s → (recv j).bind Prod.snd = some s then
        if s = p₀ then some st.val1 else some st.val0
      else
        none
  else
    none

/-- **Case-1 Counterexample (`main.tex:370, 374-384, 438-442, 473-475`)**: for any `P` with two
distinct processes `p₀ ≠ p₁`, this 2-round fail-to-send algorithm satisfies Agreement and Validity
in ALL executions and terminates in 2 rounds in ALL globally failure-free and ALL globally 1-silent
executions (`IsLiteralPseudoConsensus`), yet EVERY execution has a deciding process (namely the
round-0 omitted sender `a₀`), and NO 1-step successor of a `p₀`-dependent initial configuration is
`q`-dependent for any `q`. -/
noncomputable def twoRoundLiteralAlg {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ p₁ : P) : SyncAlg P Bool (TwoRoundState P) (TwoRoundMsg P) where
  init _ v := ⟨0, none, v, v⟩
  send _ v st := (v, st.missed1)
  update q v st recv := trUpdate p₀ p₁ q v st recv
  output q _ st recv := trOutput p₀ q st recv

private theorem tr_ftsRecv_eq {P : Type u} [Fintype P] [DecidableEq P]
    {p₀ p₁ a q s : P} {drop : Finset P} {c : Config P Bool (TwoRoundState P)}
    (hsq : s ≠ q) (hnd : ¬ (s = a ∧ q ∈ drop)) :
    (twoRoundLiteralAlg p₀ p₁).ftsRecv a drop c q s =
      some ((c s).input, (c s).internal.missed1) :=
  (twoRoundLiteralAlg p₀ p₁).ftsRecv_of_ne_of_not_drop c hsq hnd

private theorem tr_round_eq {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ p₁ : P) (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) :
    ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv r q).internal.round = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (trUpdate p₀ p₁ q _ ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv r q).internal _).round =
      r + 1
    unfold trUpdate
    by_cases h0 : ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv r q).internal.round = 0
    · rw [ite_eq_left h0]; dsimp only; omega
    · rw [ite_eq_right h0]; dsimp only; omega

private theorem tr_round0 {P : Type u} [Fintype P] [DecidableEq P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (inp : P → Bool) (adv : FtsAdv P) (q : P) :
    let st := ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1 q).internal
    st.round = 1 ∧
    st.missed1 = (if (adv 0).1 ≠ q ∧ q ∈ (adv 0).2 then some (adv 0).1 else none) ∧
    (st.missed1 ≠ some p₀ → st.val0 = inp p₀) ∧
    ((st.missed1 = none ∨ st.missed1 = some p₀) → st.val1 = inp p₁) := by
  set A := twoRoundLiteralAlg p₀ p₁
  have hMiss : findMissed q (A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q) =
      if (adv 0).1 ≠ q ∧ q ∈ (adv 0).2 then some (adv 0).1 else none :=
    findMissed_eq_some_iff A
  refine ⟨rfl, hMiss, ?_, ?_⟩
  · intro hNotM0
    change (if q = p₀ then inp q else
      match A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q p₀ with
      | some msg => msg.1 | none => inp q) = inp p₀
    by_cases hq0 : q = p₀
    · subst hq0; simp
    · rw [ite_eq_right hq0]
      have hNotDrop : ¬ (p₀ = (adv 0).1 ∧ q ∈ (adv 0).2) := by
        rintro ⟨hEq, hqd⟩
        apply hNotM0
        have hM : findMissed q (A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q) = some p₀ := by
          rw [findMissed_eq_some_iff A, ← hEq, ite_eq_left ⟨Ne.symm hq0, hqd⟩]
        exact hM
      have hRec : A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q p₀ =
          some (inp p₀, none) := by
        simpa [A, twoRoundLiteralAlg] using
          tr_ftsRecv_eq (p₀ := p₀) (p₁ := p₁) (c := A.initConfig inp) (Ne.symm hq0) hNotDrop
      rw [hRec]
  · intro hCase
    change (if q = p₁ then inp q else
      match A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q p₁ with
      | some msg => msg.1 | none => inp q) = inp p₁
    by_cases hq1 : q = p₁
    · subst hq1; simp
    · rw [ite_eq_right hq1]
      have hNotDrop : ¬ (p₁ = (adv 0).1 ∧ q ∈ (adv 0).2) := by
        rintro ⟨hEq, hqd⟩
        have hM : findMissed q (A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q) = some p₁ := by
          rw [findMissed_eq_some_iff A, ← hEq, ite_eq_left ⟨Ne.symm hq1, hqd⟩]
        rcases hCase with hN | h0
        · exact Option.some_ne_none _ (hM.symm.trans hN)
        · exact hne (Option.some.inj (hM.symm.trans h0)).symm
      have hRec : A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q p₁ =
          some (inp p₁, none) := by
        simpa [A, twoRoundLiteralAlg] using
          tr_ftsRecv_eq (p₀ := p₀) (p₁ := p₁) (c := A.initConfig inp) (Ne.symm hq1) hNotDrop
      rw [hRec]

private theorem tr_out_eq_round2 {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ p₁ : P) (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (q : P) (v : Bool)
    (h : ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv r q).out = some v) :
    ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 2 q).out = some v := by
  set A := twoRoundLiteralAlg p₀ p₁
  have hOut1 : (A.ftsExec inp adv 1 q).out = none := by
    change writeOnce none (trOutput p₀ q ⟨0, none, inp q, inp q⟩
      (A.ftsRecv (adv 0).1 (adv 0).2 (A.initConfig inp) q)) = none
    rfl
  have hConst : ∀ t, (A.ftsExec inp adv (2 + t) q).out = (A.ftsExec inp adv 2 q).out := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← Nat.add_assoc]
      change writeOnce (A.ftsExec inp adv (2 + t) q).out
        (trOutput p₀ q (A.ftsExec inp adv (2 + t) q).internal
          (A.ftsRecv (adv (2 + t)).1 (adv (2 + t)).2 (A.ftsExec inp adv (2 + t)) q)) =
        (A.ftsExec inp adv 2 q).out
      have hRnd : (A.ftsExec inp adv (2 + t) q).internal.round = 2 + t :=
        tr_round_eq p₀ p₁ inp adv (2 + t) q
      have hNe1 : ¬ ((A.ftsExec inp adv (2 + t) q).internal.round = 1) := by omega
      have hOutNone : trOutput p₀ q (A.ftsExec inp adv (2 + t) q).internal
          (A.ftsRecv (adv (2 + t)).1 (adv (2 + t)).2 (A.ftsExec inp adv (2 + t)) q) = none := by
        unfold trOutput; rw [ite_eq_right hNe1]
      rw [hOutNone, writeOnce_right_none, ih]
  match r with
  | 0 => cases h
  | 1 => rw [hOut1] at h; cases h
  | r' + 2 => rw [show r' + 2 = 2 + r' by omega, hConst r'] at h; exact h

private theorem tr_out2_eq_trOutput {P : Type u} [Fintype P] [DecidableEq P]
    (p₀ p₁ : P) (inp : P → Bool) (adv : FtsAdv P) (q : P) :
    ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 2 q).out =
      trOutput p₀ q ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1 q).internal
        ((twoRoundLiteralAlg p₀ p₁).ftsRecv (adv 1).1 (adv 1).2
          ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1) q) := by
  have hOut1 : ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1 q).out = none := by
    change writeOnce none (trOutput p₀ q ⟨0, none, inp q, inp q⟩
      ((twoRoundLiteralAlg p₀ p₁).ftsRecv (adv 0).1 (adv 0).2
        ((twoRoundLiteralAlg p₀ p₁).initConfig inp) q)) = none
    rfl
  change writeOnce ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1 q).out
    (trOutput p₀ q ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1 q).internal
      ((twoRoundLiteralAlg p₀ p₁).ftsRecv (adv 1).1 (adv 1).2
        ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 1) q)) = _
  rw [hOut1, writeOnce_none]

/-- **Case-1 Counterexample Part A**: `twoRoundLiteralAlg p₀ p₁` satisfies literal global-from-`c₁`
pseudo-consensus (`main.tex:382-384`) for every `p₀ ≠ p₁`. -/
theorem twoRoundLiteral_isLiteralPseudoConsensus {P : Type u} [Fintype P] [DecidableEq P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) :
    IsLiteralPseudoConsensus (twoRoundLiteralAlg p₀ p₁) := by
  set A := twoRoundLiteralAlg p₀ p₁
  have hOut2Spec : ∀ (inp : P → Bool) (adv : FtsAdv P) (q : P) (v : Bool),
      (A.ftsExec inp adv 2 q).out = some v →
      (v = inp p₀ ∨ v = inp p₁) ∧
      (v = inp p₁ → (∀ j ≠ p₀, (A.ftsExec inp adv 1 j).internal.missed1 = some p₀ ∧
        (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) p₀ j).bind Prod.snd = some p₀) ∨
        v = inp p₀) := by
    intro inp adv q v hv
    rw [tr_out2_eq_trOutput] at hv
    have hr0 := tr_round0 hne inp adv q
    unfold trOutput at hv
    rw [ite_eq_left hr0.1] at hv
    cases hM : (A.ftsExec inp adv 1 q).internal.missed1 with
    | none =>
      rw [hM] at hv; dsimp only at hv
      by_cases hCond : q = p₀ ∧ ∀ j : P, j ≠ p₀ →
          (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) q j).bind Prod.snd = some p₀
      · rw [ite_eq_left hCond, Option.some.injEq] at hv
        have hv1 : (A.ftsExec inp adv 1 q).internal.val1 = inp p₁ := hr0.2.2.2 (Or.inl hM)
        rw [← hv, hv1]
        refine ⟨Or.inr rfl, fun _ => Or.inl fun j hjp => ?_⟩
        have hRec := hCond.2 j hjp
        rw [hCond.1] at hRec
        refine ⟨?_, hRec⟩
        cases hR : A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) p₀ j with
        | none => rw [hR] at hRec; cases hRec
        | some msg =>
          rw [hR, Option.bind_some] at hRec
          have hSend := (A.ftsRecv_eq_some_iff _ _ _ p₀ j msg).mp hR
          rw [← hRec, ← hSend.2.2]; rfl
      · rw [ite_eq_right hCond, Option.some.injEq] at hv
        have hv0 : (A.ftsExec inp adv 1 q).internal.val0 = inp p₀ :=
          hr0.2.2.1 (by rw [hM]; simp)
        rw [← hv, hv0]
        exact ⟨Or.inl rfl, fun _ => Or.inr rfl⟩
    | some s =>
      rw [hM] at hv; dsimp only at hv
      by_cases hCond : (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) q s).isNone ∧
          ∀ j : P, j ≠ q → j ≠ s →
            (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) q j).bind Prod.snd = some s
      · rw [ite_eq_left hCond] at hv
        by_cases hsp0 : s = p₀
        · rw [ite_eq_left hsp0, Option.some.injEq] at hv
          subst s
          have hv1 : (A.ftsExec inp adv 1 q).internal.val1 = inp p₁ := hr0.2.2.2 (Or.inr hM)
          rw [← hv, hv1]
          refine ⟨Or.inr rfl, fun _ => Or.inl ?_⟩
          have hqp0 : q ≠ p₀ := by
            have := hr0.2.1; rw [hM] at this
            by_cases hD : (adv 0).1 ≠ q ∧ q ∈ (adv 0).2
            · rw [ite_eq_left hD, Option.some.injEq] at this; rw [this]; exact hD.1.symm
            · rw [ite_eq_right hD] at this; cases this
          have hAdv1 : (adv 1).1 = p₀ := by
            have hNone : A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) q p₀ = none :=
              Option.isNone_iff_eq_none.mp hCond.1
            rcases (A.ftsRecv_eq_none_iff _ _ _ q p₀).mp hNone with hEq | ⟨hEq, _⟩
            · exact absurd hEq.symm hqp0
            · exact hEq.symm
          intro j hjp
          have hMissJ : (A.ftsExec inp adv 1 j).internal.missed1 = some p₀ := by
            by_cases hjq : j = q
            · subst hjq; exact hM
            · have hRecJ := hCond.2 j hjq hjp
              have hNotDrop : ¬ (j = (adv 1).1 ∧ q ∈ (adv 1).2) := by
                rintro ⟨hEq, _⟩; exact hjp (hEq.trans hAdv1)
              have hVal : A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) q j =
                  some ((A.ftsExec inp adv 1 j).input, (A.ftsExec inp adv 1 j).internal.missed1) :=
                tr_ftsRecv_eq hjq hNotDrop
              rw [hVal] at hRecJ; exact hRecJ
          have hNotDrop0 : ¬ (j = (adv 1).1 ∧ p₀ ∈ (adv 1).2) := by
            rintro ⟨hEq, _⟩; exact hjp (hEq.trans hAdv1)
          have hRecP0 :
              (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) p₀ j).bind Prod.snd =
                some p₀ := by
            rw [tr_ftsRecv_eq hjp hNotDrop0]; exact hMissJ
          exact ⟨hMissJ, hRecP0⟩
        · rw [ite_eq_right hsp0, Option.some.injEq] at hv
          have hv0 : (A.ftsExec inp adv 1 q).internal.val0 = inp p₀ :=
            hr0.2.2.1 (by rw [hM]; exact fun h => hsp0 (Option.some.inj h))
          rw [← hv, hv0]
          exact ⟨Or.inl rfl, fun _ => Or.inr rfl⟩
      · rw [ite_eq_right hCond] at hv; cases hv
  have hAgree : ∀ (inp : P → Bool) (adv : FtsAdv P) (r₁ r₂ : ℕ) (p q : P) (v₁ v₂ : Bool),
      (A.ftsExec inp adv r₁ p).out = some v₁ → (A.ftsExec inp adv r₂ q).out = some v₂ →
        v₁ = v₂ := by
    intro inp adv r₁ r₂ p q v₁ v₂ h₁ h₂
    have h1' := tr_out_eq_round2 p₀ p₁ inp adv r₁ p v₁ h₁
    have h2' := tr_out_eq_round2 p₀ p₁ inp adv r₂ q v₂ h₂
    have hNo0WhenAll : (∀ j ≠ p₀, (A.ftsExec inp adv 1 j).internal.missed1 = some p₀ ∧
        (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) p₀ j).bind Prod.snd = some p₀) →
        ∀ u w, (A.ftsExec inp adv 2 u).out = some w → w = inp p₁ := by
      intro hAll u w hw
      rw [tr_out2_eq_trOutput] at hw
      have hru := tr_round0 hne inp adv u
      unfold trOutput at hw
      rw [ite_eq_left hru.1] at hw
      by_cases hup : u = p₀
      · subst u
        have hMiss0 : (A.ftsExec inp adv 1 p₀).internal.missed1 = none := by
          have h1j := (hAll p₁ hne.symm).1
          have h1r := (tr_round0 hne inp adv p₁).2.1
          rw [h1j] at h1r
          have hAdv0 : (adv 0).1 = p₀ := by
            by_cases hD : (adv 0).1 ≠ p₁ ∧ p₁ ∈ (adv 0).2
            · rw [ite_eq_left hD, Option.some.injEq] at h1r; exact h1r.symm
            · rw [ite_eq_right hD] at h1r; cases h1r
          have := hru.2.1; rw [hAdv0] at this; simpa using this
        rw [hMiss0] at hw; dsimp only at hw
        have hCond : p₀ = p₀ ∧ ∀ j : P, j ≠ p₀ →
            (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) p₀ j).bind Prod.snd = some p₀ :=
          ⟨rfl, fun j hjp => (hAll j hjp).2⟩
        rw [ite_eq_left hCond, Option.some.injEq] at hw
        exact hw.symm.trans (hru.2.2.2 (Or.inl hMiss0))
      · have hMissU := (hAll u hup).1
        rw [hMissU] at hw; dsimp only at hw
        by_cases hC : (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) u p₀).isNone ∧
            ∀ j : P, j ≠ u → j ≠ p₀ →
              (A.ftsRecv (adv 1).1 (adv 1).2 (A.ftsExec inp adv 1) u j).bind Prod.snd = some p₀
        · rw [ite_eq_left hC, ite_eq_left rfl, Option.some.injEq] at hw
          exact hw.symm.trans (hru.2.2.2 (Or.inr hMissU))
        · rw [ite_eq_right hC] at hw; cases hw
    by_contra hneV
    rcases (hOut2Spec inp adv p v₁ h1') with ⟨hv1, h1Imp⟩
    rcases (hOut2Spec inp adv q v₂ h2') with ⟨hv2, h2Imp⟩
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    · exact hneV rfl
    · rcases h2Imp rfl with hAll | hEq
      · exact hneV (hNo0WhenAll hAll p (inp p₀) h1')
      · exact hneV hEq.symm
    · rcases h1Imp rfl with hAll | hEq
      · exact hneV (hNo0WhenAll hAll q (inp p₀) h2').symm
      · exact hneV hEq
    · exact hneV rfl
  have hValid : ∀ (inp : P → Bool) (adv : FtsAdv P) (r : ℕ) (p : P) (v : Bool),
      (A.ftsExec inp adv r p).out = some v → ∃ q, inp q = v := by
    intro inp adv r p v hv
    rcases (hOut2Spec inp adv p v (tr_out_eq_round2 p₀ p₁ inp adv r p v hv)).1 with rfl | rfl
    · exact ⟨p₀, rfl⟩
    · exact ⟨p₁, rfl⟩
  have hTermFF : ∀ (inp : P → Bool) (adv : FtsAdv P), IsFailureFree adv →
      ∀ q : P, ∃ r v, (A.ftsExec inp adv r q).out = some v := by
    intro inp adv hff q
    have hr0 := tr_round0 hne inp adv q
    have hMiss : (A.ftsExec inp adv 1 q).internal.missed1 = none := by
      simpa [hff 0] using hr0.2.1
    refine ⟨2, ?_⟩
    suffices hIsSome : ((A.ftsExec inp adv 2 q).out).isSome = true from
      Option.isSome_iff_exists.mp hIsSome
    rw [tr_out2_eq_trOutput]; unfold trOutput
    rw [ite_eq_left hr0.1, hMiss]
    split_ifs <;> rfl
  have hTerm1S : ∀ (inp : P → Bool) (adv : FtsAdv P), IsOneSilent adv →
      ∀ q : P, ∃ r v, (A.ftsExec inp adv r q).out = some v := by
    intro inp adv h1s q
    rcases h1s with ⟨s, hs⟩
    rw [eq_pSilentAdv_of_isPSilent hs]
    have hr0 := tr_round0 hne inp (pSilentAdv s) q
    refine ⟨2, ?_⟩
    suffices hIsSome : ((A.ftsExec inp (pSilentAdv s) 2 q).out).isSome = true from
      Option.isSome_iff_exists.mp hIsSome
    rw [tr_out2_eq_trOutput]; unfold trOutput
    rw [ite_eq_left hr0.1]
    by_cases hqs : q = s
    · subst q
      have hMiss : (A.ftsExec inp (pSilentAdv s) 1 s).internal.missed1 = none := by
        simpa using hr0.2.1
      rw [hMiss]; dsimp only; split_ifs <;> rfl
    · have hMiss : (A.ftsExec inp (pSilentAdv s) 1 q).internal.missed1 = some s := by
        have hM := hr0.2.1
        change _ = (if s ≠ q ∧ q ∈ Finset.univ then some s else none) at hM
        rw [ite_eq_left ⟨Ne.symm hqs, Finset.mem_univ q⟩] at hM
        exact hM
      rw [hMiss]; dsimp only
      have hCond :
          (A.ftsRecv (pSilentAdv s 1).1 (pSilentAdv s 1).2
            (A.ftsExec inp (pSilentAdv s) 1) q s).isNone ∧
          ∀ j : P, j ≠ q → j ≠ s →
            (A.ftsRecv (pSilentAdv s 1).1 (pSilentAdv s 1).2
              (A.ftsExec inp (pSilentAdv s) 1) q j).bind Prod.snd = some s := by
        refine ⟨by rw [pSilentAdv_fst, pSilentAdv_snd, A.ftsRecv_univ_drop]; rfl,
          fun j hjq hjs => ?_⟩
        have hMissJ : (A.ftsExec inp (pSilentAdv s) 1 j).internal.missed1 = some s := by
          have hM := (tr_round0 hne inp (pSilentAdv s) j).2.1
          change _ = (if s ≠ j ∧ j ∈ Finset.univ then some s else none) at hM
          rw [ite_eq_left ⟨Ne.symm hjs, Finset.mem_univ j⟩] at hM
          exact hM
        rw [pSilentAdv_fst, pSilentAdv_snd, tr_ftsRecv_eq hjq (fun h => hjs h.1)]; exact hMissJ
      rw [ite_eq_left hCond]; split_ifs <;> rfl
  exact ⟨hAgree, hValid, hTermFF, hTerm1S⟩

/-- **Case-1 Counterexample Part B (`main.tex:370, 473-475`)**: In EVERY fail-to-send execution of
`twoRoundLiteralAlg p₀ p₁`, the round-0 omitted sender `a₀ := (adv 0).1` decides by round 2, so NO
non-deciding execution exists. -/
theorem twoRoundLiteral_every_exec_decides {P : Type u} [Fintype P] [DecidableEq P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) (inp : P → Bool) (adv : FtsAdv P) :
    ∃ (q : P) (v : Bool), ((twoRoundLiteralAlg p₀ p₁).ftsExec inp adv 2 q).out = some v := by
  set A := twoRoundLiteralAlg p₀ p₁
  let q := (adv 0).1
  have hr0 := tr_round0 hne inp adv q
  have hMiss : (A.ftsExec inp adv 1 q).internal.missed1 = none := by
    simpa [q] using hr0.2.1
  have hIsSome : ((A.ftsExec inp adv 2 q).out).isSome = true := by
    rw [tr_out2_eq_trOutput]; unfold trOutput
    rw [ite_eq_left hr0.1, hMiss]; dsimp only
    split_ifs <;> rfl
  rcases Option.isSome_iff_exists.mp hIsSome with ⟨v, hv⟩
  exact ⟨q, v, hv⟩

/-- **Case-1 Counterexample Part C (`main.tex:438-442`)**: For `twoRoundLiteralAlg p₀ p₁`, the
initial configuration `inp q := decide (q ≠ p₀)` is `p₀`-dependent, yet NO 1-step successor
`A.ftsStep p₀ drop (A.initConfig inp)` is `q`-dependent for any `q : P`. -/
theorem twoRoundLiteral_l3_false {P : Type u} [Fintype P] [DecidableEq P]
    {p₀ p₁ : P} (hne : p₀ ≠ p₁) :
    let A := twoRoundLiteralAlg p₀ p₁
    let inp : P → Bool := fun q => decide (q ≠ p₀)
    IsPDependent A p₀ (A.initConfig inp) ∧
      ∀ (drop : Finset P) (q : P), ¬ IsPDependent A q (A.ftsStep p₀ drop (A.initConfig inp)) := by
  set A := twoRoundLiteralAlg p₀ p₁
  let inp : P → Bool := fun q => decide (q ≠ p₀)
  have hInp0 : inp p₀ = false := by simp [inp]
  have hInp1 : inp p₁ = true := by simp [inp, hne.symm]
  have hDepInit : IsPDependent A p₀ (A.initConfig inp) := by
    refine ⟨false, true, Bool.false_ne_true, ?_, ?_⟩
    · refine ⟨fun _ => (p₀, ∅), fun _ => rfl, fun q => ⟨2, ?_⟩⟩
      change (A.ftsExec inp (fun _ => (p₀, ∅)) 2 q).out = some false
      rw [tr_out2_eq_trOutput]; unfold trOutput
      have hr0 := tr_round0 hne inp (fun _ => (p₀, ∅)) q
      have hMiss : (A.ftsExec inp (fun _ => (p₀, ∅)) 1 q).internal.missed1 = none := by
        simpa using hr0.2.1
      have hv0 : (A.ftsExec inp (fun _ => (p₀, ∅)) 1 q).internal.val0 = false :=
        (hr0.2.2.1 (by rw [hMiss]; simp)).trans hInp0
      rw [ite_eq_left hr0.1, hMiss]; dsimp only
      have hNotAll : ¬ (q = p₀ ∧ ∀ j : P, j ≠ p₀ →
          (A.ftsRecv p₀ ∅ (A.ftsExec inp (fun _ => (p₀, ∅)) 1) q j).bind Prod.snd = some p₀) := by
        rintro ⟨hqp, hAll⟩
        subst q
        have h1 := hAll p₁ hne.symm
        have hMiss1 : (A.ftsExec inp (fun _ => (p₀, ∅)) 1 p₁).internal.missed1 = none := by
          simpa using (tr_round0 hne inp (fun _ => (p₀, ∅)) p₁).2.1
        rw [tr_ftsRecv_eq hne.symm (by simp)] at h1
        change (A.ftsExec inp (fun _ => (p₀, ∅)) 1 p₁).internal.missed1 = some p₀ at h1
        rw [hMiss1] at h1; cases h1
      rw [ite_eq_right hNotAll, hv0]
    · intro q
      refine ⟨2, ?_⟩
      change (A.ftsExec inp (pSilentAdv p₀) 2 q).out = some true
      rw [tr_out2_eq_trOutput]; unfold trOutput
      have hr0 := tr_round0 hne inp (pSilentAdv p₀) q
      rw [ite_eq_left hr0.1]
      by_cases hqp : q = p₀
      · subst q
        have hMiss : (A.ftsExec inp (pSilentAdv p₀) 1 p₀).internal.missed1 = none := by
          simpa using hr0.2.1
        have hv1 : (A.ftsExec inp (pSilentAdv p₀) 1 p₀).internal.val1 = true :=
          (hr0.2.2.2 (Or.inl hMiss)).trans hInp1
        rw [hMiss]; dsimp only
        have hAll : p₀ = p₀ ∧ ∀ j : P, j ≠ p₀ →
            (A.ftsRecv (pSilentAdv p₀ 1).1 (pSilentAdv p₀ 1).2
              (A.ftsExec inp (pSilentAdv p₀) 1) p₀ j).bind Prod.snd = some p₀ := by
          refine ⟨rfl, fun j hjp => ?_⟩
          have hMissJ : (A.ftsExec inp (pSilentAdv p₀) 1 j).internal.missed1 = some p₀ := by
            have hM := (tr_round0 hne inp (pSilentAdv p₀) j).2.1
            change _ = (if p₀ ≠ j ∧ j ∈ Finset.univ then some p₀ else none) at hM
            rw [ite_eq_left ⟨Ne.symm hjp, Finset.mem_univ j⟩] at hM
            exact hM
          rw [pSilentAdv_fst, pSilentAdv_snd, tr_ftsRecv_eq hjp (fun h => hjp h.1)]; exact hMissJ
        rw [ite_eq_left hAll, hv1]
      · have hMiss : (A.ftsExec inp (pSilentAdv p₀) 1 q).internal.missed1 = some p₀ := by
          have hM := hr0.2.1
          change _ = (if p₀ ≠ q ∧ q ∈ Finset.univ then some p₀ else none) at hM
          rw [ite_eq_left ⟨Ne.symm hqp, Finset.mem_univ q⟩] at hM
          exact hM
        have hv1 : (A.ftsExec inp (pSilentAdv p₀) 1 q).internal.val1 = true :=
          (hr0.2.2.2 (Or.inr hMiss)).trans hInp1
        rw [hMiss]; dsimp only
        have hCond :
            (A.ftsRecv (pSilentAdv p₀ 1).1 (pSilentAdv p₀ 1).2
              (A.ftsExec inp (pSilentAdv p₀) 1) q p₀).isNone ∧
            ∀ j : P, j ≠ q → j ≠ p₀ →
              (A.ftsRecv (pSilentAdv p₀ 1).1 (pSilentAdv p₀ 1).2
                (A.ftsExec inp (pSilentAdv p₀) 1) q j).bind Prod.snd = some p₀ := by
          refine ⟨by rw [pSilentAdv_fst, pSilentAdv_snd, A.ftsRecv_univ_drop]; rfl,
            fun j hjq hjp => ?_⟩
          have hMissJ : (A.ftsExec inp (pSilentAdv p₀) 1 j).internal.missed1 = some p₀ := by
            have hM := (tr_round0 hne inp (pSilentAdv p₀) j).2.1
            change _ = (if p₀ ≠ j ∧ j ∈ Finset.univ then some p₀ else none) at hM
            rw [ite_eq_left ⟨Ne.symm hjp, Finset.mem_univ j⟩] at hM
            exact hM
          rw [pSilentAdv_fst, pSilentAdv_snd, tr_ftsRecv_eq hjq (fun h => hjp h.1)]; exact hMissJ
        rw [ite_eq_left hCond, ite_eq_left rfl, hv1]
  refine ⟨hDepInit, fun drop q hDep => ?_⟩
  set c' := A.ftsStep p₀ drop (A.initConfig inp)
  have hStep1 : ∀ adv' : FtsAdv P, ∀ t,
      A.ftsExecFrom c' adv' t =
        A.ftsExec inp (fun r => if r = 0 then (p₀, drop) else adv' (r - 1)) (t + 1) := by
    intro adv' t
    induction t with
    | zero => rfl
    | succ t ih =>
      change A.ftsStep (adv' t).1 (adv' t).2 (A.ftsExecFrom c' adv' t) =
        A.ftsStep (if t + 1 = 0 then (p₀, drop) else adv' (t + 1 - 1)).1
          (if t + 1 = 0 then (p₀, drop) else adv' (t + 1 - 1)).2
          (A.ftsExec inp (fun r => if r = 0 then (p₀, drop) else adv' (r - 1)) (t + 1))
      rw [ih]; simp
  by_cases hDropAny : ∃ j ≠ p₀, j ∈ drop
  · rcases hDropAny with ⟨j, hjp, hjDrop⟩
    rcases hDep with ⟨b₀, _, _, ⟨advFF, hff, hdFF⟩, _⟩
    rcases hdFF j with ⟨t, ht⟩
    let advFull : FtsAdv P := fun r => if r = 0 then (p₀, drop) else advFF (r - 1)
    rw [hStep1 advFF t] at ht
    have ht2 := tr_out_eq_round2 p₀ p₁ inp advFull (t + 1) j b₀ ht
    rw [tr_out2_eq_trOutput] at ht2
    have hr0 := tr_round0 hne inp advFull j
    have hMissJ : (A.ftsExec inp advFull 1 j).internal.missed1 = some p₀ := by
      have hM := hr0.2.1
      have h0 : advFull 0 = (p₀, drop) := rfl
      rw [h0] at hM
      rw [ite_eq_left ⟨Ne.symm hjp, hjDrop⟩] at hM
      exact hM
    unfold trOutput at ht2
    rw [ite_eq_left hr0.1, hMissJ] at ht2; dsimp only at ht2
    have hRecSome : (A.ftsRecv (advFull 1).1 (advFull 1).2 (A.ftsExec inp advFull 1) j p₀).isNone =
        false := by
      have hFF1 : (advFull 1).2 = ∅ := hff 0
      rw [hFF1, A.ftsRecv_empty_drop _ _ (Ne.symm hjp)]; rfl
    have hNotCond : ¬ ((A.ftsRecv (advFull 1).1 (advFull 1).2 (A.ftsExec inp advFull 1) j
        p₀).isNone ∧ ∀ j' : P, j' ≠ j → j' ≠ p₀ →
        (A.ftsRecv (advFull 1).1 (advFull 1).2 (A.ftsExec inp advFull 1) j j').bind Prod.snd =
          some p₀) := by
      rintro ⟨hN, _⟩; rw [hRecSome] at hN; cases hN
    rw [ite_eq_right hNotCond] at ht2; cases ht2
  · push Not at hDropAny
    rcases hDep with ⟨b₀, b₁, hneB, ⟨advFF, _, hdFF⟩, hdSil⟩
    have hAlwaysFalse : ∀ (adv' : FtsAdv P) (b : Bool), DecidesFrom A c' adv' b → b = false := by
      intro adv' b hd
      rcases hd p₀ with ⟨t, ht⟩
      let advFull : FtsAdv P := fun r => if r = 0 then (p₀, drop) else adv' (r - 1)
      rw [hStep1 adv' t] at ht
      have ht2 := tr_out_eq_round2 p₀ p₁ inp advFull (t + 1) p₀ b ht
      rw [tr_out2_eq_trOutput] at ht2
      have hr0 := tr_round0 hne inp advFull p₀
      have hMiss0 : (A.ftsExec inp advFull 1 p₀).internal.missed1 = none := by
        simpa [advFull] using hr0.2.1
      have hv0 : (A.ftsExec inp advFull 1 p₀).internal.val0 = false :=
        (hr0.2.2.1 (by rw [hMiss0]; simp)).trans hInp0
      unfold trOutput at ht2
      rw [ite_eq_left hr0.1, hMiss0] at ht2; dsimp only at ht2
      have hNotAll : ¬ (p₀ = p₀ ∧ ∀ j : P, j ≠ p₀ →
          (A.ftsRecv (advFull 1).1 (advFull 1).2 (A.ftsExec inp advFull 1) p₀ j).bind Prod.snd =
            some p₀) := by
        rintro ⟨_, hAll⟩
        have h1 := hAll p₁ hne.symm
        have hMiss1 : (A.ftsExec inp advFull 1 p₁).internal.missed1 = none := by
          have hM := (tr_round0 hne inp advFull p₁).2.1
          have h0 : advFull 0 = (p₀, drop) := rfl
          rw [h0] at hM
          have hNotD : ¬ (p₀ ≠ p₁ ∧ p₁ ∈ drop) := fun h => hDropAny p₁ hne.symm h.2
          rw [ite_eq_right hNotD] at hM; exact hM
        by_cases hDrop1 : p₁ = (advFull 1).1 ∧ p₀ ∈ (advFull 1).2
        · rw [hDrop1.1, A.ftsRecv_of_drop _ hDrop1.2] at h1; cases h1
        · rw [tr_ftsRecv_eq hne.symm hDrop1] at h1
          change (A.ftsExec inp advFull 1 p₁).internal.missed1 = some p₀ at h1
          rw [hMiss1] at h1; cases h1
      rw [ite_eq_right hNotAll, hv0, Option.some.injEq] at ht2
      exact ht2.symm
    exact hneB ((hAlwaysFalse advFF b₀ hdFF).trans (hAlwaysFalse (pSilentAdv q) b₁ hdSil).symm)

/-! ### Part 2: Sharpness (`n = 1` Consensus) and Model Non-Vacuity Witnesses -/

/-- **Sharpness Witness**: For `P = Fin 1`, binary consensus IS solvable in the 1-resilient
fail-to-send model (process `0` immediately outputs its own input), proving that the hypothesis
`2 ≤ Fintype.card P` in `not_solvesConsensus_fts` is sharp. -/
theorem fin1_solvesConsensus_fts :
    SolvesColorlessTask (Fin 1) Bool .fts consensusTask := by
  let A : SyncAlg (Fin 1) Bool Unit Unit :=
    { init := fun _ _ => ()
      send := fun _ _ _ => ()
      update := fun _ _ _ _ => ()
      output := fun _ v _ _ => some v }
  refine ⟨⟨Unit, Unit, A⟩, fun inp _ q => ⟨1, inp q, rfl⟩, fun inp advU => ?_⟩
  have hOutSub : ModelExec.outputs (m := .fts) (alg := ⟨Unit, Unit, A⟩) advU ⊆ Set.range inp := by
    rintro v ⟨r, q, hq⟩
    cases r with
    | zero => cases hq
    | succ r =>
      have hEq : (A.ftsExec inp advU.down (r + 1) q).out = some (inp q) :=
        A.ftsExecFrom_out_mono (A.initConfig inp) advU.down (Nat.succ_le_succ (Nat.zero_le r)) rfl
      rw [hEq, Option.some.injEq] at hq
      exact ⟨q, hq⟩
  refine ⟨fun x hx y hy => ?_, consensusTask_validity_iff_subset.mpr hOutSub⟩
  rcases hOutSub hx with ⟨qx, rfl⟩
  rcases hOutSub hy with ⟨qy, rfl⟩
  rw [Subsingleton.elim qx qy]

/-- The trivial downward-closed colorless task allowing any nonempty subset of inputs. -/
@[expose] def anyInputTask (V : Type v) : ColorlessTask V where
  rel I O := O.Nonempty ∧ O ⊆ I
  downward_closed := fun h hne hSub => ⟨hne, hSub.trans h.2⟩

/-- **Model Non-Vacuity Witness**: For any `P` with `2 ≤ Fintype.card P` and any value type `V`,
all four distributed models (`.flp`, `.sharedMem`, `.ftr`, `.fts`) solve `anyInputTask V`,
confirming that `SolvesColorlessTask` and `Simulates` are jointly non-vacuous across all models. -/
theorem anyInputTask_solved_all_models {P : Type u} {V : Type v} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) :
    SolvesColorlessTask P V .flp (anyInputTask V) ∧
    SolvesColorlessTask P V .sharedMem (anyInputTask V) ∧
    SolvesColorlessTask P V .ftr (anyInputTask V) ∧
    SolvesColorlessTask P V .fts (anyInputTask V) := by
  have hS : SolvesColorlessTask P V .fts (anyInputTask V) := by
    let A : SyncAlg P V PUnit PUnit :=
      { init := fun _ _ => PUnit.unit
        send := fun _ _ _ => PUnit.unit
        update := fun _ _ _ _ => PUnit.unit
        output := fun _ v _ _ => some v }
    have hTerm : ModelAlg.Terminating (m := .fts) ⟨PUnit, PUnit, A⟩ :=
      fun inp _ q => ⟨1, inp q, rfl⟩
    refine ⟨⟨PUnit, PUnit, A⟩, hTerm, fun inp advU =>
      ⟨ModelExec.outputs_nonempty hcard advU (hTerm inp advU), ?_⟩⟩
    rintro v ⟨r, q, hq⟩
    cases r with
    | zero => cases hq
    | succ r =>
      have hEq : (A.ftsExec inp advU.down (r + 1) q).out = some (inp q) :=
        A.ftsExecFrom_out_mono (A.initConfig inp) advU.down (Nat.succ_le_succ (Nat.zero_le r)) rfl
      rw [hEq, Option.some.injEq] at hq
      exact ⟨q, hq⟩
  have hR : SolvesColorlessTask P V .ftr (anyInputTask V) := by
    let A : SyncAlg P V PUnit PUnit :=
      { init := fun _ _ => PUnit.unit
        send := fun _ _ _ => PUnit.unit
        update := fun _ _ _ _ => PUnit.unit
        output := fun _ v _ _ => some v }
    have hTerm : ModelAlg.Terminating (m := .ftr) ⟨PUnit, PUnit, A⟩ :=
      fun inp _ q => ⟨1, inp q, rfl⟩
    refine ⟨⟨PUnit, PUnit, A⟩, hTerm, fun inp advU =>
      ⟨ModelExec.outputs_nonempty hcard advU (hTerm inp advU), ?_⟩⟩
    rintro v ⟨r, q, hq⟩
    cases r with
    | zero => cases hq
    | succ r =>
      have hEq : (A.ftrExec inp advU.down (r + 1) q).out = some (inp q) :=
        A.ftrExecFrom_out_mono (A.initConfig inp) advU.down (Nat.succ_le_succ (Nat.zero_le r)) rfl
      rw [hEq, Option.some.injEq] at hq
      exact ⟨q, hq⟩
  have hFlp : SolvesColorlessTask P V .flp (anyInputTask V) := by
    let A : FlpAlg P V PUnit PUnit :=
      { init := fun _ _ => PUnit.unit
        step := fun _ v _ _ => ⟨PUnit.unit, some v, []⟩ }
    have hFlpInp : ∀ (inp : P → V) (e : FlpExec A inp) (k : ℕ) (u : P),
        ((e.cs k).proc u).input = inp u := by
      intro inp e k
      induction k with
      | zero => intro u; rw [e.admissible.init]; rfl
      | succ k ih => intro u; rw [(e.admissible.step k).input_eq u]; exact ih u
    have hFlpOut : ∀ (inp : P → V) (e : FlpExec A inp) (k : ℕ) (u : P) (w : V),
        ((e.cs k).proc u).out = some w → w = inp u := by
      intro inp e k
      induction k with
      | zero => intro u w hu; rw [e.admissible.init] at hu; cases hu
      | succ k ih =>
        intro u w hu
        rcases e.admissible.step k with ⟨hp, _⟩
        rw [hp] at hu
        by_cases huk : u = (e.acts k).1
        · subst huk
          rw [Function.update_self] at hu
          cases hO : ((e.cs k).proc (e.acts k).1).out with
          | some w' =>
            rw [hO, writeOnce_some, Option.some.injEq] at hu
            exact ih _ _ (hu ▸ hO)
          | none =>
            rw [hO, writeOnce_none] at hu
            have hI := hFlpInp inp e k (e.acts k).1
            simp only [A, hI, Option.some.injEq] at hu
            exact hu.symm
        · rw [Function.update_of_ne huk] at hu
          exact ih u w hu
    have hTerm : ModelAlg.Terminating (m := .flp) ⟨PUnit, PUnit, A⟩ := by
      intro inp (e : FlpExec A inp) q hq
      rcases hq 0 with ⟨j, _, hj⟩
      refine ⟨j + 1, inp q, ?_⟩
      rcases e.admissible.step j with ⟨hproc, _⟩
      rw [hproc, ← hj, Function.update_self]
      cases hOld : ((e.cs j).proc (e.acts j).1).out with
      | none => simpa [A, hj] using hFlpInp inp e j q
      | some w => simp [hFlpOut inp e j (e.acts j).1 w hOld, hj]
    refine ⟨⟨PUnit, PUnit, A⟩, hTerm, fun inp e =>
      ⟨ModelExec.outputs_nonempty hcard e (hTerm inp e), ?_⟩⟩
    rintro v ⟨k, q, hq⟩
    exact ⟨q, (hFlpOut inp e k q v hq).symm⟩
  have hSm : SolvesColorlessTask P V .sharedMem (anyInputTask V) := by
    let A : SharedMemAlg P V PUnit PUnit PUnit :=
      { initReg := fun _ => PUnit.unit
        init := fun _ _ => PUnit.unit
        target := fun _ _ _ => PUnit.unit
        op := fun _ _ _ => .read
        next := fun _ _ _ _ => PUnit.unit
        output := fun _ v _ _ => some v }
    have hSmInp : ∀ (inp : P → V) (e : SharedMemExec A inp) (k : ℕ) (u : P),
        ((e.cs k).proc u).input = inp u := by
      intro inp e k
      induction k with
      | zero => intro u; rw [e.admissible.init]; rfl
      | succ k ih =>
        intro u
        rcases e.admissible.step k with ⟨_, _, hp⟩
        rw [hp]
        by_cases huk : u = e.sched k <;> simp [huk, ih]
    have hSmOut : ∀ (inp : P → V) (e : SharedMemExec A inp) (k : ℕ) (u : P) (w : V),
        ((e.cs k).proc u).out = some w → w = inp u := by
      intro inp e k
      induction k with
      | zero => intro u w hu; rw [e.admissible.init] at hu; cases hu
      | succ k ih =>
        intro u w hu
        rcases e.admissible.step k with ⟨_, _, hp⟩
        rw [hp] at hu
        by_cases huk : u = e.sched k
        · subst huk
          rw [Function.update_self] at hu
          cases hO : ((e.cs k).proc (e.sched k)).out with
          | some w' =>
            rw [hO, writeOnce_some, Option.some.injEq] at hu
            exact ih _ _ (hu ▸ hO)
          | none =>
            rw [hO, writeOnce_none] at hu
            have hI := hSmInp inp e k (e.sched k)
            simp only [A, hI, Option.some.injEq] at hu
            exact hu.symm
        · rw [Function.update_of_ne huk] at hu
          exact ih u w hu
    have hTerm : ModelAlg.Terminating (m := .sharedMem) ⟨PUnit, PUnit, PUnit, A⟩ := by
      intro inp (e : SharedMemExec A inp) q hq
      rcases hq 0 with ⟨j, _, hj⟩
      refine ⟨j + 1, inp q, ?_⟩
      rcases e.admissible.step j with ⟨_, _, hproc⟩
      rw [hproc, ← hj, Function.update_self]
      cases hOld : ((e.cs j).proc (e.sched j)).out with
      | none => simpa [A, hj] using hSmInp inp e j q
      | some w => simp [hSmOut inp e j (e.sched j) w hOld, hj]
    refine ⟨⟨PUnit, PUnit, PUnit, A⟩, hTerm, fun inp e =>
      ⟨ModelExec.outputs_nonempty hcard e (hTerm inp e), ?_⟩⟩
    rintro v ⟨k, q, hq⟩
    exact ⟨q, (hSmOut inp e k q v hq).symm⟩
  exact ⟨hFlp, hSm, hR, hS⟩

end

end Papers.arxiv_2305_02295
