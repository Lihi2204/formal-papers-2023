module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.SpecSMS.Invariants
import Mathlib.Logic.Relation

/-!
# Termination of `specSMS` via Bounded Lexicographic Rank

This module defines the 4-component lexicographic termination rank `specRank` for `specSMS`
(*Speculative SAT Modulo SAT*, `arXiv:2306.17765`), proves that every transition from an invariant
state strictly decreases `specRank` (`SpecStep.rank_lt`), and deduces well-founded termination
of all reachable `specSMS` runs (`specsms_terminates`).

## Main definitions

* `maxCDCLMeasure`, `modeRank`, `rankBaseTrail`, `rankR1`, `rankR2`, `rankR3`, `rankR4`,
  `specRank`: bounded 4-component lexicographic termination rank encoded as `ℕ`.
* `SpecReachable`: reflexive-transitive reachability from `initSpecSMS Φs Φm`.

## Main results

* `SpecStep.rank_lt`: every `specSMS` transition from an invariant state strictly decreases
  `specRank`.
* `SpecReachable.inv`: every reachable `specSMS` configuration satisfies `SpecInv`.
* `specsms_terminates`: the reachable one-step transition relation of `specSMS` is well-founded
  (no infinite execution exists).
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section TerminationRank

variable {V : Type*}

/-- Mode priority component `r₂ ∈ {0, 1, 2, 3, 4}` of the lexicographic termination rank. -/
@[expose] def modeRank : SpecMode → ℕ
  | .normal => 4
  | .speculate _ => 3
  | .validate _ _ => 2
  | .finishS _ => 1
  | .sat => 0

/-- Mode rank component `r₂` extracted from a state. -/
@[expose] def rankR2 : SpecSMSState V → ℕ
  | .unsat _ => 0
  | .running mode _ _ _ _ => modeRank mode

/-- Frozen base trail on which main-solver CDCL progress (`r₁`) is measured. -/
@[expose] def rankBaseTrail (T : JointTrail V) : SpecMode → JointTrail V
  | .normal => T
  | .speculate iLen => baseTrail T iLen
  | .validate iLen _ => baseTrail T iLen
  | .finishS nLen => baseTrail T nLen
  | .sat => []

private theorem rankR2_lt (st : SpecSMSState V) : rankR2 st < 5 := by
  cases st with
  | unsat _ => simp [rankR2]
  | running mode _ _ _ _ => cases mode <;> simp [rankR2, modeRank]

variable [DecidableEq V]

/-- Strict upper bound on `cdclMeasure n M` for any trail `M` of length `≤ n`. -/
@[expose] def maxCDCLMeasure (Φs Φm : CNF V) : ℕ :=
  let n := (Φs ++ Φm).vars.dedup.length
  n * (n + 1) ^ n + 1

/-- Primary rank component `r₁`: main-solver CDCL progress (`0` iff terminal). -/
@[expose] def rankR1 (Φs Φm : CNF V) : SpecSMSState V → ℕ
  | .unsat _ => 0
  | .running .sat _ _ _ _ => 0
  | .running mode _ _ T _ =>
    let n := (Φs ++ Φm).vars.dedup.length
    (maxCDCLMeasure Φs Φm - cdclMeasure n (mainCDCLTrail (rankBaseTrail T mode))) + 1

/-- Sub-solver CDCL progress component `r₃` above the current mode boundary. -/
@[expose] def rankR3 (Φs Φm : CNF V) : SpecSMSState V → ℕ
  | .unsat _ => 0
  | .running .normal _ _ _ _ => 0
  | .running (.speculate iLen) _ _ T _ =>
    let n := (Φs ++ Φm).vars.dedup.length
    maxCDCLMeasure Φs Φm - cdclMeasure n (secCDCLTrail (aboveBase T iLen))
  | .running (.validate _ mLen) _ _ T _ =>
    let n := (Φs ++ Φm).vars.dedup.length
    maxCDCLMeasure Φs Φm - cdclMeasure n (mainCDCLTrail (aboveBase T mLen))
  | .running (.finishS nLen) _ _ T _ =>
    let n := (Φs ++ Φm).vars.dedup.length
    maxCDCLMeasure Φs Φm - cdclMeasure n (secCDCLTrail (aboveBase T nLen))
  | .running .sat _ _ _ _ => 0

/-- Passive-solver local propagation progress component `r₄`. -/
@[expose] def rankR4 (Φs Φm : CNF V) : SpecSMSState V → ℕ
  | .unsat _ => 0
  | .running .normal _ _ T _ => (Φs ++ Φm).vars.dedup.length - (litsS T).length
  | .running (.speculate _) _ _ T _ => (Φs ++ Φm).vars.dedup.length - (litsM T).length
  | .running (.validate _ _) _ _ _ _ => 0
  | .running (.finishS _) _ _ _ _ => 0
  | .running .sat _ _ _ _ => 0

/-- Bounded 4-component lexicographic termination rank encoded as a natural number. -/
@[expose] def specRank (Φs Φm : CNF V) (st : SpecSMSState V) : ℕ :=
  let n := (Φs ++ Φm).vars.dedup.length
  let mMax := maxCDCLMeasure Φs Φm
  ((rankR1 Φs Φm st * 5 + rankR2 st) * (mMax + 1) + rankR3 Φs Φm st) * (n + 1) + rankR4 Φs Φm st

private theorem rankR3_lt (Φs Φm : CNF V) (st : SpecSMSState V) :
    rankR3 Φs Φm st < maxCDCLMeasure Φs Φm + 1 := by
  cases st with
  | unsat _ => simp [rankR3]
  | running mode _ _ _ _ => cases mode <;> simp only [rankR3] <;> omega

private theorem rankR4_lt (Φs Φm : CNF V) (st : SpecSMSState V) :
    rankR4 Φs Φm st < (Φs ++ Φm).vars.dedup.length + 1 := by
  cases st with
  | unsat _ => simp [rankR4]
  | running mode _ _ _ _ => cases mode <;> simp only [rankR4] <;> omega

private theorem lex2_lt {B a₁ b₁ a₂ b₂ : ℕ} (ha₂ : a₂ < B)
    (h : a₁ < b₁ ∨ (a₁ = b₁ ∧ a₂ < b₂)) : a₁ * B + a₂ < b₁ * B + b₂ := by
  rcases h with hlt | ⟨rfl, hlt⟩
  · have hmul : (a₁ + 1) * B ≤ b₁ * B := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · omega

private theorem specRank_lt_of_r1 {Φs Φm : CNF V} {st' st : SpecSMSState V}
    (h1 : rankR1 Φs Φm st' < rankR1 Φs Φm st) : specRank Φs Φm st' < specRank Φs Φm st := by
  unfold specRank
  refine lex2_lt (rankR4_lt Φs Φm st') (Or.inl ?_)
  refine lex2_lt (rankR3_lt Φs Φm st') (Or.inl ?_)
  exact lex2_lt (rankR2_lt st') (Or.inl h1)

private theorem specRank_lt_of_r2 {Φs Φm : CNF V} {st' st : SpecSMSState V}
    (h1 : rankR1 Φs Φm st' = rankR1 Φs Φm st) (h2 : rankR2 st' < rankR2 st) :
    specRank Φs Φm st' < specRank Φs Φm st := by
  unfold specRank
  refine lex2_lt (rankR4_lt Φs Φm st') (Or.inl ?_)
  refine lex2_lt (rankR3_lt Φs Φm st') (Or.inl ?_)
  exact lex2_lt (rankR2_lt st') (Or.inr ⟨h1, h2⟩)

private theorem specRank_lt_of_r3 {Φs Φm : CNF V} {st' st : SpecSMSState V}
    (h1 : rankR1 Φs Φm st' = rankR1 Φs Φm st) (h2 : rankR2 st' = rankR2 st)
    (h3 : rankR3 Φs Φm st' < rankR3 Φs Φm st) : specRank Φs Φm st' < specRank Φs Φm st := by
  unfold specRank
  refine lex2_lt (rankR4_lt Φs Φm st') (Or.inl ?_)
  exact lex2_lt (rankR3_lt Φs Φm st') (Or.inr ⟨by rw [h1, h2], h3⟩)

private theorem specRank_lt_of_r4 {Φs Φm : CNF V} {st' st : SpecSMSState V}
    (h1 : rankR1 Φs Φm st' = rankR1 Φs Φm st) (h2 : rankR2 st' = rankR2 st)
    (h3 : rankR3 Φs Φm st' = rankR3 Φs Φm st) (h4 : rankR4 Φs Φm st' < rankR4 Φs Φm st) :
    specRank Φs Φm st' < specRank Φs Φm st := by
  unfold specRank
  exact lex2_lt (rankR4_lt Φs Φm st') (Or.inr ⟨by rw [h1, h2, h3], h4⟩)

private theorem cdclMeasure_lt_max_of_le {Φs Φm : CNF V} {M : List (CDCLEntry V)}
    (hlen : M.length ≤ (Φs ++ Φm).vars.dedup.length) :
    cdclMeasure (Φs ++ Φm).vars.dedup.length M < maxCDCLMeasure Φs Φm := by
  dsimp only [maxCDCLMeasure]
  have h1 := cdclMeasure_le (Φs ++ Φm).vars.dedup.length M
  have h2 : M.length * ((Φs ++ Φm).vars.dedup.length + 1) ^ (Φs ++ Φm).vars.dedup.length ≤
      (Φs ++ Φm).vars.dedup.length *
        ((Φs ++ Φm).vars.dedup.length + 1) ^ (Φs ++ Φm).vars.dedup.length :=
    Nat.mul_le_mul_right _ hlen
  omega

private theorem cdclMeasure_main_lt_max {Φs Φm : CNF V} {I : V → Bool} {dbS dbM : CNF V}
    {T : JointTrail V} (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T) :
    cdclMeasure (Φs ++ Φm).vars.dedup.length (mainCDCLTrail T) < maxCDCLMeasure Φs Φm :=
  cdclMeasure_lt_max_of_le (by rw [length_mainCDCLTrail]; exact hwf.length_litsM_le)

omit [DecidableEq V] in
private theorem length_secCDCLTrail_aboveBase_le (T : JointTrail V) (k : ℕ) :
    (secCDCLTrail (aboveBase T k)).length ≤ (litsS T).length := by
  rw [← length_secCDCLTrail T]
  have hEq : secCDCLTrail T = secCDCLTrail (aboveBase T k) ++ secCDCLTrail (baseTrail T k) := by
    rw [← secCDCLTrail_append, aboveBase_append_baseTrail]
  rw [hEq, List.length_append]
  omega

omit [DecidableEq V] in
private theorem length_mainCDCLTrail_aboveBase_le (T : JointTrail V) (k : ℕ) :
    (mainCDCLTrail (aboveBase T k)).length ≤ (litsM T).length := by
  rw [← length_mainCDCLTrail T]
  have hEq : mainCDCLTrail T = mainCDCLTrail (aboveBase T k) ++ mainCDCLTrail (baseTrail T k) := by
    rw [← mainCDCLTrail_append, aboveBase_append_baseTrail]
  rw [hEq, List.length_append]
  omega

private theorem cdclMeasure_sec_aboveBase_lt_max {Φs Φm : CNF V} {I : V → Bool} {dbS dbM : CNF V}
    {T : JointTrail V} {k : ℕ} (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T) :
    cdclMeasure (Φs ++ Φm).vars.dedup.length (secCDCLTrail (aboveBase T k)) <
      maxCDCLMeasure Φs Φm :=
  cdclMeasure_lt_max_of_le (Nat.le_trans (length_secCDCLTrail_aboveBase_le T k) hwf.length_litsS_le)

private theorem cdclMeasure_main_aboveBase_lt_max {Φs Φm : CNF V} {I : V → Bool} {dbS dbM : CNF V}
    {T : JointTrail V} {k : ℕ} (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T) :
    cdclMeasure (Φs ++ Φm).vars.dedup.length (mainCDCLTrail (aboveBase T k)) <
      maxCDCLMeasure Φs Φm :=
  cdclMeasure_lt_max_of_le
    (Nat.le_trans (length_mainCDCLTrail_aboveBase_le T k) hwf.length_litsM_le)

private theorem NormalConflictStep.rankR1_lt {Φs Φm : CNF V} {I : V → Bool}
    {dbS dbM : CNF V} {T_base : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    {st' : SpecSMSState V}
    (hlenM : (litsM T_base).length ≤ (Φs ++ Φm).vars.dedup.length)
    (hnoS : ∀ e ∈ T_base, ∀ l b, e ≠ .decideS l b)
    (hinv' : SpecInv Φs Φm I st')
    (hnorm : NormalConflictStep Φs Φm I dbS dbM T_base log C st') :
    rankR1 Φs Φm st' <
      (maxCDCLMeasure Φs Φm -
        cdclMeasure (Φs ++ Φm).vars.dedup.length (mainCDCLTrail T_base)) + 1 := by
  cases hnorm with
  | unsat _ _ =>
    simp only [rankR1]
    omega
  | @backjump C_m dbS' dbM' π' x₀ target _ _ _ hlt _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    obtain ⟨N, d, hsp⟩ := mainCDCLTrail_split_of_lt hnoS hlt
    have hlen : (N ++ ⟨d, true⟩ :: mainCDCLTrail (truncate T_base target)).length ≤
        (Φs ++ Φm).vars.dedup.length := by
      rw [← hsp, length_mainCDCLTrail]
      exact hlenM
    have hbj := cdclMeasure_backjump_lt (l := x₀) hlen
    rw [← hsp] at hbj
    have hlt_max := cdclMeasure_main_lt_max hwf'
    simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_propM] at hlt_max ⊢
    omega

private theorem SpecSConflictStep.rank_lt {Φs Φm : CNF V} {I : V → Bool} {iLen : ℕ}
    {dbS dbM : CNF V} {T : JointTrail V} {log : List (ModDRUPStep V)} {C : Clause V}
    {st' : SpecSMSState V}
    {dbS₀ : CNF V} {log₀ : List (ModDRUPStep V)}
    (hwf : TrailWF I (Φs ++ Φm).vars dbS dbM T)
    (hiLen : iLen ≤ T.length)
    (hnoS_base : ∀ e ∈ baseTrail T iLen, ∀ l b, e ≠ .decideS l b)
    (hnoM_ab : ∀ e ∈ aboveBase T iLen, ∀ l b, e ≠ .decideM l b)
    (hinv' : SpecInv Φs Φm I st')
    (hsp : SpecSConflictStep Φs Φm I iLen dbS dbM T log C st') :
    specRank Φs Φm st' < specRank Φs Φm (.running (.speculate iLen) dbS₀ dbM T log₀) := by
  have hsplit := aboveBase_append_baseTrail T iLen
  have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
    rwa [hsplit]
  have hwf_Ti := hwf_sp.of_append_right
  cases hsp with
  | @refine lit dbS' π' _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    apply specRank_lt_of_r1
    have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
      ⟨lit.negate, true⟩ (mainCDCLTrail (baseTrail T iLen))
    have hlt_max := cdclMeasure_main_lt_max hwf'
    simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_decideM] at hlt_max ⊢
    omega
  | @backjumpS C'' dbS' π' x₀ target _ _ _ hle hlt _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    obtain ⟨hiTr, hbaseTr, _⟩ := baseTrail_truncate hiLen hle
    apply specRank_lt_of_r3
    · simp only [rankR1, rankBaseTrail, baseTrail_cons hiTr, hbaseTr]
    · simp [rankR2]
    · obtain ⟨N, d, hsplit_cdcl⟩ := secCDCLTrail_aboveBase_split_of_lt hiLen hle hlt hnoM_ab
      have hlen : (N ++ ⟨d, true⟩ :: secCDCLTrail (aboveBase (truncate T target) iLen)).length ≤
          (Φs ++ Φm).vars.dedup.length := by
        rw [← hsplit_cdcl]
        exact Nat.le_trans (length_secCDCLTrail_aboveBase_le T iLen) hwf.length_litsS_le
      have hbj := cdclMeasure_backjump_lt (l := x₀) hlen
      rw [← hsplit_cdcl] at hbj
      have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := iLen) hwf'
      simp only [rankR3, aboveBase_cons hiTr, secCDCLTrail_cons_propS] at hlt_max ⊢
      omega
  | @exitNormal C'' dbS' π' st' _ _ hnorm =>
    apply specRank_lt_of_r1
    simpa [rankR1, rankBaseTrail] using hnorm.rankR1_lt hwf_Ti.length_litsM_le hnoS_base hinv'

/-- Every `specSMS` transition from an invariant configuration strictly decreases `specRank`. -/
theorem SpecStep.rank_lt {Φs Φm : CNF V} {I : V → Bool} {st st' : SpecSMSState V}
    (hI : ValidInterface Φs Φm I) (hinv : SpecInv Φs Φm I st)
    (hstep : SpecStep Φs Φm I st st') : specRank Φs Φm st' < specRank Φs Φm st := by
  have hinv' := hstep.inv hI hinv
  cases hstep with
  | @propM mode dbS dbM T log r l hmode _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmi⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    rcases hmode with rfl | ⟨i, rfl⟩ | ⟨i, m, rfl⟩
    · apply specRank_lt_of_r1
      have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
        ⟨l, false⟩ (mainCDCLTrail T)
      have hlt_max := cdclMeasure_main_lt_max hwf'
      simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_propM] at hlt_max ⊢
      omega
    · obtain ⟨hi, _, _, _⟩ := hmi
      cases hIl : I l.1 with
      | true =>
        apply specRank_lt_of_r3
        · simp only [rankR1, rankBaseTrail, baseTrail_cons hi]
        · simp [rankR2]
        · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
            ⟨l, false⟩ (secCDCLTrail (aboveBase T i))
          have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := i) hwf'
          simp only [rankR3, aboveBase_cons hi, hIl, secCDCLTrail_cons_propM_true] at hlt_max ⊢
          omega
      | false =>
        apply specRank_lt_of_r4
        · simp only [rankR1, rankBaseTrail, baseTrail_cons hi]
        · simp [rankR2]
        · simp only [rankR3, aboveBase_cons hi, secCDCLTrail_cons_propM_false]
        · have hle' := hwf'.length_litsM_le
          simp only [rankR4, litsM_cons_propM, List.length_cons] at hle' ⊢
          omega
    · obtain ⟨him, hmT, _, _, _, _, _, _⟩ := hmi
      have hiT : i ≤ T.length := Nat.le_trans him hmT
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hiT]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, false⟩ (mainCDCLTrail (aboveBase T m))
        have hlt_max := cdclMeasure_main_aboveBase_lt_max (k := m) hwf'
        simp only [rankR3, aboveBase_cons hmT, mainCDCLTrail_cons_propM] at hlt_max ⊢
        omega
  | @propS mode dbS dbM T log r l hmode _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmi⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    rcases hmode with rfl | ⟨i, rfl⟩ | ⟨nLen, rfl⟩
    · cases hIl : I l.1 with
      | true =>
        apply specRank_lt_of_r1
        have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, false⟩ (mainCDCLTrail T)
        have hlt_max := cdclMeasure_main_lt_max hwf'
        simp only [rankR1, rankBaseTrail, hIl, mainCDCLTrail_cons_propS_true] at hlt_max ⊢
        omega
      | false =>
        apply specRank_lt_of_r4
        · simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_propS_false]
        · simp [rankR2]
        · simp [rankR3]
        · have hle' := hwf'.length_litsS_le
          simp only [rankR4, litsS_cons_propS, List.length_cons] at hle' ⊢
          omega
    · obtain ⟨hi, _, _, _⟩ := hmi
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hi]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, false⟩ (secCDCLTrail (aboveBase T i))
        have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := i) hwf'
        simp only [rankR3, aboveBase_cons hi, secCDCLTrail_cons_propS] at hlt_max ⊢
        omega
    · obtain ⟨hnT, _, _, _, _, _⟩ := hmi
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hnT]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, false⟩ (secCDCLTrail (aboveBase T nLen))
        have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := nLen) hwf'
        simp only [rankR3, aboveBase_cons hnT, secCDCLTrail_cons_propS] at hlt_max ⊢
        omega
  | @decideM mode dbS dbM T log l hmode _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmi⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    rcases hmode with rfl | ⟨i, m, rfl⟩
    · apply specRank_lt_of_r1
      have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
        ⟨l, true⟩ (mainCDCLTrail T)
      have hlt_max := cdclMeasure_main_lt_max hwf'
      simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_decideM] at hlt_max ⊢
      omega
    · obtain ⟨him, hmT, _, _, _, _, _, _⟩ := hmi
      have hiT : i ≤ T.length := Nat.le_trans him hmT
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hiT]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, true⟩ (mainCDCLTrail (aboveBase T m))
        have hlt_max := cdclMeasure_main_aboveBase_lt_max (k := m) hwf'
        simp only [rankR3, aboveBase_cons hmT, mainCDCLTrail_cons_decideM] at hlt_max ⊢
        omega
  | @decideS mode dbS dbM T log l hmode _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmi⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    rcases hmode with ⟨i, rfl⟩ | ⟨nLen, rfl⟩
    · obtain ⟨hi, _, _, _⟩ := hmi
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hi]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, true⟩ (secCDCLTrail (aboveBase T i))
        have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := i) hwf'
        simp only [rankR3, aboveBase_cons hi, secCDCLTrail_cons_decideS] at hlt_max ⊢
        omega
    · obtain ⟨hnT, _, _, _, _, _⟩ := hmi
      apply specRank_lt_of_r3
      · simp only [rankR1, rankBaseTrail, baseTrail_cons hnT]
      · simp [rankR2]
      · have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
          ⟨l, true⟩ (secCDCLTrail (aboveBase T nLen))
        have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := nLen) hwf'
        simp only [rankR3, aboveBase_cons hnT, secCDCLTrail_cons_decideS] at hlt_max ⊢
        omega
  | speculate _ =>
    apply specRank_lt_of_r2
    · simp [rankR1, rankBaseTrail, baseTrail_self]
    · simp [rankR2, modeRank]
  | finishM _ _ =>
    apply specRank_lt_of_r2
    · simp [rankR1, rankBaseTrail, baseTrail_self]
    · simp [rankR2, modeRank]
  | finishS_to_validate _ _ =>
    apply specRank_lt_of_r2
    · simp [rankR1, rankBaseTrail]
    · simp [rankR2, modeRank]
  | finishS_to_sat _ _ =>
    apply specRank_lt_of_r1
    simp [rankR1]
  | finishV_to_sat _ _ =>
    apply specRank_lt_of_r1
    simp [rankR1]
  | conflictNormalM _ _ hnorm =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hnoS⟩ := hinv
    apply specRank_lt_of_r1
    simpa [rankR1, rankBaseTrail] using hnorm.rankR1_lt hwf.length_litsM_le hnoS hinv'
  | conflictNormalS _ _ hnorm =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hnoS⟩ := hinv
    apply specRank_lt_of_r1
    simpa [rankR1, rankBaseTrail] using hnorm.rankR1_lt hwf.length_litsM_le hnoS hinv'
  | @conflictSpecS iLen dbS dbM T log c st' _ _ hsp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hi, hnoS, hnoM, _⟩ := hinv
    exact hsp.rank_lt (dbS₀ := dbS) (log₀ := log) hwf hi hnoS hnoM hinv'
  | @conflictSpecM_refine iLen dbS dbM T log c x _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    apply specRank_lt_of_r1
    have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
      ⟨x, true⟩ (mainCDCLTrail (baseTrail T iLen))
    have hlt_max := cdclMeasure_main_lt_max hwf'
    simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_decideM] at hlt_max ⊢
    omega
  | @conflictSpecM_copy iLen dbS dbM T log c st' _ _ _ hsp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hi, hnoS, hnoM, _⟩ := hinv
    have hwf2 : TrailWF I (Φs ++ Φm).vars (analyzeFinalM (aboveBase T iLen) c :: dbS) dbM T :=
      hwf.mono_db (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
    exact hsp.rank_lt (dbS₀ := dbS) (log₀ := log) hwf2 hi hnoS hnoM hinv'
  | @conflictValidate_backjumpV iLen mLen dbS dbM T log c x₀ target _ _ _ _ hle hlt _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, him, hmT, _, _, hnoS_ab, _, _, _⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    obtain ⟨hmTr, hbaseM, _⟩ := baseTrail_truncate hmT hle
    have hiTr : iLen ≤ (truncate T target).length := Nat.le_trans him hmTr
    have hbaseI : baseTrail (truncate T target) iLen = baseTrail T iLen := by
      rw [← baseTrail_baseTrail him hmTr, hbaseM, baseTrail_baseTrail him hmT]
    apply specRank_lt_of_r3
    · simp only [rankR1, rankBaseTrail, baseTrail_cons hiTr, hbaseI]
    · simp [rankR2]
    · obtain ⟨N, d, hsplit_cdcl⟩ := mainCDCLTrail_aboveBase_split_of_lt hmT hle hlt hnoS_ab
      have hlen : (N ++ ⟨d, true⟩ :: mainCDCLTrail (aboveBase (truncate T target) mLen)).length ≤
          (Φs ++ Φm).vars.dedup.length := by
        rw [← hsplit_cdcl]
        exact Nat.le_trans (length_mainCDCLTrail_aboveBase_le T mLen) hwf.length_litsM_le
      have hbj := cdclMeasure_backjump_lt (l := x₀) hlen
      rw [← hsplit_cdcl] at hbj
      have hlt_max := cdclMeasure_main_aboveBase_lt_max (k := mLen) hwf'
      simp only [rankR3, aboveBase_cons hmTr, mainCDCLTrail_cons_propM] at hlt_max ⊢
      omega
  | @conflictValidate_refine iLen mLen dbS dbM T log c x _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    apply specRank_lt_of_r1
    have hlt_cons := cdclMeasure_lt_cons (Φs ++ Φm).vars.dedup.length
      ⟨x, true⟩ (mainCDCLTrail (baseTrail T iLen))
    have hlt_max := cdclMeasure_main_lt_max hwf'
    simp only [rankR1, rankBaseTrail, mainCDCLTrail_cons_decideM] at hlt_max ⊢
    omega
  | @conflictValidate_exit iLen mLen dbS dbM T log c st' _ _ _ _ hnorm =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, _, _, hnoS, _, _, _, _, _⟩ := hinv
    have hsplitI := aboveBase_append_baseTrail T iLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T iLen ++ baseTrail T iLen) := by
      rwa [hsplitI]
    apply specRank_lt_of_r1
    simpa [rankR1, rankBaseTrail] using
      hnorm.rankR1_lt hwf_sp.of_append_right.length_litsM_le hnoS hinv'
  | @conflictFinishS_backjumpS nLen dbS dbM T log c x₀ target _ _ _ _ hle hlt _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, hnT, _, hnoM_ab, _, _, _⟩ := hinv
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf', _⟩ := hinv'
    obtain ⟨hnTr, hbaseN, _⟩ := baseTrail_truncate hnT hle
    apply specRank_lt_of_r3
    · simp only [rankR1, rankBaseTrail, baseTrail_cons hnTr, hbaseN]
    · simp [rankR2]
    · obtain ⟨N, d, hsplit_cdcl⟩ := secCDCLTrail_aboveBase_split_of_lt hnT hle hlt hnoM_ab
      have hlen : (N ++ ⟨d, true⟩ :: secCDCLTrail (aboveBase (truncate T target) nLen)).length ≤
          (Φs ++ Φm).vars.dedup.length := by
        rw [← hsplit_cdcl]
        exact Nat.le_trans (length_secCDCLTrail_aboveBase_le T nLen) hwf.length_litsS_le
      have hbj := cdclMeasure_backjump_lt (l := x₀) hlen
      rw [← hsplit_cdcl] at hbj
      have hlt_max := cdclMeasure_sec_aboveBase_lt_max (k := nLen) hwf'
      simp only [rankR3, aboveBase_cons hnTr, secCDCLTrail_cons_propS] at hlt_max ⊢
      omega
  | @conflictFinishS_exit nLen dbS dbM T log c st' _ _ _ hnorm =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hwf, _, hnoS, _, _, _, _⟩ := hinv
    have hsplitN := aboveBase_append_baseTrail T nLen
    have hwf_sp : TrailWF I (Φs ++ Φm).vars dbS dbM (aboveBase T nLen ++ baseTrail T nLen) := by
      rwa [hsplitN]
    apply specRank_lt_of_r1
    simpa [rankR1, rankBaseTrail] using
      hnorm.rankR1_lt hwf_sp.of_append_right.length_litsM_le hnoS hinv'

/-- Reflexive-transitive reachability in `specSMS` from the initial configuration. -/
@[expose] def SpecReachable (Φs Φm : CNF V) (I : V → Bool) (st : SpecSMSState V) : Prop :=
  Relation.ReflTransGen (SpecStep Φs Φm I) (initSpecSMS Φs Φm) st

/-- Every reachable `specSMS` configuration satisfies `SpecInv`. -/
theorem SpecReachable.inv {Φs Φm : CNF V} {I : V → Bool} {st : SpecSMSState V}
    (hI : ValidInterface Φs Φm I) (hreach : SpecReachable Φs Φm I st) :
    SpecInv Φs Φm I st := by
  induction hreach with
  | refl => exact SpecInv.init
  | tail _ hstep ih => exact hstep.inv hI ih

/-- **Termination of `specSMS`** (part of Theorem 1 `thm:specsms`, `main.tex:578-581`): the
reachable one-step transition relation is well-founded, so every `specSMS` run terminates in
finitely many steps. -/
theorem specsms_terminates {Φs Φm : CNF V} {I : V → Bool} (hI : ValidInterface Φs Φm I) :
    WellFounded (fun st' st => SpecReachable Φs Φm I st ∧ SpecStep Φs Φm I st st') :=
  Subrelation.wf (fun ⟨hreach, hstep⟩ => hstep.rank_lt hI (hreach.inv hI))
    (InvImage.wf (specRank Φs Φm) wellFounded_lt)

end TerminationRank

end Papers.arxiv_2306_17765
