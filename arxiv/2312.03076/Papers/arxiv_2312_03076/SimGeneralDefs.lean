module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.SimBravermanDefs
public import Papers.arxiv_2312_03076.SimReject
public import Papers.arxiv_2312_03076.FirstDiff
import Papers.arxiv_2312_03076.PinskerBound
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Definitions and Lemmas for General Marginal Information Compression (`sim-2.tex`)

Shared transcript-bit builders, `firstDiff` flip-and-recompute convergence invariants,
exact true-transcript distribution factorization, stopping-time + Pinsker mistake-count
bounds, and numeric assembly helpers for `SimGeneral.lean` (`thm:simulation`, Section 6).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneralDefs

/-! ### Boolean transcript conversions for `M j = Bool` (`j ≥ 2`) -/

/-- Cast a round-`j` message (`j ≥ 2`) to `Bool`. -/
@[expose] def sim2ToB {C : ℕ} {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (v : M j) : Bool :=
  cast (hM j hj) v

/-- Cast a `Bool` to a round-`j` message (`j ≥ 2`). -/
@[expose] def sim2OfB {C : ℕ} {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (b : Bool) : M j :=
  cast (hM j hj).symm b

theorem sim2OfB_toB {C : ℕ} {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (v : M j) :
    sim2OfB hM j hj (sim2ToB hM j hj v) = v := by
  dsimp [sim2OfB, sim2ToB]; rw [cast_cast, cast_eq]

theorem sim2ToB_ofB {C : ℕ} {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (j : Fin (C + 1)) (hj : 1 < j.val) (b : Bool) :
    sim2ToB hM j hj (sim2OfB hM j hj b) = b := by
  dsimp [sim2OfB, sim2ToB]; rw [cast_cast, cast_eq]

/-- Assemble a full transcript from `(m0, m1)` and bit vector `bits : Fin (C - 1) → Bool`. -/
@[expose] def sim2TransOfBits {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩) (bits : Fin (C - 1) → Bool) : Transcript M :=
  fun j =>
    if h0 : j.val = 0 then cast (congrArg M (Fin.ext h0).symm) m0
    else if h1 : j.val = 1 then cast (congrArg M (Fin.ext h1).symm) m1
    else sim2OfB hM j (by omega) (bits ⟨j.val - 2, by omega⟩)

/-- Extract the bit vector `m_2, ..., m_C` from a transcript `m`. -/
@[expose] def sim2BitsOfTrans {C : ℕ} {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m : Transcript M) : Fin (C - 1) → Bool :=
  fun i => sim2ToB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) (m ⟨i.val + 2, by omega⟩)

theorem sim2BitsOfTrans_transOfBits {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩) (bits : Fin (C - 1) → Bool) :
    sim2BitsOfTrans hM (sim2TransOfBits hC hM m0 m1 bits) = bits := by
  funext i
  dsimp only [sim2BitsOfTrans, sim2TransOfBits]
  simp only [show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega, ↓reduceDIte,
    Nat.add_sub_cancel, sim2ToB_ofB]

theorem sim2TransOfBits_bitsOfTrans {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m : Transcript M) :
    sim2TransOfBits hC hM (m 0) (m ⟨1, by omega⟩) (sim2BitsOfTrans hM m) = m := by
  funext j
  dsimp only [sim2TransOfBits, sim2BitsOfTrans]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
    have hj : j = 0 := Fin.ext h0; subst hj; rfl
  · by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceDIte]
      have h1lt : 1 < C + 1 := by omega
      have hj : j = ⟨1, h1lt⟩ := Fin.ext h1; subst hj; rfl
    · simp only [h0, h1, ↓reduceDIte]
      have hgen : ∀ (k : Fin (C + 1)) (hk : 1 < k.val) (heq : k = j),
          sim2OfB hM j (by omega) (sim2ToB hM k hk (m k)) = m j := by
        rintro k hk rfl; exact sim2OfB_toB hM k hk (m k)
      exact hgen ⟨j.val - 2 + 2, by omega⟩ (by dsimp; omega) (Fin.ext (by dsimp; omega))

/-- Prefix `m_{< i + 2}` built from `m0, m1` and `bits : Fin (C - 1) → Bool`. -/
@[expose] def sim2PrefixOfBits {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩) (bits : Fin (C - 1) → Bool) (i : Fin (C - 1)) :
    PrefixLT M ⟨i.val + 2, by omega⟩ :=
  prefixLT (sim2TransOfBits hC hM m0 m1 bits) ⟨i.val + 2, by omega⟩

theorem sim2PrefixOfBits_eq_of_lt {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩) (b₁ b₂ : Fin (C - 1) → Bool) (i : Fin (C - 1))
    (hlt : ∀ k : Fin (C - 1), k.val < i.val → b₁ k = b₂ k) :
    sim2PrefixOfBits hC hM m0 m1 b₁ i = sim2PrefixOfBits hC hM m0 m1 b₂ i := by
  funext ⟨j, hj⟩
  dsimp only [sim2PrefixOfBits, prefixLT_apply, sim2TransOfBits]
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
  · by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceDIte]
    · simp only [h0, h1, ↓reduceDIte]
      rw [hlt ⟨j.val - 2, by omega⟩ (by dsimp at hj ⊢; omega)]

theorem sim2PrefixOfBits_bitsOfTrans {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m : Transcript M) (i : Fin (C - 1)) :
    sim2PrefixOfBits hC hM (m 0) (m ⟨1, by omega⟩) (sim2BitsOfTrans hM m) i =
      prefixLT m ⟨i.val + 2, by omega⟩ := by
  unfold sim2PrefixOfBits
  rw [sim2TransOfBits_bitsOfTrans]

/-! ### Recursive bit-sequence builder, flip-and-recompute, and `firstDiff` convergence -/

/-- Auxiliary prefix builder up to length `k ≤ C - 1`. -/
@[expose] def sim2BuildAux {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    (k : ℕ) → k ≤ C - 1 → Fin k → Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    let prev := sim2BuildAux hC hM m0 m1 rule k (by omega)
    if hlt : i.val < k then prev ⟨i.val, hlt⟩
    else
      let bits_pad : Fin (C - 1) → Bool := fun j =>
        if hj : j.val < k then prev ⟨j.val, hj⟩ else false
      rule ⟨k, by omega⟩ (sim2PrefixOfBits hC hM m0 m1 bits_pad ⟨k, by omega⟩)

/-- Full bit vector `m_2, ..., m_C` generated recursively by `rule`. -/
@[expose] def sim2Build {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    Fin (C - 1) → Bool :=
  sim2BuildAux hC hM m0 m1 rule (C - 1) le_rfl

theorem sim2BuildAux_lt {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ C - 1) (hk₂ : k₂ ≤ C - 1) (hle : k₁ ≤ k₂) (i : Fin k₁),
      sim2BuildAux hC hM m0 m1 rule k₂ hk₂ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ =
        sim2BuildAux hC hM m0 m1 rule k₁ hk₁ i := by
  intro k₁ k₂ hk₁ hk₂ hle
  induction k₂ with
  | zero =>
    intro i; have := Nat.le_zero.mp hle; subst this; exact Fin.elim0 i
  | succ k ih =>
    intro i
    by_cases h : k₁ ≤ k
    · dsimp only [sim2BuildAux]
      have hlt : i.val < k := lt_of_lt_of_le i.isLt h
      simp only [hlt, ↓reduceDIte]
      exact ih (by omega) h i
    · have hk1 : k₁ = k + 1 := by omega
      subst hk1; rfl

theorem sim2Build_eq_rule {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (i : Fin (C - 1)) :
    sim2Build hC hM m0 m1 rule i =
      rule i (sim2PrefixOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 rule) i) := by
  have hstep := sim2BuildAux_lt hC hM m0 m1 rule (i.val + 1) (C - 1) (by omega) le_rfl (by omega)
    ⟨i.val, Nat.lt_succ_self i.val⟩
  have heq : (⟨i.val, lt_of_lt_of_le (Nat.lt_succ_self i.val) (by omega : i.val + 1 ≤ C - 1)⟩ :
      Fin (C - 1)) = i := Fin.ext rfl
  rw [heq] at hstep
  change sim2BuildAux hC hM m0 m1 rule (C - 1) le_rfl i = _
  rw [hstep]
  dsimp only [sim2BuildAux]
  simp only [lt_irrefl, ↓reduceDIte]
  congr 1
  refine sim2PrefixOfBits_eq_of_lt hC hM m0 m1 _ _ i fun k hk => ?_
  simp only [hk, ↓reduceDIte]
  have hstep2 := sim2BuildAux_lt hC hM m0 m1 rule i.val (C - 1) (by omega) le_rfl (by omega)
    ⟨k.val, hk⟩
  exact hstep2.symm

/-- Flip coordinate `j` of `cur` and recompute all coordinates `i > j` using `rule`. -/
@[expose] def sim2FlipRecompute {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (cur : Fin (C - 1) → Bool) (j : Fin (C - 1)) : Fin (C - 1) → Bool :=
  sim2Build hC hM m0 m1 fun i pre =>
    if i.val < j.val then cur i else if i = j then !(cur j) else rule i pre

theorem sim2FlipRecompute_lt {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (cur : Fin (C - 1) → Bool) (j i : Fin (C - 1)) (hlt : i.val < j.val) :
    sim2FlipRecompute hC hM m0 m1 rule cur j i = cur i := by
  rw [sim2FlipRecompute, sim2Build_eq_rule]; simp [hlt]

theorem sim2FlipRecompute_self {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (cur : Fin (C - 1) → Bool) (j : Fin (C - 1)) :
    sim2FlipRecompute hC hM m0 m1 rule cur j j = !(cur j) := by
  rw [sim2FlipRecompute, sim2Build_eq_rule]; simp

theorem sim2FlipRecompute_gt {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (rule : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (cur : Fin (C - 1) → Bool) (j i : Fin (C - 1)) (hgt : j.val < i.val) :
    sim2FlipRecompute hC hM m0 m1 rule cur j i =
      rule i (sim2PrefixOfBits hC hM m0 m1 (sim2FlipRecompute hC hM m0 m1 rule cur j) i) := by
  rw [sim2FlipRecompute, sim2Build_eq_rule]
  have h1 : ¬(i.val < j.val) := by omega
  have h2 : i ≠ j := fun h => by subst h; omega
  simp [h1, h2]

/-- Single step of the `firstDiff` update: if `o = some j` and `j + 2` is even, Alice flips `mA`
at `j`; if `o = some j` and `j + 2` is odd, Bob flips `mB` at `j`; if `o = none`, no change. -/
@[expose] def sim2Step {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (state : (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool)) (o : Option (Fin (C - 1))) :
    (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool) :=
  match o with
  | none => state
  | some j =>
    if (j.val + 2) % 2 = 0 then
      (sim2FlipRecompute hC hM m0 m1 ruleA state.1 j, state.2)
    else
      (state.1, sim2FlipRecompute hC hM m0 m1 ruleB state.2 j)

/-- Run `T` iterations of `sim2Step` driven by `outs : Fin T → Option (Fin (C - 1))`. -/
@[expose] def sim2Iter {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    (T : ℕ) → (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool) →
      (Fin T → Option (Fin (C - 1))) →
      (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool)
  | 0, state, _ => state
  | T + 1, state, outs =>
    sim2Iter hC hM m0 m1 ruleA ruleB T
      (sim2Step hC hM m0 m1 ruleA ruleB state (outs 0))
      (fun k => outs k.succ)

/-- True-transcript rule: odd round `i + 2` uses `ruleA` (Alice), even round `i + 2` uses `ruleB`
(Bob). -/
@[expose] def sim2TrueRule {C : ℕ} {M : Fin (C + 1) → Type}
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool :=
  fun i pre => if (i.val + 2) % 2 = 1 then ruleA i pre else ruleB i pre

/-- Exact prefix loop invariant at index `k`: for `i < k`, both `mA i` and `mB i` already equal
the true transcript; for `i ≥ k`, `mA` follows `ruleA` and `mB` follows `ruleB`. -/
@[expose] def Sim2InvAt {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (k : ℕ) (mA mB : Fin (C - 1) → Bool) : Prop :=
  (∀ i : Fin (C - 1), i.val < k →
      mA i = sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) i ∧
      mB i = sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) i) ∧
  (∀ i : Fin (C - 1), k ≤ i.val →
      mA i = ruleA i (sim2PrefixOfBits hC hM m0 m1 mA i) ∧
      mB i = ruleB i (sim2PrefixOfBits hC hM m0 m1 mB i))

theorem sim2InvAt_init {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) :
    Sim2InvAt hC hM m0 m1 ruleA ruleB 0
      (sim2Build hC hM m0 m1 ruleA) (sim2Build hC hM m0 m1 ruleB) :=
  ⟨fun _ h => by omega,
   fun i _ => ⟨sim2Build_eq_rule hC hM m0 m1 ruleA i, sim2Build_eq_rule hC hM m0 m1 ruleB i⟩⟩

theorem sim2InvAt_eq_true {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    {k : ℕ} {mA mB : Fin (C - 1) → Bool}
    (hInv : Sim2InvAt hC hM m0 m1 ruleA ruleB k mA mB)
    (b : ℕ) (hlt : ∀ i : Fin (C - 1), i.val < b → mA i = mB i) :
    ∀ i : Fin (C - 1), i.val < b →
      mA i = sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) i := by
  intro i hi
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    subst hn
    by_cases hik : i.val < k
    · exact (hInv.1 i hik).1
    · have hki : k ≤ i.val := by omega
      have hpre : sim2PrefixOfBits hC hM m0 m1 mA i =
          sim2PrefixOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) i :=
        sim2PrefixOfBits_eq_of_lt hC hM m0 m1 _ _ i fun j hj =>
          ih j.val hj j (lt_trans hj hi) rfl
      rw [sim2Build_eq_rule]
      dsimp only [sim2TrueRule]
      by_cases hodd : (i.val + 2) % 2 = 1
      · simp only [hodd, ↓reduceIte, ← hpre]; exact (hInv.2 i hki).1
      · simp only [hodd, ↓reduceIte, ← hpre]
        have hpreB : sim2PrefixOfBits hC hM m0 m1 mB i = sim2PrefixOfBits hC hM m0 m1 mA i :=
          sim2PrefixOfBits_eq_of_lt hC hM m0 m1 _ _ i fun j hj => (hlt j (lt_trans hj hi)).symm
        rw [hlt i hi, ← hpreB]; exact (hInv.2 i hki).2

/-- Mistake indicator `E_j`: `ruleA` and `ruleB` disagree on the true transcript at round `j+2`. -/
@[expose] def sim2Mistake {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (j : Fin (C - 1)) : Bool :=
  let pre := sim2PrefixOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j
  decide (ruleA j pre ≠ ruleB j pre)

theorem sim2_firstDiff_step {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    {k : ℕ} {mA mB : Fin (C - 1) → Bool}
    (hInv : Sim2InvAt hC hM m0 m1 ruleA ruleB k mA mB)
    {j : Fin (C - 1)} (hfd : firstDiff mA mB = some j) :
    k ≤ j.val ∧ sim2Mistake hC hM m0 m1 ruleA ruleB j = true ∧
      let st := sim2Step hC hM m0 m1 ruleA ruleB (mA, mB) (some j)
      Sim2InvAt hC hM m0 m1 ruleA ruleB (j.val + 1) st.1 st.2 := by
  have hj_ne : mA j ≠ mB j := (firstDiff_eq_some_iff mA mB j).mp hfd |>.1
  have hj_min : ∀ i : Fin (C - 1), i.val < j.val → mA i = mB i := fun i hi =>
    (firstDiff_eq_some_iff mA mB j).mp hfd |>.2 i hi
  have hkj : k ≤ j.val := not_lt.mp fun hlt => by
    have h := hInv.1 j hlt; exact hj_ne (h.1.trans h.2.symm)
  have hlt_true : ∀ i : Fin (C - 1), i.val < j.val →
      mA i = sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) i ∧
      mB i = sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) i := fun i hi => by
    have hA := sim2InvAt_eq_true hC hM m0 m1 ruleA ruleB hInv j.val hj_min i hi
    exact ⟨hA, (hj_min i hi).symm.trans hA⟩
  have hpreA : sim2PrefixOfBits hC hM m0 m1 mA j =
      sim2PrefixOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j :=
    sim2PrefixOfBits_eq_of_lt hC hM m0 m1 _ _ j fun i hi => (hlt_true i hi).1
  have hpreB : sim2PrefixOfBits hC hM m0 m1 mB j =
      sim2PrefixOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j :=
    sim2PrefixOfBits_eq_of_lt hC hM m0 m1 _ _ j fun i hi => (hlt_true i hi).2
  have hmAj : mA j = ruleA j (sim2PrefixOfBits hC hM m0 m1
      (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j) := by
    rw [← hpreA]; exact (hInv.2 j hkj).1
  have hmBj : mB j = ruleB j (sim2PrefixOfBits hC hM m0 m1
      (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j) := by
    rw [← hpreB]; exact (hInv.2 j hkj).2
  have hmis : sim2Mistake hC hM m0 m1 ruleA ruleB j = true := by
    dsimp only [sim2Mistake]; rw [decide_eq_true_eq, ← hmAj, ← hmBj]; exact hj_ne
  refine ⟨hkj, hmis, ?_⟩
  dsimp only [sim2Step]
  by_cases hev : (j.val + 2) % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hnot : (j.val + 2) % 2 ≠ 1 := by omega
    have htrue_j : sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) j = mB j := by
      rw [sim2Build_eq_rule]; dsimp [sim2TrueRule]; simp only [hnot, ↓reduceIte]; exact hmBj.symm
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hij : i.val < j.val
      · rw [sim2FlipRecompute_lt hC hM m0 m1 ruleA mA j i hij]; exact hlt_true i hij
      · have hji : i = j := Fin.ext (by omega)
        subst hji
        have hflip_j : (!mA i) = mB i := by
          cases h1 : mA i <;> cases h2 : mB i <;> simp_all
        rw [sim2FlipRecompute_self hC hM m0 m1 ruleA mA i, hflip_j, htrue_j]; exact ⟨rfl, rfl⟩
    · have hgt : j.val < i.val := by omega
      exact ⟨sim2FlipRecompute_gt hC hM m0 m1 ruleA mA j i hgt,
        (hInv.2 i (by omega)).2⟩
  · simp only [hev, ↓reduceIte]
    have hodd : (j.val + 2) % 2 = 1 := by omega
    have htrue_j : sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB) j = mA j := by
      rw [sim2Build_eq_rule]; dsimp [sim2TrueRule]; simp only [hodd, ↓reduceIte]; exact hmAj.symm
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hij : i.val < j.val
      · rw [sim2FlipRecompute_lt hC hM m0 m1 ruleB mB j i hij]; exact hlt_true i hij
      · have hji : i = j := Fin.ext (by omega)
        subst hji
        have hflip_j : (!mB i) = mA i := by
          cases h1 : mA i <;> cases h2 : mB i <;> simp_all
        rw [sim2FlipRecompute_self hC hM m0 m1 ruleB mB i, hflip_j, htrue_j]; exact ⟨rfl, rfl⟩
    · have hgt : j.val < i.val := by omega
      exact ⟨(hInv.2 i (by omega)).1,
        sim2FlipRecompute_gt hC hM m0 m1 ruleB mB j i hgt⟩

/-! ### Exact distribution of `sim2TrueM` and stopping-time + Pinsker mistake bound -/

/-- Conditional probability that round `i + 2` message is `true`, given `(x, pre)` (Alice) or
`(y, pre)` (Bob). -/
@[expose] noncomputable def sim2ProbTrue {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C - 1)) :
    (X ⊕ Y) × PrefixLT M ⟨i.val + 2, by omega⟩ → ℝ := fun u =>
  match u.1 with
  | Sum.inl x =>
    (condPMFX p ⟨i.val + 2, by omega⟩ x u.2
      (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal
  | Sum.inr y =>
    (condPMFY p ⟨i.val + 2, by omega⟩ y u.2
      (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal

theorem sim2ProbTrue_bounds {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (i : Fin (C - 1))
    (u : (X ⊕ Y) × PrefixLT M ⟨i.val + 2, by omega⟩) :
    0 ≤ sim2ProbTrue hM p i u ∧ sim2ProbTrue hM p i u ≤ 1 := by
  unfold sim2ProbTrue
  cases u with
  | mk s pre =>
    cases s <;>
      exact ⟨ENNReal.toReal_nonneg,
        by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩

/-- Exact true-transcript distribution factorization: for independent threshold couplings
`acc_ρ i` matching `sim2ProbTrue hM p i`, and round-1 `outA1` matching `condPMFX p 1`, the
resulting true transcript `sim2TrueM` has exact conditional distribution `p(m | x, y)`. -/
theorem sim2TrueM_dist {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {R₁ : Type*} [Fintype R₁] (ν₁ : PMF R₁)
    (outA1 : X × M 0 → R₁ → M ⟨1, by omega⟩)
    (houtA1 : ∀ x m0 v,
      (∑ r1 : R₁, @ite _ (outA1 (x, m0) r1 = v) (Classical.propDecidable _) ((ν₁ r1).toReal) (0)) =
      (condPMFX p ⟨1, by omega⟩ x (prefixLT (sim2TransOfBits hC hM m0 v (fun _ => false))
        ⟨1, by omega⟩) v).toReal)
    {Ω_ρ : Fin (C - 1) → Type*} [∀ i, Fintype (Ω_ρ i)]
    (ν_ρ : ∀ i, PMF (Ω_ρ i))
    (acc_ρ : ∀ i, (X ⊕ Y) × PrefixLT M ⟨i.val + 2, by omega⟩ → Ω_ρ i → Bool)
    (hacc_ρ : ∀ i u,
      (∑ ω : Ω_ρ i, @ite _ (acc_ρ i u ω =
        true) (Classical.propDecidable _) ((ν_ρ i ω).toReal) (0)) =
        sim2ProbTrue hM p i u)
    (x : X) (y : Y) (m : Transcript M) (_hxy : 0 < (margXY p (x, y)).toReal) :
    let νSeq : PMF (∀ i : Fin (C - 1), Ω_ρ i) := PMF.pi ν_ρ
    (margXY p (x, y)).toReal *
      (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
        @ite _ (sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
            (sim2Build hC hM m0 (outA1 (x, m0) r1)
              (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) =
                  m) (Classical.propDecidable _)
                    ((margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal)) (0)) =
    (p (x, y, m)).toReal := by
  classical
  intro νSeq
  have hacc_ρ' : ∀ i u,
      (∑ ω : Ω_ρ i, if acc_ρ i u ω = true then (ν_ρ i ω).toReal else 0) =
        sim2ProbTrue hM p i u := fun i u =>
    (Finset.sum_congr rfl fun ω _ => by by_cases h : acc_ρ i u ω = true <;> simp [h]).trans
      (hacc_ρ i u)
  have hdist_supp : ∀ m' : Transcript M, (x, y, m') ∈ p.support →
      (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
          if sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
              (sim2Build hC hM m0 (outA1 (x, m0) r1)
                (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m'
          then (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0) =
      (p (x, y, m')).toReal := by
    intro m' hpm'
    classical
    have hsum_eq : (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
          if sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
              (sim2Build hC hM m0 (outA1 (x, m0) r1)
                (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m'
          then (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0) =
        (margM0 p (m' 0)).toReal *
          (condPMFX p ⟨1, by omega⟩ x (prefixLT m' ⟨1, by omega⟩) (m' ⟨1, by omega⟩)).toReal *
          ∏ i : Fin (C - 1),
            if (i.val + 2) % 2 = 1 then
              (condPMFX p ⟨i.val + 2, by omega⟩ x (prefixLT m' ⟨i.val + 2, by omega⟩)
                (m' ⟨i.val + 2, by omega⟩)).toReal
            else
              (condPMFY p ⟨i.val + 2, by omega⟩ y (prefixLT m' ⟨i.val + 2, by omega⟩)
                (m' ⟨i.val + 2, by omega⟩)).toReal := by
      have hm_eq_iff : ∀ (m0 : M 0) (r1 : R₁) (ρ : ∀ i : Fin (C - 1), Ω_ρ i),
          sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
              (sim2Build hC hM m0 (outA1 (x, m0) r1)
                (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m' ↔
          m0 = m' 0 ∧ outA1 (x, m' 0) r1 = m' ⟨1, by omega⟩ ∧
            ∀ i : Fin (C - 1),
              sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                (prefixLT m' ⟨i.val + 2, by omega⟩) =
              sim2BitsOfTrans hM m' i := by
        intro m0 r1 ρ
        constructor
        · intro h
          have h0 : m0 = m' 0 := by
            have := congrFun h 0; dsimp [sim2TransOfBits] at this; exact this
          subst h0
          have h1 : outA1 (x, m' 0) r1 = m' ⟨1, by omega⟩ := by
            have := congrFun h ⟨1, by omega⟩; dsimp [sim2TransOfBits] at this; exact this
          refine ⟨rfl, h1, fun i => ?_⟩
          have hb : sim2Build hC hM (m' 0) (outA1 (x, m' 0) r1)
              (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i))) = sim2BitsOfTrans hM m' := by
            conv_rhs => rw [← h]
            exact (sim2BitsOfTrans_transOfBits _ _ _ _ _).symm
          have hrule := sim2Build_eq_rule hC hM (m' 0) (outA1 (x, m' 0) r1)
            (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
              (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i))) i
          rw [hb, h1, sim2PrefixOfBits_bitsOfTrans] at hrule
          exact hrule.symm
        · rintro ⟨rfl, h1, hall⟩
          have hbuild : sim2Build hC hM (m' 0) (outA1 (x, m' 0) r1)
              (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i))) = sim2BitsOfTrans hM m' := by
            funext i
            induction hn : i.val using Nat.strong_induction_on generalizing i with
            | ind n ih =>
              subst hn
              rw [sim2Build_eq_rule]
              have hpre : sim2PrefixOfBits hC hM (m' 0) (outA1 (x, m' 0) r1)
                  (sim2Build hC hM (m' 0) (outA1 (x, m' 0) r1)
                    (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                      (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) i =
                  prefixLT m' ⟨i.val + 2, by omega⟩ := by
                rw [← sim2PrefixOfBits_bitsOfTrans hC hM m' i, h1]
                exact sim2PrefixOfBits_eq_of_lt hC hM _ _ _ _ i fun j hj => by
                  rw [← h1]; exact ih j.val hj j rfl
              rw [hpre]; exact hall i
          rw [hbuild, h1, sim2TransOfBits_bitsOfTrans]
      simp_rw [hm_eq_iff]
      rw [Finset.sum_eq_single (m' 0)]
      · have hfac : (∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
            if m' 0 = m' 0 ∧ outA1 (x, m' 0) r1 = m' ⟨1, by omega⟩ ∧
              ∀ i : Fin (C - 1),
                sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                  (prefixLT m' ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m' i
            then (margM0 p (m' 0)).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0) =
            (margM0 p (m' 0)).toReal *
              (∑ r1 : R₁, if outA1 (x, m' 0) r1 = m' ⟨1, by omega⟩ then (ν₁ r1).toReal else 0) *
              (∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
                if ∀ i : Fin (C - 1),
                  sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                    (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                    (prefixLT m' ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m' i
                then (νSeq ρ).toReal else 0) := by
          have hite2 : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (a b c : ℝ),
              (if P ∧ Q then a * (b * c) else 0) =
                a * ((if P then b else 0) * (if Q then c else 0)) := by
            intro P Q _ _ a b c
            by_cases hP : P
            · by_cases hQ : Q <;> [simp [hP, hQ]; simp [hP, hQ]]
            · simp [hP]
          simp only [true_and]
          simp_rw [hite2]
          simp_rw [← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          ring
        rw [hfac, houtA1]
        have hpre1 : prefixLT (sim2TransOfBits hC hM (m' 0) (m' ⟨1, by omega⟩) (fun _ => false))
            ⟨1, by omega⟩ = prefixLT m' ⟨1, by omega⟩ := by
          funext ⟨j, hj⟩
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
          subst hj0; rfl
        rw [hpre1]
        congr 1
        have hpi : (∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
            if ∀ i : Fin (C - 1),
              sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                (prefixLT m' ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m' i
            then (νSeq ρ).toReal else 0) =
            ∏ i : Fin (C - 1), ∑ ω : Ω_ρ i,
              if (if (i.val + 2) % 2 = 1 then
                    acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) ω
                  else acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) ω) =
                sim2BitsOfTrans hM m' i
              then (ν_ρ i ω).toReal else 0 := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp_rw [νSeq, PMF.pi_apply, ENNReal.toReal_prod]
          by_cases hall : ∀ i : Fin (C - 1),
              (if (i.val + 2) % 2 = 1 then
                 acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) (ρ i)
               else acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) (ρ i)) =
              sim2BitsOfTrans hM m' i
          · have hall' : ∀ i : Fin (C - 1),
                sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                  (prefixLT m' ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m' i := hall
            simp only [hall', implies_true, ↓reduceIte]
            exact Finset.prod_congr rfl fun i _ => by simp only [hall i, ↓reduceIte]
          · have hall' : ¬∀ i : Fin (C - 1),
                sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)) i
                  (prefixLT m' ⟨i.val + 2, by omega⟩) = sim2BitsOfTrans hM m' i := hall
            simp only [hall', ↓reduceIte]
            push Not at hall; obtain ⟨i0, hi0⟩ := hall
            exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte])).symm
        rw [hpi]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hbool_sum : ∀ (ν : PMF (M ⟨i.val + 2, by omega⟩)),
            (ν (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) false)).toReal +
            (ν (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal = 1 := fun ν => by
          have htot := PMF.sum_toReal ν
          have hne : sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) false ≠
              sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true := fun hc => by
            have := congrArg (sim2ToB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega)) hc
            rw [sim2ToB_ofB, sim2ToB_ofB] at this; exact Bool.noConfusion this
          have h2 : ∑ v : M ⟨i.val + 2, by omega⟩, (ν v).toReal =
              (ν (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) false)).toReal +
              (ν (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
              Finset.sum_eq_single (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)]
            · intro v hv hv2; exfalso
              have hvb := (sim2OfB_toB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) v).symm
              cases htv : sim2ToB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) v
              · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
              · rw [htv] at hvb; exact hv2 hvb
            · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
          linarith
        by_cases hodd : (i.val + 2) % 2 = 1
        · simp only [hodd, ↓reduceIte]
          cases hb : sim2BitsOfTrans hM m' i
          · have hcomp : (∑ ω : Ω_ρ i,
                if acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) ω = false
                then (ν_ρ i ω).toReal else 0) =
                1 - (∑ ω : Ω_ρ i,
                  if acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) ω = true
                  then (ν_ρ i ω).toReal else 0) := by
              have htot := PMF.sum_toReal (ν_ρ i)
              have : (∑ ω : Ω_ρ i,
                    if acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) ω = false
                    then (ν_ρ i ω).toReal else 0) +
                  (∑ ω : Ω_ρ i,
                    if acc_ρ i (Sum.inl x, prefixLT m' ⟨i.val + 2, by omega⟩) ω = true
                    then (ν_ρ i ω).toReal else 0) = 1 := by
                rw [← Finset.sum_add_distrib, ← htot]
                exact Finset.sum_congr rfl fun ω _ => by cases acc_ρ i _ ω <;> simp
              linarith
            rw [hcomp, hacc_ρ']; dsimp [sim2ProbTrue]
            have hm_eq : sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) false =
                m' ⟨i.val + 2, by omega⟩ := by rw [← hb]; exact sim2OfB_toB hM _ _ _
            rw [← hm_eq]
            linarith [hbool_sum
              (condPMFX p ⟨i.val + 2, by omega⟩ x (prefixLT m' ⟨i.val + 2, by omega⟩))]
          · rw [hacc_ρ']; dsimp [sim2ProbTrue]
            have hm_eq : sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true =
                m' ⟨i.val + 2, by omega⟩ := by rw [← hb]; exact sim2OfB_toB hM _ _ _
            rw [hm_eq]
        · simp only [hodd, ↓reduceIte]
          cases hb : sim2BitsOfTrans hM m' i
          · have hcomp : (∑ ω : Ω_ρ i,
                if acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) ω = false
                then (ν_ρ i ω).toReal else 0) =
                1 - (∑ ω : Ω_ρ i,
                  if acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) ω = true
                  then (ν_ρ i ω).toReal else 0) := by
              have htot := PMF.sum_toReal (ν_ρ i)
              have : (∑ ω : Ω_ρ i,
                    if acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) ω = false
                    then (ν_ρ i ω).toReal else 0) +
                  (∑ ω : Ω_ρ i,
                    if acc_ρ i (Sum.inr y, prefixLT m' ⟨i.val + 2, by omega⟩) ω = true
                    then (ν_ρ i ω).toReal else 0) = 1 := by
                rw [← Finset.sum_add_distrib, ← htot]
                exact Finset.sum_congr rfl fun ω _ => by cases acc_ρ i _ ω <;> simp
              linarith
            rw [hcomp, hacc_ρ']; dsimp [sim2ProbTrue]
            have hm_eq : sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) false =
                m' ⟨i.val + 2, by omega⟩ := by rw [← hb]; exact sim2OfB_toB hM _ _ _
            rw [← hm_eq]
            linarith [hbool_sum
              (condPMFY p ⟨i.val + 2, by omega⟩ y (prefixLT m' ⟨i.val + 2, by omega⟩))]
          · rw [hacc_ρ']; dsimp [sim2ProbTrue]
            have hm_eq : sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true =
                m' ⟨i.val + 2, by omega⟩ := by rw [← hb]; exact sim2OfB_toB hM _ _ _
            rw [hm_eq]
      · intro m0' _ hm0'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hm0']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsum_eq]
    have hp_fac := hp x y m'
    let i1 : { j : Fin (C + 1) // 0 < j.val } := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at hp_fac
    simp only [i1, Nat.one_mod, ↓reduceIte] at hp_fac
    have hprod_eq : (∏ j ∈ Finset.univ.erase i1,
        if j.1.val % 2 = 1 then condMsgGivenX p j.1 x m' else condMsgGivenY p j.1 y m') =
        ∏ i : Fin (C - 1),
          if (i.val + 2) % 2 = 1 then condMsgGivenX p ⟨i.val + 2, by omega⟩ x m'
          else condMsgGivenY p ⟨i.val + 2, by omega⟩ y m' := by
      refine Finset.prod_bij (fun j hj => ⟨j.1.val - 2, by
          have hne := (Finset.mem_erase.mp hj).1
          have : j.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
          have := j.2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have h1 := (Finset.mem_erase.mp ha).1; have h2 := (Finset.mem_erase.mp hb).1
          have : a.1.val ≠ 1 := fun h' => h1 (Subtype.ext (Fin.ext h'))
          have : b.1.val ≠ 1 := fun h' => h2 (Subtype.ext (Fin.ext h'))
          have := a.2; have := b.2
          exact Subtype.ext (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)))
        (fun i _ => ⟨⟨⟨i.val + 2, by omega⟩, by dsimp; omega⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have hv := congrArg (fun u => u.1.val) h; dsimp [i1] at hv; omega,
            Finset.mem_univ _⟩, Fin.ext (by simp only; omega)⟩)
        (fun j hj => by
          have hne := (Finset.mem_erase.mp hj).1
          have : j.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
          have := j.2; have h2 : 2 ≤ j.1.val := by omega
          dsimp only; simp only [Nat.sub_add_cancel h2])
    dsimp only [i1] at hprod_eq
    rw [hprod_eq] at hp_fac
    have hpos := marg_pos_of_mem_support hpm'
    have hpx : ∀ j : Fin (C + 1), 0 < (margXPrefixLT p j (x, prefixLT m' j)).toReal := fun j =>
      lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 j)) (x, y, m')))
    have hpy : ∀ j : Fin (C + 1), 0 < (margYPrefixLT p j (y, prefixLT m' j)).toReal := fun j =>
      lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 j)) (x, y, m')))
    rw [condPMFX_apply_toReal p ⟨1, by omega⟩ x m' (hpx _)]
    have hpt_eq : (∏ i : Fin (C - 1),
        if (i.val + 2) % 2 = 1 then
          (condPMFX p ⟨i.val + 2, by omega⟩ x (prefixLT m' ⟨i.val + 2, by omega⟩)
            (m' ⟨i.val + 2, by omega⟩)).toReal
        else
          (condPMFY p ⟨i.val + 2, by omega⟩ y (prefixLT m' ⟨i.val + 2, by omega⟩)
            (m' ⟨i.val + 2, by omega⟩)).toReal) =
        ∏ i : Fin (C - 1),
          if (i.val + 2) % 2 = 1 then condMsgGivenX p ⟨i.val + 2, by omega⟩ x m'
          else condMsgGivenY p ⟨i.val + 2, by omega⟩ y m' :=
      Finset.prod_congr rfl fun i _ => by
        split_ifs
        · exact condPMFX_apply_toReal p _ x m' (hpx _)
        · exact condPMFY_apply_toReal p _ y m' (hpy _)
    rw [hpt_eq]; linarith
  have hite_goal :
      (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
        @ite _ (sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
            (sim2Build hC hM m0 (outA1 (x, m0) r1)
              (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m)
          (Classical.propDecidable _)
          ((margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal)) 0) =
      (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
        if sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
            (sim2Build hC hM m0 (outA1 (x, m0) r1)
              (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m
        then (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hite_goal]
  by_cases hpm : (x, y, m) ∈ p.support
  · exact hdist_supp m hpm
  · have hp0 : (p (x, y, m)).toReal = 0 := by
      rw [(p.apply_eq_zero_iff _).mpr hpm, ENNReal.toReal_zero]
    rw [hp0]
    let g : Transcript M → ℝ := fun m' =>
      (margXY p (x, y)).toReal *
        (∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
          if sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
              (sim2Build hC hM m0 (outA1 (x, m0) r1)
                (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m'
          then (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0)
    have hg_nn : ∀ m', 0 ≤ g m' := fun m' =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity)
    have hg_sum : ∑ m' : Transcript M, g m' = (margXY p (x, y)).toReal := by
      dsimp only [g]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : (∑ m0 : M 0, ∑ m' : Transcript M, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
          if sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
              (sim2Build hC hM m0 (outA1 (x, m0) r1)
                (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                  (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))) = m'
          then (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) else 0) = 1 := by
        calc
          _ = ∑ m0 : M 0, ∑ r1 : R₁, ∑ ρ : (∀ i : Fin (C - 1), Ω_ρ i),
                (margM0 p m0).toReal * ((ν₁ r1).toReal * (νSeq ρ).toReal) := by
            refine Finset.sum_congr rfl fun m0 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_eq_single (sim2TransOfBits hC hM m0 (outA1 (x, m0) r1)
                (sim2Build hC hM m0 (outA1 (x, m0) r1)
                  (sim2TrueRule (fun i pre => acc_ρ i (Sum.inl x, pre) (ρ i))
                    (fun i pre => acc_ρ i (Sum.inr y, pre) (ρ i)))))]
            · simp
            · intro m' _ hm'; simp [hm'.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          _ = 1 := by
            simp_rw [← Finset.mul_sum, PMF.sum_toReal, mul_one, PMF.sum_toReal, mul_one]
            exact PMF.sum_toReal _
      rw [h1, mul_one]
    have hp_sum : ∑ m' : Transcript M,
        (if (x, y, m') ∈ p.support then g m' else 0) = (margXY p (x, y)).toReal := by
      calc
        _ = ∑ m' : Transcript M, (p (x, y, m')).toReal := by
          refine Finset.sum_congr rfl fun m' _ => ?_
          by_cases hm' : (x, y, m') ∈ p.support
          · simp only [hm', ↓reduceIte]; exact hdist_supp m' hm'
          · simp only [hm', ↓reduceIte]
            rw [(p.apply_eq_zero_iff _).mpr hm', ENNReal.toReal_zero]
        _ = (margXY p (x, y)).toReal := (margXY_apply_toReal p x y).symm
    have hrem : ∑ m' : Transcript M, (if (x, y, m') ∈ p.support then 0 else g m') = 0 := by
      have : (∑ m' : Transcript M, if (x, y, m') ∈ p.support then g m' else 0) +
          (∑ m' : Transcript M, if (x, y, m') ∈ p.support then 0 else g m') =
          ∑ m' : Transcript M, g m' := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m' _ => by split_ifs <;> simp
      linarith
    have hle : g m ≤ ∑ m' : Transcript M, (if (x, y, m') ∈ p.support then 0 else g m') :=
      (Finset.single_le_sum (f := fun m' => if (x, y, m') ∈ p.support then 0 else g m')
        (fun m' _ => by split_ifs <;> [exact le_rfl; exact hg_nn m'])
        (Finset.mem_univ m)).trans' (by simp [hpm])
    rw [hrem] at hle; exact le_antisymm hle (hg_nn m)

/-! ### Stopping time and Pinsker mistake-count bound (`sim-2.tex:188-245`) -/

/-- Stopping time `t(x, y, m)` (`sim-2.tex:189-192`): smallest `j : Fin (C + 1)` with
`q(x, y, m_{≤ j}) < thr * p(x, y, m_{≤ j})`, or `none` if no such `j` exists. -/
@[expose] noncomputable def sim2StopT {X Y : Type*}
    {C : ℕ} {M : Fin (C + 1) → Type*}
    (p q : PMF (X × Y × Transcript M)) (thr : ℝ) (x : X) (y : Y) (m : Transcript M) :
    Option (Fin (C + 1)) :=
  firstTrue (C + 1) fun j =>
    decide ((margXYPrefixLE q j (x, y, prefixLE m j)).toReal <
      thr * (margXYPrefixLE p j (x, y, prefixLE m j)).toReal)

/-- `q(t ≠ ⊥) ≤ thr` (`sim-2.tex:208-213`). -/
theorem sim2_stopT_q_le {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type*} [∀ j, Fintype (M j)]
    (p q : PMF (X × Y × Transcript M)) {thr : ℝ} (hthr : 0 ≤ thr) :
    (∑ u : X × Y × Transcript M,
      if (sim2StopT p q thr u.1 u.2.1 u.2.2).isSome then (q u).toReal else 0) ≤ thr := by
  classical
  have hpart : ∀ (v : PMF (X × Y × Transcript M)) (u : X × Y × Transcript M),
      (if (sim2StopT p q thr u.1 u.2.1 u.2.2).isSome then (v u).toReal else 0) =
      ∑ j : Fin (C + 1), if sim2StopT p q thr u.1 u.2.1 u.2.2 = some j then (v u).toReal else 0 :=
    fun v u => by
      cases h : sim2StopT p q thr u.1 u.2.1 u.2.2 with
      | none => simp
      | some j =>
        simp only [Option.isSome_some, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
  simp_rw [hpart q]
  rw [Finset.sum_comm]
  -- Group by `(x, y, prefixLE m j)` at each `j`: `sim2StopT = some j` depends only on `prefixLE`.
  have hdep : ∀ (j : Fin (C + 1)) (x : X) (y : Y) (m₁ m₂ : Transcript M),
      prefixLE m₁ j = prefixLE m₂ j →
      (sim2StopT p q thr x y m₁ = some j ↔ sim2StopT p q thr x y m₂ = some j) := by
    intro j x y m₁ m₂ hpre
    have hle_eq : ∀ k : Fin (C + 1), k.val ≤ j.val → prefixLE m₁ k = prefixLE m₂ k := by
      intro k hk; funext ⟨i, hi⟩
      exact congrFun hpre ⟨i, le_trans hi hk⟩
    simp only [sim2StopT, firstTrue_eq_some_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    rw [hpre]
    exact and_congr Iff.rfl (forall₂_congr fun k hk => by rw [hle_eq k (le_of_lt hk)])
  have hper_j : ∀ j : Fin (C + 1),
      (∑ u : X × Y × Transcript M,
        if sim2StopT p q thr u.1 u.2.1 u.2.2 = some j then (q u).toReal else 0) ≤
      thr * (∑ u : X × Y × Transcript M,
        if sim2StopT p q thr u.1 u.2.1 u.2.2 = some j then (p u).toReal else 0) := by
    intro j
    let g : X × Y × Transcript M → X × Y × PrefixLE M j := fun u => (u.1, u.2.1, prefixLE u.2.2 j)
    have hfib : ∀ (v : PMF (X × Y × Transcript M)),
        (∑ u : X × Y × Transcript M,
          if sim2StopT p q thr u.1 u.2.1 u.2.2 = some j then (v u).toReal else 0) =
        ∑ w : X × Y × PrefixLE M j,
          if ∃ m : Transcript M, prefixLE m j = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = some j
          then (margXYPrefixLE v j w).toReal else 0 := fun v => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hmarg : (margXYPrefixLE v j w).toReal =
          ∑ u ∈ Finset.univ.filter (fun u => g u = w), (v u).toReal := by
        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => by
          dsimp only [g]
          by_cases h : (u.1, u.2.1, prefixLE u.2.2 j) = w
          · simp only [h, ↓reduceIte]
          · have h' : w ≠ (u.1, u.2.1, prefixLE u.2.2 j) := Ne.symm h
            simp only [h, h', ↓reduceIte]
      by_cases hex : ∃ m : Transcript M, prefixLE m j = w.2.2 ∧
          sim2StopT p q thr w.1 w.2.1 m = some j
      · obtain ⟨m0, hm0_pre, hm0_t⟩ := hex
        simp only [show ∃ m, prefixLE m j = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = some j from
          ⟨m0, hm0_pre, hm0_t⟩, ↓reduceIte, hmarg]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hgu := (Finset.mem_filter.mp hu).2
        have hx : u.1 = w.1 := congrArg Prod.fst hgu
        have hy : u.2.1 = w.2.1 := congrArg (fun z => z.2.1) hgu
        have hpre : prefixLE u.2.2 j = prefixLE m0 j :=
          (congrArg (fun z => z.2.2) hgu).trans hm0_pre.symm
        have ht : sim2StopT p q thr u.1 u.2.1 u.2.2 = some j := by
          rw [hx, hy]; exact (hdep j w.1 w.2.1 u.2.2 m0 hpre).mpr hm0_t
        simp [ht]
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hgu := (Finset.mem_filter.mp hu).2
        have hx : u.1 = w.1 := congrArg Prod.fst hgu
        have hy : u.2.1 = w.2.1 := congrArg (fun z => z.2.1) hgu
        have hpre : prefixLE u.2.2 j = w.2.2 := congrArg (fun z => z.2.2) hgu
        have hnt : sim2StopT p q thr u.1 u.2.1 u.2.2 ≠ some j := fun ht =>
          hex ⟨u.2.2, hpre, hx ▸ hy ▸ ht⟩
        simp [hnt]
    rw [hfib q, hfib p, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hex
    · obtain ⟨m0, hm0_pre, hm0_t⟩ := hex
      have hlt := ((firstTrue_eq_some_iff (C + 1) _ j).mp hm0_t).1
      rw [decide_eq_true_eq, hm0_pre] at hlt
      exact le_of_lt hlt
    · rw [mul_zero]
  calc
    _ ≤ ∑ j : Fin (C + 1), thr * ∑ u : X × Y × Transcript M,
          if sim2StopT p q thr u.1 u.2.1 u.2.2 = some j then (p u).toReal else 0 :=
      Finset.sum_le_sum fun j _ => hper_j j
    _ = thr * ∑ u : X × Y × Transcript M,
          if (sim2StopT p q thr u.1 u.2.1 u.2.2).isSome then (p u).toReal else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun u _ => (hpart p u).symm
    _ ≤ thr * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ hthr
      calc
        _ ≤ ∑ u : X × Y × Transcript M, (p u).toReal := Finset.sum_le_sum fun _ _ => by
              split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := PMF.sum_toReal p
    _ = thr := mul_one thr

/-- Combined stopping-time + Pinsker mistake-count expectation bound (`sim-2.tex:233-245`):
`∑_{i=2}^C Pr_p[E_i = 1 ∧ t = ⊥] ≤ (4 / thr) * √(C * Mval)` (where `thr = 2^(-3 * M_eff / I)`). -/
theorem sim2_mistakes_expect_le {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p q : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
    {f : X → Y → Bool} {I Mval thr : ℝ} (hI : 1 ≤ I) (hthr : 0 < thr)
    (hM_ub : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ u : X × Y × Transcript M, (p u).toReal *
      (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then
        ∑ i : Fin (C - 1),
          |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
           sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
       else 0)) ≤
    (4 / thr) * Real.sqrt ((C : ℝ) * Mval) := by
  classical
  -- Step 1: On `sim2StopT = none`, `p(x, y, m_{< i}) ≤ (1/thr) * q(x, y, m_{< i})` for all `i ≥ 2`.
  have hnone_le : ∀ (x : X) (y : Y) (m : Transcript M) (i : Fin (C - 1)),
      sim2StopT p q thr x y m = none →
      (margXYPrefixLT p ⟨i.val + 2, by omega⟩ (x, y, prefixLT m ⟨i.val + 2, by omega⟩)).toReal ≤
      (1 / thr) * (margXYPrefixLT q ⟨i.val + 2, by omega⟩
        (x, y, prefixLT m ⟨i.val + 2, by omega⟩)).toReal := by
    intro x y m i hnone
    let j : Fin (C + 1) := ⟨i.val + 1, by omega⟩
    have hj_false : ¬((margXYPrefixLE q j (x, y, prefixLE m j)).toReal <
        thr * (margXYPrefixLE p j (x, y, prefixLE m j)).toReal) := by
      intro hlt
      have hne : sim2StopT p q thr x y m ≠ none := by
        intro hc
        have h1 : ∀ k : Fin (C + 1),
            decide ((margXYPrefixLE q k (x, y, prefixLE m k)).toReal <
              thr * (margXYPrefixLE p k (x, y, prefixLE m k)).toReal) = false := by
          -- If any `k` satisfies the predicate, `firstTrue` returns `some _`.
          have haux : ∀ (N : ℕ) (P : Fin N → Bool), firstTrue N P = none → ∀ k, P k = false := by
            intro N; induction N with
            | zero => intro _ _ k; exact Fin.elim0 k
            | succ N ih =>
              intro P hft k
              dsimp [firstTrue_succ] at hft
              cases h0 : P 0
              · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hft
                cases k using Fin.cases with
                | zero => exact h0
                | succ k' => exact ih _ hft k'
              · simp [h0] at hft
          exact haux (C + 1) _ hc
        have := h1 j; rw [decide_eq_true_eq.mpr hlt] at this; exact Bool.noConfusion this
      exact hne hnone
    have hge : thr * (margXYPrefixLE p j (x, y, prefixLE m j)).toReal ≤
        (margXYPrefixLE q j (x, y, prefixLE m j)).toReal := not_lt.mp hj_false
    have hlt_eq : ∀ v : PMF (X × Y × Transcript M),
        margXYPrefixLT v ⟨i.val + 2, by omega⟩ (x, y, prefixLT m ⟨i.val + 2, by omega⟩) =
        margXYPrefixLE v j (x, y, prefixLE m j) := fun v => by
      rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun u => ?_
      have hiff : (x, y, prefixLT m ⟨i.val + 2, by omega⟩) =
            (u.1, u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) ↔
          (x, y, prefixLE m j) = (u.1, u.2.1, prefixLE u.2.2 j) := by
        simp only [Prod.mk.injEq, and_congr_right_iff]
        intro _ _
        constructor
        · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, by dsimp [j] at hk ⊢; omega⟩
        · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, by dsimp [j] at hk ⊢; omega⟩
      by_cases h : (x, y, prefixLT m ⟨i.val + 2, by omega⟩) =
          (u.1, u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hlt_eq p, hlt_eq q]
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hthr]
    exact hge
  -- Step 2: For each `i`, bound `∑_u p(u) * 1_{t=⊥} * |pA - pB| ≤ (1/thr) * ∑_u q(u) * |pA - pB|`.
  have hper_i : ∀ i : Fin (C - 1),
      (∑ u : X × Y × Transcript M, (p u).toReal *
        (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then
          |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
           sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
         else 0)) ≤
      (1 / thr) * (∑ u : X × Y × Transcript M, (q u).toReal *
        (1 / 2 * ∑ v : M ⟨i.val + 2, by omega⟩,
          |condMsgGivenX p ⟨i.val + 2, by omega⟩ u.1
              (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v) -
           condMsgGivenY p ⟨i.val + 2, by omega⟩ u.2.1
              (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v)|)) := by
    intro i
    let idx : Fin (C + 1) := ⟨i.val + 2, by omega⟩
    let g : X × Y × Transcript M → X × Y × PrefixLT M idx :=
      fun u => (u.1, u.2.1, prefixLT u.2.2 idx)
    let diffFn : X × Y × PrefixLT M idx → ℝ := fun w =>
      |sim2ProbTrue hM p i (Sum.inl w.1, w.2.2) - sim2ProbTrue hM p i (Sum.inr w.2.1, w.2.2)|
    have hdiff_eq : ∀ u : X × Y × Transcript M, (u ∈ p.support) →
        diffFn (g u) = 1 / 2 * ∑ v : M idx,
          |condMsgGivenX p idx u.1 (Function.update u.2.2 idx v) -
           condMsgGivenY p idx u.2.1 (Function.update u.2.2 idx v)| := by
      intro ⟨x, y, m⟩ hpm
      have hpos := marg_pos_of_mem_support hpm
      have hpx : 0 < (margXPrefixLT p idx (x, prefixLT m idx)).toReal :=
        lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.1, prefixLT u.2.2 idx)) (x, y, m)))
      have hpy : 0 < (margYPrefixLT p idx (y, prefixLT m idx)).toReal :=
        lt_of_lt_of_le hpos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply p (fun u => (u.2.1, prefixLT u.2.2 idx)) (x, y, m)))
      have hsum_v : ∀ (νA νB : PMF (M idx)),
          ∑ v : M idx, |(νA v).toReal - (νB v).toReal| =
          2 * |(νA (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal -
               (νB (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal| := fun νA νB => by
        have hbool : ∀ ν : PMF (M idx),
            (ν (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal +
            (ν (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal = 1 := fun ν => by
          have htot := PMF.sum_toReal ν
          have hne : sim2OfB hM idx (by dsimp [idx]; omega) false ≠
              sim2OfB hM idx (by dsimp [idx]; omega) true := fun hc => by
            have := congrArg (sim2ToB hM idx (by dsimp [idx]; omega)) hc
            rw [sim2ToB_ofB, sim2ToB_ofB] at this; exact Bool.noConfusion this
          have h2 : ∑ v : M idx, (ν v).toReal =
              (ν (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal +
              (ν (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
              Finset.sum_eq_single (sim2OfB hM idx (by dsimp [idx]; omega) true)]
            · intro v hv hv2; exfalso
              have hvb := (sim2OfB_toB hM idx (by dsimp [idx]; omega) v).symm
              cases htv : sim2ToB hM idx (by dsimp [idx]; omega) v
              · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
              · rw [htv] at hvb; exact hv2 hvb
            · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
          linarith
        have hne : sim2OfB hM idx (by dsimp [idx]; omega) false ≠
            sim2OfB hM idx (by dsimp [idx]; omega) true := fun hc => by
          have := congrArg (sim2ToB hM idx (by dsimp [idx]; omega)) hc
          rw [sim2ToB_ofB, sim2ToB_ofB] at this; exact Bool.noConfusion this
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
          Finset.sum_eq_single (sim2OfB hM idx (by dsimp [idx]; omega) true)]
        · have hsub : (νA (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal -
              (νB (sim2OfB hM idx (by dsimp [idx]; omega) false)).toReal =
              -((νA (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal -
                (νB (sim2OfB hM idx (by dsimp [idx]; omega) true)).toReal) := by
            linarith [hbool νA, hbool νB]
          rw [hsub, abs_neg]; ring
        · intro v hv hv2; exfalso
          have hvb := (sim2OfB_toB hM idx (by dsimp [idx]; omega) v).symm
          cases htv : sim2ToB hM idx (by dsimp [idx]; omega) v
          · rw [htv] at hvb; exact (Finset.mem_erase.mp hv).1 hvb
          · rw [htv] at hvb; exact hv2 hvb
        · intro hc; exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) hc
      have hterm_eq : ∀ v : M idx,
          condMsgGivenX p idx x (Function.update m idx v) =
            (condPMFX p idx x (prefixLT m idx) v).toReal ∧
          condMsgGivenY p idx y (Function.update m idx v) =
            (condPMFY p idx y (prefixLT m idx) v).toReal := fun v => by
        have hpre_upd : prefixLT (Function.update m idx v) idx = prefixLT m idx := by
          funext ⟨k, hk⟩; simp only [prefixLT_apply]
          rw [Function.update_of_ne (by intro h; subst h; omega)]
        have hupd : Function.update m idx v idx = v := Function.update_self idx v m
        have h1 : condMsgGivenX p idx x (Function.update m idx v) =
            (condPMFX p idx x (prefixLT m idx) v).toReal := by
          have hc := (condPMFX_apply_toReal p idx x (Function.update m idx v)
            (by rwa [hpre_upd])).symm
          rwa [hpre_upd, hupd] at hc
        have h2 : condMsgGivenY p idx y (Function.update m idx v) =
            (condPMFY p idx y (prefixLT m idx) v).toReal := by
          have hc := (condPMFY_apply_toReal p idx y (Function.update m idx v)
            (by rwa [hpre_upd])).symm
          rwa [hpre_upd, hupd] at hc
        exact ⟨h1, h2⟩
      simp_rw [fun v => (hterm_eq v).1, fun v => (hterm_eq v).2]
      rw [hsum_v]
      dsimp [diffFn, g, sim2ProbTrue]
      ring
    -- Fiber over `w = (x, y, prefixLT m idx)`.
    have hfib_p : (∑ u : X × Y × Transcript M, (p u).toReal *
        (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then diffFn (g u) else 0)) ≤
        ∑ w : X × Y × PrefixLT M idx,
          (if ∃ m, prefixLT m idx = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = none
           then (margXYPrefixLT p idx w).toReal * diffFn w else 0) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun w _ => ?_
      have hmarg : (margXYPrefixLT p idx w).toReal =
          ∑ u ∈ Finset.univ.filter (fun u => g u = w), (p u).toReal := by
        rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => by
          dsimp only [g]
          by_cases h : (u.1, u.2.1, prefixLT u.2.2 idx) = w
          · simp only [h, ↓reduceIte]
          · have h' : w ≠ (u.1, u.2.1, prefixLT u.2.2 idx) := Ne.symm h
            simp only [h, h', ↓reduceIte]
      by_cases hex : ∃ m, prefixLT m idx = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = none
      · simp only [hex, ↓reduceIte, hmarg, Finset.sum_mul]
        refine Finset.sum_le_sum fun u hu => ?_
        have hgu := (Finset.mem_filter.mp hu).2
        rw [hgu]; split_ifs
        · exact le_rfl
        · simp only [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
      · simp only [hex, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
        have hgu := (Finset.mem_filter.mp hu).2
        have hne : sim2StopT p q thr u.1 u.2.1 u.2.2 ≠ none := fun hn =>
          hex ⟨u.2.2, congrArg (fun z => z.2.2) hgu,
            (congrArg Prod.fst hgu) ▸ (congrArg (fun z => z.2.1) hgu) ▸ hn⟩
        simp [hne]
    have hfib_q : ∑ w : X × Y × PrefixLT M idx,
        (if ∃ m, prefixLT m idx = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = none
         then (margXYPrefixLT p idx w).toReal * diffFn w else 0) ≤
        (1 / thr) * ∑ u : X × Y × Transcript M, (q u).toReal * diffFn (g u) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hmarg : (margXYPrefixLT q idx w).toReal =
          ∑ u ∈ Finset.univ.filter (fun u => g u = w), (q u).toReal := by
        rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => by
          dsimp only [g]
          by_cases h : (u.1, u.2.1, prefixLT u.2.2 idx) = w
          · simp only [h, ↓reduceIte]
          · have h' : w ≠ (u.1, u.2.1, prefixLT u.2.2 idx) := Ne.symm h
            simp only [h, h', ↓reduceIte]
      by_cases hex : ∃ m, prefixLT m idx = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = none
      · obtain ⟨m0, hm0_pre, hm0_n⟩ := hex
        simp only [show ∃ m, prefixLT m idx = w.2.2 ∧ sim2StopT p q thr w.1 w.2.1 m = none from
          ⟨m0, hm0_pre, hm0_n⟩, ↓reduceIte]
        have hq_eq : (∑ u ∈ Finset.univ.filter (fun u => g u = w), (q u).toReal * diffFn (g u)) =
            (margXYPrefixLT q idx w).toReal * diffFn w := by
          rw [hmarg, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        rw [hq_eq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hnl := hnone_le w.1 w.2.1 m0 i hm0_n
        rwa [hm0_pre] at hnl
      · simp only [hex, ↓reduceIte]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    refine (hfib_p.trans hfib_q).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hqu : u ∈ q.support
    · have hsupp : q.support ⊆ p.support := fun ⟨a, b, c⟩ h =>
        (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg
          (Ne.symm ((marginalInfoDist_le_iff.mp hM_ub) a b c h).1))
      rw [hdiff_eq u (hsupp hqu)]
    · have hq0 : (q u).toReal = 0 := by rw [(q.apply_eq_zero_iff _).mpr hqu, ENNReal.toReal_zero]
      simp [hq0]
  -- Step 3: Sum over `i : Fin (C - 1)` and apply `lemma_pinsker_l1_bound`.
  have hsum_i : (∑ u : X × Y × Transcript M, (p u).toReal *
      (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then
        ∑ i : Fin (C - 1),
          |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
           sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
       else 0)) ≤
      (1 / (2 * thr)) * (∑ u : X × Y × Transcript M, (q u).toReal *
        ∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
          ∑ v : M i.1,
            |condMsgGivenX p i.1 u.1 (Function.update u.2.2 i.1 v) -
             condMsgGivenY p i.1 u.2.1 (Function.update u.2.2 i.1 v)|) := by
    have hlhs : (∑ u : X × Y × Transcript M, (p u).toReal *
        (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then
          ∑ i : Fin (C - 1),
            |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
             sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
         else 0)) =
        ∑ i : Fin (C - 1), ∑ u : X × Y × Transcript M, (p u).toReal *
          (if sim2StopT p q thr u.1 u.2.1 u.2.2 = none then
            |sim2ProbTrue hM p i (Sum.inl u.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩) -
             sim2ProbTrue hM p i (Sum.inr u.2.1, prefixLT u.2.2 ⟨i.val + 2, by omega⟩)|
           else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    rw [hlhs]
    calc
      _ ≤ ∑ i : Fin (C - 1), (1 / thr) * (∑ u : X × Y × Transcript M, (q u).toReal *
            (1 / 2 * ∑ v : M ⟨i.val + 2, by omega⟩,
              |condMsgGivenX p ⟨i.val + 2, by omega⟩ u.1
                  (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v) -
               condMsgGivenY p ⟨i.val + 2, by omega⟩ u.2.1
                  (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v)|)) :=
        Finset.sum_le_sum fun i _ => hper_i i
      _ = (1 / (2 * thr)) * (∑ u : X × Y × Transcript M, (q u).toReal *
            ∑ i : Fin (C - 1), ∑ v : M ⟨i.val + 2, by omega⟩,
              |condMsgGivenX p ⟨i.val + 2, by omega⟩ u.1
                  (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v) -
               condMsgGivenY p ⟨i.val + 2, by omega⟩ u.2.1
                  (Function.update u.2.2 ⟨i.val + 2, by omega⟩ v)|) := by
        rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_; congr 1
        refine Finset.sum_bij (fun (i : Fin (C - 1)) _ => ⟨⟨i.val + 2, by omega⟩, by dsimp; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h =>
            Fin.ext (by have hv := congrArg (fun z => z.1.val) h; dsimp at hv; omega))
          (fun j _ => ⟨⟨j.1.val - 2, by have := j.2; have := j.1.isLt; omega⟩,
            Finset.mem_univ _, Subtype.ext (Fin.ext (by have := j.2; dsimp; omega))⟩)
          (fun _ _ => rfl)
  have hpink := lemma_pinsker_l1_bound hI hM_ub
  calc
    _ ≤ (1 / (2 * thr)) * (8 * Real.sqrt ((C : ℝ) * Mval)) :=
      hsum_i.trans (mul_le_mul_of_nonneg_left hpink (by positivity))
    _ = (4 / thr) * Real.sqrt ((C : ℝ) * Mval) := by field_simp; ring

end SimGeneralDefs

section SimGeneralDefsAPI

theorem sim2TransOfBits_apply {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (bits : Fin (C - 1) → Bool) (j : Fin (C + 1)) :
    sim2TransOfBits hC hM m0 m1 bits j =
      if h0 : j.val = 0 then cast (congrArg M (Fin.ext h0).symm) m0
      else if h1 : j.val = 1 then cast (congrArg M (Fin.ext h1).symm) m1
      else sim2OfB hM j (by omega) (bits ⟨j.val - 2, by omega⟩) := rfl

@[simp] theorem sim2Step_none {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (state : (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool)) :
    sim2Step hC hM m0 m1 ruleA ruleB state none = state := rfl

@[simp] theorem sim2Step_some {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (state : (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool)) (j : Fin (C - 1)) :
    sim2Step hC hM m0 m1 ruleA ruleB state (some j) =
      if (j.val + 2) % 2 = 0 then (sim2FlipRecompute hC hM m0 m1 ruleA state.1 j, state.2)
      else (state.1, sim2FlipRecompute hC hM m0 m1 ruleB state.2 j) := rfl

theorem sim2TrueRule_apply {C : ℕ} {M : Fin (C + 1) → Type}
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool)
    (i : Fin (C - 1)) (pre : PrefixLT M ⟨i.val + 2, by omega⟩) :
    sim2TrueRule ruleA ruleB i pre = if (i.val + 2) % 2 = 1 then ruleA i pre else ruleB i pre := rfl

theorem sim2Mistake_eq {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ruleA ruleB : (i : Fin (C - 1)) → PrefixLT M ⟨i.val + 2, by omega⟩ → Bool) (j : Fin (C - 1)) :
    sim2Mistake hC hM m0 m1 ruleA ruleB j =
      decide (ruleA j (sim2PrefixOfBits hC hM m0 m1
        (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j) ≠
        ruleB j (sim2PrefixOfBits hC hM m0 m1
          (sim2Build hC hM m0 m1 (sim2TrueRule ruleA ruleB)) j)) := rfl

theorem sim2ProbTrue_inl {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (p : PMF (X × Y × Transcript M))
    (i : Fin (C - 1)) (x : X) (pre : PrefixLT M ⟨i.val + 2, by omega⟩) :
    sim2ProbTrue hM p i (Sum.inl x, pre) =
      (condPMFX p ⟨i.val + 2, by omega⟩ x pre
        (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal := rfl

theorem sim2ProbTrue_inr {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool) (p : PMF (X × Y × Transcript M))
    (i : Fin (C - 1)) (y : Y) (pre : PrefixLT M ⟨i.val + 2, by omega⟩) :
    sim2ProbTrue hM p i (Sum.inr y, pre) =
      (condPMFY p ⟨i.val + 2, by omega⟩ y pre
        (sim2OfB hM ⟨i.val + 2, by omega⟩ (by dsimp; omega) true)).toReal := rfl

end SimGeneralDefsAPI

end Papers.arxiv_2312_03076

