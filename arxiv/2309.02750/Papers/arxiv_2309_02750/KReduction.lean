module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Ćirić, Ivana Micić, Stefan
   Stanimirović, Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata",
   arXiv:2309.02750, https://arxiv.org/abs/2309.02750, DOI: https://doi.org/10.4204/EPTCS.386.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02750.Automaton

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Approximate State Reduction (`k`-Reduction) of Fuzzy Finite Automata

This module formalizes all four main theorems of Section 4 of Miroslav Ćirić, Ivana Micić,
Stefan Stanimirović, and Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata"
(`arXiv:2309.02750`), together with the comparative state-count inequalities (Section 4) and the
bounded-length word-tree cardinality bound (Section 5).

## Main definitions

- `FuzzyAutomaton.rightInvSeq`: the sequence `{Q_k}_{k ∈ ℕ}` (equation `(15)` / `\label{eq:seq.Q}`)
- `FuzzyAutomaton.leftInvSeq`: the sequence `{P_k}_{k ∈ ℕ}` (equation `(18)` / `\label{eq:seq.P}`)
- `FuzzyAutomaton.weakRightInvSeq`: the sequence `{Q̂_k}_{k ∈ ℕ}`
  (equation `(19)` / `\label{eq:seq.hatQ}`)
- `FuzzyAutomaton.weakLeftInvSeq`: the sequence `{P̂_k}_{k ∈ ℕ}`
  (equation `(21)` / `\label{eq:seq.hatP}`)

## Main results

- **Theorem 4.1**: `rightInvSeq_isFuzzyQuasiOrder` (a),
  `rowAutomaton_rightInvSeq_kEquivalent` (b), `factorAutomaton_rightInvSeq_kEquivalent` (c),
  `rightInvSeq_eq_of_stabilizes`, `rowAutomaton_rightInvSeq_equivalent_of_stabilizes`, and
  `factorAutomaton_rightInvSeq_equivalent_of_stabilizes` (d), plus
  `rightInvSeq_isGreatest_rightInvariant_of_stabilizes`
- **Theorem 4.2**: `leftInvSeq_isFuzzyQuasiOrder` (a),
  `rowAutomaton_leftInvSeq_kEquivalent` (b), `factorAutomaton_leftInvSeq_kEquivalent` (c),
  `leftInvSeq_eq_of_stabilizes`, `rowAutomaton_leftInvSeq_equivalent_of_stabilizes`, and
  `factorAutomaton_leftInvSeq_equivalent_of_stabilizes` (d), plus
  `leftInvSeq_isGreatest_leftInvariant_of_stabilizes`
- **Theorem 4.3**: `weakRightInvSeq_isFuzzyQuasiOrder` and
  `rightInvSeq_le_weakRightInvSeq` (a), `rowAutomaton_weakRightInvSeq_kEquivalent` (b),
  `factorAutomaton_weakRightInvSeq_kEquivalent` (c)
- **Theorem 4.4**: `weakLeftInvSeq_isFuzzyQuasiOrder` and
  `leftInvSeq_le_weakLeftInvSeq` (a), `rowAutomaton_weakLeftInvSeq_kEquivalent` (b),
  `factorAutomaton_weakLeftInvSeq_kEquivalent` (c)
- Comparative state-count bounds: `distinctRowCount_weakRightInvSeq_le_rightInvSeq`,
  `distinctRowCount_weakLeftInvSeq_le_leftInvSeq`, monotonicity in `k`, and the word-tree count
  `card_words_length_le` / `card_words_length_le_le`
-/

public section

namespace Papers.arxiv_2309_02750

open scoped BigOperators

namespace FuzzyAutomaton

/-! ### Definitions of the four sequences `Q_k`, `P_k`, `Q̂_k`, `P̂_k` -/

section SeqDefs

variable {L X A : Type*} [CommMonoid L] [CompleteLattice L]

/-- Right-invariant approximating sequence `{Q_k}`:
`Q_0 = τ / τ`, `Q_{k+1} = Q_k ⊓ ⨅ x, (δ_x · Q_k) / δ_x`. -/
def rightInvSeq (𝒜 : FuzzyAutomaton L X A) : ℕ → (A → A → L)
  | 0 => fuzzyVecLeftRes 𝒜.term 𝒜.term
  | k + 1 =>
      𝒜.rightInvSeq k ⊓
        ⨅ x : X, fuzzyLeftRes (fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq k)) (𝒜.trans x)

/-- Left-invariant approximating sequence `{P_k}`:
`P_0 = σ \ σ`, `P_{k+1} = P_k ⊓ ⨅ x, δ_x \ (P_k · δ_x)`. -/
def leftInvSeq (𝒜 : FuzzyAutomaton L X A) : ℕ → (A → A → L)
  | 0 => fuzzyVecRightRes 𝒜.init 𝒜.init
  | k + 1 =>
      𝒜.leftInvSeq k ⊓
        ⨅ x : X, fuzzyRightRes (𝒜.trans x) (fuzzyMatMul (𝒜.leftInvSeq k) (𝒜.trans x))

/-- Weakly right-invariant approximating sequence `{Q̂_k}`:
`Q̂_k = ⨅_{|u| ≤ k} (τ_u / τ_u)`. -/
def weakRightInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) : A → A → L :=
  ⨅ (u : List X) (_ : u.length ≤ k), fuzzyVecLeftRes (𝒜.tauVec u) (𝒜.tauVec u)

/-- Weakly left-invariant approximating sequence `{P̂_k}`:
`P̂_k = ⨅_{|u| ≤ k} (σ_u \ σ_u)`. -/
def weakLeftInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) : A → A → L :=
  ⨅ (u : List X) (_ : u.length ≤ k), fuzzyVecRightRes (𝒜.sigmaVec u) (𝒜.sigmaVec u)

@[simp]
theorem rightInvSeq_zero (𝒜 : FuzzyAutomaton L X A) :
    𝒜.rightInvSeq 0 = fuzzyVecLeftRes 𝒜.term 𝒜.term := by rfl

@[simp]
theorem rightInvSeq_succ (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.rightInvSeq (k + 1) =
      𝒜.rightInvSeq k ⊓
        ⨅ x : X, fuzzyLeftRes (fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq k)) (𝒜.trans x) := by rfl

@[simp]
theorem leftInvSeq_zero (𝒜 : FuzzyAutomaton L X A) :
    𝒜.leftInvSeq 0 = fuzzyVecRightRes 𝒜.init 𝒜.init := by rfl

@[simp]
theorem leftInvSeq_succ (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.leftInvSeq (k + 1) =
      𝒜.leftInvSeq k ⊓
        ⨅ x : X, fuzzyRightRes (𝒜.trans x) (fuzzyMatMul (𝒜.leftInvSeq k) (𝒜.trans x)) := by rfl

/-- `{Q_k}` is a descending sequence of matrices. -/
theorem rightInvSeq_antitone (𝒜 : FuzzyAutomaton L X A) : Antitone 𝒜.rightInvSeq :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [rightInvSeq_succ]
    exact inf_le_left

/-- `{P_k}` is a descending sequence of matrices. -/
theorem leftInvSeq_antitone (𝒜 : FuzzyAutomaton L X A) : Antitone 𝒜.leftInvSeq :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [leftInvSeq_succ]
    exact inf_le_left

/-- `{Q̂_k}` is a descending sequence of matrices. -/
theorem weakRightInvSeq_antitone (𝒜 : FuzzyAutomaton L X A) : Antitone 𝒜.weakRightInvSeq := by
  intro j k hjk
  rw [weakRightInvSeq, weakRightInvSeq]
  exact le_iInf fun u ↦ le_iInf fun hu ↦ iInf₂_le u (hu.trans hjk)

/-- `{P̂_k}` is a descending sequence of matrices. -/
theorem weakLeftInvSeq_antitone (𝒜 : FuzzyAutomaton L X A) : Antitone 𝒜.weakLeftInvSeq := by
  intro j k hjk
  rw [weakLeftInvSeq, weakLeftInvSeq]
  exact le_iInf fun u ↦ le_iInf fun hu ↦ iInf₂_le u (hu.trans hjk)

/-- Transpose duality `(P_k)ᵀ = Q_k(𝒜ʳᵉᵛ)`. -/
theorem fuzzyTranspose_leftInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    fuzzyTranspose (𝒜.leftInvSeq k) = 𝒜.reverse.rightInvSeq k := by
  induction k with
  | zero =>
    rw [leftInvSeq_zero, rightInvSeq_zero, reverse_term, fuzzyTranspose_vecRightRes]
  | succ k ih =>
    rw [leftInvSeq_succ, rightInvSeq_succ, fuzzyTranspose_inf, ih, fuzzyTranspose_iInf]
    congr 1
    refine iInf_congr fun x ↦ ?_
    rw [fuzzyTranspose_rightRes, fuzzyTranspose_fuzzyMatMul, ih, reverse_trans]

/-- Transpose duality `(Q_k)ᵀ = P_k(𝒜ʳᵉᵛ)`. -/
theorem fuzzyTranspose_rightInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    fuzzyTranspose (𝒜.rightInvSeq k) = 𝒜.reverse.leftInvSeq k := by
  have h := fuzzyTranspose_leftInvSeq 𝒜.reverse k
  simpa using congrArg fuzzyTranspose h.symm

/-- Transpose duality `(P̂_k)ᵀ = Q̂_k(𝒜ʳᵉᵛ)`. -/
theorem fuzzyTranspose_weakLeftInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    fuzzyTranspose (𝒜.weakLeftInvSeq k) = 𝒜.reverse.weakRightInvSeq k := by
  rw [weakLeftInvSeq, weakRightInvSeq, fuzzyTranspose_iInf]
  apply le_antisymm
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    refine (iInf_le _ u.reverse).trans ?_
    rw [fuzzyTranspose_iInf]
    refine (iInf_le _ (by simpa using hu)).trans ?_
    rw [fuzzyTranspose_vecRightRes, reverse_tauVec]
  · refine le_iInf fun u ↦ ?_
    rw [fuzzyTranspose_iInf]
    refine le_iInf fun hu ↦ ?_
    refine (iInf_le _ u.reverse).trans ?_
    refine (iInf_le _ (by simpa using hu)).trans ?_
    rw [fuzzyTranspose_vecRightRes, reverse_tauVec, List.reverse_reverse]

/-- Transpose duality `(Q̂_k)ᵀ = P̂_k(𝒜ʳᵉᵛ)`. -/
theorem fuzzyTranspose_weakRightInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    fuzzyTranspose (𝒜.weakRightInvSeq k) = 𝒜.reverse.weakLeftInvSeq k := by
  have h := fuzzyTranspose_weakLeftInvSeq 𝒜.reverse k
  simpa using congrArg fuzzyTranspose h.symm

/-- `Q̂_0 = Q_0 = τ / τ`. -/
theorem weakRightInvSeq_zero (𝒜 : FuzzyAutomaton L X A) :
    𝒜.weakRightInvSeq 0 = fuzzyVecLeftRes 𝒜.term 𝒜.term := by
  rw [weakRightInvSeq]
  apply le_antisymm
  · rw [← tauVec_nil 𝒜]
    exact iInf₂_le [] (Nat.zero_le 0)
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    have hu' : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu)
    subst hu'
    rw [tauVec_nil]

/-- `P̂_0 = P_0 = σ \ σ`. -/
theorem weakLeftInvSeq_zero (𝒜 : FuzzyAutomaton L X A) :
    𝒜.weakLeftInvSeq 0 = fuzzyVecRightRes 𝒜.init 𝒜.init := by
  have h := weakRightInvSeq_zero 𝒜.reverse
  rw [← fuzzyTranspose_weakLeftInvSeq, reverse_term, ← fuzzyTranspose_vecRightRes] at h
  simpa using congrArg fuzzyTranspose h

/-- Each word `u` of length at most `k` bounds `Q̂_k` by `τ_u / τ_u`. -/
theorem weakRightInvSeq_le (𝒜 : FuzzyAutomaton L X A) {k : ℕ} {u : List X} (hu : u.length ≤ k) :
    𝒜.weakRightInvSeq k ≤ fuzzyVecLeftRes (𝒜.tauVec u) (𝒜.tauVec u) :=
  iInf₂_le u hu

/-- Each word `u` of length at most `k` bounds `P̂_k` by `σ_u \ σ_u`. -/
theorem weakLeftInvSeq_le (𝒜 : FuzzyAutomaton L X A) {k : ℕ} {u : List X} (hu : u.length ≤ k) :
    𝒜.weakLeftInvSeq k ≤ fuzzyVecRightRes (𝒜.sigmaVec u) (𝒜.sigmaVec u) :=
  iInf₂_le u hu

/-- The greatest weakly right invariant matrix is bounded above by every `Q̂_k`. -/
theorem greatestWeaklyRightInvariant_le_weakRightInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.greatestWeaklyRightInvariant ≤ 𝒜.weakRightInvSeq k := by
  rw [weakRightInvSeq]
  exact le_iInf fun u ↦ le_iInf fun _ ↦ 𝒜.greatestWeaklyRightInvariant_le u

/-- The greatest weakly left invariant matrix is bounded above by every `P̂_k`. -/
theorem greatestWeaklyLeftInvariant_le_weakLeftInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.greatestWeaklyLeftInvariant ≤ 𝒜.weakLeftInvSeq k := by
  rw [weakLeftInvSeq]
  exact le_iInf fun u ↦ le_iInf fun _ ↦ 𝒜.greatestWeaklyLeftInvariant_le u

/-- **Theorem 4.1(d), stabilization**: If `Q_s = Q_{s+1}`, then `Q_k = Q_s` for all `k ≥ s`. -/
theorem rightInvSeq_eq_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.rightInvSeq s = 𝒜.rightInvSeq (s + 1)) :
    𝒜.rightInvSeq k = 𝒜.rightInvSeq s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, rightInvSeq_succ, ih (Nat.le_add_right s d), ← rightInvSeq_succ, ← hstab]

/-- **Theorem 4.2(d), stabilization**: If `P_s = P_{s+1}`, then `P_k = P_s` for all `k ≥ s`. -/
theorem leftInvSeq_eq_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.leftInvSeq s = 𝒜.leftInvSeq (s + 1)) :
    𝒜.leftInvSeq k = 𝒜.leftInvSeq s := by
  have hrev : 𝒜.reverse.rightInvSeq s = 𝒜.reverse.rightInvSeq (s + 1) := by
    rw [← fuzzyTranspose_leftInvSeq, ← fuzzyTranspose_leftInvSeq, hstab]
  have h := rightInvSeq_eq_of_stabilizes 𝒜.reverse hsk hrev
  rw [← fuzzyTranspose_leftInvSeq, ← fuzzyTranspose_leftInvSeq] at h
  simpa using congrArg fuzzyTranspose h

end SeqDefs

/-! ### Theorem 4.1: Right-invariant `k`-reduction -/

section Theorem41

variable {L X A B : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- **Theorem 4.1(a)**: Every `Q_k` is a fuzzy quasi-order matrix. -/
theorem rightInvSeq_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    IsFuzzyQuasiOrder (𝒜.rightInvSeq k) := by
  induction k with
  | zero =>
    rw [rightInvSeq_zero]
    exact isFuzzyQuasiOrder_vecLeftRes_self 𝒜.term
  | succ k ih =>
    rw [rightInvSeq_succ]
    exact isFuzzyQuasiOrder_inf ih
      (isFuzzyQuasiOrder_iInf fun x ↦ isFuzzyQuasiOrder_leftRes_mul (𝒜.trans x) ih)

/-- Characterization of `Q_{s+1}` as the greatest solution contained in `Q_s` of the system
`U · δ_x ≤ δ_x · Q_s`. -/
theorem le_rightInvSeq_succ_iff (𝒜 : FuzzyAutomaton L X A) (s : ℕ) (U : A → A → L) :
    U ≤ 𝒜.rightInvSeq (s + 1) ↔
      U ≤ 𝒜.rightInvSeq s ∧
        ∀ x : X, fuzzyMatMul U (𝒜.trans x) ≤ fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq s) := by
  rw [rightInvSeq_succ, le_inf_iff, le_iInf_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ fuzzyMatMul_le_iff_le_leftRes.symm

/-- Fundamental identity `Q_t · τ = τ` (`\label{eq:Qs}`, first part). -/
theorem rightInvSeq_mul_term (𝒜 : FuzzyAutomaton L X A) (t : ℕ) :
    fuzzyMatVecMul (𝒜.rightInvSeq t) 𝒜.term = 𝒜.term := by
  apply le_antisymm
  · have hle : 𝒜.rightInvSeq t ≤ 𝒜.rightInvSeq 0 := 𝒜.rightInvSeq_antitone (Nat.zero_le t)
    exact (fuzzyMatVecMul_mono hle le_rfl).trans (fuzzyVecLeftRes_fuzzyMatVecMul_le 𝒜.term 𝒜.term)
  · exact le_fuzzyMatVecMul_of_isReflexive (𝒜.rightInvSeq_isFuzzyQuasiOrder t).isReflexive 𝒜.term

/-- Step inequality `Q_{t+1} · δ_x ≤ δ_x · Q_t`. -/
theorem rightInvSeq_succ_mul_trans_le (𝒜 : FuzzyAutomaton L X A) (t : ℕ) (x : X) :
    fuzzyMatMul (𝒜.rightInvSeq (t + 1)) (𝒜.trans x) ≤ fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq t) :=
  ((le_rightInvSeq_succ_iff 𝒜 t (𝒜.rightInvSeq (t + 1))).mp le_rfl).2 x

/-- Fundamental identity `Q_{t+1} · δ_x · Q_t = δ_x · Q_t` (`\label{eq:Qs}`, second part). -/
theorem rightInvSeq_succ_mul_trans_mul (𝒜 : FuzzyAutomaton L X A) (t : ℕ) (x : X) :
    fuzzyMatMul (fuzzyMatMul (𝒜.rightInvSeq (t + 1)) (𝒜.trans x)) (𝒜.rightInvSeq t) =
      fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq t) := by
  apply le_antisymm
  · calc fuzzyMatMul (fuzzyMatMul (𝒜.rightInvSeq (t + 1)) (𝒜.trans x)) (𝒜.rightInvSeq t)
        ≤ fuzzyMatMul (fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq t)) (𝒜.rightInvSeq t) :=
          fuzzyMatMul_mono (rightInvSeq_succ_mul_trans_le 𝒜 t x) le_rfl
      _ = fuzzyMatMul (𝒜.trans x) (fuzzyMatMul (𝒜.rightInvSeq t) (𝒜.rightInvSeq t)) :=
          fuzzyMatMul_assoc _ _ _
      _ = fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq t) := by
          rw [(𝒜.rightInvSeq_isFuzzyQuasiOrder t).mul_self]
  · rw [fuzzyMatMul_assoc]
    exact le_fuzzyMatMul_of_isReflexive
      (𝒜.rightInvSeq_isFuzzyQuasiOrder (t + 1)).isReflexive _

/-- Key upper bound for Theorem 4.1(b): for `|u| ≤ k`,
`Q_k · (interleavedRight 𝒜 Q_k u) ≤ τ_u`. -/
theorem rightInvSeq_mul_interleavedRight_le (𝒜 : FuzzyAutomaton L X A) :
    ∀ (u : List X) (k : ℕ), u.length ≤ k →
      fuzzyMatVecMul (𝒜.rightInvSeq k) (𝒜.interleavedRight (𝒜.rightInvSeq k) u) ≤ 𝒜.tauVec u := by
  intro u
  induction u with
  | nil =>
    intro k _
    rw [interleavedRight_nil, tauVec_nil, rightInvSeq_mul_term]
  | cons x w ih =>
    intro k hk
    cases k with
    | zero => exact absurd hk (by simp)
    | succ m =>
      have hwm : w.length ≤ m := Nat.le_of_succ_le_succ hk
      have hle : 𝒜.rightInvSeq (m + 1) ≤ 𝒜.rightInvSeq m :=
        𝒜.rightInvSeq_antitone (Nat.le_succ m)
      rw [interleavedRight_cons, tauVec_cons]
      calc fuzzyMatVecMul (𝒜.rightInvSeq (m + 1))
            (fuzzyMatVecMul (𝒜.trans x)
              (fuzzyMatVecMul (𝒜.rightInvSeq (m + 1))
                (𝒜.interleavedRight (𝒜.rightInvSeq (m + 1)) w)))
          ≤ fuzzyMatVecMul (𝒜.rightInvSeq (m + 1))
              (fuzzyMatVecMul (𝒜.trans x)
                (fuzzyMatVecMul (𝒜.rightInvSeq m)
                  (𝒜.interleavedRight (𝒜.rightInvSeq m) w))) :=
            fuzzyMatVecMul_mono le_rfl
              (fuzzyMatVecMul_mono le_rfl
                (fuzzyMatVecMul_mono hle (interleavedRight_mono 𝒜 hle w)))
        _ = fuzzyMatVecMul
              (fuzzyMatMul (𝒜.rightInvSeq (m + 1)) (𝒜.trans x))
              (fuzzyMatVecMul (𝒜.rightInvSeq m) (𝒜.interleavedRight (𝒜.rightInvSeq m) w)) :=
            fuzzyMatVecMul_assoc _ _ _
        _ ≤ fuzzyMatVecMul
              (fuzzyMatMul (𝒜.trans x) (𝒜.rightInvSeq m))
              (fuzzyMatVecMul (𝒜.rightInvSeq m) (𝒜.interleavedRight (𝒜.rightInvSeq m) w)) :=
            fuzzyMatVecMul_mono (rightInvSeq_succ_mul_trans_le 𝒜 m x) le_rfl
        _ = fuzzyMatVecMul (𝒜.trans x)
              (fuzzyMatVecMul (fuzzyMatMul (𝒜.rightInvSeq m) (𝒜.rightInvSeq m))
                (𝒜.interleavedRight (𝒜.rightInvSeq m) w)) := by
            rw [fuzzyMatVecMul_assoc, fuzzyMatMul_assoc, ← fuzzyMatVecMul_assoc]
        _ = fuzzyMatVecMul (𝒜.trans x)
              (fuzzyMatVecMul (𝒜.rightInvSeq m) (𝒜.interleavedRight (𝒜.rightInvSeq m) w)) := by
            rw [(𝒜.rightInvSeq_isFuzzyQuasiOrder m).mul_self]
        _ ≤ fuzzyMatVecMul (𝒜.trans x) (𝒜.tauVec w) :=
            fuzzyMatVecMul_mono le_rfl (ih m hwm)

/-- **Theorem 4.1(b)**: The row automaton `𝒜_{Q_k}` is `k`-equivalent to `𝒜`. -/
theorem rowAutomaton_rightInvSeq_kEquivalent [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    KEquivalent (𝒜.rowAutomaton (𝒜.rightInvSeq k)) 𝒜 k :=
  kEquivalent_iff.mpr fun u hu ↦
    rowAutomaton_behavior_eq_of_interleavedRight_le 𝒜 (𝒜.rightInvSeq_isFuzzyQuasiOrder k)
      (rightInvSeq_mul_interleavedRight_le 𝒜 u k hu)

/-- **Theorem 4.1(c)**: For any factorization `Q_k = M · N`, the factor automaton `𝒜_{M|N}` is
`k`-equivalent to `𝒜`. -/
theorem factorAutomaton_rightInvSeq_kEquivalent
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ)
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.rightInvSeq k = fuzzyMatMul M N) :
    KEquivalent (𝒜.factorAutomaton M N) 𝒜 k := by
  rw [kEquivalent_iff]
  intro u hu
  rw [factorAutomaton_behavior, ← hfac, behavior_eq_fuzzyDot_tauVec]
  apply le_antisymm
  · exact fuzzyDot_mono le_rfl (rightInvSeq_mul_interleavedRight_le 𝒜 u k hu)
  · have hrefl := (𝒜.rightInvSeq_isFuzzyQuasiOrder k).isReflexive
    exact fuzzyDot_mono le_rfl
      ((tauVec_le_interleavedRight 𝒜 hrefl u).trans (le_fuzzyMatVecMul_of_isReflexive hrefl _))

/-- If `Q_s = Q_{s+1}`, then `Q_s` is right invariant. -/
theorem rightInvSeq_isRightInvariant_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s : ℕ}
    (hstab : 𝒜.rightInvSeq s = 𝒜.rightInvSeq (s + 1)) :
    IsRightInvariant 𝒜 (𝒜.rightInvSeq s) := by
  rw [isRightInvariant_iff]
  refine ⟨(rightInvSeq_mul_term 𝒜 s).le, fun x ↦ ?_⟩
  have h := rightInvSeq_succ_mul_trans_le 𝒜 s x
  rwa [← hstab] at h

/-- Every right invariant matrix lies below every `Q_k`. -/
theorem le_rightInvSeq_of_isRightInvariant (𝒜 : FuzzyAutomaton L X A) {U : A → A → L}
    (hU : IsRightInvariant 𝒜 U) (k : ℕ) :
    U ≤ 𝒜.rightInvSeq k := by
  rw [isRightInvariant_iff] at hU
  induction k with
  | zero =>
    rw [rightInvSeq_zero]
    exact fuzzyMatVecMul_le_iff_le_vecLeftRes.mp hU.1
  | succ k ih =>
    rw [le_rightInvSeq_succ_iff]
    exact ⟨ih, fun x ↦ (hU.2 x).trans (fuzzyMatMul_mono le_rfl ih)⟩

/-- When `Q_s = Q_{s+1}`, `Q_s` is the greatest right invariant matrix (Section 3 and
Example 4.5). -/
theorem rightInvSeq_isGreatest_rightInvariant_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s : ℕ}
    (hstab : 𝒜.rightInvSeq s = 𝒜.rightInvSeq (s + 1)) :
    IsGreatest {U | IsRightInvariant 𝒜 U} (𝒜.rightInvSeq s) :=
  ⟨rightInvSeq_isRightInvariant_of_stabilizes 𝒜 hstab,
    fun _ hU ↦ le_rightInvSeq_of_isRightInvariant 𝒜 hU s⟩

/-- **Theorem 4.1(d), row automaton**: If `Q_s = Q_{s+1}` for some `s ≤ k`, then `𝒜_{Q_k}` is
strictly equivalent to `𝒜`. -/
theorem rowAutomaton_rightInvSeq_equivalent_of_stabilizes [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.rightInvSeq s = 𝒜.rightInvSeq (s + 1)) :
    Equivalent (𝒜.rowAutomaton (𝒜.rightInvSeq k)) 𝒜 := by
  rw [rightInvSeq_eq_of_stabilizes 𝒜 hsk hstab]
  exact rowAutomaton_equivalent_of_isRightInvariant 𝒜
    (𝒜.rightInvSeq_isFuzzyQuasiOrder s)
    (rightInvSeq_isRightInvariant_of_stabilizes 𝒜 hstab)

/-- **Theorem 4.1(d), factor automaton**: If `Q_s = Q_{s+1}` for some `s ≤ k` and `Q_k = M · N`,
then `𝒜_{M|N}` is strictly equivalent to `𝒜`. -/
theorem factorAutomaton_rightInvSeq_equivalent_of_stabilizes
    (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.rightInvSeq s = 𝒜.rightInvSeq (s + 1))
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.rightInvSeq k = fuzzyMatMul M N) :
    Equivalent (𝒜.factorAutomaton M N) 𝒜 := by
  rw [equivalent_iff]
  intro u
  let t := max s u.length
  have hkt : 𝒜.rightInvSeq k = 𝒜.rightInvSeq t := by
    rw [rightInvSeq_eq_of_stabilizes 𝒜 hsk hstab,
      rightInvSeq_eq_of_stabilizes 𝒜 (le_max_left s u.length) hstab]
  have hfac' : 𝒜.rightInvSeq t = fuzzyMatMul M N := hkt.symm.trans hfac
  exact kEquivalent_iff.mp (factorAutomaton_rightInvSeq_kEquivalent 𝒜 t M N hfac') u
    (le_max_right s u.length)

end Theorem41

/-! ### Theorem 4.2: Left-invariant `k`-reduction -/

section Theorem42

variable {L X A B : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- **Theorem 4.2(a)**: Every `P_k` is a fuzzy quasi-order matrix. -/
theorem leftInvSeq_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    IsFuzzyQuasiOrder (𝒜.leftInvSeq k) := by
  rw [← isFuzzyQuasiOrder_transpose_iff, fuzzyTranspose_leftInvSeq]
  exact 𝒜.reverse.rightInvSeq_isFuzzyQuasiOrder k

/-- Dual fundamental identity `σ · P_t = σ`. -/
theorem init_mul_leftInvSeq (𝒜 : FuzzyAutomaton L X A) (t : ℕ) :
    fuzzyVecMatMul 𝒜.init (𝒜.leftInvSeq t) = 𝒜.init := by
  rw [fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose, fuzzyTranspose_leftInvSeq, ← reverse_term 𝒜]
  exact 𝒜.reverse.rightInvSeq_mul_term t

/-- **Theorem 4.2(b)**: The row automaton `𝒜_{P_k}` is `k`-equivalent to `𝒜`. -/
theorem rowAutomaton_leftInvSeq_kEquivalent [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    KEquivalent (𝒜.rowAutomaton (𝒜.leftInvSeq k)) 𝒜 k := by
  rw [kEquivalent_iff]
  intro u hu
  rw [rowAutomaton_behavior_reverse 𝒜 (𝒜.leftInvSeq_isFuzzyQuasiOrder k),
    fuzzyTranspose_leftInvSeq]
  have hrev := kEquivalent_iff.mp (rowAutomaton_rightInvSeq_kEquivalent 𝒜.reverse k)
    u.reverse (by simpa using hu)
  rw [hrev, reverse_behavior, List.reverse_reverse]

/-- **Theorem 4.2(c)**: For any factorization `P_k = M · N`, the factor automaton `𝒜_{M|N}` is
`k`-equivalent to `𝒜`. -/
theorem factorAutomaton_leftInvSeq_kEquivalent
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ)
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.leftInvSeq k = fuzzyMatMul M N) :
    KEquivalent (𝒜.factorAutomaton M N) 𝒜 k := by
  rw [← kEquivalent_reverse_iff, factorAutomaton_reverse]
  have hfac' : 𝒜.reverse.rightInvSeq k =
      fuzzyMatMul (fuzzyTranspose N) (fuzzyTranspose M) := by
    rw [← fuzzyTranspose_leftInvSeq, hfac, fuzzyTranspose_fuzzyMatMul]
  exact factorAutomaton_rightInvSeq_kEquivalent 𝒜.reverse k
    (fuzzyTranspose N) (fuzzyTranspose M) hfac'

/-- If `P_s = P_{s+1}`, then `P_s` is left invariant. -/
theorem leftInvSeq_isLeftInvariant_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s : ℕ}
    (hstab : 𝒜.leftInvSeq s = 𝒜.leftInvSeq (s + 1)) :
    IsLeftInvariant 𝒜 (𝒜.leftInvSeq s) := by
  rw [isLeftInvariant_iff_reverse, fuzzyTranspose_leftInvSeq]
  apply rightInvSeq_isRightInvariant_of_stabilizes
  rw [← fuzzyTranspose_leftInvSeq, ← fuzzyTranspose_leftInvSeq, hstab]

/-- Every left invariant matrix lies below every `P_k`. -/
theorem le_leftInvSeq_of_isLeftInvariant (𝒜 : FuzzyAutomaton L X A) {U : A → A → L}
    (hU : IsLeftInvariant 𝒜 U) (k : ℕ) :
    U ≤ 𝒜.leftInvSeq k := by
  rw [← fuzzyTranspose_le_iff, fuzzyTranspose_leftInvSeq]
  exact le_rightInvSeq_of_isRightInvariant 𝒜.reverse ((isLeftInvariant_iff_reverse 𝒜 U).mp hU) k

/-- When `P_s = P_{s+1}`, `P_s` is the greatest left invariant matrix (Section 3 and
Example 4.5). -/
theorem leftInvSeq_isGreatest_leftInvariant_of_stabilizes (𝒜 : FuzzyAutomaton L X A) {s : ℕ}
    (hstab : 𝒜.leftInvSeq s = 𝒜.leftInvSeq (s + 1)) :
    IsGreatest {U | IsLeftInvariant 𝒜 U} (𝒜.leftInvSeq s) :=
  ⟨leftInvSeq_isLeftInvariant_of_stabilizes 𝒜 hstab,
    fun _ hU ↦ le_leftInvSeq_of_isLeftInvariant 𝒜 hU s⟩

/-- **Theorem 4.2(d), row automaton**: If `P_s = P_{s+1}` for some `s ≤ k`, then `𝒜_{P_k}` is
strictly equivalent to `𝒜`. -/
theorem rowAutomaton_leftInvSeq_equivalent_of_stabilizes [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.leftInvSeq s = 𝒜.leftInvSeq (s + 1)) :
    Equivalent (𝒜.rowAutomaton (𝒜.leftInvSeq k)) 𝒜 := by
  rw [leftInvSeq_eq_of_stabilizes 𝒜 hsk hstab]
  exact rowAutomaton_equivalent_of_isLeftInvariant 𝒜
    (𝒜.leftInvSeq_isFuzzyQuasiOrder s)
    (leftInvSeq_isLeftInvariant_of_stabilizes 𝒜 hstab)

/-- **Theorem 4.2(d), factor automaton**: If `P_s = P_{s+1}` for some `s ≤ k` and `P_k = M · N`,
then `𝒜_{M|N}` is strictly equivalent to `𝒜`. -/
theorem factorAutomaton_leftInvSeq_equivalent_of_stabilizes
    (𝒜 : FuzzyAutomaton L X A) {s k : ℕ}
    (hsk : s ≤ k) (hstab : 𝒜.leftInvSeq s = 𝒜.leftInvSeq (s + 1))
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.leftInvSeq k = fuzzyMatMul M N) :
    Equivalent (𝒜.factorAutomaton M N) 𝒜 := by
  rw [← equivalent_reverse_iff, factorAutomaton_reverse]
  have hrev : 𝒜.reverse.rightInvSeq s = 𝒜.reverse.rightInvSeq (s + 1) := by
    rw [← fuzzyTranspose_leftInvSeq, ← fuzzyTranspose_leftInvSeq, hstab]
  have hfac' : 𝒜.reverse.rightInvSeq k =
      fuzzyMatMul (fuzzyTranspose N) (fuzzyTranspose M) := by
    rw [← fuzzyTranspose_leftInvSeq, hfac, fuzzyTranspose_fuzzyMatMul]
  exact factorAutomaton_rightInvSeq_equivalent_of_stabilizes 𝒜.reverse hsk hrev
    (fuzzyTranspose N) (fuzzyTranspose M) hfac'

end Theorem42

/-! ### Theorem 4.3 and Theorem 4.4 -/

section Theorem43And44

variable {L X A B : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- **Theorem 4.3(a), part 1**: Every `Q̂_k` is a fuzzy quasi-order matrix. -/
theorem weakRightInvSeq_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    IsFuzzyQuasiOrder (𝒜.weakRightInvSeq k) :=
  isFuzzyQuasiOrder_iInf fun u ↦ isFuzzyQuasiOrder_iInf fun _ ↦
    isFuzzyQuasiOrder_vecLeftRes_self (𝒜.tauVec u)

/-- **Theorem 4.3(a), part 2**: `Q_k ≤ Q̂_k` for every `k ∈ ℕ`. -/
theorem rightInvSeq_le_weakRightInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.rightInvSeq k ≤ 𝒜.weakRightInvSeq k := by
  rw [weakRightInvSeq]
  refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
  rw [← fuzzyMatVecMul_le_iff_le_vecLeftRes]
  have hrefl := (𝒜.rightInvSeq_isFuzzyQuasiOrder k).isReflexive
  exact (fuzzyMatVecMul_mono le_rfl (tauVec_le_interleavedRight 𝒜 hrefl u)).trans
    (rightInvSeq_mul_interleavedRight_le 𝒜 u k hu)

/-- Fundamental identity `Q̂_k · τ_u = τ_u` for all `|u| ≤ k`. -/
theorem weakRightInvSeq_mul_tauVec (𝒜 : FuzzyAutomaton L X A) {k : ℕ} {u : List X}
    (hu : u.length ≤ k) :
    fuzzyMatVecMul (𝒜.weakRightInvSeq k) (𝒜.tauVec u) = 𝒜.tauVec u := by
  apply le_antisymm
  · rw [fuzzyMatVecMul_le_iff_le_vecLeftRes]
    exact iInf₂_le u hu
  · exact le_fuzzyMatVecMul_of_isReflexive
      (𝒜.weakRightInvSeq_isFuzzyQuasiOrder k).isReflexive _

/-- Key identity for Theorem 4.3(b): for `|u| ≤ k`, `interleavedRight 𝒜 Q̂_k u = τ_u`. -/
theorem interleavedRight_weakRightInvSeq_eq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    ∀ u : List X, u.length ≤ k →
      𝒜.interleavedRight (𝒜.weakRightInvSeq k) u = 𝒜.tauVec u := by
  intro u
  induction u with
  | nil => intro _; simp
  | cons x w ih =>
    intro hu
    have hwk : w.length ≤ k := (Nat.le_succ w.length).trans hu
    rw [interleavedRight_cons, ih hwk, weakRightInvSeq_mul_tauVec 𝒜 hwk, tauVec_cons]

/-- **Theorem 4.3(b)**: The row automaton `𝒜_{Q̂_k}` is `k`-equivalent to `𝒜`. -/
theorem rowAutomaton_weakRightInvSeq_kEquivalent [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    KEquivalent (𝒜.rowAutomaton (𝒜.weakRightInvSeq k)) 𝒜 k := by
  rw [kEquivalent_iff]
  intro u hu
  rw [rowAutomaton_behavior 𝒜 (𝒜.weakRightInvSeq_isFuzzyQuasiOrder k),
    interleavedRight_weakRightInvSeq_eq 𝒜 k u hu,
    weakRightInvSeq_mul_tauVec 𝒜 hu, behavior_eq_fuzzyDot_tauVec]

/-- **Theorem 4.3(c)**: For any factorization `Q̂_k = M · N`, the factor automaton `𝒜_{M|N}` is
`k`-equivalent to `𝒜`. -/
theorem factorAutomaton_weakRightInvSeq_kEquivalent
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ)
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.weakRightInvSeq k = fuzzyMatMul M N) :
    KEquivalent (𝒜.factorAutomaton M N) 𝒜 k := by
  rw [kEquivalent_iff]
  intro u hu
  rw [factorAutomaton_behavior, ← hfac,
    interleavedRight_weakRightInvSeq_eq 𝒜 k u hu,
    weakRightInvSeq_mul_tauVec 𝒜 hu, behavior_eq_fuzzyDot_tauVec]

/-- **Theorem 4.4(a), part 1**: Every `P̂_k` is a fuzzy quasi-order matrix. -/
theorem weakLeftInvSeq_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    IsFuzzyQuasiOrder (𝒜.weakLeftInvSeq k) := by
  rw [← isFuzzyQuasiOrder_transpose_iff, fuzzyTranspose_weakLeftInvSeq]
  exact 𝒜.reverse.weakRightInvSeq_isFuzzyQuasiOrder k

/-- **Theorem 4.4(a), part 2**: `P_k ≤ P̂_k` for every `k ∈ ℕ`. -/
theorem leftInvSeq_le_weakLeftInvSeq (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    𝒜.leftInvSeq k ≤ 𝒜.weakLeftInvSeq k := by
  rw [← fuzzyTranspose_le_iff, fuzzyTranspose_leftInvSeq, fuzzyTranspose_weakLeftInvSeq]
  exact 𝒜.reverse.rightInvSeq_le_weakRightInvSeq k

/-- Dual identity `σ_u · P̂_k = σ_u` for all `|u| ≤ k`. -/
theorem sigmaVec_mul_weakLeftInvSeq (𝒜 : FuzzyAutomaton L X A) {k : ℕ} {u : List X}
    (hu : u.length ≤ k) :
    fuzzyVecMatMul (𝒜.sigmaVec u) (𝒜.weakLeftInvSeq k) = 𝒜.sigmaVec u := by
  rw [fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose, fuzzyTranspose_weakLeftInvSeq]
  have h := weakRightInvSeq_mul_tauVec 𝒜.reverse (k := k) (u := u.reverse) (by simpa using hu)
  simpa [reverse_tauVec] using h

/-- **Theorem 4.4(b)**: The row automaton `𝒜_{P̂_k}` is `k`-equivalent to `𝒜`. -/
theorem rowAutomaton_weakLeftInvSeq_kEquivalent [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    KEquivalent (𝒜.rowAutomaton (𝒜.weakLeftInvSeq k)) 𝒜 k := by
  rw [kEquivalent_iff]
  intro u hu
  rw [rowAutomaton_behavior_reverse 𝒜 (𝒜.weakLeftInvSeq_isFuzzyQuasiOrder k),
    fuzzyTranspose_weakLeftInvSeq]
  have hrev := kEquivalent_iff.mp (rowAutomaton_weakRightInvSeq_kEquivalent 𝒜.reverse k)
    u.reverse (by simpa using hu)
  rw [hrev, reverse_behavior, List.reverse_reverse]

/-- **Theorem 4.4(c)**: For any factorization `P̂_k = M · N`, the factor automaton `𝒜_{M|N}` is
`k`-equivalent to `𝒜`. -/
theorem factorAutomaton_weakLeftInvSeq_kEquivalent
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ)
    (M : A → B → L) (N : B → A → L) (hfac : 𝒜.weakLeftInvSeq k = fuzzyMatMul M N) :
    KEquivalent (𝒜.factorAutomaton M N) 𝒜 k := by
  rw [← kEquivalent_reverse_iff, factorAutomaton_reverse]
  have hfac' : 𝒜.reverse.weakRightInvSeq k =
      fuzzyMatMul (fuzzyTranspose N) (fuzzyTranspose M) := by
    rw [← fuzzyTranspose_weakLeftInvSeq, hfac, fuzzyTranspose_fuzzyMatMul]
  exact factorAutomaton_weakRightInvSeq_kEquivalent 𝒜.reverse k
    (fuzzyTranspose N) (fuzzyTranspose M) hfac'

end Theorem43And44

/-! ### Comparative state-count bounds (Section 4) and word-tree count (Section 5) -/

section Comparisons

variable {L X A : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Smaller indices `k` yield row automata `𝒜_{Q_k}` with at most as many states (Section 4). -/
theorem distinctRowCount_rightInvSeq_mono [Finite A] (𝒜 : FuzzyAutomaton L X A) :
    Monotone (fun k ↦ distinctRowCount (𝒜.rightInvSeq k)) := fun _ _ hjk ↦
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.rightInvSeq_isFuzzyQuasiOrder _)
    (𝒜.rightInvSeq_isFuzzyQuasiOrder _)
    (𝒜.rightInvSeq_antitone hjk)

/-- Smaller indices `k` yield row automata `𝒜_{P_k}` with at most as many states (Section 4). -/
theorem distinctRowCount_leftInvSeq_mono [Finite A] (𝒜 : FuzzyAutomaton L X A) :
    Monotone (fun k ↦ distinctRowCount (𝒜.leftInvSeq k)) := fun _ _ hjk ↦
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.leftInvSeq_isFuzzyQuasiOrder _)
    (𝒜.leftInvSeq_isFuzzyQuasiOrder _)
    (𝒜.leftInvSeq_antitone hjk)

/-- Smaller indices `k` yield row automata `𝒜_{Q̂_k}` with at most as many states. -/
theorem distinctRowCount_weakRightInvSeq_mono [Finite A] (𝒜 : FuzzyAutomaton L X A) :
    Monotone (fun k ↦ distinctRowCount (𝒜.weakRightInvSeq k)) := fun _ _ hjk ↦
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.weakRightInvSeq_isFuzzyQuasiOrder _)
    (𝒜.weakRightInvSeq_isFuzzyQuasiOrder _)
    (𝒜.weakRightInvSeq_antitone hjk)

/-- Smaller indices `k` yield row automata `𝒜_{P̂_k}` with at most as many states. -/
theorem distinctRowCount_weakLeftInvSeq_mono [Finite A] (𝒜 : FuzzyAutomaton L X A) :
    Monotone (fun k ↦ distinctRowCount (𝒜.weakLeftInvSeq k)) := fun _ _ hjk ↦
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.weakLeftInvSeq_isFuzzyQuasiOrder _)
    (𝒜.weakLeftInvSeq_isFuzzyQuasiOrder _)
    (𝒜.weakLeftInvSeq_antitone hjk)

/-- `Q̂_k` always yields at most as many reduced states as `Q_k`: `d(Q̂_k) ≤ d(Q_k)` (Section 4). -/
theorem distinctRowCount_weakRightInvSeq_le_rightInvSeq [Finite A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    distinctRowCount (𝒜.weakRightInvSeq k) ≤ distinctRowCount (𝒜.rightInvSeq k) :=
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.rightInvSeq_isFuzzyQuasiOrder k)
    (𝒜.weakRightInvSeq_isFuzzyQuasiOrder k)
    (𝒜.rightInvSeq_le_weakRightInvSeq k)

/-- `P̂_k` always yields at most as many reduced states as `P_k`: `d(P̂_k) ≤ d(P_k)` (Section 4). -/
theorem distinctRowCount_weakLeftInvSeq_le_leftInvSeq [Finite A]
    (𝒜 : FuzzyAutomaton L X A) (k : ℕ) :
    distinctRowCount (𝒜.weakLeftInvSeq k) ≤ distinctRowCount (𝒜.leftInvSeq k) :=
  distinctRowCount_anti_of_isFuzzyQuasiOrder
    (𝒜.leftInvSeq_isFuzzyQuasiOrder k)
    (𝒜.weakLeftInvSeq_isFuzzyQuasiOrder k)
    (𝒜.leftInvSeq_le_weakLeftInvSeq k)

end Comparisons

section WordTreeCount

/-- Exact cardinality of the bounded-length word tree `{u ∈ X^* | |u| ≤ k}` (Section 5). -/
theorem card_words_length_le {X : Type*} [Fintype X] (k : ℕ) :
    Nat.card {u : List X // u.length ≤ k} =
      ∑ i ∈ Finset.range (k + 1), (Fintype.card X) ^ i := by
  let e : {u : List X // u.length ≤ k} ≃ Σ i : Fin (k + 1), (Fin i.val → X) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨u.length, Nat.lt_succ_of_le hu⟩, fun j ↦ u.get j⟩
      invFun := fun ⟨i, f⟩ ↦ ⟨List.ofFn f, by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun ⟨u, _⟩ ↦ by
        ext
        simp
      right_inv := fun ⟨⟨i, hi⟩, f⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        refine Function.hfunext (by simp) fun a b hab ↦ ?_
        have hval : a.val = b.val := (Fin.heq_ext_iff (List.length_ofFn (f := f))).mp hab
        simp only [List.get_eq_getElem, List.getElem_ofFn, heq_eq_eq]
        exact congrArg f (Fin.ext hval) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

/-- For an alphabet of size `m ≥ 2`, the bounded-length word tree of depth `k` has size at most
`2 * m ^ k` (supporting the `O(m^k)` bound in Section 5). -/
theorem card_words_length_le_le {X : Type*} [Fintype X]
    (hm : 2 ≤ Fintype.card X) (k : ℕ) :
    Nat.card {u : List X // u.length ≤ k} ≤ 2 * (Fintype.card X) ^ k := by
  rw [card_words_length_le]
  set m := Fintype.card X
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), m ^ i ≤ 2 * m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : 2 * m ^ n ≤ m ^ n * m := by
        calc 2 * m ^ n = m ^ n * 2 := mul_comm 2 (m ^ n)
          _ ≤ m ^ n * m := Nat.mul_le_mul_left (m ^ n) hm
      omega
  exact hsum k

end WordTreeCount

end FuzzyAutomaton

end Papers.arxiv_2309_02750
