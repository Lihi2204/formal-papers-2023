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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2309_02750.FuzzyMatrix

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.GCongr

/-!
# Fuzzy Finite Automata, Behaviors, Row Automata, and Invariance

This module formalizes Section 3 of Miroslav Ćirić, Ivana Micić, Stefan Stanimirović, and
Linh Anh Nguyen, "Approximate State Reduction of Fuzzy Finite Automata" (`arXiv:2309.02750`).

## Main definitions

- `FuzzyAutomaton`: fuzzy finite automaton `𝒜 = (A, σ, δ, τ)` over `L` and alphabet `X`
- `FuzzyAutomaton.tauVec`, `FuzzyAutomaton.sigmaVec`, `FuzzyAutomaton.wordMat`: word vectors
  `τ_u = δ_u · τ`, `σ_u = σ · δ_u`, and word transition matrices `δ_u`
- `FuzzyAutomaton.behavior`: recognized fuzzy language `⟦𝒜⟧ : List X → L` (equations `(7)`–`(10)`)
- `FuzzyAutomaton.reverse`: the reverse fuzzy automaton (Section 4)
- `FuzzyAutomaton.Equivalent`, `FuzzyAutomaton.KEquivalent`: strict and `k`-equivalence
  (equations `(11)`–`(12)`)
- `FuzzyAutomaton.factorAutomaton`, `FuzzyAutomaton.rowAutomaton`: factor automaton `𝒜_{L|R}` and
  afterset/row automaton `𝒜_Q`
- `IsRightInvariant`, `IsLeftInvariant`, `IsWeaklyRightInvariant`, `IsWeaklyLeftInvariant`:
  the four invariance systems `(ri-1)–(ri-2)`, `(li-1)–(li-2)`, `(wri)`, `(wli)`
- `greatestWeaklyRightInvariant`, `greatestWeaklyLeftInvariant`: equations `(15)`–`(16)` in
  Section 3

## Main results

- `FuzzyAutomaton.behavior_eq_iSup_paths`: equivalence of path-supremum `(7)` and matrix-vector
  `(9)` representations of automaton behavior
- `FuzzyAutomaton.reverse_behavior`: `⟦𝒜.reverse⟧(u) = ⟦𝒜⟧(u.reverse)`
- `FuzzyAutomaton.factorAutomaton_behavior`, `FuzzyAutomaton.rowAutomaton_behavior`:
  equations `(13)`–`(14)`
- `FuzzyAutomaton.factorAutomaton_equivalent_rowAutomaton`: `⟦𝒜_{L|R}⟧ = ⟦𝒜_Q⟧` for any
  factorization `Q = L · R` of a fuzzy quasi-order `Q`
- `FuzzyAutomaton.rowAutomaton_equivalent_of_isWeaklyRightInvariant` and its left/invariant
  counterparts, plus greatest-solution characterizations of `(wri)` and `(wli)`
-/

public section

namespace Papers.arxiv_2309_02750

open scoped BigOperators

/-- A fuzzy finite automaton `𝒜 = (A, σ, δ, τ)` over a complete residuated lattice `L` and
input alphabet `X` with state space `A`. -/
@[ext]
structure FuzzyAutomaton (L X A : Type*) where
  /-- The initial fuzzy state vector `σ : A → L`. -/
  init : A → L
  /-- The family of fuzzy transition matrices `δ_x : A → A → L` indexed by `x : X`. -/
  trans : X → A → A → L
  /-- The terminal fuzzy state vector `τ : A → L`. -/
  term : A → L

namespace FuzzyAutomaton

/-! ### Reverse automaton -/

section Reverse

variable {L X A : Type*}

/-- The reverse fuzzy automaton `𝒜ʳᵉᵛ` obtained by swapping `σ` and `τ` and transposing every
transition matrix `δ_x`. -/
def reverse (𝒜 : FuzzyAutomaton L X A) : FuzzyAutomaton L X A where
  init := 𝒜.term
  trans x := fuzzyTranspose (𝒜.trans x)
  term := 𝒜.init

@[simp]
theorem reverse_init (𝒜 : FuzzyAutomaton L X A) : 𝒜.reverse.init = 𝒜.term := by rfl

@[simp]
theorem reverse_trans (𝒜 : FuzzyAutomaton L X A) (x : X) :
    𝒜.reverse.trans x = fuzzyTranspose (𝒜.trans x) := by rfl

@[simp]
theorem reverse_term (𝒜 : FuzzyAutomaton L X A) : 𝒜.reverse.term = 𝒜.init := by rfl

@[simp]
theorem reverse_reverse (𝒜 : FuzzyAutomaton L X A) : 𝒜.reverse.reverse = 𝒜 := by
  ext <;> simp [reverse_trans]

end Reverse

/-! ### Word vectors, word matrices, and automaton behavior -/

section BehaviorDefs

variable {L X A : Type*} [CommMonoid L] [CompleteLattice L]

/-- Backward word vector `τ_u = δ_u · τ` defined recursively on `u : List X`. -/
def tauVec (𝒜 : FuzzyAutomaton L X A) : List X → (A → L)
  | [] => 𝒜.term
  | x :: u => fuzzyMatVecMul (𝒜.trans x) (𝒜.tauVec u)

/-- Forward word vector `σ_u = σ · δ_u` defined by folding transitions from the left. -/
def sigmaVec (𝒜 : FuzzyAutomaton L X A) (u : List X) : A → L :=
  u.foldl (fun v x ↦ fuzzyVecMatMul v (𝒜.trans x)) 𝒜.init

/-- Word transition matrix `δ_u = δ_{x₁} · ... · δ_{x_k}` (with `δ_ε = I`). -/
def wordMat [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) : List X → (A → A → L)
  | [] => fuzzyOne
  | x :: u => fuzzyMatMul (𝒜.trans x) (𝒜.wordMat u)

/-- The behavior (recognized fuzzy language) `⟦𝒜⟧ : List X → L` of `𝒜`. -/
def behavior (𝒜 : FuzzyAutomaton L X A) (u : List X) : L :=
  fuzzyDot 𝒜.init (𝒜.tauVec u)

@[simp]
theorem tauVec_nil (𝒜 : FuzzyAutomaton L X A) : 𝒜.tauVec [] = 𝒜.term := by rfl

@[simp]
theorem tauVec_cons (𝒜 : FuzzyAutomaton L X A) (x : X) (u : List X) :
    𝒜.tauVec (x :: u) = fuzzyMatVecMul (𝒜.trans x) (𝒜.tauVec u) := by rfl

@[simp]
theorem sigmaVec_nil (𝒜 : FuzzyAutomaton L X A) : 𝒜.sigmaVec [] = 𝒜.init := by rfl

@[simp]
theorem sigmaVec_append_singleton (𝒜 : FuzzyAutomaton L X A) (u : List X) (x : X) :
    𝒜.sigmaVec (u ++ [x]) = fuzzyVecMatMul (𝒜.sigmaVec u) (𝒜.trans x) := by
  simp [sigmaVec]

@[simp]
theorem wordMat_nil [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) :
    𝒜.wordMat [] = fuzzyOne := by rfl

@[simp]
theorem wordMat_cons [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (x : X) (u : List X) :
    𝒜.wordMat (x :: u) = fuzzyMatMul (𝒜.trans x) (𝒜.wordMat u) := by rfl

/-- Behavior on the empty word `ε` is the dot product `σ · τ` (equations `(8)` and `(10)`). -/
theorem behavior_nil (𝒜 : FuzzyAutomaton L X A) :
    𝒜.behavior [] = fuzzyDot 𝒜.init 𝒜.term := by rfl

/-- Behavior expressed via the backward word vector `τ_u`: `⟦𝒜⟧(u) = σ · τ_u`. -/
theorem behavior_eq_fuzzyDot_tauVec (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.behavior u = fuzzyDot 𝒜.init (𝒜.tauVec u) := by rfl

/-- Reverse automaton turns `tauVec` into `sigmaVec` of the reversed word. -/
theorem reverse_tauVec (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.reverse.tauVec u = 𝒜.sigmaVec u.reverse := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [tauVec_cons, ih, List.reverse_cons, sigmaVec_append_singleton, reverse_trans,
      fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]

/-- Reverse automaton turns `sigmaVec` into `tauVec` of the reversed word. -/
theorem reverse_sigmaVec (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.reverse.sigmaVec u = 𝒜.tauVec u.reverse := by
  have h := reverse_tauVec 𝒜.reverse u.reverse
  simpa using h.symm

/-- Two fuzzy finite automata are strictly equivalent iff they recognize the same fuzzy language
(equation `(11)`). -/
def Equivalent {B : Type*} (𝒜 : FuzzyAutomaton L X A) (ℬ : FuzzyAutomaton L X B) : Prop :=
  ∀ u : List X, 𝒜.behavior u = ℬ.behavior u

/-- Two fuzzy finite automata are `k`-equivalent iff their behaviors match on all words of length
at most `k` (equation `(12)`). -/
def KEquivalent {B : Type*} (𝒜 : FuzzyAutomaton L X A) (ℬ : FuzzyAutomaton L X B) (k : ℕ) :
    Prop :=
  ∀ u : List X, u.length ≤ k → 𝒜.behavior u = ℬ.behavior u

/-- Strict equivalence characterization by pointwise behavior equality. -/
theorem equivalent_iff {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} :
    Equivalent 𝒜 ℬ ↔ ∀ u : List X, 𝒜.behavior u = ℬ.behavior u := Iff.rfl

/-- `k`-equivalence characterization by bounded-length behavior equality. -/
theorem kEquivalent_iff {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} {k : ℕ} :
    KEquivalent 𝒜 ℬ k ↔ ∀ u : List X, u.length ≤ k → 𝒜.behavior u = ℬ.behavior u := Iff.rfl

/-- Strict equivalence as equality of behavior functions. -/
theorem equivalent_iff_behavior_eq {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} :
    Equivalent 𝒜 ℬ ↔ 𝒜.behavior = ℬ.behavior :=
  ⟨fun h ↦ funext h, fun h u ↦ congr_fun h u⟩

/-- Symmetry of strict equivalence. -/
theorem Equivalent.symm {B : Type*} {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B}
    (h : Equivalent 𝒜 ℬ) : Equivalent ℬ 𝒜 := fun u ↦ (h u).symm

/-- Transitivity of strict equivalence. -/
theorem Equivalent.trans {B C : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} {𝒞 : FuzzyAutomaton L X C}
    (h₁ : Equivalent 𝒜 ℬ) (h₂ : Equivalent ℬ 𝒞) : Equivalent 𝒜 𝒞 :=
  fun u ↦ (h₁ u).trans (h₂ u)

/-- Symmetry of `k`-equivalence. -/
theorem KEquivalent.symm {B : Type*} {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B}
    {k : ℕ} (h : KEquivalent 𝒜 ℬ k) : KEquivalent ℬ 𝒜 k :=
  fun u hu ↦ (h u hu).symm

/-- Transitivity of `k`-equivalence. -/
theorem KEquivalent.trans {B C : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} {𝒞 : FuzzyAutomaton L X C}
    {k : ℕ} (h₁ : KEquivalent 𝒜 ℬ k) (h₂ : KEquivalent ℬ 𝒞 k) : KEquivalent 𝒜 𝒞 k :=
  fun u hu ↦ (h₁ u hu).trans (h₂ u hu)

/-- `k`-equivalence is downward closed in `k`. -/
theorem KEquivalent.of_le {B : Type*} {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B}
    {j k : ℕ} (h : KEquivalent 𝒜 ℬ k) (hjk : j ≤ k) : KEquivalent 𝒜 ℬ j :=
  fun u hu ↦ h u (hu.trans hjk)

/-- Strict equivalence implies `k`-equivalence for every `k`. -/
theorem Equivalent.kEquivalent {B : Type*} {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B}
    (h : Equivalent 𝒜 ℬ) (k : ℕ) : KEquivalent 𝒜 ℬ k :=
  fun u _ ↦ h u

/-- Relation `σ_{u ++ v}` via `foldl` starting from `σ_u`. -/
theorem sigmaVec_append_eq_foldl (𝒜 : FuzzyAutomaton L X A) (u v : List X) :
    𝒜.sigmaVec (u ++ v) = v.foldl (fun w x ↦ fuzzyVecMatMul w (𝒜.trans x)) (𝒜.sigmaVec u) := by
  simp [sigmaVec]

/-- Strict equivalence holds iff `k`-equivalence holds for all `k`. -/
theorem equivalent_iff_forall_kEquivalent {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} :
    Equivalent 𝒜 ℬ ↔ ∀ k : ℕ, KEquivalent 𝒜 ℬ k :=
  ⟨fun h k ↦ h.kEquivalent k, fun h u ↦ h u.length u le_rfl⟩

end BehaviorDefs

section BehaviorLaws

variable {L X A : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Word transition matrix is a monoid homomorphism on words. -/
theorem wordMat_append [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (u v : List X) :
    𝒜.wordMat (u ++ v) = fuzzyMatMul (𝒜.wordMat u) (𝒜.wordMat v) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append, wordMat_cons, wordMat_cons, ih, fuzzyMatMul_assoc]

/-- Relation `τ_u = δ_u · τ`. -/
theorem tauVec_eq_wordMat_mul_term [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.tauVec u = fuzzyMatVecMul (𝒜.wordMat u) 𝒜.term := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [tauVec_cons, wordMat_cons, ih, fuzzyMatVecMul_assoc]

/-- Relation `τ_{u ++ v} = δ_u · τ_v`. -/
theorem tauVec_append [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (u v : List X) :
    𝒜.tauVec (u ++ v) = fuzzyMatVecMul (𝒜.wordMat u) (𝒜.tauVec v) := by
  rw [tauVec_eq_wordMat_mul_term, tauVec_eq_wordMat_mul_term, wordMat_append,
    fuzzyMatVecMul_assoc]

/-- Relation `σ_u = σ · δ_u`. -/
theorem sigmaVec_eq_init_mul_wordMat [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.sigmaVec u = fuzzyVecMatMul 𝒜.init (𝒜.wordMat u) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    rw [sigmaVec_append_singleton, ih, fuzzyVecMatMul_assoc, wordMat_append, wordMat_cons,
      wordMat_nil, fuzzyMatMul_fuzzyOne]

/-- Behavior evaluated from the left: `⟦𝒜⟧(u) = σ_u · τ`. -/
theorem behavior_eq_fuzzyDot_sigmaVec (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.behavior u = fuzzyDot (𝒜.sigmaVec u) 𝒜.term := by
  have hgen : ∀ (v : A → L) (w : List X),
      fuzzyDot v (𝒜.tauVec w) =
        fuzzyDot (w.foldl (fun acc x ↦ fuzzyVecMatMul acc (𝒜.trans x)) v) 𝒜.term := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons x w ih =>
      rw [tauVec_cons, List.foldl_cons, ← fuzzyDot_fuzzyVecMatMul, ih]
  exact hgen 𝒜.init u

/-- Vector-matrix formula for behavior: `⟦𝒜⟧(u) = (σ · δ_u) · τ` (equation `(9)`). -/
theorem behavior_eq_wordMat [DecidableEq A] (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.behavior u = fuzzyDot (fuzzyVecMatMul 𝒜.init (𝒜.wordMat u)) 𝒜.term := by
  rw [behavior_eq_fuzzyDot_sigmaVec, sigmaVec_eq_init_mul_wordMat]

/-- Path-supremum formula for automaton behavior (equation `(7)` for `u ∈ X⁺` and `(8)` for `ε`). -/
theorem behavior_eq_iSup_paths (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.behavior u =
      ⨆ path : Fin (u.length + 1) → A,
        𝒜.init (path 0) *
          (∏ i : Fin u.length, 𝒜.trans (u.get i) (path i.castSucc) (path i.succ)) *
          𝒜.term (path (Fin.last u.length)) := by
  have htau : ∀ (w : List X) (a : A),
      𝒜.tauVec w a =
        ⨆ p : Fin w.length → A,
          (∏ i : Fin w.length,
              𝒜.trans (w.get i)
                (Fin.cons (α := fun _ ↦ A) a p i.castSucc)
                (Fin.cons (α := fun _ ↦ A) a p i.succ)) *
            𝒜.term (Fin.cons (α := fun _ ↦ A) a p (Fin.last w.length)) := by
    intro w
    induction w with
    | nil =>
      intro a
      simp only [tauVec_nil, List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        Fin.last_zero, Fin.cons_zero]
      exact (iSup_const (a := 𝒜.term a)).symm
    | cons x w ih =>
      intro a
      rw [tauVec_cons, fuzzyMatVecMul_apply]
      have hstep :
          (⨆ b, 𝒜.trans x a b * 𝒜.tauVec w b) =
            ⨆ b, ⨆ p : Fin w.length → A,
              𝒜.trans x a b *
                ((∏ i : Fin w.length,
                    𝒜.trans (w.get i)
                      (Fin.cons (α := fun _ ↦ A) b p i.castSucc)
                      (Fin.cons (α := fun _ ↦ A) b p i.succ)) *
                  𝒜.term (Fin.cons (α := fun _ ↦ A) b p (Fin.last w.length))) := by
        refine iSup_congr fun b ↦ ?_
        rw [ih b, Quantale.mul_iSup_distrib]
      rw [hstep]
      apply le_antisymm
      · refine iSup_le fun b ↦ iSup_le fun p ↦ ?_
        refine le_iSup_of_le (Fin.cons (α := fun _ ↦ A) b p) ?_
        have hprod :
            (∏ i : Fin (x :: w).length,
                𝒜.trans ((x :: w).get i)
                  (Fin.cons (α := fun _ ↦ A) a (Fin.cons (α := fun _ ↦ A) b p) i.castSucc)
                  (Fin.cons (α := fun _ ↦ A) a (Fin.cons (α := fun _ ↦ A) b p) i.succ)) =
              𝒜.trans x a b *
                ∏ i : Fin w.length,
                  𝒜.trans (w.get i)
                    (Fin.cons (α := fun _ ↦ A) b p i.castSucc)
                    (Fin.cons (α := fun _ ↦ A) b p i.succ) := by
          simpa [List.get_eq_getElem, Fin.castSucc_succ, Fin.cons_succ] using
            Fin.prod_univ_succ (n := w.length) (fun i : Fin (w.length + 1) ↦
              𝒜.trans ((x :: w).get i)
                (Fin.cons (α := fun _ ↦ A) a (Fin.cons (α := fun _ ↦ A) b p) i.castSucc)
                (Fin.cons (α := fun _ ↦ A) a (Fin.cons (α := fun _ ↦ A) b p) i.succ))
        rw [hprod, mul_assoc]
        have hlast :
            Fin.cons (α := fun _ ↦ A) a (Fin.cons (α := fun _ ↦ A) b p) (Fin.last (x :: w).length) =
              Fin.cons (α := fun _ ↦ A) b p (Fin.last w.length) := by
          simp
        rw [hlast]
      · refine iSup_le fun q ↦ ?_
        refine le_iSup_of_le (q 0) (le_iSup_of_le (Fin.tail q) ?_)
        have hq : Fin.cons (α := fun _ ↦ A) (q 0) (Fin.tail q) = q := Fin.cons_self_tail q
        have hprod :
            (∏ i : Fin (x :: w).length,
                𝒜.trans ((x :: w).get i)
                  (Fin.cons (α := fun _ ↦ A) a q i.castSucc)
                  (Fin.cons (α := fun _ ↦ A) a q i.succ)) =
              𝒜.trans x a (q 0) *
                ∏ i : Fin w.length,
                  𝒜.trans (w.get i) (q i.castSucc) (q i.succ) := by
          simpa [List.get_eq_getElem, Fin.castSucc_succ, Fin.cons_succ] using
            Fin.prod_univ_succ (n := w.length) (fun i : Fin (w.length + 1) ↦
              𝒜.trans ((x :: w).get i)
                (Fin.cons (α := fun _ ↦ A) a q i.castSucc)
                (Fin.cons (α := fun _ ↦ A) a q i.succ))
        rw [hprod, mul_assoc, hq]
        have hlast :
            Fin.cons (α := fun _ ↦ A) a q (Fin.last (x :: w).length) = q (Fin.last w.length) := by
          simp
        rw [hlast]
  rw [behavior, fuzzyDot_apply]
  have hjoin :
      (⨆ a, 𝒜.init a * 𝒜.tauVec u a) =
        ⨆ a, ⨆ p : Fin u.length → A,
          𝒜.init a *
            ((∏ i : Fin u.length,
                𝒜.trans (u.get i)
                  (Fin.cons (α := fun _ ↦ A) a p i.castSucc)
                  (Fin.cons (α := fun _ ↦ A) a p i.succ)) *
              𝒜.term (Fin.cons (α := fun _ ↦ A) a p (Fin.last u.length))) := by
    refine iSup_congr fun a ↦ ?_
    rw [htau u a, Quantale.mul_iSup_distrib]
  rw [hjoin]
  apply le_antisymm
  · refine iSup_le fun a ↦ iSup_le fun p ↦ ?_
    refine le_iSup_of_le (Fin.cons (α := fun _ ↦ A) a p) ?_
    simp only [Fin.cons_zero, mul_assoc]
    exact le_rfl
  · refine iSup_le fun path ↦ ?_
    refine le_iSup_of_le (path 0) (le_iSup_of_le (Fin.tail path) ?_)
    have hp : Fin.cons (α := fun _ ↦ A) (path 0) (Fin.tail path) = path := Fin.cons_self_tail path
    simp only [hp, mul_assoc]
    exact le_rfl

/-- Reversing an automaton reverses its behavior: `⟦𝒜ʳᵉᵛ⟧(u) = ⟦𝒜⟧(uʳᵉᵛ)`. -/
theorem reverse_behavior (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.reverse.behavior u = 𝒜.behavior u.reverse := by
  rw [behavior, reverse_init, reverse_tauVec, fuzzyDot_comm, behavior_eq_fuzzyDot_sigmaVec]

/-- Strict equivalence is preserved by reversing both automata. -/
theorem equivalent_reverse_iff {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} :
    Equivalent 𝒜.reverse ℬ.reverse ↔ Equivalent 𝒜 ℬ := by
  constructor
  · intro h u
    have := h u.reverse
    simpa [reverse_behavior] using this
  · intro h u
    rw [reverse_behavior, reverse_behavior]
    exact h u.reverse

/-- `k`-equivalence is preserved by reversing both automata. -/
theorem kEquivalent_reverse_iff {B : Type*}
    {𝒜 : FuzzyAutomaton L X A} {ℬ : FuzzyAutomaton L X B} {k : ℕ} :
    KEquivalent 𝒜.reverse ℬ.reverse k ↔ KEquivalent 𝒜 ℬ k := by
  constructor
  · intro h u hu
    have := h u.reverse (by simpa using hu)
    simpa [reverse_behavior] using this
  · intro h u hu
    rw [reverse_behavior, reverse_behavior]
    exact h u.reverse (by simpa using hu)

end BehaviorLaws

/-! ### Factor automata `𝒜_{L|R}` and row/afterset automata `𝒜_Q` -/

section ReductionAutomata

variable {L X A B : Type*} [CommMonoid L] [CompleteLattice L]

/-- The factor automaton `𝒜_{M|N}` induced by a pair of matrices `M : A → B → L` and
`N : B → A → L` (Section 3, `σ^{M|N} = σ · M`, `δ_x^{M|N} = N · δ_x · M`, `τ^{M|N} = N · τ`). -/
def factorAutomaton (𝒜 : FuzzyAutomaton L X A) (M : A → B → L) (N : B → A → L) :
    FuzzyAutomaton L X B where
  init := fuzzyVecMatMul 𝒜.init M
  trans x := fuzzyMatMul (fuzzyMatMul N (𝒜.trans x)) M
  term := fuzzyMatVecMul N 𝒜.term

/-- The row (afterset) automaton `𝒜_Q = 𝒜_{Q_c | Q_r}` associated with a square fuzzy matrix `Q`,
having `d(Q)` states indexed by `Fin (distinctRowCount Q)`. -/
noncomputable def rowAutomaton [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) (Q : A → A → L) :
    FuzzyAutomaton L X (Fin (distinctRowCount Q)) :=
  𝒜.factorAutomaton (colSubmatrix Q) (rowSubmatrix Q)

/-- Interleaved backward product `δ_{x₁} · Q · δ_{x₂} · ... · Q · δ_{x_s} · Q · τ` used to
express `⟦𝒜_Q⟧` and `⟦𝒜_{M|N}⟧` (equations `(13)`–`(14)`). -/
def interleavedRight (𝒜 : FuzzyAutomaton L X A) (Q : A → A → L) : List X → (A → L)
  | [] => 𝒜.term
  | x :: u => fuzzyMatVecMul (𝒜.trans x) (fuzzyMatVecMul Q (𝒜.interleavedRight Q u))

@[simp]
theorem interleavedRight_nil (𝒜 : FuzzyAutomaton L X A) (Q : A → A → L) :
    𝒜.interleavedRight Q [] = 𝒜.term := by rfl

@[simp]
theorem interleavedRight_cons (𝒜 : FuzzyAutomaton L X A) (Q : A → A → L) (x : X) (u : List X) :
    𝒜.interleavedRight Q (x :: u) =
      fuzzyMatVecMul (𝒜.trans x) (fuzzyMatVecMul Q (𝒜.interleavedRight Q u)) := by rfl

/-- Monotonicity of `interleavedRight` in `Q`. -/
@[gcongr]
theorem interleavedRight_mono [IsQuantale L] (𝒜 : FuzzyAutomaton L X A) {Q₁ Q₂ : A → A → L}
    (hQ : Q₁ ≤ Q₂) (u : List X) :
    𝒜.interleavedRight Q₁ u ≤ 𝒜.interleavedRight Q₂ u := by
  induction u with
  | nil => exact le_rfl
  | cons x u ih =>
    rw [interleavedRight_cons, interleavedRight_cons]
    exact fuzzyMatVecMul_mono le_rfl (fuzzyMatVecMul_mono hQ ih)

/-- For a reflexive matrix `Q`, `τ_u ≤ interleavedRight 𝒜 Q u`. -/
theorem tauVec_le_interleavedRight [IsQuantale L] (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L}
    (hQ : IsReflexive Q) (u : List X) :
    𝒜.tauVec u ≤ 𝒜.interleavedRight Q u := by
  induction u with
  | nil => exact le_rfl
  | cons x u ih =>
    rw [tauVec_cons, interleavedRight_cons]
    exact fuzzyMatVecMul_mono le_rfl
      (ih.trans (le_fuzzyMatVecMul_of_isReflexive hQ (𝒜.interleavedRight Q u)))

/-- Reversing a factor automaton transposes and swaps the factor matrices. -/
theorem factorAutomaton_reverse [IsQuantale L]
    (𝒜 : FuzzyAutomaton L X A) (M : A → B → L) (N : B → A → L) :
    (𝒜.factorAutomaton M N).reverse =
      𝒜.reverse.factorAutomaton (fuzzyTranspose N) (fuzzyTranspose M) := by
  ext
  · simp only [reverse_init, factorAutomaton, fuzzyMatVecMul_eq_fuzzyVecMatMul_transpose]
  · simp only [reverse_trans, factorAutomaton, fuzzyTranspose_fuzzyMatMul, fuzzyMatMul_assoc]
  · simp only [reverse_term, factorAutomaton, fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]

/-- Backward word vector of a factor automaton `𝒜_{M|N}` in terms of `Q = M · N`. -/
theorem factorAutomaton_tauVec [IsQuantale L]
    (𝒜 : FuzzyAutomaton L X A) (M : A → B → L) (N : B → A → L) (u : List X) :
    (𝒜.factorAutomaton M N).tauVec u =
      fuzzyMatVecMul N (𝒜.interleavedRight (fuzzyMatMul M N) u) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [tauVec_cons, ih, interleavedRight_cons]
    change fuzzyMatVecMul (fuzzyMatMul (fuzzyMatMul N (𝒜.trans x)) M)
      (fuzzyMatVecMul N (𝒜.interleavedRight (fuzzyMatMul M N) u)) = _
    rw [fuzzyMatVecMul_assoc, fuzzyMatMul_assoc, fuzzyMatMul_assoc,
      ← fuzzyMatVecMul_assoc, ← fuzzyMatVecMul_assoc]

/-- Behavior formula for a factor automaton `𝒜_{M|N}` with `Q = M · N` (equations `(13)`–`(14)`). -/
theorem factorAutomaton_behavior [IsQuantale L]
    (𝒜 : FuzzyAutomaton L X A) (M : A → B → L) (N : B → A → L) (u : List X) :
    (𝒜.factorAutomaton M N).behavior u =
      fuzzyDot 𝒜.init
        (fuzzyMatVecMul (fuzzyMatMul M N) (𝒜.interleavedRight (fuzzyMatMul M N) u)) := by
  rw [behavior, factorAutomaton_tauVec]
  change fuzzyDot (fuzzyVecMatMul 𝒜.init M)
    (fuzzyMatVecMul N (𝒜.interleavedRight (fuzzyMatMul M N) u)) = _
  rw [fuzzyDot_fuzzyVecMatMul, fuzzyMatVecMul_assoc]

/-- Behavior formula for the row automaton `𝒜_Q` of a fuzzy quasi-order `Q`
(equations `(13)`–`(14)`). -/
theorem rowAutomaton_behavior [IsQuantale L] [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L} (hQ : IsFuzzyQuasiOrder Q) (u : List X) :
    (𝒜.rowAutomaton Q).behavior u =
      fuzzyDot 𝒜.init (fuzzyMatVecMul Q (𝒜.interleavedRight Q u)) := by
  rw [rowAutomaton, factorAutomaton_behavior, fuzzyMatMul_colSubmatrix_rowSubmatrix hQ]

/-- Any factorization `Q = M · N` of a fuzzy quasi-order `Q` yields a factor automaton `𝒜_{M|N}`
strictly equivalent to the row automaton `𝒜_Q` (Section 3). -/
theorem factorAutomaton_equivalent_rowAutomaton [IsQuantale L] [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L} (hQ : IsFuzzyQuasiOrder Q)
    (M : A → B → L) (N : B → A → L) (hfac : Q = fuzzyMatMul M N) :
    Equivalent (𝒜.factorAutomaton M N) (𝒜.rowAutomaton Q) := by
  intro u
  rw [factorAutomaton_behavior, rowAutomaton_behavior 𝒜 hQ, ← hfac]

/-- Reversing the automaton transposes the fuzzy quasi-order in the row-automaton behavior. -/
theorem rowAutomaton_behavior_reverse [IsQuantale L] [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L} (hQ : IsFuzzyQuasiOrder Q) (u : List X) :
    (𝒜.rowAutomaton Q).behavior u =
      (𝒜.reverse.rowAutomaton (fuzzyTranspose Q)).behavior u.reverse := by
  have hQT : IsFuzzyQuasiOrder (fuzzyTranspose Q) := isFuzzyQuasiOrder_transpose_iff.mpr hQ
  have hfac : fuzzyTranspose Q =
      fuzzyMatMul (fuzzyTranspose (rowSubmatrix Q)) (fuzzyTranspose (colSubmatrix Q)) := by
    rw [← fuzzyTranspose_fuzzyMatMul, fuzzyMatMul_colSubmatrix_rowSubmatrix hQ]
  have heq :=
    factorAutomaton_equivalent_rowAutomaton 𝒜.reverse hQT
      (fuzzyTranspose (rowSubmatrix Q)) (fuzzyTranspose (colSubmatrix Q)) hfac
  calc (𝒜.rowAutomaton Q).behavior u
      = (𝒜.rowAutomaton Q).reverse.behavior u.reverse := by
        rw [reverse_behavior, List.reverse_reverse]
    _ = (𝒜.reverse.factorAutomaton
          (fuzzyTranspose (rowSubmatrix Q)) (fuzzyTranspose (colSubmatrix Q))).behavior u.reverse :=
        by rw [rowAutomaton, factorAutomaton_reverse]
    _ = (𝒜.reverse.rowAutomaton (fuzzyTranspose Q)).behavior u.reverse := heq u.reverse

/-- If a reflexive matrix `Q` satisfies `Q · (interleavedRight 𝒜 Q u) ≤ τ_u`, then `𝒜_Q` matches
`𝒜` on `u`. -/
theorem rowAutomaton_behavior_eq_of_interleavedRight_le [IsQuantale L] [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L} (hQ : IsFuzzyQuasiOrder Q) {u : List X}
    (hle : fuzzyMatVecMul Q (𝒜.interleavedRight Q u) ≤ 𝒜.tauVec u) :
    (𝒜.rowAutomaton Q).behavior u = 𝒜.behavior u := by
  rw [rowAutomaton_behavior 𝒜 hQ, behavior]
  apply le_antisymm
  · exact fuzzyDot_mono le_rfl hle
  · exact fuzzyDot_mono le_rfl
      ((tauVec_le_interleavedRight 𝒜 hQ.isReflexive u).trans
        (le_fuzzyMatVecMul_of_isReflexive hQ.isReflexive _))

end ReductionAutomata

/-! ### Invariant and weakly invariant fuzzy matrices (Section 3) -/

section Invariance

variable {L X A : Type*} [CommMonoid L] [CompleteLattice L]

/-- Right invariant matrix system `(ri-1)` and `(ri-2)`: `U · τ ≤ τ` and `U · δ_x ≤ δ_x · U`. -/
def IsRightInvariant (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) : Prop :=
  fuzzyMatVecMul U 𝒜.term ≤ 𝒜.term ∧ ∀ x : X, fuzzyMatMul U (𝒜.trans x) ≤ fuzzyMatMul (𝒜.trans x) U

/-- Characterization of right invariant matrices. -/
theorem isRightInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsRightInvariant 𝒜 U ↔
      fuzzyMatVecMul U 𝒜.term ≤ 𝒜.term ∧
        ∀ x : X, fuzzyMatMul U (𝒜.trans x) ≤ fuzzyMatMul (𝒜.trans x) U := Iff.rfl

/-- Left invariant matrix system `(li-1)` and `(li-2)`: `σ · U ≤ σ` and `δ_x · U ≤ U · δ_x`. -/
def IsLeftInvariant (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) : Prop :=
  fuzzyVecMatMul 𝒜.init U ≤ 𝒜.init ∧ ∀ x : X, fuzzyMatMul (𝒜.trans x) U ≤ fuzzyMatMul U (𝒜.trans x)

/-- Characterization of left invariant matrices. -/
theorem isLeftInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsLeftInvariant 𝒜 U ↔
      fuzzyVecMatMul 𝒜.init U ≤ 𝒜.init ∧
        ∀ x : X, fuzzyMatMul (𝒜.trans x) U ≤ fuzzyMatMul U (𝒜.trans x) := Iff.rfl

/-- Weakly right invariant matrix system `(wri)`: `U · τ_u ≤ τ_u` for all `u : List X`. -/
def IsWeaklyRightInvariant (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) : Prop :=
  ∀ u : List X, fuzzyMatVecMul U (𝒜.tauVec u) ≤ 𝒜.tauVec u

/-- Characterization of weakly right invariant matrices. -/
theorem isWeaklyRightInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsWeaklyRightInvariant 𝒜 U ↔ ∀ u : List X, fuzzyMatVecMul U (𝒜.tauVec u) ≤ 𝒜.tauVec u := Iff.rfl

/-- Weakly left invariant matrix system `(wli)`: `σ_u · U ≤ σ_u` for all `u : List X`. -/
def IsWeaklyLeftInvariant (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) : Prop :=
  ∀ u : List X, fuzzyVecMatMul (𝒜.sigmaVec u) U ≤ 𝒜.sigmaVec u

/-- Characterization of weakly left invariant matrices. -/
theorem isWeaklyLeftInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsWeaklyLeftInvariant 𝒜 U ↔ ∀ u : List X, fuzzyVecMatMul (𝒜.sigmaVec u) U ≤ 𝒜.sigmaVec u :=
  Iff.rfl

/-- Greatest weakly right invariant matrix `⋀_{u ∈ X^*} τ_u / τ_u` (equation `(15)`). -/
def greatestWeaklyRightInvariant (𝒜 : FuzzyAutomaton L X A) : A → A → L :=
  ⨅ u : List X, fuzzyVecLeftRes (𝒜.tauVec u) (𝒜.tauVec u)

/-- Each word residual `τ_u / τ_u` bounds `greatestWeaklyRightInvariant 𝒜` from above. -/
theorem greatestWeaklyRightInvariant_le (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.greatestWeaklyRightInvariant ≤ fuzzyVecLeftRes (𝒜.tauVec u) (𝒜.tauVec u) :=
  iInf_le _ u

/-- Greatest weakly left invariant matrix `⋀_{u ∈ X^*} σ_u \ σ_u` (equation `(16)`). -/
def greatestWeaklyLeftInvariant (𝒜 : FuzzyAutomaton L X A) : A → A → L :=
  ⨅ u : List X, fuzzyVecRightRes (𝒜.sigmaVec u) (𝒜.sigmaVec u)

/-- Each word residual `σ_u \ σ_u` bounds `greatestWeaklyLeftInvariant 𝒜` from above. -/
theorem greatestWeaklyLeftInvariant_le (𝒜 : FuzzyAutomaton L X A) (u : List X) :
    𝒜.greatestWeaklyLeftInvariant ≤ fuzzyVecRightRes (𝒜.sigmaVec u) (𝒜.sigmaVec u) :=
  iInf_le _ u

/-- Left invariance on `𝒜` is dual to right invariance on `𝒜.reverse` via transpose. -/
theorem isLeftInvariant_iff_reverse (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsLeftInvariant 𝒜 U ↔ IsRightInvariant 𝒜.reverse (fuzzyTranspose U) := by
  constructor
  · rintro ⟨hσ, hδ⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [reverse_term, ← fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]
      exact hσ
    · rw [reverse_trans, ← fuzzyTranspose_fuzzyMatMul, ← fuzzyTranspose_fuzzyMatMul,
        fuzzyTranspose_le_iff]
      exact hδ x
  · rintro ⟨hτ, hδ⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]
      exact hτ
    · rw [← fuzzyTranspose_le_iff, fuzzyTranspose_fuzzyMatMul, fuzzyTranspose_fuzzyMatMul]
      exact hδ x

/-- Weak left invariance on `𝒜` is dual to weak right invariance on `𝒜.reverse` via transpose. -/
theorem isWeaklyLeftInvariant_iff_reverse (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    IsWeaklyLeftInvariant 𝒜 U ↔ IsWeaklyRightInvariant 𝒜.reverse (fuzzyTranspose U) := by
  constructor
  · intro h u
    rw [reverse_tauVec, ← fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]
    exact h u.reverse
  · intro h u
    rw [fuzzyVecMatMul_eq_fuzzyMatVecMul_transpose]
    simpa [reverse_tauVec] using h u.reverse

/-- Transpose duality between greatest weakly left and weakly right invariant matrices. -/
theorem fuzzyTranspose_greatestWeaklyLeftInvariant (𝒜 : FuzzyAutomaton L X A) :
    fuzzyTranspose (greatestWeaklyLeftInvariant 𝒜) = greatestWeaklyRightInvariant 𝒜.reverse := by
  rw [greatestWeaklyLeftInvariant, greatestWeaklyRightInvariant, fuzzyTranspose_iInf]
  apply le_antisymm
  · refine le_iInf fun u ↦ ?_
    refine (iInf_le _ u.reverse).trans ?_
    rw [fuzzyTranspose_vecRightRes, reverse_tauVec]
  · refine le_iInf fun u ↦ ?_
    refine (iInf_le _ u.reverse).trans ?_
    rw [fuzzyTranspose_vecRightRes, reverse_tauVec, List.reverse_reverse]

variable [IsQuantale L]

/-- Every right invariant matrix is weakly right invariant. -/
theorem IsRightInvariant.isWeaklyRightInvariant {𝒜 : FuzzyAutomaton L X A} {U : A → A → L}
    (hU : IsRightInvariant 𝒜 U) : IsWeaklyRightInvariant 𝒜 U := by
  intro u
  induction u with
  | nil => exact hU.1
  | cons x u ih =>
    rw [tauVec_cons, fuzzyMatVecMul_assoc]
    calc fuzzyMatVecMul (fuzzyMatMul U (𝒜.trans x)) (𝒜.tauVec u)
        ≤ fuzzyMatVecMul (fuzzyMatMul (𝒜.trans x) U) (𝒜.tauVec u) :=
          fuzzyMatVecMul_mono (hU.2 x) le_rfl
      _ = fuzzyMatVecMul (𝒜.trans x) (fuzzyMatVecMul U (𝒜.tauVec u)) :=
          (fuzzyMatVecMul_assoc _ _ _).symm
      _ ≤ fuzzyMatVecMul (𝒜.trans x) (𝒜.tauVec u) := fuzzyMatVecMul_mono le_rfl ih

/-- Every left invariant matrix is weakly left invariant. -/
theorem IsLeftInvariant.isWeaklyLeftInvariant {𝒜 : FuzzyAutomaton L X A} {U : A → A → L}
    (hU : IsLeftInvariant 𝒜 U) : IsWeaklyLeftInvariant 𝒜 U := by
  rw [isWeaklyLeftInvariant_iff_reverse]
  exact ((isLeftInvariant_iff_reverse 𝒜 U).mp hU).isWeaklyRightInvariant

/-- `greatestWeaklyRightInvariant 𝒜` is the greatest solution of `(wri)`. -/
theorem le_greatestWeaklyRightInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    U ≤ greatestWeaklyRightInvariant 𝒜 ↔ IsWeaklyRightInvariant 𝒜 U := by
  rw [greatestWeaklyRightInvariant, le_iInf_iff]
  exact forall_congr' fun u ↦ fuzzyMatVecMul_le_iff_le_vecLeftRes.symm

/-- `greatestWeaklyLeftInvariant 𝒜` is the greatest solution of `(wli)`. -/
theorem le_greatestWeaklyLeftInvariant_iff (𝒜 : FuzzyAutomaton L X A) (U : A → A → L) :
    U ≤ greatestWeaklyLeftInvariant 𝒜 ↔ IsWeaklyLeftInvariant 𝒜 U := by
  rw [greatestWeaklyLeftInvariant, le_iInf_iff]
  exact forall_congr' fun u ↦ fuzzyVecMatMul_le_iff_le_vecRightRes.symm

/-- `greatestWeaklyRightInvariant 𝒜` is a fuzzy quasi-order matrix. -/
theorem greatestWeaklyRightInvariant_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) :
    IsFuzzyQuasiOrder (greatestWeaklyRightInvariant 𝒜) :=
  isFuzzyQuasiOrder_iInf fun u ↦ isFuzzyQuasiOrder_vecLeftRes_self (𝒜.tauVec u)

/-- `greatestWeaklyLeftInvariant 𝒜` is a fuzzy quasi-order matrix. -/
theorem greatestWeaklyLeftInvariant_isFuzzyQuasiOrder (𝒜 : FuzzyAutomaton L X A) :
    IsFuzzyQuasiOrder (greatestWeaklyLeftInvariant 𝒜) :=
  isFuzzyQuasiOrder_iInf fun u ↦ isFuzzyQuasiOrder_vecRightRes_self (𝒜.sigmaVec u)

/-- Every weakly right invariant fuzzy quasi-order `Q` yields a row automaton `𝒜_Q` strictly
equivalent to `𝒜` (Section 3, citing `[SCI.14]`). -/
theorem rowAutomaton_equivalent_of_isWeaklyRightInvariant [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L}
    (hQ : IsFuzzyQuasiOrder Q) (hwri : IsWeaklyRightInvariant 𝒜 Q) :
    Equivalent (𝒜.rowAutomaton Q) 𝒜 := by
  have heq : ∀ u : List X, fuzzyMatVecMul Q (𝒜.tauVec u) = 𝒜.tauVec u := fun u ↦
    le_antisymm (hwri u) (le_fuzzyMatVecMul_of_isReflexive hQ.isReflexive _)
  have hinter : ∀ u : List X, 𝒜.interleavedRight Q u = 𝒜.tauVec u := by
    intro u
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [interleavedRight_cons, ih, heq u, tauVec_cons]
  intro u
  rw [rowAutomaton_behavior 𝒜 hQ, hinter u, heq u, behavior]

/-- Every weakly left invariant fuzzy quasi-order `Q` yields a row automaton `𝒜_Q` strictly
equivalent to `𝒜` (Section 3, citing `[SCI.14]`). -/
theorem rowAutomaton_equivalent_of_isWeaklyLeftInvariant [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L}
    (hQ : IsFuzzyQuasiOrder Q) (hwli : IsWeaklyLeftInvariant 𝒜 Q) :
    Equivalent (𝒜.rowAutomaton Q) 𝒜 := by
  intro u
  rw [rowAutomaton_behavior_reverse 𝒜 hQ]
  have hrev := rowAutomaton_equivalent_of_isWeaklyRightInvariant 𝒜.reverse
    (isFuzzyQuasiOrder_transpose_iff.mpr hQ)
    ((isWeaklyLeftInvariant_iff_reverse 𝒜 Q).mp hwli)
  rw [hrev u.reverse, reverse_behavior, List.reverse_reverse]

/-- Every right invariant fuzzy quasi-order `Q` yields a row automaton `𝒜_Q` strictly equivalent
to `𝒜` (Section 3, citing `[SCI.14]`). -/
theorem rowAutomaton_equivalent_of_isRightInvariant [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L}
    (hQ : IsFuzzyQuasiOrder Q) (hri : IsRightInvariant 𝒜 Q) :
    Equivalent (𝒜.rowAutomaton Q) 𝒜 :=
  rowAutomaton_equivalent_of_isWeaklyRightInvariant 𝒜 hQ hri.isWeaklyRightInvariant

/-- Every left invariant fuzzy quasi-order `Q` yields a row automaton `𝒜_Q` strictly equivalent
to `𝒜` (Section 3, citing `[SCI.14]`). -/
theorem rowAutomaton_equivalent_of_isLeftInvariant [Fintype A] [LinearOrder A]
    (𝒜 : FuzzyAutomaton L X A) {Q : A → A → L}
    (hQ : IsFuzzyQuasiOrder Q) (hli : IsLeftInvariant 𝒜 Q) :
    Equivalent (𝒜.rowAutomaton Q) 𝒜 :=
  rowAutomaton_equivalent_of_isWeaklyLeftInvariant 𝒜 hQ hli.isWeaklyLeftInvariant

end Invariance

end FuzzyAutomaton

end Papers.arxiv_2309_02750
