module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.GradientOptimizationExpectation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# GRADE-AO Optimization for 2D Spatially-Coupled HGP Codes

Formalization of Section V.B (eqs. 67–72, Algorithm 1 GRADE, and Algorithm 2 AO) of Siyi Yang
and Robert Calderbank, *Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`), under standard
Lean axioms:

1. **Objective Function Rescaling (eqs. 68–69)**: equivalence between the normalized Theorem 4
   expectation `E[w N_6 + N_8] / (n_4^A n_4^B)` (and the `1_{r × n}` specialization in
   Example 12 (`ex13_*`)) and the GRADE objective `gradeF`.
2. **GRADE Objective, Lagrangian, and Exact Gradients (eqs. 69–72)**: formalization of `gradeF`,
   `gradeL`, explicit gradients `gradeGradF` and `gradeGradL`, exact `HasGradientAt` proofs
   (`hasGradientAt_gradeF`, `hasGradientAt_gradeL`), and the mean-subtracted probability update
   `gradeUpdateStep` (`Algorithm 1`), preserving `∑ p = 1`.
3. **Alternating Optimization (Algorithm 2)**: `AODistanceConstraint`, lexicographic acceptance
   criterion `aoStepLex`, finite-space termination (`ao_terminates`), and a concrete single-entry
   oscillating counterexample (`counterexample_ao_nontermination_literal_or`) showing that the
   literal disjunction `n'_4 < n_4 ∨ n' < n` (`SC_QLDPC_QuantumJournal.tex:1348`) does not
   terminate.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators
open InnerProductSpace PaperLib

/-! ### Section 1: GRADE State Space, Objective Function, and Rescaling (`eqs. 68–69`) -/

section GradeState

/-- Edge-partition probability vector over `{0, ..., m₁} × {0, ..., m₂}`. -/
abbrev ProbVec (m₁ m₂ : ℕ) : Type := Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ

/-- Sum index space for `(p^A, p^B)` pairs. -/
abbrev GradeIdx (m₁ m₂ : ℕ) : Type :=
  (Fin (m₁ + 1) × Fin (m₂ + 1)) ⊕ (Fin (m₁ + 1) × Fin (m₂ + 1))

/-- Euclidean space `GradeState m₁ m₂` hosting `(p^A, p^B)` with standard `ℓ²` inner product. -/
abbrev GradeState (m₁ m₂ : ℕ) : Type := EuclideanSpace ℝ (GradeIdx m₁ m₂)

/-- Extract the `A`-distribution `p^A` from a `GradeState`. -/
def gradeStateA {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) : ProbVec m₁ m₂ := fun u ↦ x (Sum.inl u)

theorem gradeStateA_def {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    gradeStateA x = fun u ↦ x (Sum.inl u) := by rfl

@[simp]
theorem gradeStateA_apply {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) (u : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    gradeStateA x u = x (Sum.inl u) := by rfl

/-- Extract the `B`-distribution `p^B` from a `GradeState`. -/
def gradeStateB {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) : ProbVec m₁ m₂ := fun u ↦ x (Sum.inr u)

theorem gradeStateB_def {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    gradeStateB x = fun u ↦ x (Sum.inr u) := by rfl

@[simp]
theorem gradeStateB_apply {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) (u : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    gradeStateB x u = x (Sum.inr u) := by rfl

/-- Package `(p^A, p^B)` into `GradeState m₁ m₂`. -/
def toGradeState {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂) : GradeState m₁ m₂ :=
  WithLp.toLp 2 (Sum.elim pA pB)

theorem toGradeState_def {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂) :
    toGradeState pA pB = WithLp.toLp 2 (Sum.elim pA pB) := by rfl

@[simp]
theorem gradeStateA_toGradeState {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂) :
    gradeStateA (toGradeState pA pB) = pA := by rfl

@[simp]
theorem gradeStateB_toGradeState {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂) :
    gradeStateB (toGradeState pA pB) = pB := by rfl

@[simp]
theorem toGradeState_apply_inl {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂)
    (u : Fin (m₁ + 1) × Fin (m₂ + 1)) : toGradeState pA pB (Sum.inl u) = pA u := by rfl

@[simp]
theorem toGradeState_apply_inr {m₁ m₂ : ℕ} (pA pB : ProbVec m₁ m₂)
    (u : Fin (m₁ + 1) × Fin (m₂ + 1)) : toGradeState pA pB (Sum.inr u) = pB u := by rfl

/-- GRADE objective function `F(p^A, p^B)` from `eq. (69)` (`SC_QLDPC_QuantumJournal.tex:1228`). -/
noncomputable def gradeF (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c : ℝ) (x : GradeState m₁ m₂) : ℝ :=
  let fA := charPoly m₁ m₂ (gradeStateA x)
  let fAb := charPolyInv m₁ m₂ (gradeStateA x)
  let fB := charPoly m₁ m₂ (gradeStateB x)
  let fBb := charPolyInv m₁ m₂ (gradeStateB x)
  c₃A * coeff2D ((fA * fAb) ^ 3) 0 0 + c₃B * coeff2D ((fB * fBb) ^ 3) 0 0 +
    c₄A * coeff2D ((fA * fAb) ^ 4) 0 0 + c₄B * coeff2D ((fB * fBb) ^ 4) 0 0 +
    c * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0

theorem gradeF_def (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c : ℝ) (x : GradeState m₁ m₂) :
    gradeF m₁ m₂ c₃A c₃B c₄A c₄B c x =
      let fA := charPoly m₁ m₂ (gradeStateA x)
      let fAb := charPolyInv m₁ m₂ (gradeStateA x)
      let fB := charPoly m₁ m₂ (gradeStateB x)
      let fBb := charPolyInv m₁ m₂ (gradeStateB x)
      c₃A * coeff2D ((fA * fAb) ^ 3) 0 0 + c₃B * coeff2D ((fB * fBb) ^ 3) 0 0 +
        c₄A * coeff2D ((fA * fAb) ^ 4) 0 0 + c₄B * coeff2D ((fB * fBb) ^ 4) 0 0 +
        c * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by rfl

/-- **Theorem 4 objective rescaling (`eq. 69`)**: for nonzero `C4A.card` and `C4B.card`, dividing
`E[w N_6 + N_8]` (from `theorem4_expectation_polynomial`) by `C4A.card * C4B.card` equals `gradeF`
with `c₃A = C6A.card * (w(n₂ + r₂) + 30 e_B) / (C4A.card * C4B.card)`, etc., and `c = 248`. -/
theorem theorem4_gradeObjective_eq {r₁ n₁ r₂ n₂ m₁ m₂ L₁ L₂ : ℕ}
    [NeZero L₁] [NeZero L₂]
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (h8A : ∀ C ∈ C8A, C.IsEdgeSimple) (h8B : ∀ C ∈ C8B, C.IsEdgeSimple)
    (hC4A : C4A.card ≠ 0) (hC4B : C4B.card ≠ 0)
    (hm₁ : 4 * m₁ < L₁) (hm₂ : 4 * m₂ < L₂) (w : ℝ)
    (pA pB : ProbVec m₁ m₂) (hpA : ∑ x, pA x = 1) (hpB : ∑ x, pB x = 1) :
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         (w * (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) +
           (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
             (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ))) /
        ((C4A.card : ℝ) * (C4B.card : ℝ)) =
      gradeF m₁ m₂
        ((C6A.card : ℝ) * (w * ((n₂ : ℝ) + (r₂ : ℝ)) + 30 * (numEdges B : ℝ)) /
          ((C4A.card : ℝ) * (C4B.card : ℝ)))
        ((C6B.card : ℝ) * (w * ((n₁ : ℝ) + (r₁ : ℝ)) + 30 * (numEdges A : ℝ)) /
          ((C4A.card : ℝ) * (C4B.card : ℝ)))
        ((C8A.card : ℝ) * ((n₂ : ℝ) + (r₂ : ℝ)) / ((C4A.card : ℝ) * (C4B.card : ℝ)))
        ((C8B.card : ℝ) * ((n₁ : ℝ) + (r₁ : ℝ)) / ((C4A.card : ℝ) * (C4B.card : ℝ)))
        248 (toGradeState pA pB) := by
  have h4 := theorem4_expectation_polynomial C4A C6A C8A C4B C6B C8B h8A h8B hm₁ hm₂ pA pB
    hpA hpB
  have hsum : (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
      ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
        assignProb pA PA * assignProb pB PB *
          (w * (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) +
            (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
              (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ))) =
      w * (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
        ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
          assignProb pA PA * assignProb pB PB *
            (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) +
        (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
          ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
            assignProb pA PA * assignProb pB PB *
              (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
                (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) := by
    have hrw : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        assignProb pA PA * assignProb pB PB *
          (w * (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) +
            (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
              (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
        w * (assignProb pA PA * assignProb pB PB *
          (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) +
        assignProb pA PA * assignProb pB PB *
          (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
            (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) := fun PA PB ↦ by ring
    simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ha0 : (C4A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC4A
  have hb0 : (C4B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC4B
  rw [hsum, h4.1, h4.2, gradeF_def]
  simp only [gradeStateA_toGradeState, gradeStateB_toGradeState]
  field_simp
  ring

/-- **Example 12 (`ex13_*`) rescaling (`eqs. 67–68`, footnote in
`SC_QLDPC_QuantumJournal.tex:1235`)**: for `A = 1_{r₁ × n₁}` and `B = 1_{r₂ × n₂}` with
`r₁, n₁, r₂, n₂ ≥ 2`, dividing the expected `w N_6 + N_8` objective by `n_4^A n_4^B` produces
`gradeF` with `w_1..w_4` coefficients. -/
theorem ex13_gradeObjective_eq {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (hn₁ : 2 ≤ n₁) (hr₂ : 2 ≤ r₂) (hn₂ : 2 ≤ n₂)
    (w : ℝ) (pA pB : ProbVec m₁ m₂) :
    let fA := charPoly m₁ m₂ pA
    let fAb := charPolyInv m₁ m₂ pA
    let fB := charPoly m₁ m₂ pB
    let fBb := charPolyInv m₁ m₂ pB
    let n4A : ℝ := (ex13N4 r₁ n₁ : ℝ)
    let n4B : ℝ := (ex13N4 r₂ n₂ : ℝ)
    let n6A : ℝ := (ex13N6 r₁ n₁ : ℝ)
    let n6B : ℝ := (ex13N6 r₂ n₂ : ℝ)
    let n8A : ℝ := ex13N8 r₁ n₁
    let n8B : ℝ := ex13N8 r₂ n₂
    let eA : ℝ := (numEdges (allOnesMatrix r₁ n₁) : ℝ)
    let eB : ℝ := (numEdges (allOnesMatrix r₂ n₂) : ℝ)
    (w * (n6A * ((n₂ : ℝ) + (r₂ : ℝ)) * coeff2D ((fA * fAb) ^ 3) 0 0 +
          n6B * ((n₁ : ℝ) + (r₁ : ℝ)) * coeff2D ((fB * fBb) ^ 3) 0 0) +
      (n8A * ((n₂ : ℝ) + (r₂ : ℝ)) * coeff2D ((fA * fAb) ^ 4) 0 0 +
       n8B * ((n₁ : ℝ) + (r₁ : ℝ)) * coeff2D ((fB * fBb) ^ 4) 0 0 +
       30 * (n6A * eB * coeff2D ((fA * fAb) ^ 3) 0 0 +
             n6B * eA * coeff2D ((fB * fBb) ^ 3) 0 0) +
       248 * n4A * n4B * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0)) / (n4A * n4B) =
      gradeF m₁ m₂
        (w * ex13W1 r₁ n₁ * ex13W3 r₂ n₂ + 30 * ex13W1 r₁ n₁ * ex13W4 r₂ n₂)
        (w * ex13W1 r₂ n₂ * ex13W3 r₁ n₁ + 30 * ex13W1 r₂ n₂ * ex13W4 r₁ n₁)
        (ex13W2 r₁ n₁ * ex13W3 r₂ n₂)
        (ex13W2 r₂ n₂ * ex13W3 r₁ n₁)
        248 (toGradeState pA pB) := by
  intro fA fAb fB fBb n4A n4B n6A n6B n8A n8B eA eB
  have hw1A := ex13_w1_eq hr₁ hn₁
  have hw1B := ex13_w1_eq hr₂ hn₂
  have hw2A := ex13_w2_eq hr₁ hn₁
  have hw2B := ex13_w2_eq hr₂ hn₂
  have hw3A := ex13_w3_eq hr₁ hn₁
  have hw3B := ex13_w3_eq hr₂ hn₂
  have hw4A := ex13_w4_eq hr₁ hn₁
  have hw4B := ex13_w4_eq hr₂ hn₂
  have hn4A0 : (ex13N4 r₁ n₁ : ℝ) ≠ 0 := by
    have hpos : 0 < ex13N4 r₁ n₁ := by
      rw [ex13N4_def]
      exact Nat.mul_pos (Nat.choose_pos hr₁) (Nat.choose_pos hn₁)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hn4B0 : (ex13N4 r₂ n₂ : ℝ) ≠ 0 := by
    have hpos : 0 < ex13N4 r₂ n₂ := by
      rw [ex13N4_def]
      exact Nat.mul_pos (Nat.choose_pos hr₂) (Nat.choose_pos hn₂)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [gradeF_def]
  simp only [gradeStateA_toGradeState, gradeStateB_toGradeState]
  rw [← hw1A, ← hw1B, ← hw2A, ← hw2B, ← hw3A, ← hw3B, ← hw4A, ← hw4B]
  dsimp only [fA, fAb, fB, fBb, n4A, n4B, n6A, n6B, n8A, n8B, eA, eB]
  push_cast
  field_simp
  ring

end GradeState

/-! ### Section 2: GRADE Lagrangian and Exact `HasGradientAt` (`eqs. 70–72`) -/

section GradeGradient

/-- Lagrangian `L(p^A, p^B)` from `eq. (70)` (`SC_QLDPC_QuantumJournal.tex:1238`). Note that
`SC_QLDPC_QuantumJournal.tex:1237` writes "sum up to 0" as a typo for unit-sum probability
constraints `∑ p^A = 1`, `∑ p^B = 1`. -/
noncomputable def gradeL (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c cA cB : ℝ)
    (x : GradeState m₁ m₂) : ℝ :=
  gradeF m₁ m₂ c₃A c₃B c₄A c₄B c x +
    cA * (1 - ∑ u, gradeStateA x u) + cB * (1 - ∑ u, gradeStateB x u)

theorem gradeL_def (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c cA cB : ℝ) (x : GradeState m₁ m₂) :
    gradeL m₁ m₂ c₃A c₃B c₄A c₄B c cA cB x =
      gradeF m₁ m₂ c₃A c₃B c₄A c₄B c x +
        cA * (1 - ∑ u, gradeStateA x u) + cB * (1 - ∑ u, gradeStateB x u) := by rfl

/-- Explicit gradient `∇F(p^A, p^B)` from `eq. (72)` (`SC_QLDPC_QuantumJournal.tex:1254-1263`). -/
noncomputable def gradeGradF (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c : ℝ)
    (x : GradeState m₁ m₂) : GradeState m₁ m₂ :=
  let fA := charPoly m₁ m₂ (gradeStateA x)
  let fAb := charPolyInv m₁ m₂ (gradeStateA x)
  let fB := charPoly m₁ m₂ (gradeStateB x)
  let fBb := charPolyInv m₁ m₂ (gradeStateB x)
  toGradeState
    (fun u ↦ 6 * c₃A * coeff2D ((fA * fAb) ^ 2 * fA) (u.1 : ℤ) (u.2 : ℤ) +
      8 * c₄A * coeff2D ((fA * fAb) ^ 3 * fA) (u.1 : ℤ) (u.2 : ℤ) +
      4 * c * coeff2D ((fA * fAb) * fA * (fB * fBb) ^ 2) (u.1 : ℤ) (u.2 : ℤ))
    (fun u ↦ 6 * c₃B * coeff2D ((fB * fBb) ^ 2 * fB) (u.1 : ℤ) (u.2 : ℤ) +
      8 * c₄B * coeff2D ((fB * fBb) ^ 3 * fB) (u.1 : ℤ) (u.2 : ℤ) +
      4 * c * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) * fB) (u.1 : ℤ) (u.2 : ℤ))

theorem gradeGradF_def (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c : ℝ) (x : GradeState m₁ m₂) :
    gradeGradF m₁ m₂ c₃A c₃B c₄A c₄B c x =
      let fA := charPoly m₁ m₂ (gradeStateA x)
      let fAb := charPolyInv m₁ m₂ (gradeStateA x)
      let fB := charPoly m₁ m₂ (gradeStateB x)
      let fBb := charPolyInv m₁ m₂ (gradeStateB x)
      toGradeState
        (fun u ↦ 6 * c₃A * coeff2D ((fA * fAb) ^ 2 * fA) (u.1 : ℤ) (u.2 : ℤ) +
          8 * c₄A * coeff2D ((fA * fAb) ^ 3 * fA) (u.1 : ℤ) (u.2 : ℤ) +
          4 * c * coeff2D ((fA * fAb) * fA * (fB * fBb) ^ 2) (u.1 : ℤ) (u.2 : ℤ))
        (fun u ↦ 6 * c₃B * coeff2D ((fB * fBb) ^ 2 * fB) (u.1 : ℤ) (u.2 : ℤ) +
          8 * c₄B * coeff2D ((fB * fBb) ^ 3 * fB) (u.1 : ℤ) (u.2 : ℤ) +
          4 * c * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) * fB) (u.1 : ℤ) (u.2 : ℤ)) := by rfl

/-- Explicit gradient `∇L(p^A, p^B)` from `eq. (71)` (`SC_QLDPC_QuantumJournal.tex:1247`). -/
noncomputable def gradeGradL (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c cA cB : ℝ)
    (x : GradeState m₁ m₂) : GradeState m₁ m₂ :=
  let gF := gradeGradF m₁ m₂ c₃A c₃B c₄A c₄B c x
  toGradeState (fun u ↦ gradeStateA gF u - cA) (fun u ↦ gradeStateB gF u - cB)

theorem gradeGradL_def (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c cA cB : ℝ) (x : GradeState m₁ m₂) :
    gradeGradL m₁ m₂ c₃A c₃B c₄A c₄B c cA cB x =
      let gF := gradeGradF m₁ m₂ c₃A c₃B c₄A c₄B c x
      toGradeState (fun u ↦ gradeStateA gF u - cA) (fun u ↦ gradeStateB gF u - cB) := by rfl

private noncomputable def coeffFDeriv {m₁ m₂ : ℕ}
    (dQ : GradeIdx m₁ m₂ → BiLaurentReal) (k l : ℤ) :
    StrongDual ℝ (GradeState m₁ m₂) :=
  ∑ idx : GradeIdx m₁ m₂, coeff2D (dQ idx) k l • EuclideanSpace.proj (𝕜 := ℝ) idx

private theorem coeffFDeriv_apply {m₁ m₂ : ℕ}
    (dQ : GradeIdx m₁ m₂ → BiLaurentReal) (k l : ℤ) (h : GradeState m₁ m₂) :
    coeffFDeriv dQ k l h = ∑ idx : GradeIdx m₁ m₂, coeff2D (dQ idx) k l * h idx := by
  simp [coeffFDeriv, sum_apply, smul_apply, smul_eq_mul]

private structure PolyJet {m₁ m₂ : ℕ} (M₁ M₂ : ℤ)
    (P : GradeState m₁ m₂ → BiLaurentReal) (dP : GradeIdx m₁ m₂ → BiLaurentReal)
    (x : GradeState m₁ m₂) : Prop where
  supp_P : ∀ y i j, coeff2D (P y) i j ≠ 0 → |i| ≤ M₁ ∧ |j| ≤ M₂
  supp_dP : ∀ idx i j, coeff2D (dP idx) i j ≠ 0 → |i| ≤ M₁ ∧ |j| ≤ M₂
  fderiv : ∀ k l : ℤ, HasFDerivAt (fun y ↦ coeff2D (P y) k l) (coeffFDeriv dP k l) x

private theorem polyJet_mul {m₁ m₂ : ℕ} {M₁ M₂ N₁ N₂ : ℤ}
    {P Q : GradeState m₁ m₂ → BiLaurentReal} {dP dQ : GradeIdx m₁ m₂ → BiLaurentReal}
    {x : GradeState m₁ m₂}
    (hP : PolyJet M₁ M₂ P dP x) (hQ : PolyJet N₁ N₂ Q dQ x) :
    PolyJet (M₁ + N₁) (M₂ + N₂) (fun y ↦ P y * Q y)
      (fun idx ↦ P x * dQ idx + dP idx * Q x) x := by
  let S₁ := Finset.Icc (-M₁) M₁
  let S₂ := Finset.Icc (-M₂) M₂
  have hS_P : ∀ y i j, coeff2D (P y) i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂ := fun y i j hne ↦ by
    have hb := hP.supp_P y i j hne
    exact ⟨Finset.mem_Icc.mpr (abs_le.mp hb.1), Finset.mem_Icc.mpr (abs_le.mp hb.2)⟩
  have hS_dP : ∀ idx i j, coeff2D (dP idx) i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂ := fun idx i j hne ↦ by
    have hb := hP.supp_dP idx i j hne
    exact ⟨Finset.mem_Icc.mpr (abs_le.mp hb.1), Finset.mem_Icc.mpr (abs_le.mp hb.2)⟩
  have hsupp_prod : ∀ {A B : BiLaurentReal},
      (∀ i j, coeff2D A i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂) →
      (∀ i j, coeff2D B i j ≠ 0 → |i| ≤ N₁ ∧ |j| ≤ N₂) →
      ∀ k l, coeff2D (A * B) k l ≠ 0 → |k| ≤ M₁ + N₁ ∧ |l| ≤ M₂ + N₂ :=
    fun {A B} hA hB k l hne ↦ by
      by_contra hbad
      apply hne
      rw [coeff2D_mul_of_support hA k l]
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      by_cases hA0 : coeff2D A i j = 0
      · simp [hA0]
      · by_cases hB0 : coeff2D B (k - i) (l - j) = 0
        · simp [hB0]
        · have hbA := Finset.mem_Icc.mp hi
          have hbA2 := Finset.mem_Icc.mp hj
          have hbB := hB (k - i) (l - j) hB0
          have hk1 := abs_le.mp hbB.1
          have hk2 := abs_le.mp hbB.2
          exfalso; apply hbad
          exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y k l hne; exact hsupp_prod (hS_P y) (hQ.supp_P y) k l hne
  · intro idx k l hne
    have hsum_ne : coeff2D (P x * dQ idx) k l ≠ 0 ∨ coeff2D (dP idx * Q x) k l ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hne
      simp [coeff2D_add, h0.1, h0.2]
    rcases hsum_ne with h1 | h2
    · exact hsupp_prod (hS_P x) (hQ.supp_dP idx) k l h1
    · exact hsupp_prod (hS_dP idx) (hQ.supp_P x) k l h2
  · intro k l
    have hfun : (fun y ↦ coeff2D (P y * Q y) k l) =
        fun y ↦ ∑ i ∈ S₁, ∑ j ∈ S₂, coeff2D (P y) i j * coeff2D (Q y) (k - i) (l - j) := by
      funext y; exact coeff2D_mul_of_support (hS_P y) k l
    rw [hfun]
    have hterm : ∀ i ∈ S₁, ∀ j ∈ S₂,
        HasFDerivAt (fun y ↦ coeff2D (P y) i j * coeff2D (Q y) (k - i) (l - j))
          (coeff2D (P x) i j • coeffFDeriv dQ (k - i) (l - j) +
           coeff2D (Q x) (k - i) (l - j) • coeffFDeriv dP i j) x := fun i _ j _ ↦
      (hP.fderiv i j).mul (hQ.fderiv (k - i) (l - j))
    have hsum1 : ∀ i ∈ S₁,
        HasFDerivAt (fun y ↦ ∑ j ∈ S₂, coeff2D (P y) i j * coeff2D (Q y) (k - i) (l - j))
          (∑ j ∈ S₂, (coeff2D (P x) i j • coeffFDeriv dQ (k - i) (l - j) +
            coeff2D (Q x) (k - i) (l - j) • coeffFDeriv dP i j)) x := fun i hi ↦ by
      convert HasFDerivAt.sum fun j hj ↦ hterm i hi j hj using 1
      funext y; simp
    have hsum : HasFDerivAt
        (fun y ↦ ∑ i ∈ S₁, ∑ j ∈ S₂, coeff2D (P y) i j * coeff2D (Q y) (k - i) (l - j))
        (∑ i ∈ S₁, ∑ j ∈ S₂,
          (coeff2D (P x) i j • coeffFDeriv dQ (k - i) (l - j) +
           coeff2D (Q x) (k - i) (l - j) • coeffFDeriv dP i j)) x := by
      convert HasFDerivAt.sum hsum1 using 1
      funext y; simp
    convert hsum using 1
    ext h
    simp only [coeffFDeriv_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, coeff2D_add]
    simp_rw [coeff2D_mul_of_support (hS_P x) k l, coeff2D_mul_of_support (hS_dP _) k l]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring

private theorem polyJet_const {m₁ m₂ : ℕ} (P : GradeState m₁ m₂ → BiLaurentReal)
    (dP : GradeIdx m₁ m₂ → BiLaurentReal) (x : GradeState m₁ m₂)
    (M₁ M₂ : ℤ)
    (hS_P : ∀ y i j, coeff2D (P y) i j ≠ 0 → |i| ≤ M₁ ∧ |j| ≤ M₂)
    (hS_dP : ∀ idx i j, coeff2D (dP idx) i j ≠ 0 → |i| ≤ M₁ ∧ |j| ≤ M₂)
    (hlin : ∀ y k l, coeff2D (P y) k l = coeffFDeriv dP k l y) :
    PolyJet M₁ M₂ P dP x :=
  ⟨hS_P, hS_dP, fun k l ↦ by
    have heq : (fun y ↦ coeff2D (P y) k l) = fun y ↦ coeffFDeriv dP k l y := funext fun y ↦
      hlin y k l
    rw [heq]
    exact (coeffFDeriv dP k l).hasFDerivAt⟩

private theorem polyJet_fA {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    PolyJet (m₁ : ℤ) (m₂ : ℤ)
      (fun y ↦ charPoly m₁ m₂ (gradeStateA y))
      (Sum.elim (fun u ↦ LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ)) (fun _ ↦ 0)) x := by
  refine polyJet_const _ _ x (m₁ : ℤ) (m₂ : ℤ) ?_ ?_ ?_
  · intro y i j hne
    rw [coeff2D_charPoly] at hne
    split_ifs at hne with h
    · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact absurd rfl hne
  · rintro (u | u) i j hne
    · simp only [Sum.elim_inl, coeff2D_monomial] at hne
      split_ifs at hne with h
      · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
      · exact absurd rfl hne
    · simp at hne
  · intro y k l
    rw [coeffFDeriv_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, coeff2D_zero, zero_mul, Finset.sum_const_zero,
      add_zero, coeff2D_monomial, coeff2D_charPoly]
    split_ifs with h
    · let u₀ : Fin (m₁ + 1) × Fin (m₂ + 1) := (⟨k.toNat, by omega⟩, ⟨l.toNat, by omega⟩)
      have hu1 : (u₀.1 : ℤ) = k := by simp [u₀]; omega
      have hu2 : (u₀.2 : ℤ) = l := by simp [u₀]; omega
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu1, hu2]; rfl
      · intro u _ hu
        have hneq : ¬((u.2 : ℤ) = l ∧ (u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦
          hu (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        simp [hneq]
      · intro hm; exact absurd (Finset.mem_univ u₀) hm
    · symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : ¬((u.2 : ℤ) = l ∧ (u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦ absurd (by omega) h
      simp [hneq]

private theorem polyJet_fAb {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    PolyJet (m₁ : ℤ) (m₂ : ℤ)
      (fun y ↦ charPolyInv m₁ m₂ (gradeStateA y))
      (Sum.elim (fun u ↦ LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)))
        (fun _ ↦ 0)) x := by
  refine polyJet_const _ _ x (m₁ : ℤ) (m₂ : ℤ) ?_ ?_ ?_
  · intro y i j hne
    rw [coeff2D_charPolyInv, coeff2D_charPoly] at hne
    split_ifs at hne with h
    · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact absurd rfl hne
  · rintro (u | u) i j hne
    · simp only [Sum.elim_inl, coeff2D_monomial] at hne
      split_ifs at hne with h
      · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
      · exact absurd rfl hne
    · simp at hne
  · intro y k l
    rw [coeffFDeriv_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, coeff2D_zero, zero_mul, Finset.sum_const_zero,
      add_zero, coeff2D_monomial, coeff2D_charPolyInv, coeff2D_charPoly]
    split_ifs with h
    · let u₀ : Fin (m₁ + 1) × Fin (m₂ + 1) := (⟨(-k).toNat, by omega⟩, ⟨(-l).toNat, by omega⟩)
      have hu1 : -(u₀.1 : ℤ) = k := by simp [u₀]; omega
      have hu2 : -(u₀.2 : ℤ) = l := by simp [u₀]; omega
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu1, hu2]; rfl
      · intro u _ hu
        have hneq : ¬(-(u.2 : ℤ) = l ∧ -(u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦
          hu (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        simp [hneq]
      · intro hm; exact absurd (Finset.mem_univ u₀) hm
    · symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : ¬(-(u.2 : ℤ) = l ∧ -(u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦ absurd (by omega) h
      simp [hneq]

private theorem polyJet_fB {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    PolyJet (m₁ : ℤ) (m₂ : ℤ)
      (fun y ↦ charPoly m₁ m₂ (gradeStateB y))
      (Sum.elim (fun _ ↦ 0) (fun u ↦ LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ))) x := by
  refine polyJet_const _ _ x (m₁ : ℤ) (m₂ : ℤ) ?_ ?_ ?_
  · intro y i j hne
    rw [coeff2D_charPoly] at hne
    split_ifs at hne with h
    · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact absurd rfl hne
  · rintro (u | u) i j hne
    · simp at hne
    · simp only [Sum.elim_inr, coeff2D_monomial] at hne
      split_ifs at hne with h
      · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
      · exact absurd rfl hne
  · intro y k l
    rw [coeffFDeriv_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, coeff2D_zero, zero_mul, Finset.sum_const_zero,
      zero_add, coeff2D_monomial, coeff2D_charPoly]
    split_ifs with h
    · let u₀ : Fin (m₁ + 1) × Fin (m₂ + 1) := (⟨k.toNat, by omega⟩, ⟨l.toNat, by omega⟩)
      have hu1 : (u₀.1 : ℤ) = k := by simp [u₀]; omega
      have hu2 : (u₀.2 : ℤ) = l := by simp [u₀]; omega
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu1, hu2]; rfl
      · intro u _ hu
        have hneq : ¬((u.2 : ℤ) = l ∧ (u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦
          hu (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        simp [hneq]
      · intro hm; exact absurd (Finset.mem_univ u₀) hm
    · symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : ¬((u.2 : ℤ) = l ∧ (u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦ absurd (by omega) h
      simp [hneq]

private theorem polyJet_fBb {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    PolyJet (m₁ : ℤ) (m₂ : ℤ)
      (fun y ↦ charPolyInv m₁ m₂ (gradeStateB y))
      (Sum.elim (fun _ ↦ 0)
        (fun u ↦ LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)))) x := by
  refine polyJet_const _ _ x (m₁ : ℤ) (m₂ : ℤ) ?_ ?_ ?_
  · intro y i j hne
    rw [coeff2D_charPolyInv, coeff2D_charPoly] at hne
    split_ifs at hne with h
    · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact absurd rfl hne
  · rintro (u | u) i j hne
    · simp at hne
    · simp only [Sum.elim_inr, coeff2D_monomial] at hne
      split_ifs at hne with h
      · exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
      · exact absurd rfl hne
  · intro y k l
    rw [coeffFDeriv_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, coeff2D_zero, zero_mul, Finset.sum_const_zero,
      zero_add, coeff2D_monomial, coeff2D_charPolyInv, coeff2D_charPoly]
    split_ifs with h
    · let u₀ : Fin (m₁ + 1) × Fin (m₂ + 1) := (⟨(-k).toNat, by omega⟩, ⟨(-l).toNat, by omega⟩)
      have hu1 : -(u₀.1 : ℤ) = k := by simp [u₀]; omega
      have hu2 : -(u₀.2 : ℤ) = l := by simp [u₀]; omega
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu1, hu2]; rfl
      · intro u _ hu
        have hneq : ¬(-(u.2 : ℤ) = l ∧ -(u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦
          hu (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        simp [hneq]
      · intro hm; exact absurd (Finset.mem_univ u₀) hm
    · symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : ¬(-(u.2 : ℤ) = l ∧ -(u.1 : ℤ) = k) := fun ⟨h2, h1⟩ ↦ absurd (by omega) h
      simp [hneq]

private theorem coeff2D_symm_pair {R f : BiLaurentReal}
    (hR : biLaurentRealInv R = R) (a b : ℤ) :
    coeff2D (R * (LaurentPolynomial.monomial ℝ a b * biLaurentRealInv f +
      f * LaurentPolynomial.monomial ℝ (-a) (-b))) 0 0 =
      2 * coeff2D (R * f) a b := by
  have h1 : coeff2D (R * (f * LaurentPolynomial.monomial ℝ (-a) (-b))) 0 0 =
      coeff2D (R * f) a b := by
    rw [← mul_assoc, mul_comm (R * f) (LaurentPolynomial.monomial ℝ (-a) (-b))]
    induction (R * f) using LaurentPolynomial.bivariate_induction_on with
    | add p q hp hq => simp [mul_add, hp, hq]
    | C_C_mul_monomial i j t =>
      rw [mul_left_comm, LaurentPolynomial.monomial_mul_monomial, coeff2D_C_C_mul_monomial,
        coeff2D_C_C_mul_monomial]
      have hiff : (-b + j = 0 ∧ -a + i = 0) ↔ (j = b ∧ i = a) := by omega
      by_cases h0 : -b + j = 0 ∧ -a + i = 0
      · simp [hiff.mp h0]
      · simp [h0, mt hiff.mpr h0]
  have h2 : coeff2D (R * (LaurentPolynomial.monomial ℝ a b * biLaurentRealInv f)) 0 0 =
      coeff2D (R * f) a b := by
    have hinv := coeff2D_biLaurentRealInv
      (R * (LaurentPolynomial.monomial ℝ a b * biLaurentRealInv f)) 0 0
    simp only [neg_zero, map_mul, hR, biLaurentRealInv_monomial, biLaurentRealInv_invol] at hinv
    rw [← hinv, mul_comm (LaurentPolynomial.monomial ℝ (-a) (-b)) f]
    exact h1
  rw [mul_add, coeff2D_add, h1, h2]
  ring

private theorem coeff2D_mul_dM {m₁ m₂ : ℕ} (p : ProbVec m₁ m₂) (R : BiLaurentReal)
    (hR : biLaurentRealInv R = R) (u : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    coeff2D (R * (charPoly m₁ m₂ p *
        LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
      LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * charPolyInv m₁ m₂ p)) 0 0 =
      2 * coeff2D (R * charPoly m₁ m₂ p) (u.1 : ℤ) (u.2 : ℤ) := by
  have h := coeff2D_symm_pair (R := R) (f := charPoly m₁ m₂ p) hR (u.1 : ℤ) (u.2 : ℤ)
  rw [biLaurentRealInv_charPoly, add_comm] at h
  exact h

private theorem polyJet_MA {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    let fA := charPoly m₁ m₂ (gradeStateA x)
    let fAb := charPolyInv m₁ m₂ (gradeStateA x)
    PolyJet (2 * (m₁ : ℤ)) (2 * (m₂ : ℤ))
      (fun y ↦ charPoly m₁ m₂ (gradeStateA y) * charPolyInv m₁ m₂ (gradeStateA y))
      (Sum.elim
        (fun u ↦ fA * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fAb)
        (fun _ ↦ 0)) x := by
  have h := polyJet_mul (polyJet_fA x) (polyJet_fAb x)
  have hderiv :
      (fun idx : GradeIdx m₁ m₂ ↦
        charPoly m₁ m₂ (gradeStateA x) *
          Sum.elim (fun u ↦ LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)))
            (fun _ ↦ 0) idx +
        Sum.elim (fun u ↦ LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ)) (fun _ ↦ 0) idx *
          charPolyInv m₁ m₂ (gradeStateA x)) =
      Sum.elim
        (fun u ↦ charPoly m₁ m₂ (gradeStateA x) *
            LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) *
            charPolyInv m₁ m₂ (gradeStateA x))
        (fun _ ↦ 0) := by
    funext idx; rcases idx with u | u <;> simp
  rw [show (m₁ : ℤ) + (m₁ : ℤ) = 2 * (m₁ : ℤ) by ring,
    show (m₂ : ℤ) + (m₂ : ℤ) = 2 * (m₂ : ℤ) by ring, hderiv] at h
  exact h

private theorem polyJet_MB {m₁ m₂ : ℕ} (x : GradeState m₁ m₂) :
    let fB := charPoly m₁ m₂ (gradeStateB x)
    let fBb := charPolyInv m₁ m₂ (gradeStateB x)
    PolyJet (2 * (m₁ : ℤ)) (2 * (m₂ : ℤ))
      (fun y ↦ charPoly m₁ m₂ (gradeStateB y) * charPolyInv m₁ m₂ (gradeStateB y))
      (Sum.elim
        (fun _ ↦ 0)
        (fun u ↦ fB * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fBb)) x := by
  have h := polyJet_mul (polyJet_fB x) (polyJet_fBb x)
  have hderiv :
      (fun idx : GradeIdx m₁ m₂ ↦
        charPoly m₁ m₂ (gradeStateB x) *
          Sum.elim (fun _ ↦ 0)
            (fun u ↦ LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ))) idx +
        Sum.elim (fun _ ↦ 0) (fun u ↦ LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ)) idx *
          charPolyInv m₁ m₂ (gradeStateB x)) =
      Sum.elim
        (fun _ ↦ 0)
        (fun u ↦ charPoly m₁ m₂ (gradeStateB x) *
            LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) *
            charPolyInv m₁ m₂ (gradeStateB x)) := by
    funext idx; rcases idx with u | u <;> simp
  rw [show (m₁ : ℤ) + (m₁ : ℤ) = 2 * (m₁ : ℤ) by ring,
    show (m₂ : ℤ) + (m₂ : ℤ) = 2 * (m₂ : ℤ) by ring, hderiv] at h
  exact h

private theorem polyJet_sq {m₁ m₂ : ℕ} {M₁ M₂ : ℤ}
    {P : GradeState m₁ m₂ → BiLaurentReal} {dP : GradeIdx m₁ m₂ → BiLaurentReal}
    {x : GradeState m₁ m₂} (hP : PolyJet M₁ M₂ P dP x) :
    PolyJet (2 * M₁) (2 * M₂) (fun y ↦ P y ^ 2)
      (fun idx ↦ (2 : BiLaurentReal) * P x * dP idx) x := by
  have h := polyJet_mul hP hP
  have hsq : (fun y ↦ P y * P y) = fun y ↦ P y ^ 2 := funext fun y ↦ (sq (P y)).symm
  have hd : (fun idx ↦ P x * dP idx + dP idx * P x) =
      fun idx ↦ (2 : BiLaurentReal) * P x * dP idx := funext fun idx ↦ by ring
  rw [show M₁ + M₁ = 2 * M₁ by ring, show M₂ + M₂ = 2 * M₂ by ring, hsq, hd] at h
  exact h

private theorem polyJet_cube {m₁ m₂ : ℕ} {M₁ M₂ : ℤ}
    {P : GradeState m₁ m₂ → BiLaurentReal} {dP : GradeIdx m₁ m₂ → BiLaurentReal}
    {x : GradeState m₁ m₂} (hP : PolyJet M₁ M₂ P dP x) :
    PolyJet (3 * M₁) (3 * M₂) (fun y ↦ P y ^ 3)
      (fun idx ↦ (3 : BiLaurentReal) * P x ^ 2 * dP idx) x := by
  have h := polyJet_mul hP (polyJet_sq hP)
  have hpow : (fun y ↦ P y * P y ^ 2) = fun y ↦ P y ^ 3 := funext fun y ↦ by ring
  have hd : (fun idx ↦ P x * ((2 : BiLaurentReal) * P x * dP idx) + dP idx * P x ^ 2) =
      fun idx ↦ (3 : BiLaurentReal) * P x ^ 2 * dP idx := funext fun idx ↦ by ring
  rw [show M₁ + 2 * M₁ = 3 * M₁ by ring, show M₂ + 2 * M₂ = 3 * M₂ by ring, hpow, hd] at h
  exact h

private theorem polyJet_pow4 {m₁ m₂ : ℕ} {M₁ M₂ : ℤ}
    {P : GradeState m₁ m₂ → BiLaurentReal} {dP : GradeIdx m₁ m₂ → BiLaurentReal}
    {x : GradeState m₁ m₂} (hP : PolyJet M₁ M₂ P dP x) :
    PolyJet (4 * M₁) (4 * M₂) (fun y ↦ P y ^ 4)
      (fun idx ↦ (4 : BiLaurentReal) * P x ^ 3 * dP idx) x := by
  have h := polyJet_mul hP (polyJet_cube hP)
  have hpow : (fun y ↦ P y * P y ^ 3) = fun y ↦ P y ^ 4 := funext fun y ↦ by ring
  have hd : (fun idx ↦ P x * ((3 : BiLaurentReal) * P x ^ 2 * dP idx) + dP idx * P x ^ 3) =
      fun idx ↦ (4 : BiLaurentReal) * P x ^ 3 * dP idx := funext fun idx ↦ by ring
  rw [show M₁ + 3 * M₁ = 4 * M₁ by ring, show M₂ + 3 * M₂ = 4 * M₂ by ring, hpow, hd] at h
  exact h

private theorem nat_mul_biLaurent_coeff2D (k : ℕ) (q : BiLaurentReal) (a b : ℤ) :
    coeff2D ((k : BiLaurentReal) * q) a b = (k : ℝ) * coeff2D q a b := by
  have hC : (k : BiLaurentReal) = LaurentPolynomial.C (LaurentPolynomial.C (k : ℝ)) := by
    simp only [map_natCast]
  rw [hC, coeff2D_C_C_mul]

private theorem two_mul_coeff2D (q : BiLaurentReal) (a b : ℤ) :
    coeff2D (2 * q) a b = 2 * coeff2D q a b := by
  simpa using nat_mul_biLaurent_coeff2D 2 q a b

private theorem three_mul_coeff2D (q : BiLaurentReal) (a b : ℤ) :
    coeff2D (3 * q) a b = 3 * coeff2D q a b := by
  simpa using nat_mul_biLaurent_coeff2D 3 q a b

private theorem four_mul_coeff2D (q : BiLaurentReal) (a b : ℤ) :
    coeff2D (4 * q) a b = 4 * coeff2D q a b := by
  simpa using nat_mul_biLaurent_coeff2D 4 q a b

private theorem coeffFDeriv_eq_toDual {m₁ m₂ : ℕ} (g : GradeIdx m₁ m₂ → ℝ) :
    (∑ idx : GradeIdx m₁ m₂, g idx • EuclideanSpace.proj (𝕜 := ℝ) idx) =
      toDual ℝ (GradeState m₁ m₂) (WithLp.toLp 2 g) := by
  ext h
  simp only [sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Gradient of GRADE Objective (`eq. 72`, `SC_QLDPC_QuantumJournal.tex:1254-1263`)**:
`gradeGradF` is the exact `HasGradientAt` gradient of `gradeF` at every `x : GradeState m₁ m₂`. -/
theorem hasGradientAt_gradeF (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c : ℝ) (x : GradeState m₁ m₂) :
    HasGradientAt (gradeF m₁ m₂ c₃A c₃B c₄A c₄B c)
      (gradeGradF m₁ m₂ c₃A c₃B c₄A c₄B c x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let fA := charPoly m₁ m₂ (gradeStateA x)
  let fAb := charPolyInv m₁ m₂ (gradeStateA x)
  let fB := charPoly m₁ m₂ (gradeStateB x)
  let fBb := charPolyInv m₁ m₂ (gradeStateB x)
  let dMA : GradeIdx m₁ m₂ → BiLaurentReal :=
    Sum.elim (fun u ↦ fA * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
      LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fAb) (fun _ ↦ 0)
  let dMB : GradeIdx m₁ m₂ → BiLaurentReal :=
    Sum.elim (fun _ ↦ 0)
      (fun u ↦ fB * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
        LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fBb)
  have hMA := polyJet_MA x
  have hMB := polyJet_MB x
  have hA3 := (polyJet_cube hMA).fderiv 0 0
  have hB3 := (polyJet_cube hMB).fderiv 0 0
  have hA4 := (polyJet_pow4 hMA).fderiv 0 0
  have hB4 := (polyJet_pow4 hMB).fderiv 0 0
  have h22 := (polyJet_mul (polyJet_sq hMA) (polyJet_sq hMB)).fderiv 0 0
  have hF : HasFDerivAt (gradeF m₁ m₂ c₃A c₃B c₄A c₄B c)
      (c₃A • coeffFDeriv (fun idx ↦ (3 : BiLaurentReal) * (fA * fAb) ^ 2 * dMA idx) 0 0 +
       c₃B • coeffFDeriv (fun idx ↦ (3 : BiLaurentReal) * (fB * fBb) ^ 2 * dMB idx) 0 0 +
       c₄A • coeffFDeriv (fun idx ↦ (4 : BiLaurentReal) * (fA * fAb) ^ 3 * dMA idx) 0 0 +
       c₄B • coeffFDeriv (fun idx ↦ (4 : BiLaurentReal) * (fB * fBb) ^ 3 * dMB idx) 0 0 +
       c • coeffFDeriv (fun idx ↦ (fA * fAb) ^ 2 * ((2 : BiLaurentReal) * (fB * fBb) * dMB idx) +
         ((2 : BiLaurentReal) * (fA * fAb) * dMA idx) * (fB * fBb) ^ 2) 0 0) x := by
    have hfun : gradeF m₁ m₂ c₃A c₃B c₄A c₄B c = fun y ↦
        c₃A * coeff2D ((charPoly m₁ m₂ (gradeStateA y) *
          charPolyInv m₁ m₂ (gradeStateA y)) ^ 3) 0 0 +
        c₃B * coeff2D ((charPoly m₁ m₂ (gradeStateB y) *
          charPolyInv m₁ m₂ (gradeStateB y)) ^ 3) 0 0 +
        c₄A * coeff2D ((charPoly m₁ m₂ (gradeStateA y) *
          charPolyInv m₁ m₂ (gradeStateA y)) ^ 4) 0 0 +
        c₄B * coeff2D ((charPoly m₁ m₂ (gradeStateB y) *
          charPolyInv m₁ m₂ (gradeStateB y)) ^ 4) 0 0 +
        c * coeff2D ((charPoly m₁ m₂ (gradeStateA y) * charPolyInv m₁ m₂ (gradeStateA y)) ^ 2 *
          (charPoly m₁ m₂ (gradeStateB y) * charPolyInv m₁ m₂ (gradeStateB y)) ^ 2) 0 0 := rfl
    rw [hfun]
    exact ((((hA3.const_mul c₃A).add (hB3.const_mul c₃B)).add (hA4.const_mul c₄A)).add
      (hB4.const_mul c₄B)).add (h22.const_mul c)
  convert hF using 1
  rw [gradeGradF_def, toGradeState_def]
  rw [← coeffFDeriv_eq_toDual]
  ext h
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, coeffFDeriv_apply,
    EuclideanSpace.coe_proj, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hinvA : biLaurentRealInv (fA * fAb) = fA * fAb := by
    simp only [fA, fAb, map_mul, biLaurentRealInv_charPoly,
      biLaurentRealInv_charPolyInv, mul_comm]
  have hinvB : biLaurentRealInv (fB * fBb) = fB * fBb := by
    simp only [fB, fBb, map_mul, biLaurentRealInv_charPoly,
      biLaurentRealInv_charPolyInv, mul_comm]
  have hinvA2 : biLaurentRealInv ((fA * fAb) ^ 2) = (fA * fAb) ^ 2 := by rw [map_pow, hinvA]
  have hinvA3 : biLaurentRealInv ((fA * fAb) ^ 3) = (fA * fAb) ^ 3 := by rw [map_pow, hinvA]
  have hinvB2 : biLaurentRealInv ((fB * fBb) ^ 2) = (fB * fBb) ^ 2 := by rw [map_pow, hinvB]
  have hinvB3 : biLaurentRealInv ((fB * fBb) ^ 3) = (fB * fBb) ^ 3 := by rw [map_pow, hinvB]
  have hinvAB : biLaurentRealInv ((fA * fAb) * (fB * fBb) ^ 2) = (fA * fAb) * (fB * fBb) ^ 2 := by
    rw [map_mul, hinvA, hinvB2]
  have hinvBA : biLaurentRealInv ((fA * fAb) ^ 2 * (fB * fBb)) = (fA * fAb) ^ 2 * (fB * fBb) := by
    rw [map_mul, hinvA2, hinvB]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with u | u
  · have hdMA_rw : dMA (Sum.inl u) =
        fA * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fAb := rfl
    have h3' : coeff2D ((3 : BiLaurentReal) * (fA * fAb) ^ 2 * dMA (Sum.inl u)) 0 0 =
        6 * coeff2D ((fA * fAb) ^ 2 * fA) (u.1 : ℤ) (u.2 : ℤ) := by
      have := coeff2D_mul_dM (gradeStateA x) ((fA * fAb) ^ 2) hinvA2 u
      rw [mul_assoc, three_mul_coeff2D, hdMA_rw, this]; ring
    have h4' : coeff2D ((4 : BiLaurentReal) * (fA * fAb) ^ 3 * dMA (Sum.inl u)) 0 0 =
        8 * coeff2D ((fA * fAb) ^ 3 * fA) (u.1 : ℤ) (u.2 : ℤ) := by
      have := coeff2D_mul_dM (gradeStateA x) ((fA * fAb) ^ 3) hinvA3 u
      rw [mul_assoc, four_mul_coeff2D, hdMA_rw, this]; ring
    have h12 : coeff2D ((fA * fAb) ^ 2 * ((2 : BiLaurentReal) * (fB * fBb) * dMB (Sum.inl u)) +
        ((2 : BiLaurentReal) * (fA * fAb) * dMA (Sum.inl u)) * (fB * fBb) ^ 2) 0 0 =
        4 * coeff2D ((fA * fAb) * fA * (fB * fBb) ^ 2) (u.1 : ℤ) (u.2 : ℤ) := by
      have hdMB0 : dMB (Sum.inl u) = 0 := rfl
      rw [hdMB0, mul_zero, mul_zero, zero_add]
      rw [show ((2 : BiLaurentReal) * (fA * fAb) * dMA (Sum.inl u)) * (fB * fBb) ^ 2 =
          (2 : BiLaurentReal) * (((fA * fAb) * (fB * fBb) ^ 2) * dMA (Sum.inl u)) by ring]
      rw [two_mul_coeff2D, hdMA_rw]
      have hc := coeff2D_mul_dM (gradeStateA x) ((fA * fAb) * (fB * fBb) ^ 2) hinvAB u
      rw [show (fA * fAb) * (fB * fBb) ^ 2 * fA = (fA * fAb) * fA * (fB * fBb) ^ 2 by ring] at hc
      linarith
    have hdMB_rw : dMB (Sum.inl u) = 0 := rfl
    rw [h3', h4', h12]
    simp only [Sum.elim_inl, hdMB_rw, mul_zero, coeff2D_zero]
    ring
  · have hdMB_rw : dMB (Sum.inr u) =
        fB * LaurentPolynomial.monomial ℝ (-(u.1 : ℤ)) (-(u.2 : ℤ)) +
          LaurentPolynomial.monomial ℝ (u.1 : ℤ) (u.2 : ℤ) * fBb := rfl
    have h3' : coeff2D ((3 : BiLaurentReal) * (fB * fBb) ^ 2 * dMB (Sum.inr u)) 0 0 =
        6 * coeff2D ((fB * fBb) ^ 2 * fB) (u.1 : ℤ) (u.2 : ℤ) := by
      have := coeff2D_mul_dM (gradeStateB x) ((fB * fBb) ^ 2) hinvB2 u
      rw [mul_assoc, three_mul_coeff2D, hdMB_rw, this]; ring
    have h4' : coeff2D ((4 : BiLaurentReal) * (fB * fBb) ^ 3 * dMB (Sum.inr u)) 0 0 =
        8 * coeff2D ((fB * fBb) ^ 3 * fB) (u.1 : ℤ) (u.2 : ℤ) := by
      have := coeff2D_mul_dM (gradeStateB x) ((fB * fBb) ^ 3) hinvB3 u
      rw [mul_assoc, four_mul_coeff2D, hdMB_rw, this]; ring
    have h12 : coeff2D ((fA * fAb) ^ 2 * ((2 : BiLaurentReal) * (fB * fBb) * dMB (Sum.inr u)) +
        ((2 : BiLaurentReal) * (fA * fAb) * dMA (Sum.inr u)) * (fB * fBb) ^ 2) 0 0 =
        4 * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) * fB) (u.1 : ℤ) (u.2 : ℤ) := by
      have hdMA0 : dMA (Sum.inr u) = 0 := rfl
      rw [hdMA0, mul_zero, zero_mul, add_zero]
      rw [show (fA * fAb) ^ 2 * ((2 : BiLaurentReal) * (fB * fBb) * dMB (Sum.inr u)) =
          (2 : BiLaurentReal) * (((fA * fAb) ^ 2 * (fB * fBb)) * dMB (Sum.inr u)) by ring]
      rw [two_mul_coeff2D, hdMB_rw]
      have hc := coeff2D_mul_dM (gradeStateB x) ((fA * fAb) ^ 2 * (fB * fBb)) hinvBA u
      linarith
    have hdMA_rw : dMA (Sum.inr u) = 0 := rfl
    rw [h3', h4', h12]
    simp only [Sum.elim_inr, hdMA_rw, mul_zero, coeff2D_zero]
    ring

/-- **Gradient of GRADE Lagrangian (`eq. 71`, `SC_QLDPC_QuantumJournal.tex:1247`)**: `gradeGradL`
is the exact `HasGradientAt` gradient of `gradeL` at every `x : GradeState m₁ m₂`. -/
theorem hasGradientAt_gradeL (m₁ m₂ : ℕ) (c₃A c₃B c₄A c₄B c cA cB : ℝ) (x : GradeState m₁ m₂) :
    HasGradientAt (gradeL m₁ m₂ c₃A c₃B c₄A c₄B c cA cB)
      (gradeGradL m₁ m₂ c₃A c₃B c₄A c₄B c cA cB x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hF := (hasGradientAt_gradeF m₁ m₂ c₃A c₃B c₄A c₄B c x).hasFDerivAt
  let lA : StrongDual ℝ (GradeState m₁ m₂) :=
    ∑ u : Fin (m₁ + 1) × Fin (m₂ + 1), EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl u)
  let lB : StrongDual ℝ (GradeState m₁ m₂) :=
    ∑ u : Fin (m₁ + 1) × Fin (m₂ + 1), EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr u)
  have hlA : HasFDerivAt (fun y ↦ cA * (1 - ∑ u, gradeStateA y u)) (-cA • lA) x := by
    have hsum : HasFDerivAt (fun y ↦ ∑ u, gradeStateA y u) lA x := by
      have : (fun y ↦ ∑ u, gradeStateA y u) = fun y ↦ lA y := by
        funext y; simp [lA, sum_apply, gradeStateA_apply]
      rw [this]; exact lA.hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hsum).const_mul cA
    convert h1 using 1
    ext h; simp [lA, sum_apply]
  have hlB : HasFDerivAt (fun y ↦ cB * (1 - ∑ u, gradeStateB y u)) (-cB • lB) x := by
    have hsum : HasFDerivAt (fun y ↦ ∑ u, gradeStateB y u) lB x := by
      have : (fun y ↦ ∑ u, gradeStateB y u) = fun y ↦ lB y := by
        funext y; simp [lB, sum_apply, gradeStateB_apply]
      rw [this]; exact lB.hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hsum).const_mul cB
    convert h1 using 1
    ext h; simp [lB, sum_apply]
  have hL : HasFDerivAt (gradeL m₁ m₂ c₃A c₃B c₄A c₄B c cA cB)
      (toDual ℝ (GradeState m₁ m₂) (gradeGradF m₁ m₂ c₃A c₃B c₄A c₄B c x) +
        (-cA • lA) + (-cB • lB)) x :=
    (hF.add hlA).add hlB
  convert hL using 1
  ext h
  simp only [gradeGradL_def, toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_sum_type, toGradeState_apply_inl, toGradeState_apply_inr,
    gradeStateA_apply, gradeStateB_apply, add_apply, smul_apply, smul_eq_mul, lA, lB, sum_apply,
    EuclideanSpace.coe_proj]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

end GradeGradient

/-! ### Section 3: Algorithm 1 (GRADE Update) and Algorithm 2 (AO Termination) -/

section Algorithms

/-- Arithmetic mean of entries in a gradient or probability vector over `{0..m₁} × {0..m₂}`. -/
noncomputable def probVecMean {m₁ m₂ : ℕ} (g : ProbVec m₁ m₂) : ℝ :=
  (∑ u, g u) / (((m₁ + 1) * (m₂ + 1) : ℕ) : ℝ)

theorem probVecMean_def {m₁ m₂ : ℕ} (g : ProbVec m₁ m₂) :
    probVecMean g = (∑ u, g u) / (((m₁ + 1) * (m₂ + 1) : ℕ) : ℝ) := by rfl

/-- Single projected gradient step from `Algorithm 1` (`SC_QLDPC_QuantumJournal.tex:1310-1311`):
`p' = p - α (g - mean g)` (note `SC_QLDPC_QuantumJournal.tex:1265` writes `+ α` whereas
Algorithm 1 (`:1310`) writes `- α g^A / ‖g^A‖`; setting `α` to `α / ‖g^A‖` or `-α` covers
both). -/
noncomputable def gradeUpdateStep {m₁ m₂ : ℕ} (α : ℝ) (p g : ProbVec m₁ m₂) : ProbVec m₁ m₂ :=
  fun u ↦ p u - α * (g u - probVecMean g)

theorem gradeUpdateStep_def {m₁ m₂ : ℕ} (α : ℝ) (p g : ProbVec m₁ m₂) :
    gradeUpdateStep α p g = fun u ↦ p u - α * (g u - probVecMean g) := by rfl

@[simp]
theorem gradeUpdateStep_apply {m₁ m₂ : ℕ} (α : ℝ) (p g : ProbVec m₁ m₂)
    (u : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    gradeUpdateStep α p g u = p u - α * (g u - probVecMean g) := by rfl

/-- Subtracting the mean ensures `gradeUpdateStep` preserves `∑ u, p u` for every `α : ℝ`. -/
theorem gradeUpdateStep_sum_eq {m₁ m₂ : ℕ} (α : ℝ) (p g : ProbVec m₁ m₂) :
    ∑ u, gradeUpdateStep α p g u = ∑ u, p u := by
  have hcard : (Fintype.card (Fin (m₁ + 1) × Fin (m₂ + 1)) : ℝ) =
      (((m₁ + 1) * (m₂ + 1) : ℕ) : ℝ) := by
    simp [Fintype.card_prod]
  have hne : (((m₁ + 1) * (m₂ + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.succ_pos m₁) (Nat.succ_pos m₂)).ne'
  have hmean : ∑ u : Fin (m₁ + 1) × Fin (m₂ + 1), (g u - probVecMean g) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      probVecMean_def]
    field_simp
    ring
  simp only [gradeUpdateStep_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean, mul_zero,
    sub_zero]

/-- Empirical bin counts of a partitioning assignment
`P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)` for tracking the distance vector `d` in
Algorithm 2 (`SC_QLDPC_QuantumJournal.tex:1338, 1344`). -/
def edgeBinCounts {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) : Fin (m₁ + 1) × Fin (m₂ + 1) → ℕ :=
  fun x ↦ (Finset.univ.filter fun e ↦ P e = x).card

theorem edgeBinCounts_def {r n m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) (x : Fin (m₁ + 1) × Fin (m₂ + 1)) :
    edgeBinCounts P x = (Finset.univ.filter fun e ↦ P e = x).card := by rfl

/-- `L₁` and `L_∞` distribution-distance constraint `‖d'‖₁ ≤ d₁ ∧ ‖d'‖_∞ ≤ d₂` from Algorithm 2
(`SC_QLDPC_QuantumJournal.tex:1345`). -/
def AODistanceConstraint {m₁ m₂ : ℕ} (d₁ d₂ : ℤ)
    (init cur : Fin (m₁ + 1) × Fin (m₂ + 1) → ℕ) : Prop :=
  (∑ x, |((init x : ℤ) - (cur x : ℤ))|) ≤ d₁ ∧ ∀ x, |((init x : ℤ) - (cur x : ℤ))| ≤ d₂

theorem aoDistanceConstraint_def {m₁ m₂ : ℕ} (d₁ d₂ : ℤ)
    (init cur : Fin (m₁ + 1) × Fin (m₂ + 1) → ℕ) :
    AODistanceConstraint d₁ d₂ init cur ↔
      (∑ x, |((init x : ℤ) - (cur x : ℤ))|) ≤ d₁ ∧
        ∀ x, |((init x : ℤ) - (cur x : ℤ))| ≤ d₂ := by rfl

private theorem aoDistanceConstraint_symm {m₁ m₂ : ℕ} {d₁ d₂ : ℤ}
    {init cur : Fin (m₁ + 1) × Fin (m₂ + 1) → ℕ}
    (h : AODistanceConstraint d₁ d₂ init cur) : AODistanceConstraint d₁ d₂ cur init := by
  simpa only [aoDistanceConstraint_def, abs_sub_comm] using h

/-- Corrected lexicographic AO acceptance relation (`SC_QLDPC_QuantumJournal.tex:1348` repaired
from `∨` to lexicographic order): `s₂` strictly improves on `s₁` iff `n₄ s₂ < n₄ s₁` or
(`n₄ s₂ = n₄ s₁` and `n s₂ < n s₁`). -/
def aoStepLex {S : Type*} (n₄ : S → ℕ) (n : S → ℝ) (s₂ s₁ : S) : Prop :=
  n₄ s₂ < n₄ s₁ ∨ (n₄ s₂ = n₄ s₁ ∧ n s₂ < n s₁)

theorem aoStepLex_def {S : Type*} (n₄ : S → ℕ) (n : S → ℝ) (s₂ s₁ : S) :
    aoStepLex n₄ n s₂ s₁ ↔ n₄ s₂ < n₄ s₁ ∨ (n₄ s₂ = n₄ s₁ ∧ n s₂ < n s₁) := by rfl

/-- **Finite-state AO termination (`Algorithm 2` repaired)**: over any `Finite` search space `S`
(such as all partitioning pairs `(PA, PB)` satisfying `AODistanceConstraint`), `aoStepLex n₄ n`
is well-founded and admits no infinite strictly improving sequence. -/
theorem ao_wellFounded_of_finite {S : Type*} [Finite S] (n₄ : S → ℕ) (n : S → ℝ) :
    WellFounded (aoStepLex n₄ n) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let below : S → Finset S := fun s ↦ Finset.univ.filter fun t ↦ aoStepLex n₄ n t s
  have hmono : ∀ {s₂ s₁ : S}, aoStepLex n₄ n s₂ s₁ → (below s₂).card < (below s₁).card := by
    intro s₂ s₁ h21
    have hsub : below s₂ ⊂ below s₁ := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ s₂, h21⟩, ?_⟩
        simp only [below, Finset.mem_filter, aoStepLex_def, lt_irrefl, or_self, and_false,
          not_false_eq_true]
      · intro t ht
        have hts2 := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
        rw [aoStepLex_def] at hts2 h21 ⊢
        rcases hts2 with h1 | ⟨heq1, hl1⟩ <;> rcases h21 with h2 | ⟨heq2, hl2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (heq2 ▸ h1)
        · exact Or.inl (heq1 ▸ h2)
        · exact Or.inr ⟨heq1.trans heq2, lt_trans hl1 hl2⟩
    exact Finset.card_lt_card hsub
  exact Subrelation.wf (fun h ↦ hmono h) (measure (fun s ↦ (below s).card)).wf

/-- Corollary: no infinite strictly decreasing sequence exists under `aoStepLex` on a finite
search space `S`. -/
theorem ao_terminates {S : Type*} [Finite S] (n₄ : S → ℕ) (n : S → ℝ) :
    ¬∃ seq : ℕ → S, ∀ k : ℕ, aoStepLex n₄ n (seq (k + 1)) (seq k) := by
  rintro ⟨seq, hseq⟩
  have hno : ∀ s : S, ∀ k : ℕ, seq k = s → False := fun s ↦
    (ao_wellFounded_of_finite n₄ n).induction
      (C := fun s ↦ ∀ k : ℕ, seq k = s → False) s fun x ih k hk ↦
      ih (seq (k + 1)) (hk ▸ hseq k) (k + 1) rfl
  exact hno (seq 0) 0 rfl

/-- Specialization of `ao_terminates` to the actual 2D-SC HGP partitioning state space
`PA, PB` and cycle counts `(n₄, w * N₆ + N₈)`. -/
theorem ao_hgp_terminates {r₁ n₁ r₂ n₂ m₁ m₂ L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (w : ℝ) :
    let State := (BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1)) ×
      (BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1))
    let n₄ : State → ℕ := fun s ↦
      (n₂ + r₂) * countAltModZero C4A L₁ L₂ (partOfEdgeAssign s.1) +
      (n₁ + r₁) * countAltModZero C4B L₁ L₂ (partOfEdgeAssign s.2)
    let obj : State → ℝ := fun s ↦
      w * (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign s.1) (partOfEdgeAssign s.2) : ℝ) +
      (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
        (partOfEdgeAssign s.1) (partOfEdgeAssign s.2) : ℝ)
    ¬∃ seq : ℕ → State, ∀ k : ℕ, aoStepLex n₄ obj (seq (k + 1)) (seq k) := by
  intro State n₄ obj
  exact ao_terminates n₄ obj

private theorem altSumInt_eq_sum {r n g m : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (P : Matrix (Fin r) (Fin n) (Fin (m + 1))) :
    C.altSumInt P = ∑ k : Fin g,
      (((P (C.rows k) (C.cols k) : ℕ) : ℤ) -
        ((P (C.rows k) (C.cols (C.nextIdx k)) : ℕ) : ℤ)) := rfl

private theorem nextIdx_eq_mod {r n g : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (k : Fin g) :
    C.nextIdx k = ⟨(k.val + 1) % g, Nat.mod_lt _ (by have := C.hg; omega)⟩ := rfl

/-- Canonical `4`-cycle candidate on `1_{2×2}` visiting columns `0, 1` and rows `0, 1`. -/
def ex12aCand01 : CycleCandidate ex12aBase 2 where
  hg := le_rfl
  cols := ![0, 1]
  rows := ![0, 1]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

/-- Oscillating edge-partitioning sequence on `(ex12aBase, ex12aBase)` witnessing non-termination
of the literal `∨` acceptance condition from `SC_QLDPC_QuantumJournal.tex:1348`. -/
def aoOscState (k : ℕ) :
    (BaseEdge ex12aBase → Fin 2 × Fin 1) × (BaseEdge ex12aBase → Fin 2 × Fin 1) :=
  let pa0 : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun _ ↦ (0, 0)
  let pa1 : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun e ↦
    if e.1 = (1, 1) then (1, 0) else (0, 0)
  let pb : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun e ↦
    if e.1 = (1, 1) then (1, 0) else (0, 0)
  (if Even k then pa0 else pa1, pb)

theorem aoOscState_def (k : ℕ) :
    aoOscState k =
      (if Even k then (fun _ ↦ (0, 0)) else (fun e ↦ if e.1 = (1, 1) then (1, 0) else (0, 0)),
        fun e ↦ if e.1 = (1, 1) then (1, 0) else (0, 0)) := by rfl

private theorem countAltModZero_singleton {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (h : C.altSum2DMod L₁ L₂ P = (0, 0)) : countAltModZero {C} L₁ L₂ P = 1 := by
  rw [countAltModZero_def, Finset.filter_singleton]
  split_ifs
  exact Finset.card_singleton C

private theorem countAltModZero_singleton_ne {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (h : C.altSum2DMod L₁ L₂ P ≠ (0, 0)) : countAltModZero {C} L₁ L₂ P = 0 := by
  rw [countAltModZero_def, Finset.filter_singleton]
  split_ifs with heq
  · exact absurd heq h
  · exact Finset.card_empty

private theorem countAltModVal_singleton {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate B g) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ZMod L₁ × ZMod L₂)
    (h : C.altSum2DMod L₁ L₂ P = v) : countAltModVal {C} L₁ L₂ P v = 1 := by
  rw [countAltModVal_def, Finset.filter_singleton]
  split_ifs
  exact Finset.card_singleton C

private theorem countAltModVal_singleton_ne {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (C : CycleCandidate B g) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ZMod L₁ × ZMod L₂)
    (h : C.altSum2DMod L₁ L₂ P ≠ v) : countAltModVal {C} L₁ L₂ P v = 0 := by
  rw [countAltModVal_def, Finset.filter_singleton]
  split_ifs with heq
  · exact absurd heq h
  · exact Finset.card_empty

/-- **Counterexample to literal AO disjunction (`SC_QLDPC_QuantumJournal.tex:1348`)**: on
`1_{2×2}` with `(m₁, m₂) = (1, 0)`, `(L₁, L₂) = (10, 10)`, `C4A = C4B = {ex12aCand01}`, toggling
a single edge entry `(1, 1)` of `PA` between `0` and `1` (within `L₁` distance `≤ 2` and `L_∞`
distance `≤ 1`) satisfies `n'₄ < n₄ ∨ n' < n` at every step and never terminates. -/
theorem counterexample_ao_nontermination_literal_or :
    let C4 : Finset (CycleCandidate ex12aBase 2) := {ex12aCand01}
    let n₄ := fun s : (BaseEdge ex12aBase → Fin 2 × Fin 1) ×
        (BaseEdge ex12aBase → Fin 2 × Fin 1) ↦
      4 * countAltModZero C4 10 10 (partOfEdgeAssign s.1) +
      4 * countAltModZero C4 10 10 (partOfEdgeAssign s.2)
    let obj := fun s : (BaseEdge ex12aBase → Fin 2 × Fin 1) ×
        (BaseEdge ex12aBase → Fin 2 × Fin 1) ↦
      (lemma2N8Repaired C4 (∅ : Finset (CycleCandidate ex12aBase 3))
        (∅ : Finset (CycleCandidate ex12aBase 4)) C4
        (∅ : Finset (CycleCandidate ex12aBase 3))
        (∅ : Finset (CycleCandidate ex12aBase 4)) 10 10
        (partOfEdgeAssign s.1) (partOfEdgeAssign s.2) : ℝ)
    (∀ k : ℕ, AODistanceConstraint 2 1
        (edgeBinCounts (aoOscState k).1) (edgeBinCounts (aoOscState (k + 1)).1)) ∧
      (∀ k : ℕ, n₄ (aoOscState (k + 1)) < n₄ (aoOscState k) ∨
        obj (aoOscState (k + 1)) < obj (aoOscState k)) := by
  intro C4 n₄ obj
  let pa0 : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun _ ↦ (0, 0)
  let pa1 : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun e ↦
    if e.1 = (1, 1) then (1, 0) else (0, 0)
  let pb : BaseEdge ex12aBase → Fin 2 × Fin 1 := fun e ↦
    if e.1 = (1, 1) then (1, 0) else (0, 0)
  have hdist01 : AODistanceConstraint 2 1 (edgeBinCounts pa0) (edgeBinCounts pa1) := by
    rw [aoDistanceConstraint_def]
    have h0 : edgeBinCounts pa0 (0, 0) = 4 ∧ edgeBinCounts pa0 (1, 0) = 0 := by decide
    have h1 : edgeBinCounts pa1 (0, 0) = 3 ∧ edgeBinCounts pa1 (1, 0) = 1 := by decide
    have hu : (Finset.univ : Finset (Fin 2 × Fin 1)) = {(0, 0), (1, 0)} := by decide
    constructor
    · rw [hu, Finset.sum_pair (by decide), h0.1, h0.2, h1.1, h1.2]; norm_num
    · intro x
      fin_cases x <;> [simp [h0.1, h1.1]; simp [h0.2, h1.2]]
  have hdist10 : AODistanceConstraint 2 1 (edgeBinCounts pa1) (edgeBinCounts pa0) :=
    aoDistanceConstraint_symm hdist01
  have hex12_1 : ∀ i j : Fin 2, ex12aBase i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have halt0 : ex12aCand01.altSum2DMod 10 10 (partOfEdgeAssign pa0) = (0, 0) := by
    rw [CycleCandidate.altSum2DMod_eq_cast, CycleCandidate.altSum2DInt_def]
    simp [altSumInt_eq_sum, ex12aCand01, nextIdx_eq_mod, partOfEdgeAssign_def, hex12_1, pa0]
  have halt1 :
      ex12aCand01.altSum2DMod 10 10 (partOfEdgeAssign pa1) = ((1 : ZMod 10), (0 : ZMod 10)) := by
    rw [CycleCandidate.altSum2DMod_eq_cast, CycleCandidate.altSum2DInt_def]
    simp [altSumInt_eq_sum, ex12aCand01, nextIdx_eq_mod, partOfEdgeAssign_def, hex12_1, pa1]
  have hhaltB : ex12aCand01.altSum2DMod 10 10 (partOfEdgeAssign pb) =
      ((1 : ZMod 10), (0 : ZMod 10)) := halt1
  have hne : ((1 : ZMod 10), (0 : ZMod 10)) ≠ (0, 0) := by decide
  have hn0 : countAltModZero C4 10 10 (partOfEdgeAssign pa0) = 1 := by
    dsimp only [C4]; exact countAltModZero_singleton _ 10 10 _ halt0
  have hn1 : countAltModZero C4 10 10 (partOfEdgeAssign pa1) = 0 := by
    dsimp only [C4]; exact countAltModZero_singleton_ne _ 10 10 _ (halt1 ▸ hne)
  have hn4_0 : n₄ (pa0, pb) = 4 := by dsimp only [n₄]; rw [hn0, hn1]
  have hn4_1 : n₄ (pa1, pb) = 0 := by dsimp only [n₄]; rw [hn1]
  have hobj_0 : obj (pa0, pb) = 0 := by
    dsimp only [obj]
    rw [lemma2N8Repaired_def]
    have hs : (∑ v : ZMod 10 × ZMod 10,
        countAltModVal C4 10 10 (partOfEdgeAssign pa0) v *
          (countAltModVal C4 10 10 (partOfEdgeAssign pb) v +
           countAltModVal C4 10 10 (partOfEdgeAssign pb) (-v))) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v = (0, 0)
      · subst hv
        have hb0 : countAltModVal C4 10 10 (partOfEdgeAssign pb) (0, 0) = 0 := by
          dsimp only [C4]
          exact countAltModVal_singleton_ne _ 10 10 _ (0, 0) (hhaltB ▸ hne)
        simp [hb0]
      · have ha0 : countAltModVal C4 10 10 (partOfEdgeAssign pa0) v = 0 := by
          dsimp only [C4]
          exact countAltModVal_singleton_ne _ 10 10 _ v fun h ↦ hv (h.symm.trans halt0)
        simp [ha0]
    simp [countAltModZero_def, hs]
  have hobj_1 : obj (pa1, pb) = 124 := by
    dsimp only [obj]
    rw [lemma2N8Repaired_def]
    have hv1 : ((1 : ZMod 10), (0 : ZMod 10)) ≠ -((1 : ZMod 10), (0 : ZMod 10)) := by decide
    have hs : (∑ v : ZMod 10 × ZMod 10,
        countAltModVal C4 10 10 (partOfEdgeAssign pa1) v *
          (countAltModVal C4 10 10 (partOfEdgeAssign pb) v +
           countAltModVal C4 10 10 (partOfEdgeAssign pb) (-v))) = 1 := by
      rw [Finset.sum_eq_single ((1 : ZMod 10), (0 : ZMod 10))]
      · have h11 : countAltModVal C4 10 10 (partOfEdgeAssign pa1) (1, 0) = 1 := by
          dsimp only [C4]; exact countAltModVal_singleton _ 10 10 _ (1, 0) halt1
        have hb_neg : countAltModVal C4 10 10 (partOfEdgeAssign pb) (-(1, 0)) = 0 := by
          dsimp only [C4]
          exact countAltModVal_singleton_ne _ 10 10 _ (-(1, 0)) (hhaltB ▸ hv1)
        rw [h11, hb_neg]
      · intro v _ hv
        have ha0 : countAltModVal C4 10 10 (partOfEdgeAssign pa1) v = 0 := by
          dsimp only [C4]
          exact countAltModVal_singleton_ne _ 10 10 _ v fun h ↦ hv (h.symm.trans halt1)
        simp [ha0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp [countAltModZero_def, hs]
  constructor
  · intro k
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [aoOscState_def, hk, ↓reduceIte, hk1]
      exact hdist01
    · have hne : ¬Even k := Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := Nat.even_add_one.mpr hne
      simp only [aoOscState_def, hne, ↓reduceIte, hk1]
      exact hdist10
  · intro k
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [aoOscState_def, hk, ↓reduceIte, hk1]
      left; rw [hn4_0, hn4_1]; omega
    · have hne : ¬Even k := Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := Nat.even_add_one.mpr hne
      simp only [aoOscState_def, hne, ↓reduceIte, hk1]
      right; rw [hobj_0, hobj_1]; norm_num

end Algorithms

end Papers.arxiv_2305_00137
