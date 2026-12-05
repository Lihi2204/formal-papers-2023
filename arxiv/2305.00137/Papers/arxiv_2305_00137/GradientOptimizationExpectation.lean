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

public import Papers.arxiv_2305_00137.GradientOptimizationTrail
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Expectation Polynomials (Theorem 4) and Example 12 Closed-Walk Formulas

Formalization of Theorem 4 (`eq. 63`) and the all-ones base-matrix specialization (Example 12
(`ex13_*`), `eqs. 66–67`) from Section V.B of Yang & Calderbank (`arXiv:2305.00137v6`):

1. **Theorem 4 (`lemma2N6`, `lemma2N8Repaired`, `lemma2N8Literal`)**: cycle-count formulas
   (`eq. 61`), separation of the `(0, 0)` pairing term in `lemma2N8Repaired`, and expectations
   `theorem4_expectation_polynomial` (`4 * m₁ < L₁`, `4 * m₂ < L₂`) and
   `theorem4_expectation_polynomial_int` (unconditional on `(m₁, m₂)`).
2. **Example 12 (`ex13N4`, `ex13N6`, `ex13N8`, `ex13W1..ex13W4`)**: closed-walk counts on
   `allOnesMatrix r n`, exact `CycleCandidate` cardinalities (`g = 2, 3, 4`), concrete
   evaluations on `(2,2)`, `(3,3)`, `(3,7)`, `(3,8)`, `(4,4)`, and ratio identities.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators

/-! ### Section 1: Lemma 2 Counts (`eq. 61`) and Theorem 4 Expectation Polynomials (`eq. 63`) -/

section Theorem4Expectation

/-- Number of candidates in `Cset` with modular 2D alternating sum equal to `(0, 0)`. -/
def countAltModZero {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g)) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  (Cset.filter fun C ↦ C.altSum2DMod L₁ L₂ P = (0, 0)).card

theorem countAltModZero_def {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g)) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    countAltModZero Cset L₁ L₂ P =
      (Cset.filter fun C ↦ C.altSum2DMod L₁ L₂ P = (0, 0)).card := by rfl

/-- Number of candidates in `Cset` with modular 2D alternating sum equal to `v`. -/
def countAltModVal {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g)) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ZMod L₁ × ZMod L₂) : ℕ :=
  (Cset.filter fun C ↦ C.altSum2DMod L₁ L₂ P = v).card

theorem countAltModVal_def {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g)) (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ZMod L₁ × ZMod L₂) :
    countAltModVal Cset L₁ L₂ P v =
      (Cset.filter fun C ↦ C.altSum2DMod L₁ L₂ P = v).card := by rfl

/-- Number of candidates in `Cset` with integer 2D alternating sum equal to `(0, 0)`. -/
def countAltIntZero {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g))
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  (Cset.filter fun C ↦ C.altSum2DInt P = (0, 0)).card

theorem countAltIntZero_def {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g))
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    countAltIntZero Cset P = (Cset.filter fun C ↦ C.altSum2DInt P = (0, 0)).card := by rfl

/-- Number of candidates in `Cset` with integer 2D alternating sum equal to `v : ℤ × ℤ`. -/
def countAltIntVal {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g))
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ℤ × ℤ) : ℕ :=
  (Cset.filter fun C ↦ C.altSum2DInt P = v).card

theorem countAltIntVal_def {r n g m₁ m₂ : ℕ} {B : Matrix (Fin r) (Fin n) (ZMod 2)}
    (Cset : Finset (CycleCandidate B g))
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) (v : ℤ × ℤ) :
    countAltIntVal Cset P v = (Cset.filter fun C ↦ C.altSum2DInt P = v).card := by rfl

/-- `N_6` count from Lemma 2 / Theorem 4 (`SC_QLDPC_QuantumJournal.tex:1111, 1157`). -/
def lemma2N6 {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C6A : Finset (CycleCandidate A 3)) (C6B : Finset (CycleCandidate B 3)) (L₁ L₂ : ℕ)
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  countAltModZero C6A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C6B L₁ L₂ PB * (n₁ + r₁)

theorem lemma2N6_def {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C6A : Finset (CycleCandidate A 3)) (C6B : Finset (CycleCandidate B 3)) (L₁ L₂ : ℕ)
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N6 C6A C6B L₁ L₂ PA PB =
      countAltModZero C6A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C6B L₁ L₂ PB * (n₁ + r₁) := by
  rfl

/-- Unquotiented integer `N_6` count (`altSum2DInt = (0, 0)`). -/
def lemma2N6Int {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C6A : Finset (CycleCandidate A 3)) (C6B : Finset (CycleCandidate B 3))
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  countAltIntZero C6A PA * (n₂ + r₂) + countAltIntZero C6B PB * (n₁ + r₁)

theorem lemma2N6Int_def {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C6A : Finset (CycleCandidate A 3)) (C6B : Finset (CycleCandidate B 3))
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N6Int C6A C6B PA PB =
      countAltIntZero C6A PA * (n₂ + r₂) + countAltIntZero C6B PB * (n₁ + r₁) := by rfl

/-- Repaired `N_8` count from Lemma 2 (`SC_QLDPC_QuantumJournal.tex:1113-1116` with
ordered `(i, j)` pairing `∑ v, n_{4,v}^A (n_{4,v}^B + n_{4,-v}^B)`). -/
def lemma2N8Repaired {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  countAltModZero C8A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C8B L₁ L₂ PB * (n₁ + r₁) +
    30 * (countAltModZero C6A L₁ L₂ PA * numEdges B +
      countAltModZero C6B L₁ L₂ PB * numEdges A) +
    124 * ∑ v : ZMod L₁ × ZMod L₂,
      countAltModVal C4A L₁ L₂ PA v *
        (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v))

theorem lemma2N8Repaired_def {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (C4A : Finset (CycleCandidate A 2))
    (C6A : Finset (CycleCandidate A 3)) (C8A : Finset (CycleCandidate A 4))
    (C4B : Finset (CycleCandidate B 2)) (C6B : Finset (CycleCandidate B 3))
    (C8B : Finset (CycleCandidate B 4)) (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂ PA PB =
      countAltModZero C8A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C8B L₁ L₂ PB * (n₁ + r₁) +
        30 * (countAltModZero C6A L₁ L₂ PA * numEdges B +
          countAltModZero C6B L₁ L₂ PB * numEdges A) +
        124 * ∑ v : ZMod L₁ × ZMod L₂, countAltModVal C4A L₁ L₂ PA v *
          (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v)) := by rfl

/-- Unquotiented integer `N_8` count summing paired 4-cycle alternating sums over
`[-2*m₁, 2*m₁] × [-2*m₂, 2*m₂]`. -/
def lemma2N8RepairedInt {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  countAltIntZero C8A PA * (n₂ + r₂) + countAltIntZero C8B PB * (n₁ + r₁) +
    30 * (countAltIntZero C6A PA * numEdges B + countAltIntZero C6B PB * numEdges A) +
    124 * ∑ i ∈ Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁),
      ∑ j ∈ Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂),
        countAltIntVal C4A PA (i, j) *
          (countAltIntVal C4B PB (i, j) + countAltIntVal C4B PB (-i, -j))

theorem lemma2N8RepairedInt_def {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (C4A : Finset (CycleCandidate A 2))
    (C6A : Finset (CycleCandidate A 3)) (C8A : Finset (CycleCandidate A 4))
    (C4B : Finset (CycleCandidate B 2)) (C6B : Finset (CycleCandidate B 3))
    (C8B : Finset (CycleCandidate B 4))
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N8RepairedInt C4A C6A C8A C4B C6B C8B PA PB =
      countAltIntZero C8A PA * (n₂ + r₂) + countAltIntZero C8B PB * (n₁ + r₁) +
        30 * (countAltIntZero C6A PA * numEdges B + countAltIntZero C6B PB * numEdges A) +
        124 * ∑ i ∈ Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁),
          ∑ j ∈ Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂), countAltIntVal C4A PA (i, j) *
            (countAltIntVal C4B PB (i, j) + countAltIntVal C4B PB (-i, -j)) := by rfl

/-- Literal `N_8` expression printed in eq. (61) (`SC_QLDPC_QuantumJournal.tex:1113-1116`). -/
def lemma2N8Literal {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) : ℕ :=
  countAltModZero C8A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C8B L₁ L₂ PB * (n₁ + r₁) +
    30 * (countAltModZero C6A L₁ L₂ PA * numEdges B +
      countAltModZero C6B L₁ L₂ PB * numEdges A) +
    124 * (2 * countAltModVal C4A L₁ L₂ PA (0, 0) * countAltModVal C4B L₁ L₂ PB (0, 0) +
      ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
        (countAltModVal C4A L₁ L₂ PA v + countAltModVal C4A L₁ L₂ PA (-v)) *
          (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v)))

theorem lemma2N8Literal_def {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (C4A : Finset (CycleCandidate A 2))
    (C6A : Finset (CycleCandidate A 3)) (C8A : Finset (CycleCandidate A 4))
    (C4B : Finset (CycleCandidate B 2)) (C6B : Finset (CycleCandidate B 3))
    (C8B : Finset (CycleCandidate B 4)) (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    lemma2N8Literal C4A C6A C8A C4B C6B C8B L₁ L₂ PA PB =
      countAltModZero C8A L₁ L₂ PA * (n₂ + r₂) + countAltModZero C8B L₁ L₂ PB * (n₁ + r₁) +
        30 * (countAltModZero C6A L₁ L₂ PA * numEdges B +
          countAltModZero C6B L₁ L₂ PB * numEdges A) +
        124 * (2 * countAltModVal C4A L₁ L₂ PA (0, 0) * countAltModVal C4B L₁ L₂ PB (0, 0) +
          ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
            (countAltModVal C4A L₁ L₂ PA v + countAltModVal C4A L₁ L₂ PA (-v)) *
              (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v))) := by rfl

/-- Separating the `(0, 0)` term in `lemma2N8Repaired` matches
`SC_QLDPC_QuantumJournal.tex:1115-1116` with one factor `(n_{4,v}^B + n_{4,-v}^B)`
per ordered nonzero pair. -/
theorem lemma2N8Repaired_cross_eq {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C4B : Finset (CycleCandidate B 2))
    (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    (∑ v : ZMod L₁ × ZMod L₂,
      countAltModVal C4A L₁ L₂ PA v *
        (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v))) =
      2 * countAltModVal C4A L₁ L₂ PA (0, 0) * countAltModVal C4B L₁ L₂ PB (0, 0) +
        ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod L₁ × ZMod L₂)),
          countAltModVal C4A L₁ L₂ PA v *
            (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : ZMod L₁), (0 : ZMod L₂)))]
  simp only [Prod.neg_mk, neg_zero]; ring

private theorem expectation_countAltIntZero {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (Cset : Finset (CycleCandidate B g))
    (hsimple : ∀ C ∈ Cset, C.IsEdgeSimple)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hp : ∑ x, p x = 1) :
    (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb p P * (countAltIntZero Cset (partOfEdgeAssign P) : ℝ)) =
      (Cset.card : ℝ) * coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) 0 0 := by
  classical
  have hcnt : ∀ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb p P * (countAltIntZero Cset (partOfEdgeAssign P) : ℝ) =
        ∑ C ∈ Cset,
          if C.altSum2DInt (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0 := fun P ↦ by
    simp only [countAltIntZero_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  simp_rw [hcnt]
  rw [Finset.sum_comm]
  have hterm : ∀ C ∈ Cset,
      (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
        if C.altSum2DInt (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
      coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) 0 0 := fun C hC ↦
    trail_probability_eq_coeff2D C (hsimple C hC) p hp 0 0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private theorem expectation_countAltModZero {r n g m₁ m₂ : ℕ}
    {B : Matrix (Fin r) (Fin n) (ZMod 2)} (Cset : Finset (CycleCandidate B g))
    (hsimple : ∀ C ∈ Cset, C.IsEdgeSimple)
    (L₁ L₂ : ℕ) (hL₁ : g * m₁ < L₁) (hL₂ : g * m₂ < L₂)
    (p : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hp : ∑ x, p x = 1) :
    (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb p P * (countAltModZero Cset L₁ L₂ (partOfEdgeAssign P) : ℝ)) =
      (Cset.card : ℝ) * coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) 0 0 := by
  classical
  have hcnt : ∀ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb p P * (countAltModZero Cset L₁ L₂ (partOfEdgeAssign P) : ℝ) =
        ∑ C ∈ Cset,
          if C.altSum2DInt (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0 := fun P ↦ by
    simp only [countAltModZero_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    simp_rw [C.altSum2DMod_eq_zero_iff_int hL₁ hL₂]
  simp_rw [hcnt]
  rw [Finset.sum_comm]
  have hterm : ∀ C ∈ Cset,
      (∑ P : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
        if C.altSum2DInt (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
      coeff2D ((charPoly m₁ m₂ p * charPolyInv m₁ m₂ p) ^ g) 0 0 := fun C hC ↦
    trail_probability_eq_coeff2D C (hsimple C hC) p hp 0 0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private theorem expectation_cross_int_sum {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C4B : Finset (CycleCandidate B 2))
    (pA pB : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hpA : ∑ x, pA x = 1) (hpB : ∑ x, pB x = 1) :
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         ∑ cA ∈ C4A, ∑ cB ∈ C4B,
           ((if cA.altSum2DInt (partOfEdgeAssign PA) =
               cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
            (if cA.altSum2DInt (partOfEdgeAssign PA) =
               -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0))) =
      2 * (C4A.card : ℝ) * (C4B.card : ℝ) *
        coeff2D ((charPoly m₁ m₂ pA * charPolyInv m₁ m₂ pA) ^ 2 *
          (charPoly m₁ m₂ pB * charPolyInv m₁ m₂ pB) ^ 2) 0 0 := by
  classical
  let fA := charPoly m₁ m₂ pA
  let fAb := charPolyInv m₁ m₂ pA
  let fB := charPoly m₁ m₂ pB
  let fBb := charPolyInv m₁ m₂ pB
  let S₁ := Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁)
  let S₂ := Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂)
  have hpair : ∀ cA ∈ C4A, ∀ cB ∈ C4B,
      (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
       ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
         assignProb pA PA * assignProb pB PB *
           ((if cA.altSum2DInt (partOfEdgeAssign PA) =
               cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
            (if cA.altSum2DInt (partOfEdgeAssign PA) =
               -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0))) =
        2 * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := fun cA _ cB _ ↦ by
    have heq_sum : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        ((if cA.altSum2DInt (partOfEdgeAssign PA) =
            cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
         (if cA.altSum2DInt (partOfEdgeAssign PA) =
            -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0)) =
          ∑ i ∈ S₁, ∑ j ∈ S₂,
            ((if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
             (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then (1 : ℝ) else 0) +
             (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
             (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then (1 : ℝ) else 0)) :=
      fun PA PB ↦ by
        have hbA := cA.abs_altSum2DInt_le (partOfEdgeAssign PA)
        have hm1 : (cA.altSum2DInt (partOfEdgeAssign PA)).1 ∈ S₁ :=
          Finset.mem_Icc.mpr (abs_le.mp (by simpa using hbA.1))
        have hm2 : (cA.altSum2DInt (partOfEdgeAssign PA)).2 ∈ S₂ :=
          Finset.mem_Icc.mpr (abs_le.mp (by simpa using hbA.2))
        have heqneg : ∀ x y : ℤ × ℤ, (x = -y ↔ y = -x) := fun x y ↦ by
          rw [← neg_inj, neg_neg, eq_comm]
        symm
        rw [Finset.sum_eq_single (cA.altSum2DInt (partOfEdgeAssign PA)).1]
        · rw [Finset.sum_eq_single (cA.altSum2DInt (partOfEdgeAssign PA)).2]
          · simp only [↓reduceIte, one_mul]
            congr 1
            · simp only [eq_comm]
            · rw [← Prod.neg_mk, Prod.mk.eta]; simp only [heqneg]
          · intro j _ hj
            have hneq : cA.altSum2DInt (partOfEdgeAssign PA) ≠
                ((cA.altSum2DInt (partOfEdgeAssign PA)).1, j) :=
              fun h ↦ hj (congrArg Prod.snd h).symm
            simp [hneq]
          · intro hm; exact absurd hm2 hm
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hneq : cA.altSum2DInt (partOfEdgeAssign PA) ≠ (i, j) :=
            fun h ↦ hi (congrArg Prod.fst h).symm
          simp [hneq]
        · intro hm; exact absurd hm1 hm
    simp_rw [heq_sum, Finset.mul_sum]
    have hswap : ∀ (f : ℤ → ℤ → (BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1)) →
        (BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) → ℝ),
        (∑ PA, ∑ PB, ∑ i ∈ S₁, ∑ j ∈ S₂, f i j PA PB) =
          ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ PA, ∑ PB, f i j PA PB := fun f ↦ by
      rw [Finset.sum_congr rfl fun PA _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun PA _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hprod1 : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) (i j : ℤ),
        assignProb pA PA * assignProb pB PB *
          ((if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
           (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then (1 : ℝ) else 0) +
           (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
           (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then (1 : ℝ) else 0)) =
          (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then assignProb pB PB else 0) +
          (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then
              assignProb pB PB else 0) :=
      fun PA PB i j ↦ by split_ifs <;> ring
    have hsuppA : ∀ i j : ℤ, coeff2D ((fA * fAb) ^ 2) i j ≠ 0 → i ∈ S₁ ∧ j ∈ S₂ :=
      fun i j hne ↦ by
        by_contra hbad
        apply hne
        refine coeff2D_pow_mul_inv_eq_zero_of_out m₁ m₂ 2 pA ?_
        simp only [S₁, S₂, Finset.mem_Icc, Nat.cast_ofNat] at hbad ⊢
        exact not_and_or.mp hbad
    have hconv : coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 =
        ∑ i ∈ S₁, ∑ j ∈ S₂,
          coeff2D ((fA * fAb) ^ 2) i j * coeff2D ((fB * fBb) ^ 2) (-i) (-j) := by
      simpa using coeff2D_mul_of_support hsuppA 0 0
    have hE_ij : ∀ i j : ℤ,
        (∑ PA, ∑ PB,
          ((if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then assignProb pB PB else 0) +
          (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then
              assignProb pB PB else 0))) =
          2 * (coeff2D ((fA * fAb) ^ 2) i j * coeff2D ((fB * fBb) ^ 2) (-i) (-j)) :=
      fun i j ↦ by
        simp_rw [Finset.sum_add_distrib]
        have hfac : ∀ (u : (BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1)) → ℝ)
            (v : (BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) → ℝ),
            (∑ PA, ∑ PB, u PA * v PB) = (∑ PA, u PA) * (∑ PB, v PB) :=
          fun u v ↦ (Finset.sum_mul_sum _ _ u v).symm
        rw [hfac, hfac,
          trail_probability_eq_coeff2D cA cA.isEdgeSimple_of_two pA hpA i j,
          trail_probability_eq_coeff2D cB cB.isEdgeSimple_of_two pB hpB i j,
          trail_probability_eq_coeff2D cB cB.isEdgeSimple_of_two pB hpB (-i) (-j),
          coeff2D_pow_mul_inv_neg]
        ring
    have h1' :
        (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
         ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
         ∑ i ∈ S₁, ∑ j ∈ S₂, assignProb pA PA * assignProb pB PB *
           ((if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then (1 : ℝ) else 0) +
            (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then (1 : ℝ) else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then (1 : ℝ) else 0))) =
        ∑ i ∈ S₁, ∑ j ∈ S₂,
          ∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
          ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
          ((if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (i, j) then assignProb pB PB else 0) +
          (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then assignProb pA PA else 0) *
            (if cB.altSum2DInt (partOfEdgeAssign PB) = (-i, -j) then
              assignProb pB PB else 0)) := by
      simp_rw [hprod1]
      exact hswap _
    rw [h1']
    simp_rw [hE_ij]
    rw [Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum, ← hconv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun PA _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hcomm1 : ∀ (cA : CycleCandidate A 2),
      (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
       ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       ∑ cB ∈ C4B, assignProb pA PA * assignProb pB PB *
         ((if cA.altSum2DInt (partOfEdgeAssign PA) =
             cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
          (if cA.altSum2DInt (partOfEdgeAssign PA) =
             -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0))) =
        ∑ cB ∈ C4B, ∑ PA, ∑ PB, assignProb pA PA * assignProb pB PB *
          ((if cA.altSum2DInt (partOfEdgeAssign PA) =
              cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
           (if cA.altSum2DInt (partOfEdgeAssign PA) =
              -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0)) := fun cA ↦ by
    rw [Finset.sum_congr rfl fun PA _ ↦ Finset.sum_comm, Finset.sum_comm]
  calc (∑ cA ∈ C4A, ∑ PA, ∑ PB, ∑ cB ∈ C4B, _)
      = ∑ cA ∈ C4A, ∑ cB ∈ C4B, _ := Finset.sum_congr rfl fun cA _ ↦ hcomm1 cA
    _ = ∑ cA ∈ C4A, ∑ cB ∈ C4B,
          (2 * coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0) :=
        Finset.sum_congr rfl fun cA hcA ↦
          Finset.sum_congr rfl fun cB hcB ↦ hpair cA hcA cB hcB
    _ = 2 * (C4A.card : ℝ) * (C4B.card : ℝ) *
          coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem sum_expectation_fst_const {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (pA pB : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hpB : ∑ x, pB x = 1) (c : ℝ)
    (gA : (BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1)) → ℕ) :
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB * ((gA PA : ℝ) * c)) =
      (∑ PA, assignProb pA PA * (gA PA : ℝ)) * c := by
  have hsumB : ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1), assignProb pB PB = 1 := by
    rw [sum_assignProb, hpB, one_pow]
  have hinner : ∀ PA, (∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb pA PA * assignProb pB PB * ((gA PA : ℝ) * c)) =
      (assignProb pA PA * (gA PA : ℝ) * c) *
        (∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1), assignProb pB PB) := fun PA ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun PB _ ↦ by ring
  calc (∑ PA, ∑ PB, assignProb pA PA * assignProb pB PB * ((gA PA : ℝ) * c))
      = ∑ PA, (assignProb pA PA * (gA PA : ℝ) * c) :=
        Finset.sum_congr rfl fun PA _ ↦ by rw [hinner PA, hsumB, mul_one]
    _ = (∑ PA, assignProb pA PA * (gA PA : ℝ)) * c := (Finset.sum_mul _ _ _).symm

private theorem sum_expectation_snd_const {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (pA pB : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hpA : ∑ x, pA x = 1) (c : ℝ)
    (gB : (BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)) → ℕ) :
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB * ((gB PB : ℝ) * c)) =
      (∑ PB, assignProb pB PB * (gB PB : ℝ)) * c := by
  have hsumA : ∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1), assignProb pA PA = 1 := by
    rw [sum_assignProb, hpA, one_pow]
  rw [Finset.sum_comm]
  have hinner : ∀ PB, (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
      assignProb pA PA * assignProb pB PB * ((gB PB : ℝ) * c)) =
      (assignProb pB PB * (gB PB : ℝ) * c) *
        (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1), assignProb pA PA) := fun PB ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun PA _ ↦ by ring
  calc (∑ PB, ∑ PA, assignProb pA PA * assignProb pB PB * ((gB PB : ℝ) * c))
      = ∑ PB, (assignProb pB PB * (gB PB : ℝ) * c) :=
        Finset.sum_congr rfl fun PB _ ↦ by rw [hinner PB, hsumA, mul_one]
    _ = (∑ PB, assignProb pB PB * (gB PB : ℝ)) * c := (Finset.sum_mul _ _ _).symm

/-- **Unquotiented Integer Expectation (Theorem 4 without coupling-length threshold)**: holds for
all `m₁, m₂ : ℕ` without `4 * m₁ < L₁` or `4 * m₂ < L₂`. -/
theorem theorem4_expectation_polynomial_int {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (h8A : ∀ C ∈ C8A, C.IsEdgeSimple) (h8B : ∀ C ∈ C8B, C.IsEdgeSimple)
    (pA pB : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hpA : ∑ x, pA x = 1) (hpB : ∑ x, pB x = 1) :
    let fA := charPoly m₁ m₂ pA
    let fAb := charPolyInv m₁ m₂ pA
    let fB := charPoly m₁ m₂ pB
    let fBb := charPolyInv m₁ m₂ pB
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         (lemma2N6Int C6A C6B (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      (C6A.card : ℝ) * (n₂ + r₂ : ℝ) * coeff2D ((fA * fAb) ^ 3) 0 0 +
      (C6B.card : ℝ) * (n₁ + r₁ : ℝ) * coeff2D ((fB * fBb) ^ 3) 0 0 ∧
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         (lemma2N8RepairedInt C4A C6A C8A C4B C6B C8B
           (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      (C8A.card : ℝ) * (n₂ + r₂ : ℝ) * coeff2D ((fA * fAb) ^ 4) 0 0 +
      (C8B.card : ℝ) * (n₁ + r₁ : ℝ) * coeff2D ((fB * fBb) ^ 4) 0 0 +
      30 * ((C6A.card : ℝ) * (numEdges B : ℝ) * coeff2D ((fA * fAb) ^ 3) 0 0 +
            (C6B.card : ℝ) * (numEdges A : ℝ) * coeff2D ((fB * fBb) ^ 3) 0 0) +
      248 * (C4A.card : ℝ) * (C4B.card : ℝ) *
        coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by
  classical
  intro fA fAb fB fBb
  have hC6A := expectation_countAltIntZero C6A (fun C _ ↦ C.isEdgeSimple_of_three) pA hpA
  have hC6B := expectation_countAltIntZero C6B (fun C _ ↦ C.isEdgeSimple_of_three) pB hpB
  have hC8A := expectation_countAltIntZero C8A h8A pA hpA
  have hC8B := expectation_countAltIntZero C8B h8B pB hpB
  constructor
  · have hN6_rw : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        assignProb pA PA * assignProb pB PB *
          (lemma2N6Int C6A C6B (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) =
        assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C6A (partOfEdgeAssign PA) * (n₂ + r₂) : ℕ) : ℝ) +
        assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C6B (partOfEdgeAssign PB) * (n₁ + r₁) : ℕ) : ℝ) := fun PA PB ↦ by
      simp [lemma2N6Int_def, mul_add]
    simp_rw [hN6_rw, Finset.sum_add_distrib]
    push_cast
    rw [sum_expectation_fst_const pA pB hpB ((n₂ : ℝ) + (r₂ : ℝ))
        (fun PA ↦ countAltIntZero C6A (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA ((n₁ : ℝ) + (r₁ : ℝ))
        (fun PB ↦ countAltIntZero C6B (partOfEdgeAssign PB)), hC6A, hC6B]
    ring
  · have hterm_ab : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        ((∑ i ∈ Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁),
          ∑ j ∈ Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂),
            countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
              (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
               countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j)) : ℕ) : ℝ) =
          ∑ cA ∈ C4A, ∑ cB ∈ C4B,
            ((if cA.altSum2DInt (partOfEdgeAssign PA) =
                cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
             (if cA.altSum2DInt (partOfEdgeAssign PA) =
                -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0)) := fun PA PB ↦ by
      let S₁ := Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁)
      let S₂ := Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂)
      have hLHS :
          (∑ i ∈ S₁, ∑ j ∈ S₂,
            countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
              (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
               countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j))) =
            ∑ cA ∈ C4A, ∑ cB ∈ C4B,
              ((if cA.altSum2DInt (partOfEdgeAssign PA) =
                  cB.altSum2DInt (partOfEdgeAssign PB) then 1 else 0) +
               (if cA.altSum2DInt (partOfEdgeAssign PA) =
                  -cB.altSum2DInt (partOfEdgeAssign PB) then 1 else 0)) := by
        have hpair2 : ∀ (f : CycleCandidate B 2 → ℤ × ℤ),
            (∑ i ∈ S₁, ∑ j ∈ S₂,
              countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                (C4B.filter fun cB ↦ f cB = (i, j)).card) =
              ∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DInt (partOfEdgeAssign PA) = f cB then 1 else 0 := fun f ↦ by
          have hterm : ∀ i j : ℤ,
              countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                (C4B.filter fun cB ↦ f cB = (i, j)).card =
              ∑ cA ∈ C4A, ∑ cB ∈ C4B,
                (if cA.altSum2DInt (partOfEdgeAssign PA) = (i, j) then 1 else 0) *
                  (if f cB = (i, j) then 1 else 0) := fun i j ↦ by
            simp only [countAltIntVal_def, Finset.card_filter, Finset.sum_mul_sum]
          simp_rw [hterm]
          calc (∑ i ∈ S₁, ∑ j ∈ S₂, ∑ cA ∈ C4A, ∑ cB ∈ C4B, _)
              = ∑ i ∈ S₁, ∑ cA ∈ C4A, ∑ j ∈ S₂, ∑ cB ∈ C4B, _ :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ cA ∈ C4A, ∑ i ∈ S₁, ∑ j ∈ S₂, ∑ cB ∈ C4B, _ := Finset.sum_comm
            _ = ∑ cA ∈ C4A, ∑ cB ∈ C4B, ∑ i ∈ S₁, ∑ j ∈ S₂, _ := by
                refine Finset.sum_congr rfl fun cA _ ↦ ?_
                calc (∑ i ∈ S₁, ∑ j ∈ S₂, ∑ cB ∈ C4B, _)
                    = ∑ i ∈ S₁, ∑ cB ∈ C4B, ∑ j ∈ S₂, _ :=
                      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                  _ = ∑ cB ∈ C4B, ∑ i ∈ S₁, ∑ j ∈ S₂, _ := Finset.sum_comm
            _ = ∑ cA ∈ C4A, ∑ cB ∈ C4B,
                  if cA.altSum2DInt (partOfEdgeAssign PA) = f cB then 1 else 0 := by
                refine Finset.sum_congr rfl fun cA _ ↦ Finset.sum_congr rfl fun cB _ ↦ ?_
                have hbA := cA.abs_altSum2DInt_le (partOfEdgeAssign PA)
                have hm1 : (cA.altSum2DInt (partOfEdgeAssign PA)).1 ∈ S₁ :=
                  Finset.mem_Icc.mpr (abs_le.mp (by simpa using hbA.1))
                have hm2 : (cA.altSum2DInt (partOfEdgeAssign PA)).2 ∈ S₂ :=
                  Finset.mem_Icc.mpr (abs_le.mp (by simpa using hbA.2))
                rw [Finset.sum_eq_single (cA.altSum2DInt (partOfEdgeAssign PA)).1]
                · rw [Finset.sum_eq_single (cA.altSum2DInt (partOfEdgeAssign PA)).2]
                  · simp only [Prod.mk.eta, ↓reduceIte, one_mul, eq_comm]
                  · intro j _ hj
                    have hne : cA.altSum2DInt (partOfEdgeAssign PA) ≠
                        ((cA.altSum2DInt (partOfEdgeAssign PA)).1, j) :=
                      fun h ↦ hj (congrArg Prod.snd h).symm
                    simp [hne]
                  · intro hm; exact absurd hm2 hm
                · intro i _ hi
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  have hne : cA.altSum2DInt (partOfEdgeAssign PA) ≠ (i, j) :=
                    fun h ↦ hi (congrArg Prod.fst h).symm
                  simp [hne]
                · intro hm; exact absurd hm1 hm
        have hnegf : ∀ i j : ℤ,
            countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j) =
              (C4B.filter fun cB ↦ -cB.altSum2DInt (partOfEdgeAssign PB) = (i, j)).card :=
          fun i j ↦ by
            rw [countAltIntVal_def]
            congr 1
            ext cB
            simp only [Finset.mem_filter]
            exact and_congr_right fun _ ↦ by
              rw [← neg_inj]
              simp only [Prod.neg_mk, neg_neg, eq_comm]
        have hsplit : ∀ i j : ℤ,
            countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
              (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
               countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j)) =
            countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
              (C4B.filter fun cB ↦ cB.altSum2DInt (partOfEdgeAssign PB) = (i, j)).card +
            countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
              (C4B.filter fun cB ↦ -cB.altSum2DInt (partOfEdgeAssign PB) = (i, j)).card :=
          fun i j ↦ by rw [hnegf, mul_add, countAltIntVal_def (Cset := C4B)]
        calc (∑ i ∈ S₁, ∑ j ∈ S₂,
                countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                  (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
                   countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j)))
            = (∑ i ∈ S₁, ∑ j ∈ S₂,
                countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                  (C4B.filter fun cB ↦
                    cB.altSum2DInt (partOfEdgeAssign PB) = (i, j)).card) +
              (∑ i ∈ S₁, ∑ j ∈ S₂,
                countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                  (C4B.filter fun cB ↦
                    -cB.altSum2DInt (partOfEdgeAssign PB) = (i, j)).card) := by
              simp_rw [hsplit, Finset.sum_add_distrib]
          _ = (∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DInt (partOfEdgeAssign PA) =
                  cB.altSum2DInt (partOfEdgeAssign PB) then 1 else 0) +
              (∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DInt (partOfEdgeAssign PA) =
                  -cB.altSum2DInt (partOfEdgeAssign PB) then 1 else 0) := by
              rw [hpair2 (fun cB ↦ cB.altSum2DInt (partOfEdgeAssign PB)),
                hpair2 (fun cB ↦ -cB.altSum2DInt (partOfEdgeAssign PB))]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun cA _ ↦ Finset.sum_add_distrib.symm
      rw [hLHS]; push_cast; rfl
    have hCross :
        (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
         ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
           assignProb pA PA * assignProb pB PB *
             ((∑ i ∈ Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁),
               ∑ j ∈ Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂),
                 countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                   (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
                    countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j)) : ℕ) : ℝ)) =
          2 * (C4A.card : ℝ) * (C4B.card : ℝ) *
            coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by
      simp_rw [hterm_ab]
      exact expectation_cross_int_sum C4A C4B pA pB hpA hpB
    have hN8_rw : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        assignProb pA PA * assignProb pB PB *
          (lemma2N8RepairedInt C4A C6A C8A C4B C6B C8B
            (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) =
        assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C8A (partOfEdgeAssign PA) : ℝ) * ((n₂ : ℝ) + (r₂ : ℝ))) +
        assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C8B (partOfEdgeAssign PB) : ℝ) * ((n₁ : ℝ) + (r₁ : ℝ))) +
        30 * (assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C6A (partOfEdgeAssign PA) : ℝ) * (numEdges B : ℝ))) +
        30 * (assignProb pA PA * assignProb pB PB *
          ((countAltIntZero C6B (partOfEdgeAssign PB) : ℝ) * (numEdges A : ℝ))) +
        124 * (assignProb pA PA * assignProb pB PB *
          ((∑ i ∈ Finset.Icc (-(2 * m₁ : ℤ)) (2 * m₁),
            ∑ j ∈ Finset.Icc (-(2 * m₂ : ℤ)) (2 * m₂),
              countAltIntVal C4A (partOfEdgeAssign PA) (i, j) *
                (countAltIntVal C4B (partOfEdgeAssign PB) (i, j) +
                 countAltIntVal C4B (partOfEdgeAssign PB) (-i, -j)) : ℕ) : ℝ)) :=
      fun PA PB ↦ by
        simp only [lemma2N8RepairedInt_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
    simp_rw [hN8_rw, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_expectation_fst_const pA pB hpB ((n₂ : ℝ) + (r₂ : ℝ))
        (fun PA ↦ countAltIntZero C8A (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA ((n₁ : ℝ) + (r₁ : ℝ))
        (fun PB ↦ countAltIntZero C8B (partOfEdgeAssign PB)),
      sum_expectation_fst_const pA pB hpB (numEdges B : ℝ)
        (fun PA ↦ countAltIntZero C6A (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA (numEdges A : ℝ)
        (fun PB ↦ countAltIntZero C6B (partOfEdgeAssign PB)),
      hC8A, hC8B, hC6A, hC6B, hCross]
    ring

/-- **Theorem 4 (expectation formulas in characteristic polynomials, eq. 63)**: for independent
assignments `P_A, P_B` with distributions `pA, pB` summing to `1`, when `4 * m₁ < L₁` and
`4 * m₂ < L₂` and 8-cycle candidates in `C8A, C8B` are edge-simple (4- and 6-cycle candidates are
automatically edge-simple), the expectations of `lemma2N6` and `lemma2N8Repaired` equal
eq. (63). -/
theorem theorem4_expectation_polynomial {r₁ n₁ r₂ n₂ m₁ m₂ L₁ L₂ : ℕ}
    [NeZero L₁] [NeZero L₂]
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4)) (C4B : Finset (CycleCandidate B 2))
    (C6B : Finset (CycleCandidate B 3)) (C8B : Finset (CycleCandidate B 4))
    (h8A : ∀ C ∈ C8A, C.IsEdgeSimple) (h8B : ∀ C ∈ C8B, C.IsEdgeSimple)
    (hm₁ : 4 * m₁ < L₁) (hm₂ : 4 * m₂ < L₂)
    (pA pB : Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ) (hpA : ∑ x, pA x = 1) (hpB : ∑ x, pB x = 1) :
    let fA := charPoly m₁ m₂ pA
    let fAb := charPolyInv m₁ m₂ pA
    let fB := charPoly m₁ m₂ pB
    let fBb := charPolyInv m₁ m₂ pB
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      (C6A.card : ℝ) * (n₂ + r₂ : ℝ) * coeff2D ((fA * fAb) ^ 3) 0 0 +
      (C6B.card : ℝ) * (n₁ + r₁ : ℝ) * coeff2D ((fB * fBb) ^ 3) 0 0 ∧
    (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
     ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
       assignProb pA PA * assignProb pB PB *
         (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
           (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      (C8A.card : ℝ) * (n₂ + r₂ : ℝ) * coeff2D ((fA * fAb) ^ 4) 0 0 +
      (C8B.card : ℝ) * (n₁ + r₁ : ℝ) * coeff2D ((fB * fBb) ^ 4) 0 0 +
      30 * ((C6A.card : ℝ) * (numEdges B : ℝ) * coeff2D ((fA * fAb) ^ 3) 0 0 +
            (C6B.card : ℝ) * (numEdges A : ℝ) * coeff2D ((fB * fBb) ^ 3) 0 0) +
      248 * (C4A.card : ℝ) * (C4B.card : ℝ) *
        coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by
  classical
  intro fA fAb fB fBb
  have hC6A := expectation_countAltModZero C6A (fun C _ ↦ C.isEdgeSimple_of_three)
    L₁ L₂ (by omega) (by omega) pA hpA
  have hC6B := expectation_countAltModZero C6B (fun C _ ↦ C.isEdgeSimple_of_three)
    L₁ L₂ (by omega) (by omega) pB hpB
  have hC8A := expectation_countAltModZero C8A h8A L₁ L₂ hm₁ hm₂ pA hpA
  have hC8B := expectation_countAltModZero C8B h8B L₁ L₂ hm₁ hm₂ pB hpB
  constructor
  · have hN6_rw : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        assignProb pA PA * assignProb pB PB *
          (lemma2N6 C6A C6B L₁ L₂ (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) =
        assignProb pA PA * assignProb pB PB *
          ((countAltModZero C6A L₁ L₂ (partOfEdgeAssign PA) * (n₂ + r₂) : ℕ) : ℝ) +
        assignProb pA PA * assignProb pB PB *
          ((countAltModZero C6B L₁ L₂ (partOfEdgeAssign PB) * (n₁ + r₁) : ℕ) : ℝ) :=
      fun PA PB ↦ by simp [lemma2N6_def, mul_add]
    simp_rw [hN6_rw, Finset.sum_add_distrib]
    push_cast
    rw [sum_expectation_fst_const pA pB hpB ((n₂ : ℝ) + (r₂ : ℝ))
        (fun PA ↦ countAltModZero C6A L₁ L₂ (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA ((n₁ : ℝ) + (r₁ : ℝ))
        (fun PB ↦ countAltModZero C6B L₁ L₂ (partOfEdgeAssign PB)), hC6A, hC6B]
    ring
  · have hterm_ab : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        ((∑ v : ZMod L₁ × ZMod L₂,
          countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
            (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
             countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v)) : ℕ) : ℝ) =
          ∑ cA ∈ C4A, ∑ cB ∈ C4B,
            ((if cA.altSum2DInt (partOfEdgeAssign PA) =
                cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0) +
             (if cA.altSum2DInt (partOfEdgeAssign PA) =
                -cB.altSum2DInt (partOfEdgeAssign PB) then (1 : ℝ) else 0)) := fun PA PB ↦ by
      have hmod_eq : ∀ (cA : CycleCandidate A 2) (cB : CycleCandidate B 2),
          cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
            cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) ↔
            cA.altSum2DInt (partOfEdgeAssign PA) =
              cB.altSum2DInt (partOfEdgeAssign PB) := fun cA cB ↦ by
        have ha := cA.abs_altSum2DInt_le (partOfEdgeAssign PA)
        have hb := cB.abs_altSum2DInt_le (partOfEdgeAssign PB)
        simp only [CycleCandidate.altSum2DMod_eq_cast, Prod.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (((cA.altSum2DInt (partOfEdgeAssign PA)).1 -
              (cB.altSum2DInt (partOfEdgeAssign PB)).1 : ℤ) : ZMod L₁) = 0 := by
            rw [Int.cast_sub, h1, sub_self]
          have h2' : (((cA.altSum2DInt (partOfEdgeAssign PA)).2 -
              (cB.altSum2DInt (partOfEdgeAssign PB)).2 : ℤ) : ZMod L₂) = 0 := by
            rw [Int.cast_sub, h2, sub_self]
          rw [zmod_cast_eq_zero_iff_of_abs_lt] at h1' h2'
          · exact ⟨by omega, by omega⟩
          · have ha2 := abs_le.mp ha.2; have hb2 := abs_le.mp hb.2
            simp only [Nat.cast_ofNat] at ha2 hb2; rw [abs_lt]; omega
          · have ha1 := abs_le.mp ha.1; have hb1 := abs_le.mp hb.1
            simp only [Nat.cast_ofNat] at ha1 hb1; rw [abs_lt]; omega
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
      have hmod_neg : ∀ (cA : CycleCandidate A 2) (cB : CycleCandidate B 2),
          cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
            -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) ↔
            cA.altSum2DInt (partOfEdgeAssign PA) =
              -cB.altSum2DInt (partOfEdgeAssign PB) := fun cA cB ↦ by
        have ha := cA.abs_altSum2DInt_le (partOfEdgeAssign PA)
        have hb := cB.abs_altSum2DInt_le (partOfEdgeAssign PB)
        simp only [CycleCandidate.altSum2DMod_eq_cast, Prod.neg_mk, Prod.ext_iff, Prod.fst_neg,
          Prod.snd_neg]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (((cA.altSum2DInt (partOfEdgeAssign PA)).1 +
              (cB.altSum2DInt (partOfEdgeAssign PB)).1 : ℤ) : ZMod L₁) = 0 := by
            rw [Int.cast_add, h1, neg_add_cancel]
          have h2' : (((cA.altSum2DInt (partOfEdgeAssign PA)).2 +
              (cB.altSum2DInt (partOfEdgeAssign PB)).2 : ℤ) : ZMod L₂) = 0 := by
            rw [Int.cast_add, h2, neg_add_cancel]
          rw [zmod_cast_eq_zero_iff_of_abs_lt] at h1' h2'
          · exact ⟨by omega, by omega⟩
          · have ha2 := abs_le.mp ha.2; have hb2 := abs_le.mp hb.2
            simp only [Nat.cast_ofNat] at ha2 hb2; rw [abs_lt]; omega
          · have ha1 := abs_le.mp ha.1; have hb1 := abs_le.mp hb.1
            simp only [Nat.cast_ofNat] at ha1 hb1; rw [abs_lt]; omega
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Int.cast_neg], by rw [h2, Int.cast_neg]⟩
      have hLHS :
          (∑ v : ZMod L₁ × ZMod L₂,
            countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
              (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
               countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v))) =
            ∑ cA ∈ C4A, ∑ cB ∈ C4B,
              ((if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
                  cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) then 1 else 0) +
               (if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
                  -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) then 1 else 0)) := by
        have hpairCount : ∀ (f : CycleCandidate B 2 → ZMod L₁ × ZMod L₂),
            (∑ v : ZMod L₁ × ZMod L₂,
              countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                (C4B.filter fun cB ↦ f cB = v).card) =
              ∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) = f cB then 1 else 0 := fun f ↦ by
          have hterm : ∀ v : ZMod L₁ × ZMod L₂,
              countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                (C4B.filter fun cB ↦ f cB = v).card =
              ∑ cA ∈ C4A, ∑ cB ∈ C4B,
                (if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) = v then 1 else 0) *
                  (if f cB = v then 1 else 0) := fun v ↦ by
            simp only [countAltModVal_def, Finset.card_filter, Finset.sum_mul_sum]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cA _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun cB _ ↦ ?_
          rw [Finset.sum_eq_single (cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA))]
          · simp only [↓reduceIte, one_mul, eq_comm]
          · intro v _ hv; simp only [hv.symm, ↓reduceIte, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hnegf : ∀ v : ZMod L₁ × ZMod L₂,
            countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v) =
              (C4B.filter fun cB ↦ -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) = v).card :=
          fun v ↦ by
            rw [countAltModVal_def]
            congr 1
            ext cB
            simp only [Finset.mem_filter]
            exact and_congr_right fun _ ↦ by rw [← neg_inj, neg_neg, eq_comm]
        have hsplit : ∀ v : ZMod L₁ × ZMod L₂,
            countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
              (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
               countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v)) =
            countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
              (C4B.filter fun cB ↦ cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) = v).card +
            countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
              (C4B.filter fun cB ↦ -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) = v).card :=
          fun v ↦ by rw [hnegf, mul_add, countAltModVal_def (Cset := C4B)]
        calc (∑ v : ZMod L₁ × ZMod L₂,
                countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                  (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
                   countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v)))
            = (∑ v : ZMod L₁ × ZMod L₂,
                countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                  (C4B.filter fun cB ↦
                    cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) = v).card) +
              (∑ v : ZMod L₁ × ZMod L₂,
                countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                  (C4B.filter fun cB ↦
                    -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) = v).card) := by
              simp_rw [hsplit, Finset.sum_add_distrib]
          _ = (∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
                  cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) then 1 else 0) +
              (∑ cA ∈ C4A, ∑ cB ∈ C4B,
                if cA.altSum2DMod L₁ L₂ (partOfEdgeAssign PA) =
                  -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB) then 1 else 0) := by
              rw [hpairCount (fun cB ↦ cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB)),
                hpairCount (fun cB ↦ -cB.altSum2DMod L₁ L₂ (partOfEdgeAssign PB))]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun cA _ ↦ Finset.sum_add_distrib.symm
      rw [hLHS]; push_cast
      refine Finset.sum_congr rfl fun cA _ ↦ Finset.sum_congr rfl fun cB _ ↦ ?_
      congr 1 <;> simp only [hmod_eq, hmod_neg]
    have hCross :
        (∑ PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1),
         ∑ PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1),
           assignProb pA PA * assignProb pB PB *
             ((∑ v : ZMod L₁ × ZMod L₂,
               countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
                 (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
                  countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v)) : ℕ) : ℝ)) =
          2 * (C4A.card : ℝ) * (C4B.card : ℝ) *
            coeff2D ((fA * fAb) ^ 2 * (fB * fBb) ^ 2) 0 0 := by
      simp_rw [hterm_ab]
      exact expectation_cross_int_sum C4A C4B pA pB hpA hpB
    have hN8_rw : ∀ (PA : BaseEdge A → Fin (m₁ + 1) × Fin (m₂ + 1))
        (PB : BaseEdge B → Fin (m₁ + 1) × Fin (m₂ + 1)),
        assignProb pA PA * assignProb pB PB *
          (lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂
            (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ) =
        assignProb pA PA * assignProb pB PB *
          ((countAltModZero C8A L₁ L₂ (partOfEdgeAssign PA) : ℝ) * ((n₂ : ℝ) + (r₂ : ℝ))) +
        assignProb pA PA * assignProb pB PB *
          ((countAltModZero C8B L₁ L₂ (partOfEdgeAssign PB) : ℝ) * ((n₁ : ℝ) + (r₁ : ℝ))) +
        30 * (assignProb pA PA * assignProb pB PB *
          ((countAltModZero C6A L₁ L₂ (partOfEdgeAssign PA) : ℝ) * (numEdges B : ℝ))) +
        30 * (assignProb pA PA * assignProb pB PB *
          ((countAltModZero C6B L₁ L₂ (partOfEdgeAssign PB) : ℝ) * (numEdges A : ℝ))) +
        124 * (assignProb pA PA * assignProb pB PB *
          ((∑ v : ZMod L₁ × ZMod L₂,
            countAltModVal C4A L₁ L₂ (partOfEdgeAssign PA) v *
              (countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) v +
               countAltModVal C4B L₁ L₂ (partOfEdgeAssign PB) (-v)) : ℕ) : ℝ)) :=
      fun PA PB ↦ by
        simp only [lemma2N8Repaired_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
    simp_rw [hN8_rw, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_expectation_fst_const pA pB hpB ((n₂ : ℝ) + (r₂ : ℝ))
        (fun PA ↦ countAltModZero C8A L₁ L₂ (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA ((n₁ : ℝ) + (r₁ : ℝ))
        (fun PB ↦ countAltModZero C8B L₁ L₂ (partOfEdgeAssign PB)),
      sum_expectation_fst_const pA pB hpB (numEdges B : ℝ)
        (fun PA ↦ countAltModZero C6A L₁ L₂ (partOfEdgeAssign PA)),
      sum_expectation_snd_const pA pB hpA (numEdges A : ℝ)
        (fun PB ↦ countAltModZero C6B L₁ L₂ (partOfEdgeAssign PB)),
      hC8A, hC8B, hC6A, hC6B, hCross]
    ring

end Theorem4Expectation

/-! ### Section 2: Example 12 (`ex13_*`) Closed-Walk Counts on `1_{r × n}`
(`SC_QLDPC_QuantumJournal.tex:1190-1225`) -/

section Example13

/-- The all-ones `r × n` binary base matrix `1_{r × n}`. -/
def allOnesMatrix (r n : ℕ) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (r n : ℕ) :
    allOnesMatrix r n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
theorem allOnesMatrix_apply (r n : ℕ) (i : Fin r) (j : Fin n) :
    allOnesMatrix r n i j = 1 := by
  rw [allOnesMatrix_def]; rfl

/-- Closed-4-cycle count `n_4(r, n) = C(r, 2) * C(n, 2)` in `1_{r × n}`
(`SC_QLDPC_QuantumJournal.tex:1193`, display preceding `eq. 66`). -/
def ex13N4 (r n : ℕ) : ℕ := Nat.choose r 2 * Nat.choose n 2

theorem ex13N4_def (r n : ℕ) : ex13N4 r n = Nat.choose r 2 * Nat.choose n 2 := by rfl

/-- Closed-6-cycle count `n_6(r, n) = 6 * C(r, 3) * C(n, 3)` in `1_{r × n}`
(`SC_QLDPC_QuantumJournal.tex:1193`, display preceding `eq. 66`). -/
def ex13N6 (r n : ℕ) : ℕ := 6 * Nat.choose r 3 * Nat.choose n 3

theorem ex13N6_def (r n : ℕ) : ex13N6 r n = 6 * Nat.choose r 3 * Nat.choose n 3 := by rfl

/-- Normalized closed-8-walk count `n_8(r, n)` in `1_{r × n}`
(`eq. 66`, `SC_QLDPC_QuantumJournal.tex:1194-1202`). -/
noncomputable def ex13N8 (r n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Nat.choose r 2 : ℝ) * (Nat.choose n 2 : ℝ) +
    18 * (Nat.choose r 3 : ℝ) * (Nat.choose n 3 : ℝ) +
    72 * (Nat.choose r 4 : ℝ) * (Nat.choose n 4 : ℝ) +
    3 * ((Nat.choose r 2 : ℝ) * (Nat.choose n 3 : ℝ) +
      (Nat.choose r 3 : ℝ) * (Nat.choose n 2 : ℝ)) +
    6 * ((Nat.choose r 2 : ℝ) * (Nat.choose n 4 : ℝ) +
      (Nat.choose r 4 : ℝ) * (Nat.choose n 2 : ℝ)) +
    36 * ((Nat.choose r 3 : ℝ) * (Nat.choose n 4 : ℝ) + (Nat.choose r 4 : ℝ) * (Nat.choose n 3 : ℝ))

theorem ex13N8_def (r n : ℕ) :
    ex13N8 r n =
      (1 / 2 : ℝ) * (Nat.choose r 2 : ℝ) * (Nat.choose n 2 : ℝ) +
        18 * (Nat.choose r 3 : ℝ) * (Nat.choose n 3 : ℝ) +
        72 * (Nat.choose r 4 : ℝ) * (Nat.choose n 4 : ℝ) +
        3 * ((Nat.choose r 2 : ℝ) * (Nat.choose n 3 : ℝ) +
          (Nat.choose r 3 : ℝ) * (Nat.choose n 2 : ℝ)) +
        6 * ((Nat.choose r 2 : ℝ) * (Nat.choose n 4 : ℝ) +
          (Nat.choose r 4 : ℝ) * (Nat.choose n 2 : ℝ)) +
        36 * ((Nat.choose r 3 : ℝ) * (Nat.choose n 4 : ℝ) +
          (Nat.choose r 4 : ℝ) * (Nat.choose n 3 : ℝ)) := by rfl

private theorem choose2_real (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h2 : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have h2r : (2 : ℝ) * (Nat.choose k 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rcases k with _ | k
  · simp
  · rw [show k + 1 - 1 = k by omega] at h2r
    push_cast at h2r ⊢
    linarith

private theorem choose3_real (k : ℕ) :
    (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  rcases k with _ | _ | k
  · simp
  · norm_num [Nat.choose]
  · have hstep : Nat.choose (k + 2) 3 * 3 = (k + 2) * Nat.choose (k + 1) 2 :=
      (Nat.add_one_mul_choose_eq (k + 1) 2).symm
    have hr : (Nat.choose (k + 2) 3 : ℝ) * 3 =
        ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 1) 2 : ℝ) := by exact_mod_cast hstep
    rw [choose2_real] at hr
    push_cast at hr ⊢
    linarith

private theorem choose4_real (k : ℕ) :
    (Nat.choose k 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 24 := by
  rcases k with _ | _ | _ | k
  · simp
  · norm_num [Nat.choose]
  · norm_num [Nat.choose]
  · have hstep : Nat.choose (k + 3) 4 * 4 = (k + 3) * Nat.choose (k + 2) 3 :=
      (Nat.add_one_mul_choose_eq (k + 2) 3).symm
    have hr : (Nat.choose (k + 3) 4 : ℝ) * 4 =
        ((k + 3 : ℕ) : ℝ) * (Nat.choose (k + 2) 3 : ℝ) := by exact_mod_cast hstep
    rw [choose3_real] at hr
    push_cast at hr ⊢
    linarith

private theorem oneSideWalk4_real (k : ℕ) :
    2 * (Nat.choose k 2 : ℝ) + 12 * (Nat.choose k 3 : ℝ) + 24 * (Nat.choose k 4 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) := by
  rw [choose2_real, choose3_real, choose4_real]
  ring

/-- Factored form of `ex13N8 r n`:
`(1 / 8) * r * (r - 1) * (r^2 - 3r + 3) * n * (n - 1) * (n^2 - 3n + 3)`. -/
theorem ex13N8_eq_factor (r n : ℕ) :
    ex13N8 r n =
      (1 / 8 : ℝ) *
        (2 * (Nat.choose r 2 : ℝ) + 12 * (Nat.choose r 3 : ℝ) + 24 * (Nat.choose r 4 : ℝ)) *
        (2 * (Nat.choose n 2 : ℝ) + 12 * (Nat.choose n 3 : ℝ) + 24 * (Nat.choose n 4 : ℝ)) := by
  rw [ex13N8_def]; ring

private theorem ex13N4_cast_eq (r n : ℕ) :
    (ex13N4 r n : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  rw [ex13N4_def]
  push_cast
  rw [choose2_real, choose2_real]
  ring

private theorem mul_sub_one_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ≠ 0 ∧ (k : ℝ) - 1 ≠ 0 :=
  ⟨by exact_mod_cast (by omega : k ≠ 0),
   sub_ne_zero.mpr (by exact_mod_cast (by omega : k ≠ 1))⟩

/-- Ratio `n_8(r, n) / n_4(r, n) = (1 / 2) * (r^2 - 3r + 3) * (n^2 - 3n + 3)` for `r, n ≥ 2`. -/
theorem ex13_n8_div_n4 {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ex13N8 r n / (ex13N4 r n : ℝ) =
      (1 / 2 : ℝ) * ((r : ℝ) ^ 2 - 3 * (r : ℝ) + 3) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by
  obtain ⟨hr0, hr1⟩ := mul_sub_one_ne_zero hr
  obtain ⟨hn0, hn1⟩ := mul_sub_one_ne_zero hn
  rw [ex13N8_eq_factor, oneSideWalk4_real, oneSideWalk4_real, ex13N4_cast_eq]
  field_simp; ring

/-- Number of ordered 4-cycle candidates in `1_{r × n}` equals `4 * ex13N4 r n`. -/
theorem card_cycleCandidate_allOnes_two (r n : ℕ) :
    Nat.card (CycleCandidate (allOnesMatrix r n) 2) = 4 * ex13N4 r n := by
  classical
  let e : CycleCandidate (allOnesMatrix r n) 2 ≃
      {c : Fin n × Fin n // c.1 ≠ c.2} × {a : Fin r × Fin r // a.1 ≠ a.2} :=
    { toFun := fun C ↦
        (⟨(C.cols 0, C.cols 1), C.cols_ne_next 0⟩,
         ⟨(C.rows 0, C.rows 1), C.rows_ne_next 0⟩)
      invFun := fun ⟨⟨c, hc⟩, ⟨a, ha⟩⟩ ↦
        { hg := le_rfl
          cols := ![c.1, c.2]
          rows := ![a.1, a.2]
          cols_ne_next := fun k ↦ by fin_cases k <;> simp [hc, hc.symm]
          rows_ne_next := fun k ↦ by fin_cases k <;> simp [ha, ha.symm]
          edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
          edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _ }
      left_inv := fun C ↦ by
        rcases C with ⟨hg, cols, rows, hcn, hrn, hel, her⟩
        have hmk : ∀ (c₁ c₂ : Fin 2 → Fin n) (a₁ a₂ : Fin 2 → Fin r)
            hc₁ hc₂ ha₁ ha₂ el₁ el₂ er₁ er₂,
            c₁ = c₂ → a₁ = a₂ →
            ({ hg := hg, cols := c₁, rows := a₁, cols_ne_next := hc₁, rows_ne_next := ha₁,
               edge_left := el₁, edge_right := er₁ } : CycleCandidate (allOnesMatrix r n) 2) =
            { hg := hg, cols := c₂, rows := a₂, cols_ne_next := hc₂, rows_ne_next := ha₂,
              edge_left := el₂, edge_right := er₂ } := by
          rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl; rfl
        exact hmk _ cols _ rows _ hcn _ hrn _ hel _ her
          (funext fun k ↦ by fin_cases k <;> rfl)
          (funext fun k ↦ by fin_cases k <;> rfl)
      right_inv := fun ⟨⟨⟨c0, c1⟩, hc⟩, ⟨⟨a0, a1⟩, ha⟩⟩ ↦ rfl }
  have hpair : ∀ k : ℕ, Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = 2 * Nat.choose k 2 :=
    fun k ↦ by
      have htot := Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p.1 = p.2)
      simp only [Fintype.card_prod, Fintype.card_fin] at htot
      have hdiag : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
        let ed : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} :=
          { toFun := fun x ↦ ⟨(x, x), rfl⟩
            invFun := fun p ↦ p.1.1
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h) }
        rw [← Fintype.card_congr ed, Fintype.card_fin]
      have h2 : 2 * Nat.choose k 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      rcases k with _ | k
      · simp
      · rw [hdiag] at htot
        have hsub : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
          rw [show (k + 1) * (k + 1) = (k + 1) * k + (k + 1) by ring, Nat.add_sub_cancel]
        rw [htot, hsub, h2]
        simp
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    hpair n, hpair r, ex13N4_def]
  ring

private theorem card_distinct_triples (k : ℕ) :
    Fintype.card {f : Fin 3 → Fin k // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0} =
      6 * Nat.choose k 3 := by
  classical
  let e : {f : Fin 3 → Fin k // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0} ≃
      (a : Fin k) × (b : {b : Fin k // b ≠ a}) × {c : Fin k // c ≠ a ∧ c ≠ b.1} :=
    { toFun := fun ⟨f, h01, h12, h20⟩ ↦ ⟨f 0, ⟨f 1, h01.symm⟩, ⟨f 2, h20, h12.symm⟩⟩
      invFun := fun ⟨a, ⟨b, hba⟩, ⟨c, hca, hcb⟩⟩ ↦
        ⟨![a, b, c], hba.symm, hcb.symm, hca⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by funext i; fin_cases i <;> rfl)
      right_inv := fun ⟨a, ⟨b, _⟩, ⟨c, _⟩⟩ ↦ rfl }
  have h1 : ∀ a : Fin k, Fintype.card {b : Fin k // b ≠ a} = k - 1 := fun a ↦ by
    have := Fintype.card_subtype_compl (fun b : Fin k ↦ b = a)
    simp [Fintype.card_fin] at this ⊢
  have h2 : ∀ (a : Fin k) (b : {b : Fin k // b ≠ a}),
      Fintype.card {c : Fin k // c ≠ a ∧ c ≠ b.1} = k - 2 := fun a ⟨b, hba⟩ ↦ by
    have hdisj : (Finset.univ.filter fun c : Fin k ↦ c = a ∨ c = b).card = 2 := by
      rw [show (Finset.univ.filter fun c : Fin k ↦ c = a ∨ c = b) = {a, b} by
        ext c; simp [Finset.mem_insert, Finset.mem_singleton]]
      exact Finset.card_pair hba.symm
    have hcomp := Fintype.card_subtype_compl (fun c : Fin k ↦ c = a ∨ c = b)
    have heq : Fintype.card {c : Fin k // c ≠ a ∧ c ≠ b} =
        Fintype.card {c : Fin k // ¬(c = a ∨ c = b)} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun c ↦ not_or.symm)
    rw [heq]; simp only [Fintype.card_subtype, Fintype.card_fin] at hcomp ⊢
    omega
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hinner : ∀ a : Fin k, Fintype.card ((b : {b : Fin k // b ≠ a}) ×
      {c : Fin k // c ≠ a ∧ c ≠ b.1}) = (k - 1) * (k - 2) := fun a ↦ by
    rw [Fintype.card_sigma]
    simp only [h2 a, Finset.sum_const, Finset.card_univ, smul_eq_mul, h1 a]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h6 : 6 * Nat.choose k 3 = k * ((k - 1) * (k - 2)) := by
    have hr : (6 * Nat.choose k 3 : ℝ) = ((k * ((k - 1) * (k - 2)) : ℕ) : ℝ) := by
      have hk := choose3_real k
      rcases k with _ | _ | k
      · simp
      · simp [Nat.choose_eq_zero_of_lt]
      · rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
        push_cast at hk ⊢
        linarith
    exact_mod_cast hr
  rw [h6]

/-- Number of ordered 6-cycle candidates in `1_{r × n}` equals `6 * ex13N6 r n`. -/
theorem card_cycleCandidate_allOnes_three (r n : ℕ) :
    Nat.card (CycleCandidate (allOnesMatrix r n) 3) = 6 * ex13N6 r n := by
  classical
  let e : CycleCandidate (allOnesMatrix r n) 3 ≃
      {f : Fin 3 → Fin n // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0} ×
        {f : Fin 3 → Fin r // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 0} :=
    { toFun := fun C ↦
        (⟨C.cols, C.cols_ne_next 0, C.cols_ne_next 1, C.cols_ne_next 2⟩,
         ⟨C.rows, C.rows_ne_next 0, C.rows_ne_next 1, C.rows_ne_next 2⟩)
      invFun := fun ⟨⟨c, hc01, hc12, hc20⟩, ⟨a, ha01, ha12, ha20⟩⟩ ↦
        { hg := by omega
          cols := c
          rows := a
          cols_ne_next := fun k ↦ by fin_cases k <;> assumption
          rows_ne_next := fun k ↦ by fin_cases k <;> assumption
          edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
          edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _ }
      left_inv := fun C ↦ by
        rcases C with ⟨hg, cols, rows, _, _, _, _⟩; rfl
      right_inv := fun ⟨⟨c, _⟩, ⟨a, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_distinct_triples n, card_distinct_triples r, ex13N6_def]
  ring

private theorem card_closedWalk4 (k : ℕ) :
    ((Fintype.card {f : Fin 4 → Fin k //
        f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 0} : ℕ) : ℝ) =
      2 * (Nat.choose k 2 : ℝ) + 12 * (Nat.choose k 3 : ℝ) + 24 * (Nat.choose k 4 : ℝ) := by
  classical
  let S := {f : Fin 4 → Fin k // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 0}
  let e : S ≃
      ((a : Fin k) × ({b : Fin k // b ≠ a} × {d : Fin k // d ≠ a})) ⊕
      ((ac : {p : Fin k × Fin k // p.1 ≠ p.2}) ×
        ({b : Fin k // b ≠ ac.1.1 ∧ b ≠ ac.1.2} ×
         {d : Fin k // d ≠ ac.1.1 ∧ d ≠ ac.1.2})) :=
    { toFun := fun f ↦
        if h : f.1 0 = f.1 2 then
          Sum.inl ⟨f.1 0,
            (⟨f.1 1, f.2.1.symm⟩, ⟨f.1 3, f.2.2.2.2⟩)⟩
        else
          Sum.inr ⟨⟨(f.1 0, f.1 2), h⟩,
            (⟨f.1 1, f.2.1.symm, f.2.2.1⟩, ⟨f.1 3, f.2.2.2.2, f.2.2.2.1.symm⟩)⟩
      invFun := fun
        | Sum.inl ⟨a, ⟨b, hba⟩, ⟨d, hda⟩⟩ =>
          ⟨![a, b, a, d], hba.symm, hba, hda.symm, hda⟩
        | Sum.inr ⟨⟨⟨a, c⟩, hac⟩, ⟨b, hba, hbc⟩, ⟨d, hda, hdc⟩⟩ =>
          ⟨![a, b, c, d], hba.symm, hbc, hdc.symm, hda⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        by_cases h : f 0 = f 2
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (funext fun i ↦ by fin_cases i <;> simp [h])
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun
        | Sum.inl ⟨a, ⟨b, _⟩, ⟨d, _⟩⟩ => by simp
        | Sum.inr ⟨⟨⟨a, c⟩, hac⟩, ⟨b, _⟩, ⟨d, _⟩⟩ => by simp [hac] }
  have h1 : ∀ a : Fin k, Fintype.card {b : Fin k // b ≠ a} = k - 1 := fun a ↦ by
    have := Fintype.card_subtype_compl (fun b : Fin k ↦ b = a)
    simp [Fintype.card_fin] at this ⊢
  have h2 : ∀ ac : {p : Fin k × Fin k // p.1 ≠ p.2},
      Fintype.card {b : Fin k // b ≠ ac.1.1 ∧ b ≠ ac.1.2} = k - 2 := fun ⟨⟨a, c⟩, hac⟩ ↦ by
    have hdisj : (Finset.univ.filter fun b : Fin k ↦ b = a ∨ b = c).card = 2 := by
      rw [show (Finset.univ.filter fun b : Fin k ↦ b = a ∨ b = c) = {a, c} by
        ext b; simp [Finset.mem_insert, Finset.mem_singleton]]
      exact Finset.card_pair hac
    have hcomp := Fintype.card_subtype_compl (fun b : Fin k ↦ b = a ∨ b = c)
    have heq : Fintype.card {b : Fin k // b ≠ a ∧ b ≠ c} =
        Fintype.card {b : Fin k // ¬(b = a ∨ b = c)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_or.symm)
    rw [heq]; simp only [Fintype.card_subtype, Fintype.card_fin] at hcomp ⊢; omega
  have hpair : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
    have htot := Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p.1 = p.2)
    simp only [Fintype.card_prod, Fintype.card_fin] at htot
    have hdiag : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
      let ed : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} :=
        { toFun := fun x ↦ ⟨(x, x), rfl⟩
          invFun := fun p ↦ p.1.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h) }
      rw [← Fintype.card_congr ed, Fintype.card_fin]
    rcases k with _ | k
    · simp
    · rw [hdiag] at htot
      have hsub : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [show (k + 1) * (k + 1) = (k + 1) * k + (k + 1) by ring, Nat.add_sub_cancel]
      rw [htot, hsub]
      rfl
  have hcard : Fintype.card S = k * ((k - 1) * (k - 1)) + k * (k - 1) * ((k - 2) * (k - 2)) := by
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_prod, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hpair, smul_eq_mul]
  rw [hcard, oneSideWalk4_real]
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    push_cast
    ring

/-- Number of ordered 8-cycle candidates in `1_{r × n}` divided by `8` equals `ex13N8 r n`. -/
theorem card_cycleCandidate_allOnes_four (r n : ℕ) :
    (Nat.card (CycleCandidate (allOnesMatrix r n) 4) : ℝ) / 8 = ex13N8 r n := by
  classical
  let e : CycleCandidate (allOnesMatrix r n) 4 ≃
      {f : Fin 4 → Fin n // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 0} ×
        {f : Fin 4 → Fin r // f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧ f 3 ≠ f 0} :=
    { toFun := fun C ↦
        (⟨C.cols, C.cols_ne_next 0, C.cols_ne_next 1, C.cols_ne_next 2, C.cols_ne_next 3⟩,
         ⟨C.rows, C.rows_ne_next 0, C.rows_ne_next 1, C.rows_ne_next 2, C.rows_ne_next 3⟩)
      invFun := fun ⟨⟨c, hc01, hc12, hc23, hc30⟩, ⟨a, ha01, ha12, ha23, ha30⟩⟩ ↦
        { hg := by omega
          cols := c
          rows := a
          cols_ne_next := fun k ↦ by fin_cases k <;> assumption
          rows_ne_next := fun k ↦ by fin_cases k <;> assumption
          edge_left := fun _ ↦ allOnesMatrix_apply _ _ _ _
          edge_right := fun _ ↦ allOnesMatrix_apply _ _ _ _ }
      left_inv := fun C ↦ by
        rcases C with ⟨hg, cols, rows, _, _, _, _⟩; rfl
      right_inv := fun ⟨⟨c, _⟩, ⟨a, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.cast_mul, card_closedWalk4 n, card_closedWalk4 r, ex13N8_eq_factor]
  ring

/-- Concrete evaluations of `ex13N8` on `(2,2)`, `(3,3)`, `(3,7)`, `(3,8)`, and `(4,4)`,
exhibiting the fractional `.5` values for non-backtracking 8-walks divided by `8`. -/
theorem ex13N8_concrete_values :
    ex13N8 2 2 = (1 / 2 : ℝ) ∧
    ex13N8 3 3 = (81 / 2 : ℝ) ∧
    ex13N8 3 7 = (5859 / 2 : ℝ) ∧
    ex13N8 3 8 = (5418 : ℝ) ∧
    ex13N8 4 4 = (882 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [ex13N8_def]; norm_num [Nat.choose]

/-- Weight `w₁(r, n) = (2 / 3) * (r - 2) * (n - 2)` from `eq. (67)`. -/
noncomputable def ex13W1 (r n : ℕ) : ℝ := (2 / 3 : ℝ) * ((r : ℝ) - 2) * ((n : ℝ) - 2)

theorem ex13W1_def (r n : ℕ) :
    ex13W1 r n = (2 / 3 : ℝ) * ((r : ℝ) - 2) * ((n : ℝ) - 2) := by rfl

/-- Weight `w₂(r, n) = (1 / 2) * (r^2 - 3r + 3) * (n^2 - 3n + 3)` from `eq. (67)`. -/
noncomputable def ex13W2 (r n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((r : ℝ) ^ 2 - 3 * (r : ℝ) + 3) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3)

theorem ex13W2_def (r n : ℕ) :
    ex13W2 r n =
      (1 / 2 : ℝ) * ((r : ℝ) ^ 2 - 3 * (r : ℝ) + 3) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by rfl

/-- Weight `w₃(r, n) = 4 * (n + r) / (r * (r - 1) * n * (n - 1))` from `eq. (67)`. -/
noncomputable def ex13W3 (r n : ℕ) : ℝ :=
  4 * ((n : ℝ) + (r : ℝ)) / ((r : ℝ) * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1))

theorem ex13W3_def (r n : ℕ) :
    ex13W3 r n =
      4 * ((n : ℝ) + (r : ℝ)) / ((r : ℝ) * ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- Weight `w₄(r, n) = 4 / ((r - 1) * (n - 1))` from `eq. (67)`. -/
noncomputable def ex13W4 (r n : ℕ) : ℝ := 4 / (((r : ℝ) - 1) * ((n : ℝ) - 1))

theorem ex13W4_def (r n : ℕ) :
    ex13W4 r n = 4 / (((r : ℝ) - 1) * ((n : ℝ) - 1)) := by rfl

theorem ex13_w1_eq {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    (ex13N6 r n : ℝ) / (ex13N4 r n : ℝ) = ex13W1 r n := by
  obtain ⟨hr0, hr1⟩ := mul_sub_one_ne_zero hr
  obtain ⟨hn0, hn1⟩ := mul_sub_one_ne_zero hn
  rw [ex13N6_def, ex13N4_cast_eq, ex13W1_def]
  push_cast
  rw [choose3_real, choose3_real]
  field_simp; ring

theorem ex13_w2_eq {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ex13N8 r n / (ex13N4 r n : ℝ) = ex13W2 r n :=
  ex13_n8_div_n4 hr hn

theorem ex13_w3_eq {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    ((n + r : ℕ) : ℝ) / (ex13N4 r n : ℝ) = ex13W3 r n := by
  obtain ⟨hr0, hr1⟩ := mul_sub_one_ne_zero hr
  obtain ⟨hn0, hn1⟩ := mul_sub_one_ne_zero hn
  rw [ex13N4_cast_eq, ex13W3_def]
  push_cast
  field_simp

theorem ex13_w4_eq {r n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) :
    (numEdges (allOnesMatrix r n) : ℝ) / (ex13N4 r n : ℝ) = ex13W4 r n := by
  obtain ⟨hr0, hr1⟩ := mul_sub_one_ne_zero hr
  obtain ⟨hn0, hn1⟩ := mul_sub_one_ne_zero hn
  have hnum : numEdges (allOnesMatrix r n) = r * n := by
    simp [numEdges_def, allOnesMatrix_apply]
  rw [hnum, ex13N4_cast_eq, ex13W4_def]
  push_cast
  field_simp

end Example13

/-! ### Section 3: Small-Coupling Counterexample and Joint Non-Vacuity for Theorem 4 -/
section Theorem4Witnesses

private theorem coeff2D_unif_pow4 (k : ℤ) :
    coeff2D ((charPoly 1 0 (fun _ : Fin 2 × Fin 1 ↦ (1 / 2 : ℝ)) *
      charPolyInv 1 0 (fun _ : Fin 2 × Fin 1 ↦ (1 / 2 : ℝ))) ^ 4) k 0 =
      ((Finset.univ.filter fun xy : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) ↦
        (∑ i : Fin 4, (((xy.1 i : ℕ) : ℤ) - ((xy.2 i : ℕ) : ℤ))) = k).card : ℝ) *
        (1 / 256 : ℝ) := by
  rw [coeff2D_pow_mul_inv]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num only
  let eqv : ((Fin 4 → Fin 2 × Fin 1) × (Fin 4 → Fin 2 × Fin 1)) ≃
      ((Fin 4 → Fin 2) × (Fin 4 → Fin 2)) :=
    ⟨fun ⟨x, y⟩ ↦ (fun i ↦ (x i).1, fun i ↦ (y i).1),
     fun ⟨x, y⟩ ↦ (fun i ↦ (x i, 0), fun i ↦ (y i, 0)),
     fun ⟨_, _⟩ ↦ by ext i <;> simp, fun ⟨_, _⟩ ↦ by ext i <;> rfl⟩
  rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv eqv.symm _ (fun xy ↦
    if (∑ i : Fin 4, (((xy.1 i).1 : ℤ) - ((xy.2 i).1 : ℤ))) = k ∧
        (∑ i : Fin 4, (((xy.1 i).2 : ℤ) - ((xy.2 i).2 : ℤ))) = 0 then (1 / 256 : ℝ) else 0)
    (fun _ ↦ rfl)]
  simp only [eqv, Equiv.coe_fn_symm_mk, sub_self, Finset.sum_const_zero, and_true,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem smallC8_isEdgeSimple (C : CycleCandidate (allOnesMatrix 3 4) 4)
    (hc : C.cols = ![0, 1, 2, 3]) (hr : C.rows = ![0, 1, 0, 2]) : C.IsEdgeSimple := by
  rw [CycleCandidate.isEdgeSimple_def]
  have hidx : ∀ k : Fin 4, C.nextIdx k = k + 1 := fun k ↦ by fin_cases k <;> rfl
  rintro (a | a) (b | b) hab <;> fin_cases a <;> fin_cases b <;>
    simp only [CycleCandidate.edgeList_inl, CycleCandidate.edgeList_inr, Subtype.mk.injEq,
      Prod.mk.injEq, hidx, hc, hr] at hab <;>
    first | rfl | exact absurd hab (by decide)

/-- **Modular wrap-around counterexample to Theorem 4 (`L₁ ≤ 4 * m₁`)**: for `m₁ = 1, m₂ = 0,
L₁ = 4, L₂ = 1`, uniform `p = 1/2`, and edge-simple `C` on `1_{3×4}`, `2 * 1 < 4`, `¬(4 * 1 < 4)`,
and `P[altSum2DMod = (0,0)] = 9/32 ≠ 35/128 = coeff2D ((f f̄)^4) 0 0`. -/
theorem counterexample_theorem4_small_coupling :
    let p : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1 / 2
    let C : CycleCandidate (allOnesMatrix 3 4) 4 := ⟨by omega, ![0, 1, 2, 3], ![0, 1, 0, 2],
      by decide, by decide, fun _ ↦ allOnesMatrix_apply _ _ _ _,
      fun _ ↦ allOnesMatrix_apply _ _ _ _⟩
    2 * 1 < 4 ∧ ¬(4 * 1 < 4) ∧ C.IsEdgeSimple ∧ (∑ P : BaseEdge (allOnesMatrix 3 4) → Fin 2 ×
      Fin 1, if C.altSum2DMod 4 1 (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
        (9 / 32 : ℝ) ∧ coeff2D ((charPoly 1 0 p * charPolyInv 1 0 p) ^ 4) 0 0 = (35 / 128 : ℝ) ∧
      (9 / 32 : ℝ) ≠ (35 / 128 : ℝ) := by
  intro p C
  have hsimple : C.IsEdgeSimple := smallC8_isEdgeSimple C rfl rfl
  have hp : ∑ _x : Fin 2 × Fin 1, p _x = 1 := by simp only [p]; norm_num
  have hc : ∀ (k : ℤ) (c : ℕ), (Finset.univ.filter fun xy : (Fin 4 → Fin 2) × (Fin 4 → Fin 2) ↦
      (∑ i : Fin 4, (((xy.1 i : ℕ) : ℤ) - ((xy.2 i : ℕ) : ℤ))) = k).card = c →
      coeff2D ((charPoly 1 0 p * charPolyInv 1 0 p) ^ 4) k 0 = (c : ℝ) / 256 := fun k c h ↦ by
    rw [coeff2D_unif_pow4, h]; ring
  have hc0 : coeff2D ((charPoly 1 0 p * charPolyInv 1 0 p) ^ 4) 0 0 = (35 / 128 : ℝ) := by
    rw [hc 0 70 (by decide)]; norm_num
  have hprob : (∑ P : BaseEdge (allOnesMatrix 3 4) → Fin 2 × Fin 1,
      if C.altSum2DMod 4 1 (partOfEdgeAssign P) = (0, 0) then assignProb p P else 0) =
      (9 / 32 : ℝ) := by
    rw [trail_probability_mod_zero (L₁ := 4) (L₂ := 1) C hsimple p hp]
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, mul_zero, neg_zero, mul_one]
    rw [show Finset.Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} by decide,
      show Finset.Icc (0 : ℤ) 0 = {0} by decide]
    simp only [Finset.sum_singleton, Int.cast_zero, and_true]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [show ((-4 : ℤ) : ZMod 4) = 0 by decide, show ((-3 : ℤ) : ZMod 4) ≠ 0 by decide,
      show ((-2 : ℤ) : ZMod 4) ≠ 0 by decide, show ((-1 : ℤ) : ZMod 4) ≠ 0 by decide,
      show ((1 : ℤ) : ZMod 4) ≠ 0 by decide, show ((2 : ℤ) : ZMod 4) ≠ 0 by decide,
      show ((3 : ℤ) : ZMod 4) ≠ 0 by decide, show ((4 : ℤ) : ZMod 4) = 0 by decide,
      ↓reduceIte, hc (-4) 1 (by decide), hc0, hc 4 1 (by decide)]; norm_num
  exact ⟨by decide, by decide, hsimple, hprob, hc0, by norm_num⟩

/-- Joint-hypothesis non-vacuity witness for `theorem4_expectation_polynomial` on
`A = B = 1_{3×4}`, `(m₁, m₂) = (1, 1)`, `(L₁, L₂) = (5, 5)`, nonempty `C4, C6, C8`, `p = 1/4`. -/
theorem theorem4_expectation_polynomial_nonvacuous :
    let A := allOnesMatrix 3 4
    let c4 : CycleCandidate A 2 := ⟨by omega, ![0, 1], ![0, 1], by decide, by decide,
      fun _ ↦ allOnesMatrix_apply _ _ _ _, fun _ ↦ allOnesMatrix_apply _ _ _ _⟩
    let c6 : CycleCandidate A 3 := ⟨by omega, ![0, 1, 2], ![0, 1, 2], by decide, by decide,
      fun _ ↦ allOnesMatrix_apply _ _ _ _, fun _ ↦ allOnesMatrix_apply _ _ _ _⟩
    let c8 : CycleCandidate A 4 := ⟨by omega, ![0, 1, 2, 3], ![0, 1, 0, 2], by decide, by decide,
      fun _ ↦ allOnesMatrix_apply _ _ _ _, fun _ ↦ allOnesMatrix_apply _ _ _ _⟩
    let p : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4
    let f := charPoly 1 1 p; let fb := charPolyInv 1 1 p
    let s4 := (({c4} : Finset _).card : ℝ); let s6 := (({c6} : Finset _).card : ℝ)
    let s8 := (({c8} : Finset _).card : ℝ)
    ({c4} : Finset _).Nonempty ∧ ({c6} : Finset _).Nonempty ∧ ({c8} : Finset _).Nonempty ∧
    (∀ C ∈ ({c8} : Finset (CycleCandidate A 4)), C.IsEdgeSimple) ∧ 4 * 1 < 5 ∧ ∑ x, p x = 1 ∧
    ((∑ PA : BaseEdge A → Fin 2 × Fin 2, ∑ PB : BaseEdge A → Fin 2 × Fin 2, assignProb p PA *
      assignProb p PB * (lemma2N6 {c6} {c6} 5 5 (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      s6 * (4 + 3 : ℝ) * coeff2D ((f * fb) ^ 3) 0 0 +
      s6 * (4 + 3 : ℝ) * coeff2D ((f * fb) ^ 3) 0 0 ∧
     (∑ PA : BaseEdge A → Fin 2 × Fin 2, ∑ PB : BaseEdge A → Fin 2 × Fin 2, assignProb p PA *
      assignProb p PB * (lemma2N8Repaired {c4} {c6} {c8} {c4} {c6} {c8} 5 5
        (partOfEdgeAssign PA) (partOfEdgeAssign PB) : ℝ)) =
      s8 * (4 + 3 : ℝ) * coeff2D ((f * fb) ^ 4) 0 0 +
      s8 * (4 + 3 : ℝ) * coeff2D ((f * fb) ^ 4) 0 0 +
      30 * (s6 * (numEdges A : ℝ) * coeff2D ((f * fb) ^ 3) 0 0 +
        s6 * (numEdges A : ℝ) * coeff2D ((f * fb) ^ 3) 0 0) +
      248 * s4 * s4 * coeff2D ((f * fb) ^ 2 * (f * fb) ^ 2) 0 0) := by
  intro A c4 c6 c8 p f fb _ _ _
  have h8 : ∀ C ∈ ({c8} : Finset (CycleCandidate A 4)), C.IsEdgeSimple := fun C hC ↦ by
    rw [Finset.mem_singleton.mp hC]; exact smallC8_isEdgeSimple c8 rfl rfl
  have hp : ∑ _x : Fin 2 × Fin 2, p _x = 1 := by simp only [p]; norm_num
  exact ⟨⟨c4, Finset.mem_singleton_self c4⟩, ⟨c6, Finset.mem_singleton_self c6⟩,
    ⟨c8, Finset.mem_singleton_self c8⟩, h8, by decide, hp,
    theorem4_expectation_polynomial {c4} {c6} {c8} {c4} {c6} {c8} h8 h8 (by decide) (by decide)
      p p hp hp⟩
end Theorem4Witnesses
end Papers.arxiv_2305_00137
