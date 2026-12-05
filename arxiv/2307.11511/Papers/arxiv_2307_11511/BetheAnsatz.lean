module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v1), https://arxiv.org/abs/2307.11511v1, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.TransferMatrixIntegrability

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.BigOperators

/-!
# Analytical Bethe Ansatz, Twisted Equations, and Apparent-Pole Cancellation

Formalizes Section 2.3 (`\eqref{simult1}`–`\eqref{shiftconjecture}`) of `arXiv:2307.11511v1`:
Bethe factors (`\eqref{AB1B2}`–`\eqref{CB3B4}`), the dressed and twisted transfer-matrix
eigenvalue formulas `\eqref{TQtwist}` and `\eqref{TQ}`, `shiftEigval`, `h1Val`/`h2Val`,
`SatisfiesTwistedBAE`, periodicity and crossing symmetries (`(402)`, `(410)`), root-shift
invariances (`(431)`, `(436)`), and apparent-pole residue cancellation (`residueLevel1`,
`residueLevel2`) under standard Lean axioms.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v1`, Section 2.3
  `\eqref{simult1}`–`\eqref{shiftconjecture}` and Section 2.4 `(473)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_11511

open Complex Filter
open scoped BigOperators Topology

/-! ### Bethe factors, eigenvalue ansatz, and twisted Bethe ansatz equations -/

/-- Level-1 leading Bethe factor $A(u)$ (`\eqref{AB1B2}`). -/
def betheA (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) : ℂ :=
  ∏ j : Fin m₁, sinh (u - u1 j + I * γ) / sinh (u - u1 j - I * γ)
theorem betheA_def (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) : betheA γ u1 =
    fun u ↦ ∏ j : Fin m₁, sinh (u - u1 j + I * γ) / sinh (u - u1 j - I * γ) := by rfl
@[simp] theorem betheA_apply (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) :
    betheA γ u1 u = ∏ j : Fin m₁, sinh (u - u1 j + I * γ) / sinh (u - u1 j - I * γ) := by rfl

/-- First middle Bethe factor $B_1(u)$ (`\eqref{AB1B2}`). -/
def betheB1 (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ :=
  (∏ j : Fin m₁, sinh (u - u1 j - 3 * I * γ) / sinh (u - u1 j - I * γ)) *
    ∏ j : Fin m₂, sinh (u - u2 j) / sinh (u - u2 j - 2 * I * γ)
theorem betheB1_def (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    betheB1 γ u1 u2 = fun u ↦
      (∏ j : Fin m₁, sinh (u - u1 j - 3 * I * γ) / sinh (u - u1 j - I * γ)) *
        ∏ j : Fin m₂, sinh (u - u2 j) / sinh (u - u2 j - 2 * I * γ) := by rfl
@[simp] theorem betheB1_apply (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB1 γ u1 u2 u = (∏ j : Fin m₁, sinh (u - u1 j - 3 * I * γ) / sinh (u - u1 j - I * γ)) *
      ∏ j : Fin m₂, sinh (u - u2 j) / sinh (u - u2 j - 2 * I * γ) := by rfl

/-- Second middle Bethe factor $B_2(u)$ (`\eqref{AB1B2}`). -/
def betheB2 (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ := ∏ j : Fin m₂,
  2 * cosh ((u - u2 j) / 2) * sinh ((u - u2 j - 4 * I * γ) / 2) / sinh (u - u2 j - 2 * I * γ)
theorem betheB2_def (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) : betheB2 γ u2 = fun u ↦ ∏ j : Fin m₂,
    2 * cosh ((u - u2 j) / 2) * sinh ((u - u2 j - 4 * I * γ) / 2) /
      sinh (u - u2 j - 2 * I * γ) := by rfl
@[simp] theorem betheB2_apply (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB2 γ u2 u = ∏ j : Fin m₂, 2 * cosh ((u - u2 j) / 2) *
      sinh ((u - u2 j - 4 * I * γ) / 2) / sinh (u - u2 j - 2 * I * γ) := by rfl

/-- Negated-root Bethe factor $\bar{A}(u)$ (`(393)`). -/
def betheBarA (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) : ℂ := betheA γ (-u1) u
theorem betheBarA_def (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) :
    betheBarA γ u1 = betheA γ (-u1) := by rfl
@[simp] theorem betheBarA_apply (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) :
    betheBarA γ u1 u = ∏ j : Fin m₁, sinh (u + u1 j + I * γ) / sinh (u + u1 j - I * γ) := by
  simp only [betheBarA, betheA_apply, Pi.neg_apply, sub_neg_eq_add]

/-- Negated-root Bethe factor $\bar{B}_1(u)$ (`(394)`–`(396)`). -/
def betheBarB1 (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ :=
  betheB1 γ (-u1) (-u2) u
theorem betheBarB1_def (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    betheBarB1 γ u1 u2 = betheB1 γ (-u1) (-u2) := by rfl
@[simp] theorem betheBarB1_apply (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ)
    (u : ℂ) : betheBarB1 γ u1 u2 u =
      (∏ j : Fin m₁, sinh (u + u1 j - 3 * I * γ) / sinh (u + u1 j - I * γ)) *
        ∏ j : Fin m₂, sinh (u + u2 j) / sinh (u + u2 j - 2 * I * γ) := by
  simp only [betheBarB1, betheB1_apply, Pi.neg_apply, sub_neg_eq_add]

/-- Negated-root Bethe factor $\bar{B}_2(u)$ (`(397)`). -/
def betheBarB2 (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ := betheB2 γ (-u2) u
theorem betheBarB2_def (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) :
    betheBarB2 γ u2 = betheB2 γ (-u2) := by rfl
@[simp] theorem betheBarB2_apply (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheBarB2 γ u2 u = ∏ j : Fin m₂, 2 * cosh ((u + u2 j) / 2) *
      sinh ((u + u2 j - 4 * I * γ) / 2) / sinh (u + u2 j - 2 * I * γ) := by
  simp only [betheBarB2, betheB2_apply, Pi.neg_apply, sub_neg_eq_add]

/-- Crossing-reflected Bethe factor $C(u) = \bar{A}(4i\gamma - u)$ (`\eqref{CB3B4}`). -/
def betheC (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) : ℂ := betheBarA γ u1 (4 * I * γ - u)
theorem betheC_def (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) :
    betheC γ u1 = fun u ↦ betheBarA γ u1 (4 * I * γ - u) := by rfl
@[simp] theorem betheC_apply (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) : betheC γ u1 u =
    ∏ j : Fin m₁, sinh (4 * I * γ - u + u1 j + I * γ) /
      sinh (4 * I * γ - u + u1 j - I * γ) := by
  rw [betheC]; exact betheBarA_apply γ u1 (4 * I * γ - u)

/-- Third middle Bethe factor $B_3(u) = \bar{B}_2(4i\gamma - u)$ (`\eqref{CB3B4}`). -/
def betheB3 (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ := betheBarB2 γ u2 (4 * I * γ - u)
theorem betheB3_def (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) :
    betheB3 γ u2 = fun u ↦ betheBarB2 γ u2 (4 * I * γ - u) := by rfl
@[simp] theorem betheB3_apply (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB3 γ u2 u = ∏ j : Fin m₂, 2 * cosh ((4 * I * γ - u + u2 j) / 2) *
      sinh ((4 * I * γ - u + u2 j - 4 * I * γ) / 2) /
      sinh (4 * I * γ - u + u2 j - 2 * I * γ) := by
  rw [betheB3]; exact betheBarB2_apply γ u2 (4 * I * γ - u)

/-- Fourth middle Bethe factor $B_4(u) = \bar{B}_1(4i\gamma - u)$ (`\eqref{CB3B4}`). -/
def betheB4 (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ :=
  betheBarB1 γ u1 u2 (4 * I * γ - u)
theorem betheB4_def (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    betheB4 γ u1 u2 = fun u ↦ betheBarB1 γ u1 u2 (4 * I * γ - u) := by rfl
@[simp] theorem betheB4_apply (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB4 γ u1 u2 u = (∏ j : Fin m₁, sinh (4 * I * γ - u + u1 j - 3 * I * γ) /
      sinh (4 * I * γ - u + u1 j - I * γ)) * ∏ j : Fin m₂, sinh (4 * I * γ - u + u2 j) /
        sinh (4 * I * γ - u + u2 j - 2 * I * γ) := by
  rw [betheB4]; exact betheBarB1_apply γ u1 u2 (4 * I * γ - u)

/-- Dressed transfer-matrix eigenvalue ansatz (`\eqref{TQtwist2}`). -/
def dressedTransferEigval (γ a b₁ b₂ b₃ b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ :=
  (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * (a * betheA γ u1 u) +
    (4 * sinh (u - 4 * I * γ) * sinh u) ^ L * (b₁ * betheB1 γ u1 u2 u + b₂ * betheB2 γ u2 u +
      b₃ * betheB3 γ u2 u + b₄ * betheB4 γ u1 u2 u) +
    (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * (c * betheC γ u1 u)
theorem dressedTransferEigval_def (γ a b₁ b₂ b₃ b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) : dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 =
      fun u ↦ (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * (a * betheA γ u1 u) +
        (4 * sinh (u - 4 * I * γ) * sinh u) ^ L * (b₁ * betheB1 γ u1 u2 u +
          b₂ * betheB2 γ u2 u + b₃ * betheB3 γ u2 u + b₄ * betheB4 γ u1 u2 u) +
        (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * (c * betheC γ u1 u) := by rfl
@[simp] theorem dressedTransferEigval_apply (γ a b₁ b₂ b₃ b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    dressedTransferEigval γ a b₁ b₂ b₃ b₄ c L u1 u2 u =
      (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * (a * betheA γ u1 u) +
        (4 * sinh (u - 4 * I * γ) * sinh u) ^ L * (b₁ * betheB1 γ u1 u2 u +
          b₂ * betheB2 γ u2 u + b₃ * betheB3 γ u2 u + b₄ * betheB4 γ u1 u2 u) +
        (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * (c * betheC γ u1 u) := by rfl

/-- Twisted transfer-matrix eigenvalue $\Lambda(u)$ (`\eqref{TQtwist}`). -/
def transferEigval (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : ℂ :=
  dressedTransferEigval γ (exp (I * φ₁)) (exp (I * φ₂)) 1 1 (exp (-I * φ₂)) (exp (-I * φ₁))
    L u1 u2 u
theorem transferEigval_def (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) : transferEigval γ φ₁ φ₂ L u1 u2 =
      dressedTransferEigval γ (exp (I * φ₁)) (exp (I * φ₂)) 1 1 (exp (-I * φ₂)) (exp (-I * φ₁))
        L u1 u2 := by rfl
@[simp] theorem transferEigval_apply (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : transferEigval γ φ₁ φ₂ L u1 u2 u =
      (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * (exp (I * φ₁) * betheA γ u1 u) +
        (4 * sinh (u - 4 * I * γ) * sinh u) ^ L * (exp (I * φ₂) * betheB1 γ u1 u2 u +
          betheB2 γ u2 u + betheB3 γ u2 u + exp (-I * φ₂) * betheB4 γ u1 u2 u) +
        (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * (exp (-I * φ₁) * betheC γ u1 u) := by
  simp only [transferEigval, dressedTransferEigval_apply, one_mul]

/-- Untwisted specialization `\eqref{TQ}` of `transferEigval` at `φ₁ = φ₂ = 0`. -/
theorem transferEigval_zero_twists (γ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) : transferEigval γ 0 0 L u1 u2 u =
      (4 * sinh (u - 2 * I * γ) * sinh (u - 4 * I * γ)) ^ L * betheA γ u1 u +
        (4 * sinh (u - 4 * I * γ) * sinh u) ^ L *
          (betheB1 γ u1 u2 u + betheB2 γ u2 u + betheB3 γ u2 u + betheB4 γ u1 u2 u) +
        (4 * sinh (u - 2 * I * γ) * sinh u) ^ L * betheC γ u1 u := by
  simp only [transferEigval_apply, mul_zero, Complex.exp_zero, one_mul]

/-- One-site translation eigenvalue $e^{iP}$ parameterized by level-1 Bethe roots (`(473)`). -/
def shiftEigval (γ φ₁ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) : ℂ :=
  exp (I * φ₁) * ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ)
theorem shiftEigval_def (γ φ₁ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) : shiftEigval γ φ₁ u1 =
    exp (I * φ₁) * ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ) := by rfl
@[simp] theorem shiftEigval_apply (γ φ₁ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) : shiftEigval γ φ₁ u1 =
    exp (I * φ₁) * ∏ k : Fin m₁, sinh (u1 k - I * γ) / sinh (u1 k + I * γ) := by rfl

/-- First $U(1)$ generator eigenvalue $h_1 = L - m_1$ (`\eqref{hvals}`). -/
def h1Val (L m₁ : ℕ) : ℤ := (L : ℤ) - (m₁ : ℤ)
theorem h1Val_def (L m₁ : ℕ) : h1Val L m₁ = (L : ℤ) - (m₁ : ℤ) := by rfl
@[simp] theorem h1Val_apply (L m₁ : ℕ) : h1Val L m₁ = (L : ℤ) - (m₁ : ℤ) := by rfl

/-- Second $U(1)$ generator eigenvalue $h_2 = m_1 - m_2$ (`\eqref{hvals}`). -/
def h2Val (m₁ m₂ : ℕ) : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
theorem h2Val_def (m₁ m₂ : ℕ) : h2Val m₁ m₂ = (m₁ : ℤ) - (m₂ : ℤ) := by rfl
@[simp] theorem h2Val_apply (m₁ m₂ : ℕ) : h2Val m₁ m₂ = (m₁ : ℤ) - (m₂ : ℤ) := by rfl

/-- Bethe-root sector bound $L \ge m_1 \ge m_2 \ge 0$ (`\eqref{NumBRConstraint}`). -/
def betheRootSectorBound (L m₁ m₂ : ℕ) : Prop := m₂ ≤ m₁ ∧ m₁ ≤ L
theorem betheRootSectorBound_def (L m₁ m₂ : ℕ) :
    betheRootSectorBound L m₁ m₂ = (m₂ ≤ m₁ ∧ m₁ ≤ L) := by rfl
@[simp] theorem betheRootSectorBound_iff (L m₁ m₂ : ℕ) :
    betheRootSectorBound L m₁ m₂ ↔ m₂ ≤ m₁ ∧ m₁ ≤ L := by exact Iff.rfl

theorem h1Val_nonneg {L m₁ m₂ : ℕ} (h : betheRootSectorBound L m₁ m₂) : 0 ≤ h1Val L m₁ := by
  have := h.2; simp only [h1Val_apply]; omega
theorem h2Val_nonneg {L m₁ m₂ : ℕ} (h : betheRootSectorBound L m₁ m₂) : 0 ≤ h2Val m₁ m₂ := by
  have := h.1; simp only [h2Val_apply]; omega

/-- Nested twisted Bethe ansatz equations (`\eqref{Twisted_BAE}`). -/
def SatisfiesTwistedBAE (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) : Prop :=
  (∀ j : Fin m₁, (sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L = exp (I * (φ₂ - φ₁)) *
    (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) /
      sinh (u1 j - u1 k + 2 * I * γ)) *
    ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ)) ∧
  (∀ j : Fin m₂, (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) =
    exp (-I * φ₂) * ∏ k ∈ Finset.univ.erase j,
      sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh ((u2 j - u2 k + 2 * I * γ) / 2))
theorem SatisfiesTwistedBAE_def (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) : SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2 =
      ((∀ j : Fin m₁, (sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L = exp (I * (φ₂ - φ₁)) *
        (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) /
          sinh (u1 j - u1 k + 2 * I * γ)) *
        ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ)) ∧
      (∀ j : Fin m₂, (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) =
        exp (-I * φ₂) * ∏ k ∈ Finset.univ.erase j,
          sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh ((u2 j - u2 k + 2 * I * γ) / 2))) := by rfl
@[simp] theorem SatisfiesTwistedBAE_iff (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) : SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2 ↔
      (∀ j : Fin m₁, (sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L = exp (I * (φ₂ - φ₁)) *
        (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) /
          sinh (u1 j - u1 k + 2 * I * γ)) *
        ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ)) ∧
      (∀ j : Fin m₂, (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) =
        exp (-I * φ₂) * ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2) /
          sinh ((u2 j - u2 k + 2 * I * γ) / 2)) := by exact Iff.rfl

/-! ### Periodicity, crossing symmetry, and Bethe-root shift invariances -/

private theorem sinh_sub_pi_I (z : ℂ) : sinh (z - Real.pi * I) = -sinh z := by
  have h := Complex.sinh_add_pi_mul_I (z - Real.pi * I)
  rw [sub_add_cancel] at h; exact neg_eq_iff_eq_neg.mp h.symm

private theorem sinh_div_shift_pi_I {a b c d : ℂ}
    (h : (a = c + Real.pi * I ∧ b = d + Real.pi * I) ∨
      (a = c - Real.pi * I ∧ b = d - Real.pi * I)) : sinh a / sinh b = sinh c / sinh d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Complex.sinh_add_pi_mul_I, Complex.sinh_add_pi_mul_I, neg_div_neg_eq]
  · rw [sinh_sub_pi_I, sinh_sub_pi_I, neg_div_neg_eq]

private theorem sinh_div_shift_two_pi_I {a b c d : ℂ}
    (h : (a = c + 2 * Real.pi * I ∧ b = d + 2 * Real.pi * I) ∨
      (a = c - 2 * Real.pi * I ∧ b = d - 2 * Real.pi * I)) : sinh a / sinh b = sinh c / sinh d := by
  have hp (z : ℂ) : sinh (z + 2 * Real.pi * I) = sinh z := by
    rw [show z + 2 * Real.pi * I = (z + Real.pi * I) + Real.pi * I by ring,
      Complex.sinh_add_pi_mul_I, Complex.sinh_add_pi_mul_I, neg_neg]
  have hm (z : ℂ) : sinh (z - 2 * Real.pi * I) = sinh z := by
    rw [show z - 2 * Real.pi * I = (z - Real.pi * I) - Real.pi * I by ring,
      sinh_sub_pi_I, sinh_sub_pi_I, neg_neg]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hp, hm]

/-- Numerator identity transforming $B_2(u)$ into $\sinh$-difference form. -/
theorem betheB2_numerator_eq (γ a : ℂ) :
    2 * cosh (a / 2) * sinh ((a - 4 * I * γ) / 2) = sinh (a - 2 * I * γ) - sinh (2 * I * γ) := by
  rw [show a - 2 * I * γ = a / 2 + (a - 4 * I * γ) / 2 by ring,
    show 2 * I * γ = a / 2 - (a - 4 * I * γ) / 2 by ring, Complex.sinh_add, Complex.sinh_sub]; ring

/-- Numerator identity transforming $B_3(u)$ into $\sinh$-sum form. -/
theorem betheB3_numerator_eq (γ a : ℂ) :
    2 * cosh ((a - 4 * I * γ) / 2) * sinh (a / 2) = sinh (a - 2 * I * γ) + sinh (2 * I * γ) := by
  rw [show a - 2 * I * γ = (a - 4 * I * γ) / 2 + a / 2 by ring,
    show 2 * I * γ = a / 2 - (a - 4 * I * γ) / 2 by ring, Complex.sinh_add, Complex.sinh_sub]; ring

/-- Product rewriting $B_3(u)$ into shifted $\sinh$-sum form. -/
theorem betheB3_apply_sinh (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) : betheB3 γ u2 u =
    ∏ j : Fin m₂,
      (sinh (u - u2 j - 2 * I * γ) + sinh (2 * I * γ)) / sinh (u - u2 j - 2 * I * γ) := by
  rw [betheB3_apply]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hn : 2 * cosh ((4 * I * γ - u + u2 j) / 2) * sinh ((4 * I * γ - u + u2 j - 4 * I * γ) / 2) =
      -(sinh (u - u2 j - 2 * I * γ) + sinh (2 * I * γ)) := by
    rw [show (4 * I * γ - u + u2 j) / 2 = -((u - u2 j - 4 * I * γ) / 2) by ring,
      show (4 * I * γ - u + u2 j - 4 * I * γ) / 2 = -((u - u2 j) / 2) by ring,
      Complex.cosh_neg, Complex.sinh_neg, mul_neg, betheB3_numerator_eq]
  rw [hn, show 4 * I * γ - u + u2 j - 2 * I * γ = -(u - u2 j - 2 * I * γ) by ring,
    Complex.sinh_neg, neg_div_neg_eq]

private theorem sinh_shift_pi_sign (s : ℂ) {x y : ℂ}
    (h : x = y + Real.pi * I ∨ x = y - Real.pi * I) :
    (sinh x - s) / sinh x = (sinh y + s) / sinh y := by
  rcases h with rfl | rfl
  · rw [Complex.sinh_add_pi_mul_I, show -sinh y - s = -(sinh y + s) by ring, neg_div_neg_eq]
  · rw [sinh_sub_pi_I, show -sinh y - s = -(sinh y + s) by ring, neg_div_neg_eq]

/-- Shifting `u` by $i\pi$ exchanges $B_2(u)$ and $B_3(u)$. -/
theorem betheB2_add_pi_I (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB2 γ u2 (u + Real.pi * I) = betheB3 γ u2 u := by
  rw [betheB2_apply, betheB3_apply_sinh]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [betheB2_numerator_eq]; exact sinh_shift_pi_sign _ (Or.inl (by ring))

/-- Shifting `u` by $i\pi$ exchanges $B_3(u)$ and $B_2(u)$. -/
theorem betheB3_add_pi_I (γ : ℂ) {m₂ : ℕ} (u2 : Fin m₂ → ℂ) (u : ℂ) :
    betheB3 γ u2 (u + Real.pi * I) = betheB2 γ u2 u := by
  rw [betheB3_apply_sinh, betheB2_apply]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [betheB2_numerator_eq]; exact (sinh_shift_pi_sign _ (Or.inr (by ring))).symm

/-- $i\pi$-periodicity of `dressedTransferEigval` when $b_2 = b_3$. -/
theorem dressedTransferEigval_periodicity (γ a b₁ b b₄ c : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    dressedTransferEigval γ a b₁ b b b₄ c L u1 u2 (u + Real.pi * I) =
      dressedTransferEigval γ a b₁ b b b₄ c L u1 u2 u := by
  have hA : betheA γ u1 (u + Real.pi * I) = betheA γ u1 u := by
    rw [betheA_apply, betheA_apply]
    exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)
  have hB1 : betheB1 γ u1 u2 (u + Real.pi * I) = betheB1 γ u1 u2 u := by
    rw [betheB1_apply, betheB1_apply]; congr 1 <;>
      exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)
  have hC : betheC γ u1 (u + Real.pi * I) = betheC γ u1 u := by
    rw [betheC_apply, betheC_apply]
    exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
  have hB4 : betheB4 γ u1 u2 (u + Real.pi * I) = betheB4 γ u1 u2 u := by
    rw [betheB4_apply, betheB4_apply]; congr 1 <;>
      exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
  simp only [dressedTransferEigval_apply]
  rw [show u + Real.pi * I - 2 * I * γ = (u - 2 * I * γ) + Real.pi * I by ring,
    show u + Real.pi * I - 4 * I * γ = (u - 4 * I * γ) + Real.pi * I by ring,
    Complex.sinh_add_pi_mul_I, Complex.sinh_add_pi_mul_I, Complex.sinh_add_pi_mul_I,
    hA, hB1, betheB2_add_pi_I, betheB3_add_pi_I, hB4, hC]; ring

/-- $i\pi$-periodicity $\Lambda(u + i\pi) = \Lambda(u)$ (`(410)`). -/
theorem transferEigval_periodicity (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    transferEigval γ φ₁ φ₂ L u1 u2 (u + Real.pi * I) = transferEigval γ φ₁ φ₂ L u1 u2 u :=
  dressedTransferEigval_periodicity γ _ _ 1 _ _ L u1 u2 u

/-- Crossing symmetry of the twisted transfer-matrix eigenvalue (`(402)`). -/
theorem transferEigval_crossing (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    transferEigval γ φ₁ φ₂ L (-u1) (-u2) u =
      transferEigval γ (-φ₁) (-φ₂) L u1 u2 (4 * I * γ - u) := by
  simp only [transferEigval_apply, betheC_def, betheBarA_def, betheB3_def, betheBarB2_def,
    betheB4_def, betheBarB1_def, sub_sub_cancel, neg_neg, mul_neg]
  rw [show 4 * I * γ - u - 2 * I * γ = -(u - 2 * I * γ) by ring,
    show 4 * I * γ - u - 4 * I * γ = -u by ring, show 4 * I * γ - u = -(u - 4 * I * γ) by ring,
    Complex.sinh_neg, Complex.sinh_neg, Complex.sinh_neg]; ring

/-- Untwisted crossing symmetry $\bar{\Lambda}(u) = \Lambda(4i\gamma - u)$ (`(402)`). -/
theorem transferEigval_crossing_zero_twists (γ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    transferEigval γ 0 0 L (-u1) (-u2) u = transferEigval γ 0 0 L u1 u2 (4 * I * γ - u) := by
  simpa using transferEigval_crossing γ 0 0 L u1 u2 u

/-- Simultaneous $i\pi$ shift of all type-2 Bethe roots leaves $\Lambda(u)$ invariant (`(436)`). -/
theorem transferEigval_shift_all_u2 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (u : ℂ) :
    transferEigval γ φ₁ φ₂ L u1 (fun j ↦ u2 j + Real.pi * I) u =
      transferEigval γ φ₁ φ₂ L u1 u2 u := by
  have hB1 : betheB1 γ u1 (fun j ↦ u2 j + Real.pi * I) u = betheB1 γ u1 u2 u := by
    rw [betheB1_apply, betheB1_apply]; congr 1
    exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
  have hB2 : betheB2 γ (fun j ↦ u2 j + Real.pi * I) u = betheB3 γ u2 u := by
    rw [betheB2_apply, betheB3_apply_sinh]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [betheB2_numerator_eq]; exact sinh_shift_pi_sign _ (Or.inr (by ring))
  have hB3 : betheB3 γ (fun j ↦ u2 j + Real.pi * I) u = betheB2 γ u2 u := by
    rw [betheB3_apply_sinh, betheB2_apply]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [betheB2_numerator_eq]; exact (sinh_shift_pi_sign _ (Or.inl (by ring))).symm
  have hB4 : betheB4 γ u1 (fun j ↦ u2 j + Real.pi * I) u = betheB4 γ u1 u2 u := by
    rw [betheB4_apply, betheB4_apply]; congr 1
    exact Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)
  simp only [transferEigval_apply, hB1, hB2, hB3, hB4]; ring

/-- Invariance of `SatisfiesTwistedBAE` under shifting one type-1 root by $i\pi$ (`(431)`). -/
theorem satisfiesTwistedBAE_shift_single_u1 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (i : Fin m₁) :
    SatisfiesTwistedBAE γ φ₁ φ₂ L (Function.update u1 i (u1 i + Real.pi * I)) u2 ↔
      SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2 := by
  simp only [SatisfiesTwistedBAE_iff]
  refine and_congr (Iff.of_eq (forall_congr fun j ↦ ?_)) (Iff.of_eq (forall_congr fun j ↦ ?_))
  · by_cases hij : j = i
    · subst hij; simp only [Function.update_self]
      rw [sinh_div_shift_pi_I (c := u1 j - I * γ) (d := u1 j + I * γ) (Or.inl ⟨by ring, by ring⟩)]
      refine congrArg₂ (· = ·) rfl (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
        (Finset.prod_congr rfl fun k hk ↦ ?_))
        (Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)))
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      exact sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)
    · simp only [Function.update_of_ne hij]
      refine congrArg₂ (· = ·) rfl (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
        (Finset.prod_congr rfl fun k _ ↦ ?_)) rfl)
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self]
        exact sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
      · rw [Function.update_of_ne hki]
  · refine congrArg₂ (· = ·) (Finset.prod_congr rfl fun k _ ↦ ?_) rfl
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]
      exact sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
    · rw [Function.update_of_ne hki]

/-- Invariance of `SatisfiesTwistedBAE` under shifting one type-2 root by $2i\pi$ (`(431)`). -/
theorem satisfiesTwistedBAE_shift_single_u2 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (i : Fin m₂) :
    SatisfiesTwistedBAE γ φ₁ φ₂ L u1 (Function.update u2 i (u2 i + 2 * Real.pi * I)) ↔
      SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2 := by
  simp only [SatisfiesTwistedBAE_iff]
  refine and_congr (Iff.of_eq (forall_congr fun j ↦ ?_)) (Iff.of_eq (forall_congr fun j ↦ ?_))
  · refine congrArg₂ (· = ·) rfl (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ ↦ ?_))
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]
      exact sinh_div_shift_two_pi_I (Or.inr ⟨by ring, by ring⟩)
    · rw [Function.update_of_ne hki]
  · by_cases hij : j = i
    · subst hij; simp only [Function.update_self]
      refine congrArg₂ (· = ·)
        (Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_two_pi_I (Or.inl ⟨by ring, by ring⟩))
        (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k hk ↦ ?_))
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      exact sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩)
    · simp only [Function.update_of_ne hij]
      refine congrArg₂ (· = ·) rfl (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ ↦ ?_))
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self]
        exact sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)
      · rw [Function.update_of_ne hki]

/-- Invariance of `SatisfiesTwistedBAE` under shifting all type-2 roots by $i\pi$ (`(436)`). -/
theorem satisfiesTwistedBAE_shift_all_u2 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) :
    SatisfiesTwistedBAE γ φ₁ φ₂ L u1 (fun j ↦ u2 j + Real.pi * I) ↔
      SatisfiesTwistedBAE γ φ₁ φ₂ L u1 u2 := by
  simp only [SatisfiesTwistedBAE_iff]
  refine and_congr (Iff.of_eq (forall_congr fun j ↦ ?_)) (Iff.of_eq (forall_congr fun j ↦ ?_))
  · refine congrArg₂ (· = ·) rfl (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦
      sinh_div_shift_pi_I (Or.inr ⟨by ring, by ring⟩)))
  · refine congrArg₂ (· = ·)
      (Finset.prod_congr rfl fun _ _ ↦ sinh_div_shift_pi_I (Or.inl ⟨by ring, by ring⟩))
      (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ ↦ by
        rw [show (u2 j + Real.pi * I - (u2 k + Real.pi * I) - 2 * I * γ) / 2 =
            (u2 j - u2 k - 2 * I * γ) / 2 by ring,
          show (u2 j + Real.pi * I - (u2 k + Real.pi * I) + 2 * I * γ) / 2 =
            (u2 j - u2 k + 2 * I * γ) / 2 by ring]))

/-! ### Apparent-pole residue cancellation -/

/-- Apparent-pole residue of `transferEigval γ φ₁ φ₂ L u1 u2` at `u = u1 j + I * γ`. -/
def residueLevel1 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₁) : ℂ :=
  (4 * sinh (u1 j - I * γ) * sinh (u1 j - 3 * I * γ)) ^ L * exp (I * φ₁) * sinh (2 * I * γ) *
      (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k)) -
    (4 * sinh (u1 j - 3 * I * γ) * sinh (u1 j + I * γ)) ^ L * exp (I * φ₂) * sinh (2 * I * γ) *
      (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k)) *
      ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ)
theorem residueLevel1_def (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₁) : residueLevel1 γ φ₁ φ₂ L u1 u2 j =
      (4 * sinh (u1 j - I * γ) * sinh (u1 j - 3 * I * γ)) ^ L * exp (I * φ₁) * sinh (2 * I * γ) *
          (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k)) -
        (4 * sinh (u1 j - 3 * I * γ) * sinh (u1 j + I * γ)) ^ L * exp (I * φ₂) *
          sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j,
            sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k)) *
          ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ) := by rfl
@[simp] theorem residueLevel1_apply (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₁) : residueLevel1 γ φ₁ φ₂ L u1 u2 j =
      (4 * sinh (u1 j - I * γ) * sinh (u1 j - 3 * I * γ)) ^ L * exp (I * φ₁) * sinh (2 * I * γ) *
          (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k)) -
        (4 * sinh (u1 j - 3 * I * γ) * sinh (u1 j + I * γ)) ^ L * exp (I * φ₂) *
          sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j,
            sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k)) *
          ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ) := by rfl

/-- Reduced apparent-pole residue factor of the middle bracket at `u = u2 j + 2 * I * γ`. -/
def residueLevel2 (γ φ₂ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂) : ℂ :=
  exp (I * φ₂) * sinh (2 * I * γ) *
      (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) *
      (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) -
    sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k + 2 * I * γ) / 2) *
      sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh (u2 j - u2 k)) +
    sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k - 2 * I * γ) / 2) *
      sinh ((u2 j - u2 k + 2 * I * γ) / 2) / sinh (u2 j - u2 k)) -
    exp (-I * φ₂) * sinh (2 * I * γ) *
      (∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) *
      (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k - 2 * I * γ) / sinh (u2 j - u2 k))
theorem residueLevel2_def (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂) : residueLevel2 γ φ₂ u1 u2 j =
      exp (I * φ₂) * sinh (2 * I * γ) * (∏ k : Fin m₁,
        sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) * (∏ k ∈ Finset.univ.erase j,
          sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) -
        sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k + 2 * I * γ) / 2) *
          sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh (u2 j - u2 k)) +
        sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k - 2 * I * γ) / 2) *
          sinh ((u2 j - u2 k + 2 * I * γ) / 2) / sinh (u2 j - u2 k)) -
        exp (-I * φ₂) * sinh (2 * I * γ) * (∏ k : Fin m₁,
          sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) * (∏ k ∈ Finset.univ.erase j,
            sinh (u2 j - u2 k - 2 * I * γ) / sinh (u2 j - u2 k)) := by rfl
@[simp] theorem residueLevel2_apply (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂) : residueLevel2 γ φ₂ u1 u2 j =
      exp (I * φ₂) * sinh (2 * I * γ) * (∏ k : Fin m₁,
        sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) * (∏ k ∈ Finset.univ.erase j,
          sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) -
        sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k + 2 * I * γ) / 2) *
          sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh (u2 j - u2 k)) +
        sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k - 2 * I * γ) / 2) *
          sinh ((u2 j - u2 k + 2 * I * γ) / 2) / sinh (u2 j - u2 k)) -
        exp (-I * φ₂) * sinh (2 * I * γ) * (∏ k : Fin m₁,
          sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) * (∏ k ∈ Finset.univ.erase j,
            sinh (u2 j - u2 k - 2 * I * γ) / sinh (u2 j - u2 k)) := by rfl

private theorem sinh_neg_div_neg {a b x y : ℂ} (ha : a = -x) (hb : b = -y) :
    sinh a / sinh b = sinh x / sinh y := by
  subst ha hb; rw [Complex.sinh_neg, Complex.sinh_neg, neg_div_neg_eq]

private theorem betheB4_apply_sub (γ : ℂ) {m₁ m₂ : ℕ} (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ)
    (u : ℂ) : betheB4 γ u1 u2 u =
      (∏ j : Fin m₁, sinh (u - (u1 j + I * γ)) / sinh (u - (u1 j + 3 * I * γ))) *
        ∏ j : Fin m₂, sinh (u - (u2 j + 4 * I * γ)) / sinh (u - (u2 j + 2 * I * γ)) := by
  rw [betheB4_apply]; congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦
    sinh_neg_div_neg (by ring) (by ring)

private theorem betheC_apply_sub (γ : ℂ) {m₁ : ℕ} (u1 : Fin m₁ → ℂ) (u : ℂ) : betheC γ u1 u =
    ∏ j : Fin m₁, sinh (u - (u1 j + 5 * I * γ)) / sinh (u - (u1 j + 3 * I * γ)) := by
  rw [betheC_apply]; exact Finset.prod_congr rfl fun _ _ ↦ sinh_neg_div_neg (by ring) (by ring)

private theorem tendsto_sub_nhdsNE (p : ℂ) :
    Tendsto (fun u : ℂ ↦ u - p) (𝓝[≠] p) (𝓝 0) := by
  have hca : ContinuousAt (fun u : ℂ ↦ u - p) p := (continuous_sub_right p).continuousAt
  simpa only [sub_self] using hca.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))

private theorem tendsto_sub_div_sinh_nhdsNE (p : ℂ) :
    Tendsto (fun u : ℂ ↦ (u - p) / sinh (u - p)) (𝓝[≠] p) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℂ ↦ t⁻¹ * sinh t) (𝓝[≠] 0) (𝓝 1) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp (by simpa using Complex.hasDerivAt_sinh 0)
    simpa only [smul_eq_mul, zero_add, Complex.sinh_zero, sub_zero] using hs
  have hdiv : Tendsto (fun t : ℂ ↦ t / sinh t) (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hslope.inv₀ one_ne_zero; simp only [inv_one, _root_.mul_inv_rev, inv_inv] at hinv
    exact hinv.congr fun t ↦ mul_comm (sinh t)⁻¹ t
  exact hdiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_sub_nhdsNE p)
    (eventually_nhdsWithin_of_forall fun _ hu ↦ sub_ne_zero.mpr hu))

private theorem tendsto_sub_mul_zero {f : ℂ → ℂ} {p L : ℂ}
    (hf : Tendsto f (𝓝[≠] p) (𝓝 L)) : Tendsto (fun u ↦ (u - p) * f u) (𝓝[≠] p) (𝓝 0) := by
  simpa only [zero_mul] using (tendsto_sub_nhdsNE p).mul hf

private theorem tendsto_sinh_sub_ne (c p : ℂ) :
    Tendsto (fun u : ℂ ↦ sinh (u - c)) (𝓝[≠] p) (𝓝 (sinh (p - c))) :=
  (Complex.continuous_sinh.continuousAt.tendsto.comp
    (continuous_sub_right c).continuousAt.tendsto).mono_left nhdsWithin_le_nhds

private theorem tendsto_prod_sinh_sub {n : ℕ} (s : Finset (Fin n)) (a b : Fin n → ℂ) (p : ℂ)
    (hb : ∀ k ∈ s, sinh (p - b k) ≠ 0) : Tendsto (fun u ↦ ∏ k ∈ s, sinh (u - a k) /
      sinh (u - b k)) (𝓝[≠] p) (𝓝 (∏ k ∈ s, sinh (p - a k) / sinh (p - b k))) :=
  tendsto_finsetProd s fun k hk ↦
    (tendsto_sinh_sub_ne (a k) p).div (tendsto_sinh_sub_ne (b k) p) (hb k hk)

private theorem tendsto_prod_sinh_shift {n : ℕ} (s : Finset (Fin n)) (b : Fin n → ℂ) (c p : ℂ)
    (hb : ∀ k ∈ s, sinh (p - b k) ≠ 0) : Tendsto (fun u ↦ ∏ k ∈ s, (sinh (u - b k) + c) /
      sinh (u - b k)) (𝓝[≠] p) (𝓝 (∏ k ∈ s, (sinh (p - b k) + c) / sinh (p - b k))) :=
  tendsto_finsetProd s fun k hk ↦ ((tendsto_sinh_sub_ne (b k) p).add
    (tendsto_const_nhds (x := c))).div (tendsto_sinh_sub_ne (b k) p) (hb k hk)

private theorem tendsto_sub_mul_prod_sinh_sub {n : ℕ} (j : Fin n) (a b : Fin n → ℂ) (p : ℂ)
    (hbj : b j = p) (hb : ∀ k ∈ Finset.univ.erase j, sinh (p - b k) ≠ 0) :
    Tendsto (fun u ↦ (u - p) * ∏ k : Fin n, sinh (u - a k) / sinh (u - b k)) (𝓝[≠] p)
      (𝓝 (sinh (p - a j) * ∏ k ∈ Finset.univ.erase j, sinh (p - a k) / sinh (p - b k))) := by
  have hj0 : Tendsto (fun u ↦ (u - p) * (sinh (u - a j) / sinh (u - b j))) (𝓝[≠] p)
      (𝓝 (sinh (p - a j))) := by
    have h1 : Tendsto (fun u ↦ sinh (u - a j) * ((u - p) / sinh (u - p))) (𝓝[≠] p)
        (𝓝 (sinh (p - a j))) := by
      simpa only [mul_one] using (tendsto_sinh_sub_ne (a j) p).mul (tendsto_sub_div_sinh_nhdsNE p)
    exact h1.congr fun u ↦ by rw [hbj]; ring
  exact (hj0.mul (tendsto_prod_sinh_sub (Finset.univ.erase j) a b p hb)).congr fun u ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc]

private theorem tendsto_sub_mul_prod_sinh_shift {n : ℕ} (j : Fin n) (b : Fin n → ℂ) (c p : ℂ)
    (hbj : b j = p) (hb : ∀ k ∈ Finset.univ.erase j, sinh (p - b k) ≠ 0) :
    Tendsto (fun u ↦ (u - p) * ∏ k : Fin n, (sinh (u - b k) + c) / sinh (u - b k)) (𝓝[≠] p)
      (𝓝 (c * ∏ k ∈ Finset.univ.erase j, (sinh (p - b k) + c) / sinh (p - b k))) := by
  have hj0 : Tendsto (fun u ↦ (u - p) * ((sinh (u - b j) + c) / sinh (u - b j))) (𝓝[≠] p)
      (𝓝 c) := by
    have h1 : Tendsto (fun u ↦ (sinh (u - b j) + c) * ((u - p) / sinh (u - p))) (𝓝[≠] p)
        (𝓝 c) := by
      simpa only [hbj, sub_self, Complex.sinh_zero, zero_add, mul_one] using
        ((tendsto_sinh_sub_ne (b j) p).add (tendsto_const_nhds (x := c))).mul
          (tendsto_sub_div_sinh_nhdsNE p)
    exact h1.congr fun u ↦ by rw [hbj]; ring
  exact (hj0.mul (tendsto_prod_sinh_shift (Finset.univ.erase j) b c p hb)).congr fun u ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_assoc]

private theorem tendsto_sub_mul_transferEigval_of {γ φ₁ φ₂ p : ℂ} {L m₁ m₂ : ℕ}
    {u1 : Fin m₁ → ℂ} {u2 : Fin m₂ → ℂ} {lA lB1 lB2 lB3 lB4 lC : ℂ}
    (hA : Tendsto (fun u ↦ (u - p) * betheA γ u1 u) (𝓝[≠] p) (𝓝 lA))
    (hB1 : Tendsto (fun u ↦ (u - p) * betheB1 γ u1 u2 u) (𝓝[≠] p) (𝓝 lB1))
    (hB2 : Tendsto (fun u ↦ (u - p) * betheB2 γ u2 u) (𝓝[≠] p) (𝓝 lB2))
    (hB3 : Tendsto (fun u ↦ (u - p) * betheB3 γ u2 u) (𝓝[≠] p) (𝓝 lB3))
    (hB4 : Tendsto (fun u ↦ (u - p) * betheB4 γ u1 u2 u) (𝓝[≠] p) (𝓝 lB4))
    (hC : Tendsto (fun u ↦ (u - p) * betheC γ u1 u) (𝓝[≠] p) (𝓝 lC)) :
    Tendsto (fun u : ℂ ↦ (u - p) * transferEigval γ φ₁ φ₂ L u1 u2 u) (𝓝[≠] p)
      (𝓝 ((4 * sinh (p - 2 * I * γ) * sinh (p - 4 * I * γ)) ^ L * (exp (I * φ₁) * lA) +
        (4 * sinh (p - 4 * I * γ) * sinh p) ^ L * (exp (I * φ₂) * lB1 + lB2 + lB3 +
          exp (-I * φ₂) * lB4) +
        (4 * sinh (p - 2 * I * γ) * sinh p) ^ L * (exp (-I * φ₁) * lC))) := by
  have hp0 : Tendsto (fun u : ℂ ↦ sinh u) (𝓝[≠] p) (𝓝 (sinh p)) := by
    simpa only [sub_zero] using tendsto_sinh_sub_ne 0 p
  have hpA := (((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_sinh_sub_ne (2 * I * γ) p)).mul
    (tendsto_sinh_sub_ne (4 * I * γ) p)).pow L
  have hpB := (((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_sinh_sub_ne (4 * I * γ) p)).mul
    hp0).pow L
  have hpC := (((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_sinh_sub_ne (2 * I * γ) p)).mul
    hp0).pow L
  exact (((hpA.mul (tendsto_const_nhds.mul hA)).add (hpB.mul ((((tendsto_const_nhds.mul hB1).add
    hB2).add hB3).add (tendsto_const_nhds.mul hB4)))).add
    (hpC.mul (tendsto_const_nhds.mul hC))).congr fun u ↦ by rw [transferEigval_apply]; ring

/-- Residue limit of `(u - (u1 j + I * γ)) * transferEigval ... u` at `u = u1 j + I * γ`. -/
theorem tendsto_sub_mul_transferEigval_level1 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₁)
    (hd1 : ∀ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k) ≠ 0)
    (hd2 : ∀ k : Fin m₁, sinh (u1 j - u1 k - 2 * I * γ) ≠ 0)
    (hd3 : ∀ k : Fin m₂, sinh (u1 j - u2 k - I * γ) ≠ 0) :
    Tendsto (fun u : ℂ ↦ (u - (u1 j + I * γ)) * transferEigval γ φ₁ φ₂ L u1 u2 u)
      (𝓝[≠] (u1 j + I * γ)) (𝓝 (residueLevel1 γ φ₁ φ₂ L u1 u2 j)) := by
  let p : ℂ := u1 j + I * γ
  have hA : Tendsto (fun u ↦ (u - p) * betheA γ u1 u) (𝓝[≠] p) (𝓝 (sinh (2 * I * γ) *
      ∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k))) := by
    have h0 := tendsto_sub_mul_prod_sinh_sub j (fun k ↦ u1 k - I * γ) (fun k ↦ u1 k + I * γ) p rfl
      fun k hk ↦ by simpa only [p, add_sub_add_right_eq_sub] using hd1 k hk
    refine (h0.congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [betheA_apply]; congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show u - (u1 k - I * γ) = u - u1 k + I * γ by ring, sub_sub]
    · rw [show p - (u1 j - I * γ) = 2 * I * γ by dsimp [p]; ring]; congr 1
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show p - (u1 k - I * γ) = u1 j - u1 k + 2 * I * γ by dsimp [p]; ring,
          show p - (u1 k + I * γ) = u1 j - u1 k by dsimp [p]; ring]
  have hB1 : Tendsto (fun u ↦ (u - p) * betheB1 γ u1 u2 u) (𝓝[≠] p) (𝓝 ((-sinh (2 * I * γ) *
      ∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k)) *
      ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ))) := by
    have h1 := tendsto_sub_mul_prod_sinh_sub j (fun k ↦ u1 k + 3 * I * γ) (fun k ↦ u1 k + I * γ) p
      rfl fun k hk ↦ by simpa only [p, add_sub_add_right_eq_sub] using hd1 k hk
    have h2 := tendsto_prod_sinh_sub Finset.univ u2 (fun k ↦ u2 k + 2 * I * γ) p fun k _ ↦ by
      rw [show p - (u2 k + 2 * I * γ) = u1 j - u2 k - I * γ by dsimp [p]; ring]; exact hd3 k
    refine ((h1.mul h2).congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [betheB1_apply, mul_assoc]; simp only [sub_sub]
    · congr 1
      · rw [show p - (u1 j + 3 * I * γ) = -(2 * I * γ) by dsimp [p]; ring, Complex.sinh_neg]
        congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
          rw [show p - (u1 k + 3 * I * γ) = u1 j - u1 k - 2 * I * γ by dsimp [p]; ring,
            show p - (u1 k + I * γ) = u1 j - u1 k by dsimp [p]; ring]
      · exact Finset.prod_congr rfl fun k _ ↦ by
          rw [show p - u2 k = u1 j - u2 k + I * γ by dsimp [p]; ring,
            show p - (u2 k + 2 * I * γ) = u1 j - u2 k - I * γ by dsimp [p]; ring]
  have hd3p : ∀ k ∈ Finset.univ, sinh (p - (u2 k + 2 * I * γ)) ≠ 0 := fun k _ ↦ by
    rw [show p - (u2 k + 2 * I * γ) = u1 j - u2 k - I * γ by dsimp [p]; ring]; exact hd3 k
  have hB2 : Tendsto (fun u ↦ (u - p) * betheB2 γ u2 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero (tendsto_prod_sinh_shift Finset.univ (fun k ↦ u2 k + 2 * I * γ)
      (-sinh (2 * I * γ)) p hd3p)).congr fun u ↦ by
      rw [betheB2_apply]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [betheB2_numerator_eq, sub_sub]; simp only [sub_eq_add_neg]
  have hB3 : Tendsto (fun u ↦ (u - p) * betheB3 γ u2 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero (tendsto_prod_sinh_shift Finset.univ (fun k ↦ u2 k + 2 * I * γ)
      (sinh (2 * I * γ)) p hd3p)).congr fun u ↦ by
      rw [betheB3_apply_sinh]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [sub_sub]
  have hB4 : Tendsto (fun u ↦ (u - p) * betheB4 γ u1 u2 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero ((tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k + I * γ)
      (fun k ↦ u1 k + 3 * I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + 3 * I * γ) = u1 j - u1 k - 2 * I * γ by dsimp [p]; ring]
        exact hd2 k).mul
      (tendsto_prod_sinh_sub Finset.univ (fun k ↦ u2 k + 4 * I * γ) (fun k ↦ u2 k + 2 * I * γ) p
        hd3p))).congr fun u ↦ by rw [betheB4_apply_sub]
  have hC : Tendsto (fun u ↦ (u - p) * betheC γ u1 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero (tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k + 5 * I * γ)
      (fun k ↦ u1 k + 3 * I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + 3 * I * γ) = u1 j - u1 k - 2 * I * γ by dsimp [p]; ring]
        exact hd2 k)).congr fun u ↦ by rw [betheC_apply_sub]
  refine (tendsto_sub_mul_transferEigval_of hA hB1 hB2 hB3 hB4 hC).trans_eq (congrArg 𝓝 ?_)
  rw [residueLevel1_apply, show p - 2 * I * γ = u1 j - I * γ by dsimp [p]; ring,
    show p - 4 * I * γ = u1 j - 3 * I * γ by dsimp [p]; ring]; ring

/-- Vanishing of `residueLevel1` is equivalent to the `j`-th level-1 twisted BAE. -/
theorem residueLevel1_eq_zero_iff (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₁)
    (hγ : sinh (2 * I * γ) ≠ 0) (h3 : sinh (u1 j - 3 * I * γ) ≠ 0)
    (h1p : sinh (u1 j + I * γ) ≠ 0) (hd1 : ∀ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k) ≠ 0)
    (hd2 : ∀ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) ≠ 0) :
    residueLevel1 γ φ₁ φ₂ L u1 u2 j = 0 ↔
      (sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L =
        exp (I * (φ₂ - φ₁)) * (∏ k ∈ Finset.univ.erase j,
          sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k + 2 * I * γ)) *
          ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ) := by
  have hcprod : (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) /
      sinh (u1 j - u1 k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ div_ne_zero (hd2 k hk) (hd1 k hk)
  have hC : (4 * sinh (u1 j - 3 * I * γ)) ^ L * sinh (2 * I * γ) * (sinh (u1 j + I * γ)) ^ L *
      exp (I * φ₁) * (∏ k ∈ Finset.univ.erase j,
        sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero L (mul_ne_zero (by norm_num) h3)) hγ) (pow_ne_zero L h1p))
      (Complex.exp_ne_zero _)) hcprod
  have hmul1 : (4 * sinh (u1 j - I * γ) * sinh (u1 j - 3 * I * γ)) ^ L =
      (4 * sinh (u1 j - 3 * I * γ)) ^ L * (sinh (u1 j + I * γ)) ^ L *
        (sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp [h1p]
  have hmul2 : (4 * sinh (u1 j - 3 * I * γ) * sinh (u1 j + I * γ)) ^ L =
      (4 * sinh (u1 j - 3 * I * γ)) ^ L * (sinh (u1 j + I * γ)) ^ L := by rw [← mul_pow]
  have hprod : (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k)) *
      (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k + 2 * I * γ)) =
      ∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k hk ↦ by field_simp [hd2 k hk]
  have hexp : exp (I * φ₁) * exp (I * (φ₂ - φ₁)) = exp (I * φ₂) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hfact : residueLevel1 γ φ₁ φ₂ L u1 u2 j =
      ((4 * sinh (u1 j - 3 * I * γ)) ^ L * sinh (2 * I * γ) * (sinh (u1 j + I * γ)) ^ L *
          exp (I * φ₁) * (∏ k ∈ Finset.univ.erase j,
            sinh (u1 j - u1 k + 2 * I * γ) / sinh (u1 j - u1 k))) *
        ((sinh (u1 j - I * γ) / sinh (u1 j + I * γ)) ^ L - exp (I * (φ₂ - φ₁)) *
          (∏ k ∈ Finset.univ.erase j,
            sinh (u1 j - u1 k - 2 * I * γ) / sinh (u1 j - u1 k + 2 * I * γ)) *
          ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) / sinh (u1 j - u2 k - I * γ)) := by
    rw [residueLevel1_apply, hmul1, hmul2, mul_sub]; refine congrArg₂ (· - ·) (by ring) ?_
    calc _ = ((4 * sinh (u1 j - 3 * I * γ)) ^ L * (sinh (u1 j + I * γ)) ^ L) * exp (I * φ₂) *
            sinh (2 * I * γ) * (∏ k ∈ Finset.univ.erase j, sinh (u1 j - u1 k - 2 * I * γ) /
              sinh (u1 j - u1 k)) * ∏ k : Fin m₂, sinh (u1 j - u2 k + I * γ) /
                sinh (u1 j - u2 k - I * γ) := by ring
      _ = _ := by rw [← hexp, ← hprod]; ring
  rw [hfact, mul_eq_zero, or_iff_right hC, sub_eq_zero]

/-- Residue limit of `(u - (u2 j + 2 * I * γ)) * transferEigval ... u` at `u = u2 j + 2 * I * γ`. -/
theorem tendsto_sub_mul_transferEigval_level2 (γ φ₁ φ₂ : ℂ) (L : ℕ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂)
    (hd1 : ∀ k : Fin m₁, sinh (u2 j - u1 k + I * γ) ≠ 0)
    (hd2 : ∀ k : Fin m₁, sinh (u2 j - u1 k - I * γ) ≠ 0)
    (hd3 : ∀ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k) ≠ 0) :
    Tendsto (fun u : ℂ ↦ (u - (u2 j + 2 * I * γ)) * transferEigval γ φ₁ φ₂ L u1 u2 u)
      (𝓝[≠] (u2 j + 2 * I * γ))
      (𝓝 ((4 * sinh (u2 j - 2 * I * γ) * sinh (u2 j + 2 * I * γ)) ^ L *
        residueLevel2 γ φ₂ u1 u2 j)) := by
  let p : ℂ := u2 j + 2 * I * γ
  have hA : Tendsto (fun u ↦ (u - p) * betheA γ u1 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero (tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k - I * γ)
      (fun k ↦ u1 k + I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + I * γ) = u2 j - u1 k + I * γ by dsimp [p]; ring]
        exact hd1 k)).congr fun u ↦ by
      rw [betheA_apply]; congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show u - (u1 k - I * γ) = u - u1 k + I * γ by ring, sub_sub]
  have hC : Tendsto (fun u ↦ (u - p) * betheC γ u1 u) (𝓝[≠] p) (𝓝 0) :=
    (tendsto_sub_mul_zero (tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k + 5 * I * γ)
      (fun k ↦ u1 k + 3 * I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + 3 * I * γ) = u2 j - u1 k - I * γ by dsimp [p]; ring]
        exact hd2 k)).congr fun u ↦ by rw [betheC_apply_sub]
  have hB1 : Tendsto (fun u ↦ (u - p) * betheB1 γ u1 u2 u) (𝓝[≠] p)
      (𝓝 ((∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) *
        (sinh (2 * I * γ) * ∏ k ∈ Finset.univ.erase j,
          sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)))) := by
    have h1 := tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k + 3 * I * γ)
      (fun k ↦ u1 k + I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + I * γ) = u2 j - u1 k + I * γ by dsimp [p]; ring]; exact hd1 k
    have h2 := tendsto_sub_mul_prod_sinh_sub j u2 (fun k ↦ u2 k + 2 * I * γ) p rfl fun k hk ↦ by
      simpa only [p, add_sub_add_right_eq_sub] using hd3 k hk
    refine ((h1.mul h2).congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [betheB1_apply]; simp only [sub_sub]; ring
    · congr 1
      · exact Finset.prod_congr rfl fun k _ ↦ by
          rw [show p - (u1 k + 3 * I * γ) = u2 j - u1 k - I * γ by dsimp [p]; ring,
            show p - (u1 k + I * γ) = u2 j - u1 k + I * γ by dsimp [p]; ring]
      · rw [show p - u2 j = 2 * I * γ by dsimp [p]; ring]; congr 1
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [show p - u2 k = u2 j - u2 k + 2 * I * γ by dsimp [p]; ring,
            show p - (u2 k + 2 * I * γ) = u2 j - u2 k by dsimp [p]; ring]
  have hd3p : ∀ k ∈ Finset.univ.erase j, sinh (p - (u2 k + 2 * I * γ)) ≠ 0 := fun k hk ↦ by
    simpa only [p, add_sub_add_right_eq_sub] using hd3 k hk
  have hB2 : Tendsto (fun u ↦ (u - p) * betheB2 γ u2 u) (𝓝[≠] p)
      (𝓝 (-sinh (2 * I * γ) * ∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k + 2 * I * γ) / 2) *
        sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh (u2 j - u2 k))) := by
    have h0 := tendsto_sub_mul_prod_sinh_shift j (fun k ↦ u2 k + 2 * I * γ) (-sinh (2 * I * γ)) p
      rfl hd3p
    refine (h0.congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [betheB2_apply]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [betheB2_numerator_eq, sub_sub]; simp only [sub_eq_add_neg]
    · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        have hn := betheB2_numerator_eq γ (u2 j - u2 k + 2 * I * γ)
        rw [show u2 j - u2 k + 2 * I * γ - 4 * I * γ = u2 j - u2 k - 2 * I * γ by ring,
          show u2 j - u2 k + 2 * I * γ - 2 * I * γ = u2 j - u2 k by ring] at hn
        rw [show p - (u2 k + 2 * I * γ) = u2 j - u2 k by dsimp [p]; ring, ← sub_eq_add_neg, hn]
  have hB3 : Tendsto (fun u ↦ (u - p) * betheB3 γ u2 u) (𝓝[≠] p)
      (𝓝 (sinh (2 * I * γ) * ∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k - 2 * I * γ) / 2) *
        sinh ((u2 j - u2 k + 2 * I * γ) / 2) / sinh (u2 j - u2 k))) := by
    have h0 := tendsto_sub_mul_prod_sinh_shift j (fun k ↦ u2 k + 2 * I * γ) (sinh (2 * I * γ)) p
      rfl hd3p
    refine (h0.congr fun u ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · rw [betheB3_apply_sinh]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by rw [sub_sub]
    · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        have hn := betheB3_numerator_eq γ (u2 j - u2 k + 2 * I * γ)
        rw [show u2 j - u2 k + 2 * I * γ - 4 * I * γ = u2 j - u2 k - 2 * I * γ by ring,
          show u2 j - u2 k + 2 * I * γ - 2 * I * γ = u2 j - u2 k by ring] at hn
        rw [show p - (u2 k + 2 * I * γ) = u2 j - u2 k by dsimp [p]; ring, hn]
  have hB4 : Tendsto (fun u ↦ (u - p) * betheB4 γ u1 u2 u) (𝓝[≠] p)
      (𝓝 ((∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) *
        (-sinh (2 * I * γ) * ∏ k ∈ Finset.univ.erase j,
          sinh (u2 j - u2 k - 2 * I * γ) / sinh (u2 j - u2 k)))) := by
    have h1 := tendsto_prod_sinh_sub Finset.univ (fun k ↦ u1 k + I * γ)
      (fun k ↦ u1 k + 3 * I * γ) p fun k _ ↦ by
        rw [show p - (u1 k + 3 * I * γ) = u2 j - u1 k - I * γ by dsimp [p]; ring]; exact hd2 k
    have h2 := tendsto_sub_mul_prod_sinh_sub j (fun k ↦ u2 k + 4 * I * γ)
      (fun k ↦ u2 k + 2 * I * γ) p rfl hd3p
    refine ((h1.mul h2).congr fun u ↦ by rw [betheB4_apply_sub, mul_left_comm]).trans_eq
      (congrArg 𝓝 ?_)
    congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show p - (u1 k + I * γ) = u2 j - u1 k + I * γ by dsimp [p]; ring,
          show p - (u1 k + 3 * I * γ) = u2 j - u1 k - I * γ by dsimp [p]; ring]
    · rw [show p - (u2 j + 4 * I * γ) = -(2 * I * γ) by dsimp [p]; ring, Complex.sinh_neg]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show p - (u2 k + 4 * I * γ) = u2 j - u2 k - 2 * I * γ by dsimp [p]; ring,
          show p - (u2 k + 2 * I * γ) = u2 j - u2 k by dsimp [p]; ring]
  refine (tendsto_sub_mul_transferEigval_of hA hB1 hB2 hB3 hB4 hC).trans_eq (congrArg 𝓝 ?_)
  rw [residueLevel2_apply, show p - 4 * I * γ = u2 j - 2 * I * γ by dsimp [p]; ring]; ring

private theorem sinh_eq_two_cosh_sinh_half (z : ℂ) :
    sinh z = 2 * cosh (z / 2) * sinh (z / 2) := by
  have h := Complex.sinh_two_mul (x := z / 2); rw [show 2 * (z / 2) = z by ring] at h; rw [h]; ring

private theorem residueLevel2_poly_eq (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂)
    (hd1 : ∀ k : Fin m₁, sinh (u2 j - u1 k + I * γ) ≠ 0)
    (hd2 : ∀ k : Fin m₁, sinh (u2 j - u1 k - I * γ) ≠ 0) :
    residueLevel2 γ φ₂ u1 u2 j = sinh (2 * I * γ) *
      (∏ k ∈ Finset.univ.erase j, (2 : ℂ) / sinh (u2 j - u2 k)) *
      (∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) *
      (exp (I * φ₂) * (∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k + 2 * I * γ) / 2)) *
        (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) -
        ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2)) *
      ((∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k + 2 * I * γ) / 2)) *
        (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) +
        exp (-I * φ₂) * ∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k - 2 * I * γ) / 2)) := by
  let P₁ := ∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)
  let P₁' := ∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)
  let S_p := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k + 2 * I * γ) / 2)
  let S_m := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2)
  let C_p := ∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k + 2 * I * γ) / 2)
  let C_m := ∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k - 2 * I * γ) / 2)
  let D := ∏ k ∈ Finset.univ.erase j, (2 : ℂ) / sinh (u2 j - u2 k)
  have hPP' : P₁' * P₁ = 1 := by
    dsimp [P₁, P₁']; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ by field_simp [hd1 k, hd2 k]
  have h1 : (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) =
      D * C_p * S_p := by
    dsimp [D, C_p, S_p]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [sinh_eq_two_cosh_sinh_half]; ring
  have h2 : (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k + 2 * I * γ) / 2) *
      sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh (u2 j - u2 k)) = D * C_p * S_m := by
    dsimp [D, C_p, S_m]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have h3 : (∏ k ∈ Finset.univ.erase j, 2 * cosh ((u2 j - u2 k - 2 * I * γ) / 2) *
      sinh ((u2 j - u2 k + 2 * I * γ) / 2) / sinh (u2 j - u2 k)) = D * C_m * S_p := by
    dsimp [D, C_m, S_p]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have h4 : (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k - 2 * I * γ) / sinh (u2 j - u2 k)) =
      D * C_m * S_m := by
    dsimp [D, C_m, S_m]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [sinh_eq_two_cosh_sinh_half]; ring
  have hexp : exp (I * φ₂) * exp (-I * φ₂) = 1 := by rw [← Complex.exp_add]; simp
  rw [residueLevel2_apply, h1, h2, h3, h4]
  calc exp (I * φ₂) * sinh (2 * I * γ) * P₁ * (D * C_p * S_p) -
        sinh (2 * I * γ) * (D * C_p * S_m) + sinh (2 * I * γ) * (D * C_m * S_p) -
        exp (-I * φ₂) * sinh (2 * I * γ) * P₁' * (D * C_m * S_m)
      = exp (I * φ₂) * sinh (2 * I * γ) * (P₁' * P₁) * P₁ * (D * C_p * S_p) -
          sinh (2 * I * γ) * (P₁' * P₁) * (D * C_p * S_m) +
          sinh (2 * I * γ) * (P₁' * P₁) * (exp (I * φ₂) * exp (-I * φ₂)) * (D * C_m * S_p) -
          exp (-I * φ₂) * sinh (2 * I * γ) * P₁' * (D * C_m * S_m) := by
        rw [hPP', hexp]; ring
    _ = _ := by ring

/-- Vanishing of `residueLevel2` when the `j`-th level-2 twisted BAE holds. -/
theorem residueLevel2_eq_zero_of_bae (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂)
    (hd1 : ∀ k : Fin m₁, sinh (u2 j - u1 k + I * γ) ≠ 0)
    (hd2 : ∀ k : Fin m₁, sinh (u2 j - u1 k - I * γ) ≠ 0)
    (hbae : (∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) =
      exp (-I * φ₂) * ∏ k ∈ Finset.univ.erase j,
        sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh ((u2 j - u2 k + 2 * I * γ) / 2)) :
    residueLevel2 γ φ₂ u1 u2 j = 0 := by
  let P₁ := ∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)
  let S_p := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k + 2 * I * γ) / 2)
  let S_m := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2)
  have hP1 : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hd2 k) (hd1 k)
  have hbae' : P₁ = exp (-I * φ₂) * (S_m / S_p) := by rw [← Finset.prod_div_distrib]; exact hbae
  have hSp : S_p ≠ 0 := fun h0 ↦ hP1 (by rw [hbae', h0, div_zero, mul_zero])
  have hexp : exp (I * φ₂) * exp (-I * φ₂) = 1 := by rw [← Complex.exp_add]; simp
  have hfac : exp (I * φ₂) * S_p * P₁ - S_m = 0 := by
    calc exp (I * φ₂) * S_p * P₁ - S_m = (exp (I * φ₂) * exp (-I * φ₂)) * ((S_m / S_p) * S_p) -
          S_m := by rw [hbae']; ring
      _ = 0 := by rw [hexp, one_mul, div_mul_cancel₀ _ hSp, sub_self]
  rw [residueLevel2_poly_eq γ φ₂ u1 u2 j hd1 hd2]
  change _ * (exp (I * φ₂) * S_p * P₁ - S_m) * _ = 0
  rw [hfac, mul_zero, zero_mul]

/-- Two-branch factorization of `residueLevel2` showing the physical BAE and companion branches. -/
theorem residueLevel2_factorization (γ φ₂ : ℂ) {m₁ m₂ : ℕ}
    (u1 : Fin m₁ → ℂ) (u2 : Fin m₂ → ℂ) (j : Fin m₂)
    (hd1 : ∀ k : Fin m₁, sinh (u2 j - u1 k + I * γ) ≠ 0)
    (hd2 : ∀ k : Fin m₁, sinh (u2 j - u1 k - I * γ) ≠ 0)
    (hd3 : ∀ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k + 2 * I * γ) / 2) ≠ 0)
    (hd4 : ∀ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k + 2 * I * γ) / 2) ≠ 0) :
    residueLevel2 γ φ₂ u1 u2 j = sinh (2 * I * γ) * exp (I * φ₂) *
      (∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)) *
      (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) *
      ((∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) - exp (-I * φ₂) *
        ∏ k ∈ Finset.univ.erase j,
          sinh ((u2 j - u2 k - 2 * I * γ) / 2) / sinh ((u2 j - u2 k + 2 * I * γ) / 2)) *
      ((∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)) + exp (-I * φ₂) *
        ∏ k ∈ Finset.univ.erase j,
          cosh ((u2 j - u2 k - 2 * I * γ) / 2) / cosh ((u2 j - u2 k + 2 * I * γ) / 2)) := by
  let P₁ := ∏ k : Fin m₁, sinh (u2 j - u1 k - I * γ) / sinh (u2 j - u1 k + I * γ)
  let P₁' := ∏ k : Fin m₁, sinh (u2 j - u1 k + I * γ) / sinh (u2 j - u1 k - I * γ)
  let S_p := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k + 2 * I * γ) / 2)
  let S_m := ∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2)
  let C_p := ∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k + 2 * I * γ) / 2)
  let C_m := ∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k - 2 * I * γ) / 2)
  let D := ∏ k ∈ Finset.univ.erase j, (2 : ℂ) / sinh (u2 j - u2 k)
  have hSp : S_p ≠ 0 := Finset.prod_ne_zero_iff.mpr hd3
  have hCp : C_p ≠ 0 := Finset.prod_ne_zero_iff.mpr hd4
  have h1 : (∏ k ∈ Finset.univ.erase j, sinh (u2 j - u2 k + 2 * I * γ) / sinh (u2 j - u2 k)) =
      D * C_p * S_p := by
    dsimp [D, C_p, S_p]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [sinh_eq_two_cosh_sinh_half]; ring
  have hdivS : (∏ k ∈ Finset.univ.erase j, sinh ((u2 j - u2 k - 2 * I * γ) / 2) /
      sinh ((u2 j - u2 k + 2 * I * γ) / 2)) = S_m / S_p := by rw [Finset.prod_div_distrib]
  have hdivC : (∏ k ∈ Finset.univ.erase j, cosh ((u2 j - u2 k - 2 * I * γ) / 2) /
      cosh ((u2 j - u2 k + 2 * I * γ) / 2)) = C_m / C_p := by rw [Finset.prod_div_distrib]
  have hexp : exp (I * φ₂) * exp (-I * φ₂) = 1 := by rw [← Complex.exp_add]; simp
  have hF1 : exp (I * φ₂) * S_p * P₁ - S_m =
      S_p * exp (I * φ₂) * (P₁ - exp (-I * φ₂) * (S_m / S_p)) := by
    calc exp (I * φ₂) * S_p * P₁ - S_m
        = exp (I * φ₂) * S_p * P₁ - (exp (I * φ₂) * exp (-I * φ₂)) * (S_p * (S_m / S_p)) := by
          rw [hexp, one_mul, mul_div_cancel₀ _ hSp]
      _ = _ := by ring
  have hF2 : C_p * P₁ + exp (-I * φ₂) * C_m = C_p * (P₁ + exp (-I * φ₂) * (C_m / C_p)) := by
    calc C_p * P₁ + exp (-I * φ₂) * C_m
        = C_p * P₁ + exp (-I * φ₂) * (C_p * (C_m / C_p)) := by rw [mul_div_cancel₀ _ hCp]
      _ = _ := by ring
  rw [residueLevel2_poly_eq γ φ₂ u1 u2 j hd1 hd2, h1, hdivS, hdivC]
  calc sinh (2 * I * γ) * D * P₁' * (exp (I * φ₂) * S_p * P₁ - S_m) *
          (C_p * P₁ + exp (-I * φ₂) * C_m)
      = sinh (2 * I * γ) * D * P₁' * (S_p * exp (I * φ₂) * (P₁ - exp (-I * φ₂) * (S_m / S_p))) *
          (C_p * (P₁ + exp (-I * φ₂) * (C_m / C_p))) := by rw [hF1, hF2]
    _ = _ := by ring

end Papers.arxiv_2307_11511
